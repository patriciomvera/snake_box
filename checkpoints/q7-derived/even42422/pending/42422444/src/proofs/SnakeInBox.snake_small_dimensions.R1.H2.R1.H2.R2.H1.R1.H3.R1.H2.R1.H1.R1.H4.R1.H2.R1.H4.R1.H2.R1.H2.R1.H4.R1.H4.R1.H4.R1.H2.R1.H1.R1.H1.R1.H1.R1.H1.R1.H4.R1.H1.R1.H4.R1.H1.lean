import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s41597 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 140204578824415) (lf 6125057700878335901710) (lf 548875)) (node (lf 160532187643941) (lf 981870486714081308) (lf 9076743949046417866822) (lf 160532187643941)) (node (lf 581699) (lf 7896044219945569435678) (lf 581699) (lf 581699)) (node (lf 14832853149) (lf 1125988427864424474) (lf 14832853149) (lf 14832853149))) (node (node (lf 112709673787525) (lf 3424537) (lf 1071946878649925652) (lf 112709673787525)) (node (lf 3020201997) (lf 1144034160575987779) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 9150485876150976970798) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 5682227753418909384712) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3440973) (lf 9002956946363166375958) (lf 46731190542357)) (node (lf 1482805) (lf 7526974227183351070744) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 9298239996915272777818) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 7748524298456525225992) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102815008776331) (lf 3277175) (lf 1107993271479484452) (lf 102815008776331)) (node (lf 4094124085) (lf 6862972507520915324956) (lf 4094124085) (lf 4094124085)) (node (lf 8191327264458147414166) (lf 1125988426924900364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117028513516011702) (lf 7748380185467472363532) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 40134926016521) (lf 3162371) (lf 9224119712466432475150) (lf 40134926016521)) (node (lf 100617059377319) (lf 1134993975838007326) (lf 9224471030620763357266) (lf 100617059377319)) (node (lf 12027664488512367419458) (lf 9371927861033094037534) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8523603999) (lf 141300398866470) (lf 8523603999) (lf 8523603999))) (node (node (lf 43432789811215) (lf 3490079) (lf 1071965570347876372) (lf 43432789811215)) (node (lf 4228243471) (lf 7379400270195359711248) (lf 4228243471) (lf 4228243471)) (node (lf 13758931085) (lf 9150539922645040398388) (lf 13758931085) (lf 13758931085)) (node (lf 136904835670185) (lf 8559928836122088685576) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87421443301523) (lf 3424597) (lf 8560027925209495666714) (lf 87421443301523)) (node (lf 12416639143) (lf 7379508360984463310872) (lf 12416639143) (lf 12416639143)) (node (lf 1089990970954113170) (lf 1157502079175065608) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2056435) (lf 6124958620587021942796) (lf 2056435) (lf 2056435))) (node (node (lf 51131384569877) (lf 3375485) (lf 9224443983734231646244) (lf 51131384569877)) (node (lf 16980091061) (lf 7600896313666168111132) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 1071945231530573838) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302006923448) (lf 9002902897670079692812) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 900803498022609028) (lf 3178761) (lf 9002956941965119864846) (lf 900803498022609028)) (node (lf 101716168335525) (lf 963865983540813870) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101460473106039095304) (lf 8855337967672552390696) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1056861) (lf 141301338636370) (lf 1056861) (lf 1056861))) (node (node (lf 783713206245908618) (lf 3195179) (lf 9002704744784033169430) (lf 783713206245908618)) (node (lf 1071961176664227982) (lf 6862963493724590800912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405666967751) (lf 9298086856935755857978) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980418733) (lf 9076473698983914684424) (lf 16980418733) (lf 16980418733))) (node (node (lf 31337759301653) (lf 3539297) (lf 1107993270808395802) (lf 31337759301653)) (node (lf 3825639449) (lf 9150539907251877609496) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 1044923633363648520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 5682272791614206427148) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 52231030431771) (lf 774698305241579536) (lf 8781596026274342125606) (lf 52231030431771)) (node (lf 12819325087) (lf 8043744272225569259548) (lf 12819325087) (lf 12819325087)) (node (lf 67626341195803) (lf 141303619682324) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067032763) (lf 693632409685622798) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1269899) (lf 3408145) (lf 1044917583901540372) (lf 1269899)) (node (lf 8560118009301034123400) (lf 963880277192015939) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906121) (lf 9371729710346070769708) (lf 128107668906121) (lf 128107668906121)) (node (lf 1777825) (lf 141304022990970) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849055752) (lf 3522881) (lf 9224119716864478986262) (lf 82209907429036952849055752)) (node (lf 11879653521) (lf 8043681215233716191248) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 9150548940839411433544) (lf 7583965261) (lf 7583965261)) (node (lf 13503584177088541573198) (lf 8781388844198808289288) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 50031738724379) (lf 3342703) (lf 9224443978236673507354) (lf 50031738724379)) (node (lf 4094124059) (lf 7895918118056491204636) (lf 4094124059) (lf 4094124059)) (node (lf 119311441748167) (lf 1157509776025010188) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537923154006) (lf 8559982881516640485388) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 8191210140627843104918) (lf 783709902542848024) (lf 1098993770953605202) (lf 8191210140627843104918)) (node (lf 1564861) (lf 7527046288075924013086) (lf 1564861) (lf 1564861)) (node (lf 16846119067) (lf 1157560354231730198) (lf 16846119067) (lf 16846119067)) (node (lf 16980599029) (lf 7748308128972945932302) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1204363) (lf 9445881521099733975230) (lf 8560027918612425900046) (lf 1204363)) (node (lf 99517413499013) (lf 774706001822973982) (lf 9003083073541012045894) (lf 99517413499013)) (node (lf 125908377215173) (lf 9297996769550045495326) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353229) (lf 107763146694692) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293049477) (lf 3195163) (lf 891803990382395412) (lf 95118293049477)) (node (lf 11879686309) (lf 5756068777307456864272) (lf 11879686309) (lf 11879686309)) (node (lf 1495245659191222284) (lf 9298140893534214635566) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 66528037642281) (lf 7748263089678137262088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1243039678521868309) (lf 3359055) (lf 9076843001849941131286) (lf 1243039678521868309)) (node (lf 12416622757) (lf 6862900447727854010392) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157846519874) (lf 9372081016405773746266) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16175194289) (lf 8781596009781667708936) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043492070650799079562) (lf 3408249) (lf 8781541981979301953572) (lf 8043492070650799079562)) (node (lf 4094074925) (lf 7822203199355556839452) (lf 4094074925) (lf 4094074925)) (node (lf 9076798001593970114710) (lf 1157507577135939598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 9076545758776975998988) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1188989886728896521) (lf 3252619) (lf 1071964472984059918) (lf 1188989886728896521)) (node (lf 12215238823) (lf 1080956277062393896) (lf 9224444021117626990696) (lf 12215238823)) (node (lf 118211393167559) (lf 7527055300772736909352) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 1157552658723962918) (lf 14967070879) (lf 14967070879))) (node (node (lf 43433863536651) (lf 3260709) (lf 1071972167417741332) (lf 43433863536651)) (node (lf 97318524477583) (lf 8043483056850111528976) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330887) (lf 9372080995515052818484) (lf 61029271330887) (lf 61029271330887)) (node (lf 1117020815994978472) (lf 9224011622776840503304) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 118208171548823) (lf 3473751) (lf 9224110711864247484442) (lf 118208171548823)) (node (lf 12819292327) (lf 7379517368183718068248) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158293) (lf 1157507576733286408) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867061) (lf 8559928838321111941132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 121506572230797) (lf 3473789) (lf 945863685028069414) (lf 121506572230797)) (node (lf 4228341815) (lf 9150422815860589019164) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 1125988427059118094) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979451) (lf 8781596011980690964492) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1138699) (lf 3326217) (lf 9003056021156922195982) (lf 1138699)) (node (lf 128104984289447) (lf 1135002771931029550) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502125765) (lf 9371864816135868874792) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 130855038361710) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 927837191354310794) (lf 3326251) (lf 882795696984719382) (lf 927837191354310794)) (node (lf 3288702993) (lf 6862972500923845558288) (lf 3288702993) (lf 3288702993)) (node (lf 13893165199) (lf 9298140900131284402234) (lf 13893165199) (lf 13893165199)) (node (lf 138554573095084) (lf 7305604282303086018568) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 84628054252200188107194376) (lf 3260771) (lf 8781541976481743814682) (lf 84628054252200188107194376)) (node (lf 8120639513) (lf 9371927857734559154200) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269653364932) (lf 1157559253780561928) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664330421) (lf 7305586270103599759372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664234464075638292494) (lf 900799095143686160) (lf 9003083055948826001446) (lf 86441664234464075638292494)) (node (lf 17114325175) (lf 9371927859933582409756) (lf 17114325175) (lf 17114325175)) (node (lf 12765696389844770185242) (lf 738678859641421846) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1144052860663513274) (lf 891790796242714638) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 42333143965709) (lf 3522833) (lf 738675003700232212) (lf 42333143965709)) (node (lf 7181033517) (lf 1117004865827602499) (lf 7181033517) (lf 7181033517)) (node (lf 8560262138234951729288) (lf 8855337969871575646252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 876611) (lf 1157552661676752978) (lf 876611) (lf 876611))) (node (node (lf 6493974569610265067656) (lf 3227975) (lf 1071964473520930838) (lf 6493974569610265067656)) (node (lf 12282405011) (lf 9371864802941729341456) (lf 12282405011) (lf 12282405011)) (node (lf 7583965201) (lf 9372062994310682837068) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735759) (lf 882796795556839432) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738707979) (lf 3457393) (lf 7305658340891777351716) (lf 50031738707979)) (node (lf 8254906427) (lf 9297870667660967264284) (lf 8254906427) (lf 8254906427)) (node (lf 119311441649815) (lf 1157516373094875148) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672243) (lf 9224065668171392303116) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 270367) (lf 1080947480969371672) (lf 1099005865581510760) (lf 270367)) (node (lf 2105535) (lf 6862972508620426952734) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 107762945310746) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345000124) (lf 9076473702282449567758) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 13221568645) (lf 1056895) (lf 9224110705267177717774) (lf 13221568645)) (node (lf 1026919682362613892) (lf 900806791725080606) (lf 9224471024023693590598) (lf 1026919682362613892)) (node (lf 125908377182341) (lf 7896125284738862252062) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376087631) (lf 1044925284308811812) (lf 6376087631) (lf 6376087631))) (node (node (lf 7526974222789667537028) (lf 3391773) (lf 108864805060628) (lf 7526974222789667537028)) (node (lf 11611185293) (lf 7379382255796850196496) (lf 11611185293) (lf 11611185293)) (node (lf 14832738501) (lf 9372062977818008420398) (lf 14832738501) (lf 14832738501)) (node (lf 1621361844068098088) (lf 9224002615577585745928) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 30238650343447) (lf 3539279) (lf 9224443976037650251798) (lf 30238650343447)) (node (lf 16443154597) (lf 9371657641756916432920) (lf 16443154597) (lf 16443154597)) (node (lf 133605361361107) (lf 88520082333708) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 8781695088973470040072) (lf 16577896691) (lf 16577896691))) (node (node (lf 8043618172539877081226) (lf 3506553) (lf 8781596025174830497828) (lf 8043618172539877081226)) (node (lf 8389107757) (lf 8043591149838238384156) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 747686058359308302) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 1044942875085570060) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 92919001325701) (lf 3326211) (lf 7748524301755060109326) (lf 92919001325701)) (node (lf 57727112241189) (lf 900814488306475052) (lf 9224480053213180903534) (lf 57727112241189)) (node (lf 14362984647) (lf 7379508369780556333096) (lf 14362984647) (lf 14362984647)) (node (lf 17114587343) (lf 1125991177113255974) (lf 17114587343) (lf 17114587343))) (node (node (lf 9961593105863934074890) (lf 3211559) (lf 1108013059601661972) (lf 9961593105863934074890)) (node (lf 131404458746023) (lf 7379409277394614468624) (lf 131404458746023) (lf 131404458746023)) (node (lf 12322848423588720590862) (lf 9298140897932261146678) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1007723) (lf 945830694041583624) (lf 1007723) (lf 1007723))) (node (node (lf 118209782210711) (lf 3440987) (lf 8560036932408750424090) (lf 118209782210711)) (node (lf 16577388695) (lf 8043618169236979400728) (lf 16577388695) (lf 16577388695)) (node (lf 12544308438262711230484) (lf 747686057956655112) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1675405039931916340) (lf 9224011624975863758860) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8117414157133615939724) (lf 3383707) (lf 1107993271613702182) (lf 8117414157133615939724)) (node (lf 4228309039) (lf 8043681221830785957916) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 141297579147284) (lf 14564270233) (lf 14564270233)) (node (lf 13946306041455445885018) (lf 9003056020057410568204) (lf 13946306041455445885018) (lf 13946306041455445885018)))) (node (node (node (lf 1812062219) (lf 3326221) (lf 9076870019049658892302) (lf 1812062219)) (node (lf 128104984289445) (lf 900822184887869498) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906183) (lf 9150548923247225389096) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105567) (lf 141303620337780) (lf 2105567) (lf 2105567))) (node (node (lf 44531361898509) (lf 3424567) (lf 8781388851895389683734) (lf 44531361898509)) (node (lf 7583703057) (lf 7822230214356251344912) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 9298276008120105762874) (lf 131406606491847) (lf 131406606491847)) (node (lf 1957999) (lf 9002704737087451774984) (lf 1957999) (lf 1957999))) (node (node (lf 972878685320454294) (lf 3211625) (lf 8560235090792355086362) (lf 972878685320454294)) (node (lf 16711622839) (lf 6346391615862070296604) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907539) (lf 1157503178955145228) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040563618382004) (lf 9002686724887965515788) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 87421577519247) (lf 963849490866397200) (lf 945864786552963142) (lf 87421577519247)) (node (lf 516153) (lf 6346436652957855711262) (lf 516153) (lf 516153)) (node (lf 16846135515) (lf 107762945277974) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 1098956382188765198) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9887797112474236461066) (lf 3293461) (lf 1098962979258581012) (lf 9887797112474236461066)) (node (lf 7181033483) (lf 1117005965339246659) (lf 7181033483) (lf 7181033483)) (node (lf 13893214347) (lf 9372026947921477763116) (lf 13893214347) (lf 13893214347)) (node (lf 1908965) (lf 1157555961688080488) (lf 1908965) (lf 1908965))) (node (node (lf 7674638256168252833928) (lf 3375433) (lf 7748524306153106620438) (lf 7674638256168252833928)) (node (lf 12550856851) (lf 9371927853336512643088) (lf 12550856851) (lf 12550856851)) (node (lf 14027448465) (lf 9372026966613175435342) (lf 14027448465) (lf 14027448465)) (node (lf 139654084813006) (lf 9224119709167897591816) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 10404369013426501148682) (lf 3178869) (lf 9002758795676143108132) (lf 10404369013426501148682)) (node (lf 16845873339) (lf 6862945485923151052828) (lf 16845873339) (lf 16845873339)) (node (lf 122609976631447) (lf 945844441829752844) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204444672183) (lf 7748371178268217606156) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319071) (lf 774704902311346204) (lf 1108016363371151470) (lf 1319071)) (node (lf 2105533) (lf 7822230222052832739358) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 945844442769276954) (lf 8389369941) (lf 8389369941)) (node (lf 69827243663455) (lf 882790198889627662) (lf 69827243663455) (lf 69827243663455))))) (node (node (node (node (lf 882795696314450053) (lf 2105599) (lf 8560036925811680657422) (lf 882795696314450053)) (node (lf 1324087980348211239) (lf 963857187447791646) (lf 9224416987425234813010) (lf 1324087980348211239)) (node (lf 1026937276696404100) (lf 8043744273325080887326) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8523604055) (lf 1157559255659610148) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046286980976582788) (lf 3522845) (lf 135253084520468) (lf 7527046286980976582788)) (node (lf 3288719375) (lf 8043465042451602014224) (lf 3288719375) (lf 3288719375)) (node (lf 14832738445) (lf 7822320306140008218676) (lf 14832738445) (lf 14832738445)) (node (lf 128108474212521) (lf 6051171642093026263048) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1252030385236410391) (lf 3277139) (lf 6125057707475405668378) (lf 1252030385236410391)) (node (lf 34638307581975) (lf 7822176175558769311768) (lf 34638307581975) (lf 34638307581975)) (node (lf 1089990970954121427) (lf 141303619682337) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846348531) (lf 639588114242846732) (lf 16846348531) (lf 16846348531))) (node (node (lf 51129237069845) (lf 3244411) (lf 8781695104366632828964) (lf 51129237069845)) (node (lf 12685107357) (lf 8043600157037493141532) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 141300398669838) (lf 5973385241) (lf 5973385241)) (node (lf 136905775456441) (lf 1126007668378386444) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 9076689875064563744782) (lf 110511187435657)) (node (lf 57727112224777) (lf 900815587818102830) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 9297996775047603634216) (lf 57730333745223) (lf 57730333745223)) (node (lf 778329) (lf 141300533329990) (lf 778329) (lf 778329))) (node (node (lf 113810124972175) (lf 3326247) (lf 882790199426498582) (lf 113810124972175)) (node (lf 1071961176731410598) (lf 6420223621556246741008) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12322920488879339913230) (lf 9372080996614564446262) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980517069) (lf 6051207670890045292552) (lf 16980517069) (lf 16980517069))) (node (node (lf 963870386419859607) (lf 3440993) (lf 945863684222763034) (lf 963870386419859607)) (node (lf 9076653869361651826838) (lf 7896107267041817853976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206611) (lf 107761267384328) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 107761534926860) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 34636696870935) (lf 684626312694005776) (lf 9002902911963730853926) (lf 34636696870935)) (node (lf 8523341871) (lf 8043708243428550230044) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978131) (lf 17248583700) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204713140443) (lf 9224443970540092112908) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 10403029131) (lf 3260687) (lf 693636807732150292) (lf 10403029131)) (node (lf 6789194545579406164104) (lf 981886979388497978) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 7527055302971760164908) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105565) (lf 141303754555510) (lf 2105565) (lf 2105565))) (node (node (lf 44533509398537) (lf 3408193) (lf 7305658333195195957270) (lf 44533509398537)) (node (lf 16174686383) (lf 9297996761853464100880) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 8855365006862502707272) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574767) (lf 882795696045195272) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17044376608779) (lf 3211631) (lf 9224317877447106904090) (lf 17044376608779)) (node (lf 12416524441) (lf 7379409283991684235292) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 1157507577001721868) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 6125012663782550487052) (lf 2023543) (lf 2023543))) (node (node (lf 105014031999119) (lf 1134986279256612880) (lf 1107994373138595910) (lf 105014031999119)) (node (lf 466993) (lf 8043537107742221467678) (lf 466993) (lf 466993)) (node (lf 16846151899) (lf 1044923634303172630) (lf 16846151899) (lf 16846151899)) (node (lf 14020102025499227619388) (lf 6051207674188580175886) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 112709673787531) (lf 3293463) (lf 107763145670676) (lf 112709673787531)) (node (lf 1342130966965354506) (lf 1144030862041055299) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 119860593524874) (lf 9297996778346138517550) (lf 119860593524874) (lf 119860593524874)) (node (lf 2007269) (lf 1157559260625666158) (lf 2007269) (lf 2007269))) (node (node (lf 1269907) (lf 3490121) (lf 9076689879462610255894) (lf 1269907)) (node (lf 133053390700724) (lf 6346382606463792283672) (lf 133053390700724) (lf 133053390700724)) (node (lf 16174948553) (lf 9372081013107238862932) (lf 16174948553) (lf 16174948553)) (node (lf 139654017433774) (lf 1071964472581406728) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 102814874558611) (lf 3162487) (lf 945863684893851684) (lf 102814874558611)) (node (lf 138001528610971) (lf 6862963500321660567580) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068487) (lf 1071945231396356108) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 9076536751577721241612) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 900805692213452828) (lf 1126035159927177334) (lf 1351717)) (node (lf 1450145) (lf 7379535385880762466334) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 1071945232335880218) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186097745982) (lf 8781343811501069385742) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))) (node (node (node (node (node (lf 17314627594) (lf 140203773386943) (lf 882795696447848462) (lf 17314627594)) (node (lf 160532187676709) (lf 1080949679992627228) (lf 9224317901636362715206) (lf 160532187676709)) (node (lf 680003) (lf 8043618172535514284062) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 1157562553523453978) (lf 14832804045) (lf 14832804045))) (node (node (lf 95118293082253) (lf 3473689) (lf 1107975676205760532) (lf 95118293082253)) (node (lf 4094009357) (lf 1117024657037197379) (lf 4094009357) (lf 4094009357)) (node (lf 182525104881741) (lf 9371846805035894243374) (lf 182525104881741) (lf 182525104881741)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 3457357) (lf 9076743922658138800150) (lf 46732801155093)) (node (lf 33538661720085) (lf 7895909108658213191704) (lf 33538661720085) (lf 33538661720085)) (node (lf 12470404365078758056002) (lf 9372026973210245202010) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 13577380161131920359472) (lf 8781541966586139164680) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 120407194820747) (lf 3309943) (lf 1126007669988999204) (lf 120407194820747)) (node (lf 4094124077) (lf 7379481341585722294300) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571222) (lf 88520215658510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050661371592886) (lf 8560036924712169029644) (lf 1144050661371592886) (lf 1144050661371592886)))) (node (node (node (lf 40134926082057) (lf 3195139) (lf 891820487888912398) (lf 40134926082057)) (node (lf 100067236446375) (lf 1144001175226966046) (lf 9224480037820018114642) (lf 100067236446375)) (node (lf 1468216364308684866) (lf 9372026940224896368670) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967070935) (lf 891803996489564198) (lf 14967070935) (lf 14967070935))) (node (node (lf 43433863553039) (lf 3178789) (lf 1107994367903711252) (lf 43433863553039)) (node (lf 7449600047) (lf 7600761199080276983824) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 9298113875234985246772) (lf 1695823) (lf 1695823)) (node (lf 1117024664621449416) (lf 8781289765007005958152) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 100615582834835) (lf 3539285) (lf 8781388854094412939290) (lf 100615582834835)) (node (lf 12416639127) (lf 7822230218754297856024) (lf 12416639127) (lf 12416639127)) (node (lf 1744981) (lf 725157614459142152) (lf 1744981) (lf 1744981)) (node (lf 1990867) (lf 882783601685544972) (lf 1990867) (lf 1990867))) (node (node (lf 85837127663781805736280084) (lf 3391869) (lf 9224471005331995918372) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 7822257242551085383708) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 1157555955648282638) (lf 14564384969) (lf 14564384969)) (node (lf 9445854496202495295672) (lf 9076689873965052117004) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 900812294115631236) (lf 3211529) (lf 9076743918260092289038) (lf 900812294115631236)) (node (lf 92919941079177) (lf 981880382318731310) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 9150485872852442087464) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 729169) (lf 127556503478376) (lf 729169) (lf 729169))) (node (node (lf 927828394321764490) (lf 3244331) (lf 9076491721079005593622) (lf 927828394321764490)) (node (lf 1450033) (lf 7600833256674315042832) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 8043735281518988918842) (lf 114912858267791) (lf 114912858267791)) (node (lf 15369609389) (lf 6051225685288554807304) (lf 15369609389) (lf 15369609389))) (node (node (lf 84626873552489231146975240) (lf 3162467) (lf 1126007669317910554) (lf 84626873552489231146975240)) (node (lf 8120639541) (lf 9298113859841822457880) (lf 8120639541) (lf 8120639541)) (node (lf 990910679573217476) (lf 1157552656710696968) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905641205941) (lf 6051207673089068548108) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 34636696838159) (lf 783705504496336912) (lf 9076743931454231822374) (lf 34636696838159)) (node (lf 17114325179) (lf 8855419025868775440412) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694811) (lf 141303753916436) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578857147) (lf 738668406630416398) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 1155085) (lf 3440913) (lf 1071939182068416532) (lf 1155085)) (node (lf 8560118009301034107016) (lf 1080973869248479299) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 9371765739143089799212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105553) (lf 945864784204152902) (lf 2105553) (lf 2105553))) (node (node (lf 79724190736521) (lf 3547567) (lf 891820488425783318) (lf 79724190736521)) (node (lf 16174686377) (lf 7600977371862391160848) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 9372026963314640552008) (lf 5436448785) (lf 5436448785)) (node (lf 13503584177088541573166) (lf 9002749773083725561864) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 32437673615371) (lf 3375473) (lf 9076897047244492931098) (lf 32437673615371)) (node (lf 8254890043) (lf 8043492070646436053020) (lf 8254890043) (lf 8254890043)) (node (lf 135804250415315) (lf 738678858970333196) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537923153974) (lf 8781343810401557757964) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 8191210140627843104910) (lf 837753098071392280) (lf 1108000970208362578) (lf 8191210140627843104910)) (node (lf 1564857) (lf 8043555122140730982430) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 1125988427595989014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 8559964868217642598414) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 9799024772) (lf 9445881521099197104318) (lf 8781388847497343172622) (lf 9799024772)) (node (lf 810742502202318980) (lf 783713201077731358) (lf 9076870049835984470086) (lf 810742502202318980)) (node (lf 117111478853765) (lf 9371783745845017919518) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832738461) (lf 141300398850084) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3244315) (lf 945847186716147732) (lf 112710479093893)) (node (lf 11879686285) (lf 5829855753602429288464) (lf 11879686285) (lf 11879686285)) (node (lf 14027432133) (lf 9371927869829187059758) (lf 14027432133) (lf 14027432133)) (node (lf 62129453998121) (lf 8559919828922833928200) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1243039680132481045) (lf 3408207) (lf 9224416954439885979670) (lf 1243039680132481045)) (node (lf 16443187381) (lf 7379409281792660979736) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 9372063014101892137072) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175145137) (lf 9002956938666584981512) (lf 16175145137) (lf 16175145137))) (node (node (lf 8043618172539944263826) (lf 3424633) (lf 9002902910864219226148) (lf 8043618172539944263826)) (node (lf 4094074909) (lf 8043564128240474112028) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 725164211931660302) (lf 1777753) (lf 1777753)) (node (lf 66528440393817) (lf 9224119711366920847372) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1188989886728962057) (lf 3260675) (lf 1098986070748332046) (lf 1188989886728962057)) (node (lf 1384489) (lf 1116985074618228776) (lf 9224471042715391262824) (lf 1384489)) (node (lf 117661570236615) (lf 7822203205952626606120) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038159) (lf 1098969579348983846) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863667727) (lf 3309861) (lf 1098993765584617492) (lf 43433863667727)) (node (lf 131403519221927) (lf 6198817656675055681552) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 8043618185729653817398) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117024664621220008) (lf 738665108095533064) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 118209782161559) (lf 3539287) (lf 882796796764799002) (lf 118209782161559)) (node (lf 12819292311) (lf 7527091320773662916632) (lf 12819292311) (lf 12819292311)) (node (lf 12544308438262711230546) (lf 725164211529007112) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528305913909) (lf 8781289767206029213708) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 846764701413228684) (lf 3506557) (lf 1044942876830400550) (lf 846764701413228684)) (node (lf 4228341807) (lf 9297996768450533867548) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 88520752545812) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 9002956940865608237068) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 1006739467) (lf 3178765) (lf 9076842997451894620174) (lf 1006739467)) (node (lf 128105521160359) (lf 1144009971319988270) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147973) (lf 8855364989270316662824) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827037) (lf 141303217684590) (lf 1827037) (lf 1827037))) (node (node (lf 1187857) (lf 3506477) (lf 7305649325995941199894) (lf 1187857)) (node (lf 7583703085) (lf 7527055287578597376016) (lf 7583703085) (lf 7583703085)) (node (lf 16040845519) (lf 9371927876426256826426) (lf 16040845519) (lf 16040845519)) (node (lf 131956697825452) (lf 7748326140072920563720) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 119307280507017) (lf 3309923) (lf 9002902905366661087258) (lf 119307280507017)) (node (lf 12416639157) (lf 9372026936926361485336) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716100) (lf 1107974028146950152) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 134705544077493) (lf 7748308127873434304524) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86441664369572614550798358) (lf 918813493921603600) (lf 9224443984833743274022) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 9372026939125384740892) (lf 12819226783) (lf 12819226783)) (node (lf 12765696389844703002650) (lf 1157515274254319638) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1144052860663316666) (lf 945833992576466958) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 42334217707533) (lf 3178773) (lf 107762474500116) (lf 42334217707533)) (node (lf 7181131821) (lf 1144026463994478659) (lf 7181131821) (lf 7181131821)) (node (lf 8560262142083443769480) (lf 7822338316140471222316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 23757406274) (lf 1071972168693039186) (lf 23757406274) (lf 23757406274))) (node (node (lf 7674566190327676371080) (lf 3260743) (lf 1098986071285202966) (lf 7674566190327676371080)) (node (lf 16308953269) (lf 8043735258429244735504) (lf 16308953269) (lf 16308953269)) (node (lf 14027448525) (lf 9372081008709192351820) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735727) (lf 7305658325498614562824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404224882845128286218) (lf 3482023) (lf 7748380198661611896868) (lf 10404224882845128286218)) (node (lf 67624193450011) (lf 9371657643955939688476) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415255) (lf 107762945196044) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775538391) (lf 6125057699778824273932) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 270365) (lf 1116976278525206552) (lf 1108013064836268136) (lf 270365)) (node (lf 1548473) (lf 8043564129339985739806) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 107762475343898) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 9224047654872394416142) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 11074117765) (lf 1056893) (lf 882796795959492622) (lf 11074117765)) (node (lf 1026919682631049348) (lf 918821190502998046) (lf 9224480031222948347974) (lf 1026919682631049348)) (node (lf 1026937276964864197) (lf 8043699237328807100446) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523604059) (lf 1157552658589745188) (lf 8523604059) (lf 8523604059))) (node (node (lf 7527046280383705464964) (lf 3440925) (lf 115461874925588) (lf 7527046280383705464964)) (node (lf 12684992653) (lf 7526956208386795044880) (lf 12684992653) (lf 12684992653)) (node (lf 1679557) (lf 9372080992216517935150) (lf 1679557) (lf 1679557)) (node (lf 1621357445551554600) (lf 639585915219591176) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 47830836387863) (lf 3162451) (lf 9076897045045469675542) (lf 47830836387863)) (node (lf 1098981675520925860) (lf 6420223625954293252120) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410819158163) (lf 88520753422358) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 9224416946743304585224) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286173) (lf 3539321) (lf 9002956954059747770404) (lf 1286173)) (node (lf 8389107741) (lf 9150395794262824747036) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 107761669251086) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 1071964472849842188) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 110511187370117) (lf 3350935) (lf 8560181040999756775438) (lf 110511187370117)) (node (lf 26940786663433) (lf 918828887084392492) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 7822230227550390878248) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 108864805060641) (lf 14966972575) (lf 14966972575))) (node (node (lf 9961593105864873598986) (lf 3227943) (lf 1108016358136594452) (lf 9961593105864873598986)) (node (lf 131403384938639) (lf 7526983229984559317008) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182758518798) (lf 9371927874227233570870) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980517093) (lf 1044909887320129544) (lf 16980517093) (lf 16980517093))) (node (node (lf 819742003801809042) (lf 3318163) (lf 8781397861293667696666) (lf 819742003801809042)) (node (lf 105015642742935) (lf 9297996766251510611992) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 1157516372826439688) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407238955171892) (lf 675616911396077580) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 990895282853224588) (lf 3473791) (lf 1126007670123216934) (lf 990895282853224588)) (node (lf 4228309023) (lf 7822338307344378200092) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 13153607700) (lf 16711884953) (lf 16711884953)) (node (lf 13946297033705294348346) (lf 9076842996352382992396) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 122891) (lf 3162383) (lf 9224443971639603740686) (lf 122891)) (node (lf 101716168319113) (lf 918836583665786938) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 9371927866530652176424) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 135253084520481) (lf 1826977) (lf 1826977))) (node (node (lf 26939175854089) (lf 3506487) (lf 9076536757075279380502) (lf 26939175854089)) (node (lf 11879702701) (lf 8043591143241168617488) (lf 11879702701) (lf 11879702701)) (node (lf 131405532684431) (lf 9372062984415078187066) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574827) (lf 9076491713382424199176) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7969822190145161576584) (lf 3260777) (lf 8781596019677272358938) (lf 7969822190145161576584)) (node (lf 12416622761) (lf 6420178592157042720796) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 88520081440780) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150688575524852891828) (lf 9076473701182937939980) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 105014032031895) (lf 981863889644314640) (lf 1044943978355294278) (lf 105014032031895)) (node (lf 516145) (lf 6420223629252828135454) (lf 516145) (lf 516145)) (node (lf 14832853147) (lf 891801246972297238) (lf 14832853147) (lf 14832853147)) (node (lf 68727732084829) (lf 1107963581577723918) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 9887797121270329483274) (lf 3326229) (lf 1107970178647539732) (lf 9887797121270329483274)) (node (lf 1342104577880981514) (lf 1144027563506122819) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14698520715) (lf 9372080991117006307372) (lf 14698520715) (lf 14698520715)) (node (lf 16443580645) (lf 1157559260223012968) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403111059) (lf 3408201) (lf 8560181045397803286550) (lf 10403111059)) (node (lf 16308986039) (lf 9372026932528314974224) (lf 16308986039) (lf 16308986039)) (node (lf 14027432137) (lf 9372062995410194464846) (lf 14027432137) (lf 14027432137)) (node (lf 139654084812974) (lf 891820487486259208) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 87421711769747) (lf 3277173) (lf 9076545771971115532324) (lf 87421711769747)) (node (lf 138001394393243) (lf 7379454319987958022172) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804116164807) (lf 1157540562351046668) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 8560027917512914272268) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319069) (lf 783712101566103580) (lf 1126030761880666222) (lf 1319069)) (node (lf 1515697) (lf 8043591150937750011934) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 1157540563290570778) (lf 6241820701) (lf 6241820701)) (node (lf 69827243663423) (lf 7305604285601620901902) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 1122313) (lf 2105597) (lf 8781397854696597929998) (lf 1122313)) (node (lf 161631296618535) (lf 981871586225709086) (lf 9003083080138081812562) (lf 161631296618535)) (node (lf 1026937276964839556) (lf 8855419026968287068190) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6376054815) (lf 1125990074983677985) (lf 6376054815) (lf 6376054815))) (node (node (lf 1171471) (lf 3359007) (lf 137452107808788) (lf 1171471)) (node (lf 7449485359) (lf 5829873768000938803216) (lf 7449485359) (lf 7449485359)) (node (lf 1679501) (lf 9371864822732938641460) (lf 1679501) (lf 1679501)) (node (lf 136905372803273) (lf 6124958618387998687240) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1252047977422454807) (lf 3293523) (lf 882795697253154842) (lf 1252047977422454807)) (node (lf 65424633159703) (lf 6420241640352802766872) (lf 65424633159703) (lf 65424633159703)) (node (lf 981902380739747986) (lf 134151224172660) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577880275) (lf 5534662810227242549260) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537051025421) (lf 3277179) (lf 9076843009546522525732) (lf 33537051025421)) (node (lf 16980091067) (lf 9371765730346996776988) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 891801246435426318) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 7748524300655548481548) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 9224263827654508593166) (lf 110512261177481)) (node (lf 89464347826477860678582280) (lf 918829986596020270) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 48933166964745) (lf 7600959370658021179432) (lf 48933166964745) (lf 48933166964745)) (node (lf 778321) (lf 115461874925601) (lf 778321) (lf 778321))) (node (node (lf 113811198713999) (lf 3506473) (lf 7305604289999667413014) (lf 113811198713999)) (node (lf 1071953480082833550) (lf 7379454313390888255504) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448519) (lf 8043681238323460374586) (lf 14027448519) (lf 14027448519)) (node (lf 16980517037) (lf 882787999463686152) (lf 16980517037) (lf 16980517037))) (node (node (lf 963870386419851410) (lf 3473761) (lf 1044942876025094170) (lf 963870386419851410)) (node (lf 3825655861) (lf 8043681219631762702360) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 141300398620680) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 891789696731086860) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 52228882915351) (lf 702640711203520528) (lf 9076689888258703278118) (lf 52228882915351)) (node (lf 8523341855) (lf 8043735265026314502172) (lf 8523341855) (lf 8523341855)) (node (lf 51133398278171) (lf 115459526115348) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204713140411) (lf 9076897039547911536652) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 1155211) (lf 3293455) (lf 738672804676943892) (lf 1155211)) (node (lf 8560118009301034123428) (lf 1144016568389754938) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 7600842279266732589100) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810593) (lf 137452107808801) (lf 1810593) (lf 1810593))) (node (node (lf 82209907356971112272592904) (lf 3440961) (lf 7748380190965030502422) (lf 82209907356971112272592904)) (node (lf 11879686313) (lf 9371783738148436525072) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 9150512912042392404040) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 7305649318299359805448) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 32437673631771) (lf 3244399) (lf 9003056027753991962650) (lf 32437673631771)) (node (lf 16711622825) (lf 7526983236581629083676) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151174) (lf 693631310643806220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511255) (lf 882790198755409932) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 122606218043535) (lf 1143993478645571600) (lf 1126008771648110662) (lf 122606218043535)) (node (lf 1056825) (lf 8855193846986918133790) (lf 1056825) (lf 1056825)) (node (lf 14967070875) (lf 1157552657650221078) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658288700) (lf 6124994650483552600078) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 112711552835723) (lf 3326231) (lf 891802890870751252) (lf 112711552835723)) (node (lf 1342130966965370890) (lf 981902372551442499) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 13826097290) (lf 9371783754641110941742) (lf 13826097290) (lf 13826097290)) (node (lf 1876165) (lf 1126030759531855982) (lf 1876165) (lf 1876165))) (node (node (lf 14161240211) (lf 3539273) (lf 9224263832052555104278) (lf 14161240211)) (node (lf 133053122248850) (lf 6420169582758764707864) (lf 133053122248850) (lf 133053122248850)) (node (lf 14027399313) (lf 9150666042126304673878) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 1098986070345678856) (lf 1974385) (lf 1974385))) (node (node (lf 120407060603027) (lf 3211639) (lf 1044942876696182820) (lf 120407060603027)) (node (lf 16845856923) (lf 7822194192156302082076) (lf 16845856923) (lf 16845856923)) (node (lf 122609976533143) (lf 1098966829160628236) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310192311) (lf 9224110704167666089996) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29140078370853) (lf 918820090991370268) (lf 8560235114981610897478) (lf 29140078370853)) (node (lf 2105521) (lf 7527109338470707314718) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 1098966830100152346) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711701987074490430) (lf 9002704740385986658318) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))))) (node (node (node (node (node (lf 1138821) (lf 9445881521099734106334) (lf 7305649321597894688782) (lf 1138821)) (node (lf 99517413531813) (lf 1116978477548462108) (lf 8781695123058330501190) (lf 99517413531813)) (node (lf 117111747322053) (lf 8855274911780210950174) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 747687708901818404) (lf 16980353237) (lf 16980353237))) (node (node (lf 112710479126669) (lf 3490073) (lf 1125990074983677972) (lf 112710479126669)) (node (lf 11068316686594672459788) (lf 1144046255204073539) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1495245659191222284) (lf 9150512897748741242926) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1908841) (lf 882782501905465352) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3490125) (lf 9224317875248083648534) (lf 46732801187861)) (node (lf 64324987297813) (lf 8043483061248158040088) (lf 64324987297813) (lf 64324987297813)) (node (lf 1522263958689046594) (lf 9298276025712291807322) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16175194345) (lf 9076689871766028861448) (lf 16175194345) (lf 16175194345))) (node (node (lf 120409073901723) (lf 3342711) (lf 7748524313849688014884) (lf 120409073901723)) (node (lf 4094124061) (lf 7527055294175667142684) (lf 4094124061) (lf 4094124061)) (node (lf 9076770979996205891734) (lf 141296773791758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280234678) (lf 8781397853597086302220) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1188972293469110281) (lf 3219847) (lf 945863683417456654) (lf 1188972293469110281)) (node (lf 11678318759) (lf 783718698635870248) (lf 9003083092232709718120) (lf 11678318759)) (node (lf 1468220762355195970) (lf 9372080983420424912926) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967070927) (lf 945847192018108454) (lf 14967070927) (lf 14967070927))) (node (node (lf 25840603750411) (lf 3195173) (lf 1126008766681628692) (lf 25840603750411)) (node (lf 7449468943) (lf 7822122127965194256400) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806791) (lf 9371900851529957670964) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621449384) (lf 9002650693891923230728) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 118207768879251) (lf 3359063) (lf 9002749782979330211866) (lf 118207768879251)) (node (lf 101717107859607) (lf 9150395792063801491480) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369429) (lf 141296371138568) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 7305550241306580729868) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280076) (lf 3416479) (lf 9224480012531250675748) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 8043618171436002656284) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 1157559254183215118) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 9224263826554996965388) (lf 2056315) (lf 2056315)))) (node (node (node (lf 900812294652502148) (lf 3227913) (lf 9224317870850037137422) (lf 900812294652502148)) (node (lf 128104447402149) (lf 1080959575597277230) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532535098593320968) (lf 9298059825442386935848) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1056857) (lf 127556503216232) (lf 1056857) (lf 1056857))) (node (node (lf 927837190414786698) (lf 3260715) (lf 9224065673668950442006) (lf 927837190414786698)) (node (lf 3288719405) (lf 7822194185559232315408) (lf 3288719405) (lf 3288719405)) (node (lf 14966972615) (lf 8855419042361449857082) (lf 14966972615) (lf 14966972615)) (node (lf 16980222125) (lf 6125012661583527231496) (lf 16980222125) (lf 16980222125))) (node (node (lf 84628054252200188107210772) (lf 3195235) (lf 7748524308352129875994) (lf 84628054252200188107210772)) (node (lf 3825541145) (lf 9371909843336049639448) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269854716114) (lf 1071945231127920648) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641074869) (lf 6124994649384040972300) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 52228882882575) (lf 810727102260609040) (lf 9224317884044176670758) (lf 52228882882575)) (node (lf 12819292335) (lf 9150566931048665137180) (lf 12819292335) (lf 12819292335)) (node (lf 12765696389844770185298) (lf 137449758998548) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 140204578660539) (lf 747675606019375118) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 15944059559947) (lf 3457297) (lf 1107967979624251412) (lf 15944059559947)) (node (lf 3959808045) (lf 1117002666804314179) (lf 3959808045) (lf 3959808045)) (node (lf 7969930299079227113608) (lf 7527109346167288709164) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1712289) (lf 1157552660871446598) (lf 1712289) (lf 1712289))) (node (node (lf 97316511015053) (lf 3162439) (lf 945863683954327574) (lf 97316511015053)) (node (lf 16174686353) (lf 7822338300747308433424) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 9372081006510169096264) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666798638) (lf 9076536749378697986056) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50029859659787) (lf 3408241) (lf 9224480007033692536858) (lf 50029859659787)) (node (lf 67624059232283) (lf 8855148809891132719132) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748119) (lf 1157515273583230988) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684412239320891446) (lf 9002704739286475030540) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8191210140627843072142) (lf 900803493190197272) (lf 1126015368717877330) (lf 8191210140627843072142)) (node (lf 1564849) (lf 9150359766565317345310) (lf 1564849) (lf 1564849)) (node (lf 1810525) (lf 738678859909857306) (lf 1810525) (lf 1810525)) (node (lf 16980598973) (lf 8781325797102559870990) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 9463472261) (lf 9445881518900173848766) (lf 9002749776382260445198) (lf 9463472261)) (node (lf 1026919682631073957) (lf 810734798842003486) (lf 9224444002425929318470) (lf 1026919682631073957)) (node (lf 125908377247941) (lf 8043681222930297585694) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353181) (lf 891802896977936420) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552966797) (lf 3277083) (lf 1044926379994693652) (lf 112711552966797)) (node (lf 103915460010125) (lf 6346364587667236257808) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712333) (lf 9150666020136072118318) (lf 1712333) (lf 1712333)) (node (lf 66527500509225) (lf 8781280757807751200776) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1243039680132513813) (lf 3440975) (lf 9003083047152732979222) (lf 1243039680132513813)) (node (lf 12685058213) (lf 7526983234382605828120) (lf 12685058213) (lf 12685058213)) (node (lf 133605092925651) (lf 9372081028500401651824) (lf 133605092925651) (lf 133605092925651)) (node (lf 16174948529) (lf 9076743914961557405704) (lf 16174948529) (lf 16174948529))) (node (node (lf 8043618172539944263818) (lf 3449251) (lf 9224263839749136498724) (lf 8043618172539944263818)) (node (lf 8389107765) (lf 6862999529118679597084) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 1157509776159227918) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393785) (lf 891820487754694668) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 84122371432581) (lf 3293443) (lf 1107993270003089422) (lf 84122371432581)) (node (lf 31338833174565) (lf 1144006672785104936) (lf 9076897093423981297774) (lf 31338833174565)) (node (lf 13826064583) (lf 8855220874082240544808) (lf 13826064583) (lf 13826064583)) (node (lf 17114587351) (lf 1157559255793827878) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961448981879765196810) (lf 3326245) (lf 1108000964973576212) (lf 9961448981879765196810)) (node (lf 131403519221903) (lf 6346391609265000529936) (lf 131403519221903) (lf 131403519221903)) (node (lf 61029271330831) (lf 9371846809433940754486) (lf 61029271330831) (lf 61029271330831)) (node (lf 8255299691) (lf 747672307484491784) (lf 8255299691) (lf 8255299691))) (node (node (lf 100615985488019) (lf 3359067) (lf 7305658335394219212826) (lf 100615985488019)) (node (lf 12282290327) (lf 9371765728147973521432) (lf 12282290327) (lf 12282290327)) (node (lf 12544200349672429731860) (lf 738678858701897736) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727329169461) (lf 9002650696090946486284) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990879889489084556) (lf 3539325) (lf 1071964474594672678) (lf 990879889489084556)) (node (lf 4228341791) (lf 9371783744745506291740) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 141297310679060) (lf 14564368537) (lf 14564368537)) (node (lf 69827243630651) (lf 9076743917160580661260) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 1812045835) (lf 3244301) (lf 9224416950041839468558) (lf 1812045835)) (node (lf 128104447402121) (lf 954862082686738484) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 9150512894450206359592) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 134153573245044) (lf 1827033) (lf 1827033))) (node (node (lf 9346855575561) (lf 3391797) (lf 7748371183765775745046) (lf 9346855575561)) (node (lf 3288670225) (lf 7822203192758487072784) (lf 3288670225) (lf 3288670225)) (node (lf 14966972559) (lf 9298239979323086733370) (lf 14966972559) (lf 14966972559)) (node (lf 138554572898476) (lf 8559982879317617229832) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 119309428007063) (lf 3342691) (lf 9076689881661633511450) (lf 119309428007063)) (node (lf 12416639145) (lf 9372080980121890029592) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 1125988426656464904) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 8559964867118130970636) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86441664369572614550798350) (lf 927820693310562320) (lf 9224471006431507546150) (lf 86441664369572614550798350)) (node (lf 17114325167) (lf 9298275991627431346204) (lf 17114325167) (lf 17114325167)) (node (lf 14832853203) (lf 747686058896179222) (lf 14832853203) (lf 14832853203)) (node (lf 1135045111048782010) (lf 1044913185855012878) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 42334217805837) (lf 3195157) (lf 891797393312530452) (lf 42334217805837)) (node (lf 7181017099) (lf 963883575726948419) (lf 7181017099) (lf 7181017099)) (node (lf 8560262142083443753096) (lf 8855364991469339918380) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990885) (lf 1108000967859552338) (lf 1990885) (lf 1990885))) (node (node (lf 7674638256168252850316) (lf 3293511) (lf 1107993270539960342) (lf 7674638256168252850316)) (node (lf 16308986037) (lf 8043744265628499492880) (lf 16308986037) (lf 16308986037)) (node (lf 14027448521) (lf 9298140911126400680014) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 7748380183268449107976) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10404368998033204142090) (lf 3506545) (lf 8560036937906308562980) (lf 10404368998033204142090)) (node (lf 8254873627) (lf 6420223628153316507676) (lf 8254873627) (lf 8254873627)) (node (lf 122609976631495) (lf 141300398653452) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775538359) (lf 882795696313630732) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 270361) (lf 1143997876692082712) (lf 1126027463345782888) (lf 270361)) (node (lf 1548465) (lf 9371729702649489375262) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 141300398768154) (lf 6241869853) (lf 6241869853)) (node (lf 69827243729007) (lf 6051225688587089690638) (lf 69827243729007) (lf 69827243729007))))) (node (node (node (node (lf 13221601413) (lf 1056889) (lf 7305658328797149446158) (lf 13221601413)) (node (lf 1368103) (lf 927828389891956766) (lf 8781695129655400267858) (lf 1368103)) (node (lf 954875284611965060) (lf 8043708244528061857822) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6376087583) (lf 1157555957124677668) (lf 6376087583) (lf 6376087583))) (node (node (lf 7527046286980976582794) (lf 3473693) (lf 127556503011348) (lf 7527046286980976582794)) (node (lf 846773498580074636) (lf 7822104113566684741648) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13758931085) (lf 9371765743541136310324) (lf 13758931085) (lf 13758931085)) (node (lf 1621361843598065704) (lf 5534662808028219293704) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 47832447000599) (lf 3195219) (lf 9224470997635414523926) (lf 47832447000599)) (node (lf 1499191) (lf 6641584554839210524696) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 88521021857818) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 9224443968341068857352) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944730714125) (lf 3187075) (lf 9076743930354720194596) (lf 15944730714125)) (node (lf 12685107381) (lf 9297969746852769595420) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 107762945212430) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554793) (lf 1098986070614114316) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 110512261111941) (lf 3416479) (lf 8781541969884674048014) (lf 110512261111941)) (node (lf 31338833174537) (lf 927836086473351212) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 9371765736944066543656) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587295) (lf 108864805806150) (lf 17114587295) (lf 17114587295))) (node (node (lf 96216999387275) (lf 3260711) (lf 1126030756914511892) (lf 96216999387275)) (node (lf 131404458745999) (lf 7895918111459421437968) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879407095822) (lf 9372026953419035902006) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16175112397) (lf 1125974681820758024) (lf 16175112397) (lf 16175112397))) (node (node (lf 963857191877664914) (lf 3375457) (lf 9224119719063502241818) (lf 963857191877664914)) (node (lf 135802505322663) (lf 9371783742546483036184) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771155) (lf 107761266597896) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028083) (lf 693631310173995020) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1302559) (lf 3506559) (lf 7748524314949199642662) (lf 1302559)) (node (lf 8523341879) (lf 8043699236229295472668) (lf 8523341879) (lf 8523341879)) (node (lf 9150562459341049888920) (lf 13154656276) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 13946306040904549089338) (lf 9224416948942327840780) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 221195) (lf 3211535) (lf 9076897040647423164430) (lf 221195)) (node (lf 128105521160357) (lf 954865381221621818) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 9372026945722454507560) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810649) (lf 135253084872822) (lf 1810649) (lf 1810649))) (node (node (lf 26939175837705) (lf 3350935) (lf 9224110709665224228886) (lf 26939175837705)) (node (lf 11879702697) (lf 9371765723749927010320) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 9372080998813587701818) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856929839) (lf 9224065665972369047560) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972878685320454280) (lf 3309929) (lf 9002956948562189631514) (lf 972878685320454280)) (node (lf 12416622745) (lf 6641539521041959993372) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 141296639574028) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298262528114529304756) (lf 9224047653772882788364) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 122606218076311) (lf 1080943082922860560) (lf 1071965576119566406) (lf 122606218076311)) (node (lf 499769) (lf 6862945487022662680606) (lf 499769) (lf 499769)) (node (lf 14967070931) (lf 1157533965952270358) (lf 14967070931) (lf 14967070931)) (node (lf 68727732084797) (lf 1125977980355641358) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 9887797121271134789642) (lf 3211543) (lf 1125984577425457172) (lf 9887797121271134789642)) (node (lf 1342130966965370924) (lf 1080980466318344259) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698537099) (lf 9371765740242601426990) (lf 14698537099) (lf 14698537099)) (node (lf 15638241477) (lf 1157560359734657128) (lf 15638241477) (lf 15638241477))) (node (node (lf 1237139) (lf 3424585) (lf 8781541974282720559126) (lf 1237139)) (node (lf 16308953235) (lf 9372080975723843518480) (lf 16308953235) (lf 16308953235)) (node (lf 16174948557) (lf 9372081009808703979598) (lf 16174948557) (lf 16174948557)) (node (lf 131957436039342) (lf 945863683014803464) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 102815008792731) (lf 3309941) (lf 9224119724561060380708) (lf 102815008792731)) (node (lf 12819325083) (lf 8043537106642709839900) (lf 12819325083) (lf 12819325083)) (node (lf 118211661586583) (lf 1044923633632083980) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 8781388846397831544844) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1319065) (lf 810733699330375708) (lf 1108019661906034804) (lf 1319065)) (node (lf 1515681) (lf 6863008537417445982238) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 1044923634571608090) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227999) (lf 7748326143371455447054) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 22541666230281) (lf 2105593) (lf 9002758783581515202574) (lf 22541666230281)) (node (lf 161631833489447) (lf 1080950779504255006) (lf 9224444009022999085138) (lf 161631833489447)) (node (lf 1630279) (lf 9150566932148176764958) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 1125990075454144548) (lf 8523604047) (lf 8523604047))) (node (node (lf 17043571204107) (lf 3408159) (lf 945864778902454292) (lf 17043571204107)) (node (lf 3154436111) (lf 6420169578360718196752) (lf 3154436111) (lf 3154436111)) (node (lf 14027432133) (lf 7896161325630509187124) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803241) (lf 882783601417109512) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1252047979033067543) (lf 3342675) (lf 7305649328194964455450) (lf 1252047979033067543)) (node (lf 11437260579666835849238) (lf 7527046284777389129752) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1089988771796639890) (lf 137449759055994) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2023667) (lf 5682236762817187397644) (lf 2023667) (lf 2023667))) (node (node (lf 51129237069837) (lf 3309947) (lf 9224416962136467374116) (lf 51129237069837)) (node (lf 12685058221) (lf 7379535384781250838556) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 945844441963970574) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360888) (lf 8560181039900245147660) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 8560235084195285319694) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 927837185984978990) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259986953) (lf 7822320299542938452008) (lf 57729259986953) (lf 57729259986953)) (node (lf 761945) (lf 115461875572818) (lf 761945) (lf 761945))) (node (node (lf 96217938911371) (lf 3522857) (lf 8559982887014198624278) (lf 96217938911371)) (node (lf 1071961176731410574) (lf 7822176171160722800656) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040730831) (lf 8043699252721969889338) (lf 16040730831) (lf 16040730831)) (node (lf 16174915757) (lf 7305586267904576503816) (lf 16174915757) (lf 16174915757))) (node (node (lf 1253401) (lf 3490145) (lf 1071964473789366298) (lf 1253401)) (node (lf 3825655833) (lf 7896125281440327368728) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771141) (lf 945844441561317384) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 945832893064839180) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 34636696870927) (lf 711647910458277904) (lf 9224263840848648126502) (lf 34636696870927)) (node (lf 12819325111) (lf 9150539909450900865052) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978075) (lf 141301337702420) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067229403) (lf 9224470992137856385036) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 10403045515) (lf 3326223) (lf 107762206031892) (lf 10403045515)) (node (lf 8560081976655523119240) (lf 927851479636181059) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 7822203208151649861676) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777873) (lf 137452108128378) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849072140) (lf 3473729) (lf 8781397859094644441110) (lf 82209907429036952849072140)) (node (lf 11879686289) (lf 7822320286348798918672) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 9371873840927309676616) (lf 5436465169) (lf 5436465169)) (node (lf 69826438324303) (lf 7748371176069194350600) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 50029859676187) (lf 3285391) (lf 9076843004048964386842) (lf 50029859676187)) (node (lf 16711622809) (lf 7600770212876601507868) (lf 16711622809) (lf 16711622809)) (node (lf 103366625961301253300994070) (lf 725164211797442572) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827109511223) (lf 7305604284502109274124) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7010483411371519295630) (lf 702645109250031640) (lf 1044950575425060946) (lf 7010483411371519295630)) (node (lf 1056817) (lf 9371702681051725103134) (lf 1056817) (lf 1056817)) (node (lf 16846119123) (lf 1157555956185153558) (lf 16846119123) (lf 16846119123)) (node (lf 14020102025499227422780) (lf 882787999866339342) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 86321394720901) (lf 3375385) (lf 945846087204503572) (lf 86321394720901)) (node (lf 1417261) (lf 1144031961552699459) (lf 1417261) (lf 1417261)) (node (lf 14631403658) (lf 7600959373956556062766) (lf 14631403658) (lf 14631403658)) (node (lf 1876133) (lf 1126035157578367094) (lf 1876133) (lf 1876133))) (node (node (lf 1728659) (lf 3375437) (lf 8560235088593331830806) (lf 1728659)) (node (lf 133053390684306) (lf 6862891440528599253016) (lf 133053390684306) (lf 133053390684306)) (node (lf 16174948497) (lf 9372026971011221946454) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913489) (lf 1107993269600436232) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102814874558603) (lf 3228023) (lf 1071964474460454948) (lf 102814874558603)) (node (lf 1126004373065261210) (lf 8043555121041219354652) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116066455) (lf 1157559254048997388) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050661371822294) (lf 882796795825274892) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1315079681447624741) (lf 927827290380328988) (lf 8781596043866528170054) (lf 1315079681447624741)) (node (lf 2105505) (lf 7600896314765679738910) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 1157559254988521498) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889967) (lf 9076491716680959082510) (lf 140204578889967) (lf 140204578889967)))))) (node (node (node (node (node (lf 1204357) (lf 9445881521099734106302) (lf 7748371179367729233934) (lf 1204357)) (node (lf 95119098552453) (lf 1144000075715338268) (lf 9224416980828165046342) (lf 95119098552453)) (node (lf 112713432342661) (lf 9150422816960100646942) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832803997) (lf 1157516374705487908) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552868493) (lf 3522841) (lf 107763279904788) (lf 112711552868493)) (node (lf 97318390243469) (lf 1144050653250650179) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495245659191222284) (lf 9371900848231422787630) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 66528037642313) (lf 7305541231908302716936) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1243022086335823893) (lf 3539277) (lf 8781695096670051434518) (lf 1243022086335823893)) (node (lf 11363716799950966136852) (lf 9371648634557661675544) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1522266157712302146) (lf 9372063002007264231514) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16175194321) (lf 8560235080896750436360) (lf 16175194321) (lf 16175194321))) (node (node (lf 6862900449933387776138) (lf 3375481) (lf 8560181053094384680996) (lf 6862900449933387776138)) (node (lf 8389107771) (lf 7600842270470639566876) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061472918) (lf 725162012908371982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 9002758782482003574796) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1188989885655154697) (lf 3227907) (lf 1044942875219787790) (lf 1188989885655154697)) (node (lf 12215189671) (lf 900812289283219496) (lf 9076870068527682142312) (lf 12215189671)) (node (lf 1468220762757849154) (lf 7379481348182792060968) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587355) (lf 1044926383820439590) (lf 17114587355) (lf 17114587355))) (node (node (lf 43432789794827) (lf 3227941) (lf 1044950569250865172) (lf 43432789794827)) (node (lf 61026049777679) (lf 7895909104260166680592) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 9372026952319524274228) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992018976014504) (lf 9076437670186895654920) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 100615985504407) (lf 3424599) (lf 9076536759274302636058) (lf 100615985504407)) (node (lf 135802102669479) (lf 9297969744653746339864) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995624981) (lf 725162012505718792) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 7748272099076415275020) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736230924) (lf 3441021) (lf 891820489499525158) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 8855274910680699322396) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 1107974028549603342) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979483) (lf 8560235083095773691916) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 900812294652559497) (lf 3293449) (lf 8781695092272004923406) (lf 900812294652559497)) (node (lf 97318121824393) (lf 1116988373153112110) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 9371846801737359360040) (lf 114912455614661) (lf 114912455614661)) (node (lf 1056849) (lf 141302815031400) (lf 1056849) (lf 1056849))) (node (node (lf 927837191354318991) (lf 3309867) (lf 6125057705276382412822) (lf 927837191354318991)) (node (lf 3288719377) (lf 7895981161854204739600) (lf 3288719377) (lf 3288719377)) (node (lf 16040714439) (lf 9150566947541339553850) (lf 16040714439) (lf 16040714439)) (node (lf 138554573095116) (lf 882790198486974472) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 84628054252200188107210760) (lf 3228003) (lf 8560181047596826542106) (lf 84628054252200188107210760)) (node (lf 8120639529) (lf 9298140881439586730008) (lf 8120639529) (lf 8120639529)) (node (lf 1098997070630109380) (lf 1098966828892192776) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104664461525) (lf 882787999732121612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86440483642843358226989070) (lf 837748700024881168) (lf 8781695105466144456742) (lf 86440483642843358226989070)) (node (lf 12819292319) (lf 9298140883638609985564) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955625000986) (lf 725164212468531222) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1144052860663513306) (lf 107761669144590) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 24740957921293) (lf 3490065) (lf 1125982378402168852) (lf 24740957921293)) (node (lf 3154485259) (lf 1144024264971190339) (lf 3154485259) (lf 3154485259)) (node (lf 8560226109437932765320) (lf 8043618180232095678508) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9445732885817342951584) (lf 1126008769299300422) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316510998665) (lf 3211591) (lf 1044942875756658710) (lf 97316510998665)) (node (lf 12550856885) (lf 7896125277042280857616) (lf 12550856885) (lf 12550856885)) (node (lf 5436416017) (lf 9372026965513663807564) (lf 5436416017) (lf 5436416017)) (node (lf 13503584176538449985582) (lf 9224110701968642834440) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50031738740763) (lf 3441009) (lf 882796797435887652) (lf 50031738740763)) (node (lf 4228341787) (lf 9150296715071022415900) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415303) (lf 747686058225090572) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684415537855774774) (lf 9076491715581447454732) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1318945) (lf 927825091357073432) (lf 1071984267817238632) (lf 1318945)) (node (lf 1564833) (lf 9371720695450234617886) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 747686059164614682) (lf 6241869909) (lf 6241869909)) (node (lf 16980549821) (lf 9002686725987477143566) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 11074084997) (lf 2105473) (lf 9076536752677232869390) (lf 11074084997)) (node (lf 1026915284316102788) (lf 837756396606275614) (lf 9076897071433748742214) (lf 1026915284316102788)) (node (lf 117111747289221) (lf 7600977379558972555294) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087639) (lf 945846092506480676) (lf 6376087639) (lf 6376087639))) (node (node (lf 6346382602072256233604) (lf 3293467) (lf 1125991174495322132) (lf 6346382602072256233604)) (node (lf 12684992677) (lf 6715299469142098378768) (lf 12684992677) (lf 12684992677)) (node (lf 14027432077) (lf 9372026949020989390894) (lf 14027432077) (lf 14027432077)) (node (lf 1621361844068098120) (lf 9076428662987640897544) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1237015) (lf 3457359) (lf 9076870023447705403414) (lf 1237015)) (node (lf 16443220149) (lf 8043492068447412797464) (lf 16443220149) (lf 16443220149)) (node (lf 118211795902611) (lf 9372081032898448162936) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445818464106941382832) (lf 9224317867551502254088) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8043618171440365453450) (lf 3473785) (lf 8560235096289913225252) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 7822230220953321111580) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 738668406630522894) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 945863683283238924) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 92918464454789) (lf 3318163) (lf 1126007668512604174) (lf 92918464454789)) (node (lf 22542605918217) (lf 783720897659125804) (lf 9224471046013926146158) (lf 22542605918217)) (node (lf 14362935495) (lf 9150368779262130241576) (lf 14362935495) (lf 14362935495)) (node (lf 14967038111) (lf 1107976778603741222) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961593097067841052682) (lf 3162407) (lf 1071984262045827092) (lf 9961593097067841052682)) (node (lf 105015105872015) (lf 6862900443329807499280) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920488879407095878) (lf 9371900852629469298742) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 909419) (lf 107761266491400) (lf 909419) (lf 909419))) (node (node (lf 118208171532435) (lf 3391835) (lf 7748380193164053757978) (lf 118208171532435)) (node (lf 16577388711) (lf 7379535382582227583000) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726248130400632852) (lf 1157515273314795528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675407239156768852) (lf 9076437672385918910476) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 990895282853224602) (lf 3359103) (lf 1098986072358944806) (lf 990895282853224602)) (node (lf 8523341883) (lf 7822320292945868685340) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 88521021014036) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 9224317869750525509644) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 106507) (lf 3293453) (lf 9003083042754686468110) (lf 106507)) (node (lf 97318121808009) (lf 1144014369366499382) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 8855401018067335692328) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827025) (lf 134153572982900) (lf 1827025) (lf 1827025))) (node (node (lf 26939175854093) (lf 3359031) (lf 8560027923010472411158) (lf 26939175854093)) (node (lf 7583703081) (lf 9297942718657935556624) (lf 7583703081) (lf 7583703081)) (node (lf 16040714383) (lf 9372026955618059157562) (lf 16040714383) (lf 16040714383)) (node (lf 138553767592108) (lf 8781343808202534502408) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 828750302635278472) (lf 3178857) (lf 9224263834251578359834) (lf 828750302635278472)) (node (lf 12416639129) (lf 6198817663272125448220) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 725157614727577612) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513076) (lf 8781325796003048243212) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 86441664369572614550765582) (lf 954842291477438480) (lf 9224480013630762303526) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 9372080982320913285148) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139091) (lf 1157516373765963798) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052310303523002) (lf 1071934784021889038) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 9887652997286160605194) (lf 3277077) (lf 1044919782924828692) (lf 9887652997286160605194)) (node (lf 7181131823) (lf 1080977167783411779) (lf 7181131823) (lf 7181131823)) (node (lf 14698537165) (lf 9371873825534146887724) (lf 14698537165) (lf 14698537165)) (node (lf 1982692) (lf 1126015366369067090) (lf 1982692) (lf 1982692))) (node (node (lf 7674638256168252850312) (lf 3342663) (lf 1126007669049475094) (lf 7674638256168252850312)) (node (lf 16308936851) (lf 9298140877041540218896) (lf 16308936851) (lf 16308936851)) (node (lf 16174948559) (lf 9150666037728258162766) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 8781397851398063046664) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10404369013426366930954) (lf 3539313) (lf 8781397866791225835556) (lf 10404369013426366930954)) (node (lf 12685107355) (lf 6641584557038233780252) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068499) (lf 891801246301208588) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672215) (lf 7305649320498383061004) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270353) (lf 711654507528044572) (lf 1099009164116394094) (lf 270353)) (node (lf 1548449) (lf 6862999530218191224862) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 891801247240732698) (lf 6241820749) (lf 6241820749)) (node (lf 69827243728991) (lf 6125012664882062114830) (lf 69827243728991) (lf 69827243728991))))) (node (node (node (node (lf 13221798021) (lf 1056881) (lf 7748380186566983991310) (lf 13221798021)) (node (lf 30239724216359) (lf 954849988058832926) (lf 9076843034835289964626) (lf 30239724216359)) (node (lf 1026932878649892996) (lf 8043735266125826129950) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6376054863) (lf 1098968479837356068) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046286980775231620) (lf 3490077) (lf 130855037943828) (lf 7527046286980775231620)) (node (lf 1433647) (lf 7895891089861657165840) (lf 1433647) (lf 1433647)) (node (lf 1810637) (lf 8043618184630142189620) (lf 1810637) (lf 1810637)) (node (lf 136904835899561) (lf 5682236760618164142088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 47832447049751) (lf 3227987) (lf 9224480004834669281302) (lf 47832447049751)) (node (lf 31339772698647) (lf 7379454317788934766616) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410953375891) (lf 141302814277665) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007283) (lf 9224470989938833129480) (lf 2007283) (lf 2007283))) (node (node (lf 33537051025429) (lf 3219847) (lf 9224317882944665042980) (lf 33537051025429)) (node (lf 12685107373) (lf 6863008536317934354460) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 107761670037518) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554777) (lf 1107993269868871692) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 9002902898769591320590) (lf 92919001391241)) (node (lf 57727112241161) (lf 837765192699297838) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 8043618178033072422952) (lf 44535120453641) (lf 44535120453641)) (node (lf 778333) (lf 108864805544006) (lf 778333) (lf 778333))) (node (node (lf 113809185431691) (lf 3309863) (lf 6051225692985136201750) (lf 113809185431691)) (node (lf 855780697969049742) (lf 8043492064049366286352) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929432590) (lf 9372062982216054931510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175112365) (lf 5682272789415183171592) (lf 16175112365) (lf 16175112365))) (node (node (lf 963870386017198226) (lf 3408225) (lf 891820488694218778) (lf 963870386017198226)) (node (lf 135801968320663) (lf 7822320290746845429784) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330785989) (lf 107762945163272) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 747674506507747340) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 17044242358287) (lf 3539327) (lf 8781541983078813581350) (lf 17044242358287)) (node (lf 4228243487) (lf 9371864809538799108124) (lf 4228243487) (lf 4228243487)) (node (lf 1794139) (lf 13154394132) (lf 1794139) (lf 1794139)) (node (lf 140204713140467) (lf 9076870017950147264524) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 9597722763) (lf 3244303) (lf 9224470993237368012814) (lf 9597722763)) (node (lf 128104447385737) (lf 963872580610580538) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 9372080988917983051816) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810641) (lf 135253084610678) (lf 1810641) (lf 1810641))) (node (node (lf 44531361882121) (lf 3375425) (lf 882796796496363542) (lf 44531361882121)) (node (lf 11879702673) (lf 8043618164838932889616) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 9371864833728054919240) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 6125057697579801018376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 3342697) (lf 9076743924857162055706) (lf 1269787)) (node (lf 16711622837) (lf 6862900449926877265948) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 725162012774154252) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040562678857908) (lf 6051225687487578062860) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606218076303) (lf 1116971880478695440) (lf 1098987173883838534) (lf 122606218076303)) (node (lf 499761) (lf 7379454321087469649950) (lf 499761) (lf 499761)) (node (lf 122610245066907) (lf 945844442500841494) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020102025499227619420) (lf 5682272792713718054926) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 95117487743115) (lf 3277079) (lf 747687700647411732) (lf 95117487743115)) (node (lf 1342130966160048138) (lf 1117009263874179139) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14631420108) (lf 8043618181331607306286) (lf 14631420108) (lf 14631420108)) (node (lf 15638241445) (lf 1157562558757945448) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161207443) (lf 3457353) (lf 9002902903167637831702) (lf 14161207443)) (node (lf 102266796671122) (lf 5829873772398985314328) (lf 102266796671122) (lf 102266796671122)) (node (lf 14027432081) (lf 9372026969911710318676) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788145326) (lf 1044942874817134600) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 120407194837147) (lf 3342709) (lf 891820489365307428) (lf 120407194837147)) (node (lf 16845889723) (lf 6420241642551826022428) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164759) (lf 1157552656979132428) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421687) (lf 9002749775282748817420) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1319057) (lf 837755297094647836) (lf 1126034060415549556) (lf 1319057)) (node (lf 2105529) (lf 8043600158137004769310) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 1157552657918656538) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634616894) (lf 8559982882616152113166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 40133852274697) (lf 2105585) (lf 9076545759876487626766) (lf 40133852274697)) (node (lf 161631833538599) (lf 1116979577060089886) (lf 9076897078030818508882) (lf 161631833538599)) (node (lf 47834058006599) (lf 9298140884738121613342) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 107763280912422) (lf 6375989279) (lf 6375989279))) (node (node (lf 25840603766799) (lf 3440927) (lf 1044943972181000212) (lf 25840603766799)) (node (lf 7449468967) (lf 6862891436130552741904) (lf 7449468967) (lf 7449468967)) (node (lf 14832738501) (lf 8855392017465150701620) (lf 14832738501) (lf 14832738501)) (node (lf 132506789159081) (lf 7748272096877392019464) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1252047979033116695) (lf 3391829) (lf 7748371185964799000602) (lf 1252047979033116695)) (node (lf 11437512784544570728486) (lf 9371729699350954491928) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1089990970819895442) (lf 725156514947497992) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16846315731) (lf 6051171644292049518604) (lf 16846315731) (lf 16846315731))) (node (node (lf 51129237020685) (lf 3342715) (lf 9076870031144286797860) (lf 51129237020685)) (node (lf 12685058205) (lf 7527109337371195686940) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 1157552657113350158) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 8781541968785162420236) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 756688309946753156) (lf 3383707) (lf 8781596013080202592270) (lf 756688309946753156)) (node (lf 97318121824421) (lf 954858784151855150) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101532535098593321030) (lf 7896107275837910876200) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 761937) (lf 115461875310674) (lf 761937) (lf 761937))) (node (node (lf 113811198828687) (lf 3162411) (lf 8781343815899115896854) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 6420241635954756255760) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448463) (lf 9371864826031473524794) (lf 14027448463) (lf 14027448463)) (node (lf 16980418765) (lf 7748308125674411048968) (lf 16980418765) (lf 16980418765))) (node (node (lf 13745439023113) (lf 3514795) (lf 1098986071553638426) (lf 13745439023113)) (node (lf 8120639543) (lf 9371864807339775852568) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 1157540562082611208) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 1044912086343385100) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52228882915343) (lf 756683906732064784) (lf 8560235097389424853030) (lf 52228882915343)) (node (lf 12819325103) (lf 9298113862040845713436) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 141302814277652) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067229371) (lf 675618010907705358) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 1171595) (lf 3375377) (lf 891795194289242132) (lf 1171595)) (node (lf 8560118005452542083208) (lf 954873077803057219) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 8855220876281263800364) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105561) (lf 137452107866234) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849072136) (lf 3506497) (lf 9076545764274534137878) (lf 82209907429036952849072136)) (node (lf 16174686381) (lf 7896107262643771342864) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 8855401035659521736776) (lf 5436448841) (lf 5436448841)) (node (lf 69826438094895) (lf 8560027915313891016712) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 50029725442059) (lf 3309935) (lf 9076870025646728658970) (lf 50029725442059)) (node (lf 1531963) (lf 7822131141761518780444) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 693631317086257164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440148023) (lf 7748326142271943819276) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8191075032088930599054) (lf 711652308504789016) (lf 1071972173189333074) (lf 8191075032088930599054)) (node (lf 96718788214909369626001440) (lf 6862963501421172195358) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14698569883) (lf 1098966829831716886) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025498824769596) (lf 7305586271203111387150) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 95117487743109) (lf 3408153) (lf 1044925280483049492) (lf 95117487743109)) (node (lf 4094009381) (lf 1117012562409111619) (lf 4094009381) (lf 4094009381)) (node (lf 14631420042) (lf 8855337970971087274030) (lf 14631420042) (lf 14631420042)) (node (lf 16443547845) (lf 5239505895649074839560) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004497941) (lf 3391821) (lf 8781596017478249103382) (lf 29139004497941)) (node (lf 133053390700690) (lf 7379400274593406222360) (lf 133053390700690) (lf 133053390700690)) (node (lf 1728595) (lf 9372081014206750490710) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323012656) (lf 1126007668109950984) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 120407194820755) (lf 3252619) (lf 1098986072224727076) (lf 120407194820755)) (node (lf 1548349) (lf 9297933718055750565916) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 1107974028415385612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050661371822262) (lf 7305658327697637818380) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 160531650773029) (lf 963856087936163868) (lf 9002956972751445442630) (lf 160531650773029)) (node (lf 9445588753034933305504) (lf 7822257243650597011486) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 1107974029354909722) (lf 16980353243) (lf 16980353243)) (node (lf 140204578889919) (lf 9224065669270903930894) (lf 140204578889919) (lf 140204578889919)))))))
set_option maxRecDepth 524288 in
private def p41597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230c2cb859b195e32b4202854297370b442748702965b0e343ef48c395aa207c40d86c70d92206432c83fd07e2230c5968b9b011a06ca596c07b1032207465b881f196a206c65c880f0cbe0ff41fb85f907261f7c9af89a307b20d1c1a48835186a2cb44b281550e0600f42728cac9187206440e8cb7103632e432f86590e4a1c9c461535f872617e43c987df26b7262464ac9a513452b56391866e80f72b5403d8c638cf21c54337407b95aa206440f8cb5103a32dc3438cad0d1230d434283f707e21c8c07e82fb00f619f4189407b903e206c1fd83f70d921b1c1028263006a002c03d92fc95ab206440f8cb5103a32dc3438cad10364d5c9ad86c90d8e325425084051036206465c881d196e32bc3938c6315a9325640c881f196a207465b8689186a0fdc1f88c9526bb0814189535ba6ae206440e8cb7103632e432f86590cf6150465787271ca14d6641e8886992b206440e8cb7103632e464a87291ca14d5e33c93558e2e19ba9a9c5f9072606926e1cdc30f1236fa940c1af1c5b03e40054dfd932a250a6a4c3fb07e24a6a56ac81907e219641fe81b3173635f46e0819515aa37f2631cd7d103231d46318b9a98eb19641fe83f10365318e07c8dfd032a370256ac8190cb20ff41f88dc103662e6c56a800b18c6206432f83fd07ee4a040078caf02aa04045964c639afa20641fd83f11c5a386256acd7d1032198c1fe83fb07e231d402e80ed1a92089c56a824300ce0a546314e2d852a0a046314c759c5a20641fd83e900ba369415b829d18e935266d288190cc60ff41fd8d4901de033456a53518e420dec07c82fea4e71a0438b9272a69f01740c8534d903e206c36349198a1220ae001891912ba20aa9a5c37b030d4d260e88188a68f493448b53458cc6197c00a800d08d92086001802b104221064ca884091cf22c410f48b99172239c21253438aea10c29a0c05d00154cfe1828202a67b09f4921533b903218c43334181878206040f14b7f8d3a1e8a1c8c391070e0e0c5bf439196f20e445d55339902a16443078648a65b13cc9965311a622069a0bec3e90ca2078a0bcc17d02f2002a99bc05901254cd61cf933383e606ba49ec649127a14c2998c39f03e605ec0d7532b83e61804995532f83e60e641de83fea65b1014232532b8c4a199a0c6c5a90a89062e0c6800903154ca627686252642199c23793278b52106a992cd6b1ada0ffa991c6510ca60ffa990c5fb0bfa106a98fc8d907bd490e335924304ed4c761148258a6370814131531980b2023a98bc7190ef94c5641e8940a62720dc4c553118c9222444d28936a61f1924296893d926e247e4d2891e907720ec49e8648a61b0e44482c5f5050a1224465893f120926be4d889ae90eb265c43a530b8b5e1e82984c171122e222e4bf888aa60f382c70483fea60b19d420c530386ee0ca4980c72105fd4bfe35087a29acb0b6c1ce82051ac735946b183fea5fb0b6c1ce820505294bee0fa92ef0cbe0ffa97cc7190cdd4bde338866e829f07d40a752f5880a11b2979c88d12ba2312978c7210cdd054e0fa85b102a54bbe0fa815283bb07c41e081dca5db4ba447452eb816622cc974c97f10ad4b9e3fe87848ff720443fd52e5934a2242971c8170e024b861ef896912d6237296fc91725bb25fc4cc4fbb8e2e1c747dd49259362249296dc71d0f0124264d88908a5b322c410d4945928a19aa96bc8b510ef257443b52d58cb2194407e80f90bc54b4e2e192aca5a324cc476483391721424419891ca59f014c14e827aa59b10043af868d08494b2e93c88aea593209c44552c780ae4a1267dc81f103a33ea962c83311914b0e41688c6a58320cc45c52bf9172109c473c83311dd2096412840111ce109a955c40325554af64448855932e215295dc57502754ae6200881f103a1a8c35284330456108c10d92b791da24cc45b52b58022105a959c82b00054ac6008800aa55b100c9564cfb8d161a3467d52af903e206437852ad8aa64aae21385092553239c4cb8914a54f208400148c38a8a32ba414c8c303fe20a445348ad906622b2952c6af249d48de2019236a5471c84950c67b0cdd4a7e40f881b25154a7600a849508354a6e14a86c8a533207c40d84950d8d141e2018506a52f49e445f52958d5e48da930c00324c2080a435c99510d54a4e026819502dd246e499891a9293252433552918cd6141c4a4c949251f257448c528d853e09da458c66b1162265c4a2528b89261b1a944c2a7043d4a1e118821ca50b0054005528382063702940c65f0cb2005c2a5527f832a043293ec8251162087293dc9490cd549e64ca88a290972654425482792fe209a93bc27d248a09e293ac0e300ae0312939c81d10360c443a75271904e000a937c315043d49b640e88190ae61df2935c21f24ab495445852698cd6252c416c82f105a000a933c0f50015499610092638006498645189951041497e0ca8074a4bb015c005525b80aa09ea92cc42724af239c92ac8251047208c0015253928a49464cb88e6a49f19ac921827aa49b25fc461524b9052251e4a3866aa4931df41988580a48f15d42905237a46e49163359243918649064bf8946a47f087c91ec8c12477265c4584ddd853e377291cc055053e1abc13d523780aa0a7c13d4e71853e39c2281c4030a0548d627282cf0d161c02919c42908c5) (q (ReplayFast.packedGroup 6 0x98c3428793131620dc46d8987107e233c3398c9b02ea308c417821500fe01ec08883b3063932be40d8819103e343440e8d0b0cbe19641fb83f119d105d66948819103e0eac005801500264e8c5a5881b1a1a2074685865f0cb20fdc1f8817519d10eae32883fd07d203d407c81e082eb4e0438b92730e4a206440e881f1a164e8c5a583490b3e206c407865f0cb219441fe83fb07ee0fa4003800d002a4d1413186850ce61e4c3a68d191312262c2a18835106e224446d807f05fe05d465781e082eb206440f93a3169607b4031881b1a1a055c0ba9353179501fe4178819103a207c68593a316960d240f6881b1a1a203c1738221199e323c1c383ab07be0b1c1628af300fe31c29a2c00d2746207c40e9253268a19cc35253818e2e49cc69493a3103a206c32f865907f60fdc3a8874f0ce619fc2a180fd001600349a2826324a54ae65e585f901fe4e649b981449bab236c1ef4d2987fa015c9c041738cb20ff41f88173035d20be694882f00b6499a417c819103e4e8c5a5882f00b634a4005881b1a1a2074685865907fa0fc46e78ca70e5237546e080ff01f237760d78bca9bab4e8c4178819103e2d2c02d8d290016373c40e881b0cbe19643a88dd50e9e19fc07e85429bab207c40c865f0ca20fdc1f487110e2a0ce42c193aa9b9f207c40c865107fa0fa417480f900f607840888c229a53206440f93a31696206c686881d1a16197c32c83fb07ee0fc4009800d002a096492993450d4a19cc674c54b062633dc6748ca6905f34a44174d898cea1a8a694cdcf103e20644768d891a52323c6ee84d30ded34a66e788ed1b12206440f83fb07d20ae426986f091db207c40c83fb07d2026c9d9482f9b9e207c40c83fb07d220bc9d98d88905f373c6ea93a3276a0a5c694809b1032207440f8d0b27462d2c1a4859f03da018c542801b001a038c0a38af3007e0104440822b086620dc10d8863116e036c41784dd11da108a694c3e907f60ae414b8dcf1baa207c40c93ad1a5219dc95c84a30de14ed66e78819103e323c3798ddc9a5334a46e7881f10320fec1fb82591b9608bc62a53b3856e0a7464753b183da052407093af9102263443153ad8cc6197c1fd83f704c211ac92953ab99fa045403d53a98cee1a8a9d1d3a101ea4e8c9d3c05b00154e964d888cea747197c1fe83f7001a0552624c65907fa0fc462453a187fa0fdc32f81509b1b207c40c86630cb20ff41fd83f108e6017c03084711a0603b40d8817d19e22bcc5e58c23014205746c6539f927e2212738ce711c514e76725829f1c414e6e02f800aa6df1a2c9b753998726069a596c72916594e5e1a18792a72b34ec71c843d1c8d4df640f881b0cf21b229bcc81f10324de4343937ca6f3207c40c937919c54e4e1fd83f72635335e3448cd6a72319240e6938fa71224d29c6c649271722044c68938907320e443253899362226a9c3c14926e6069a4bdc99712f54e16121937aa7071a043a7538180b205f203bc07700154dfe0788af2a6fb1a3462a537b8d0208429bcc689188d4dbe0108d42a5071d7c67e5253903e207435588191a162d2c62a8ce30d1a008c6a14d19903e2074331865f08ca1a8a674c7292505339e22f8416907b20f44344cd7803a350a65fd2530cd5326e40e881b0cbe19643a787510e2a150a624c059035d2ede33183fd07f600ec0784b3f931e1e4a574c677103e207412286a48413250c33540838106206c40f82090cfa1b1a104c81b103e4dbc36640838412206c40f86cd103220746748ceb19ce203c32c83fd07e2018c148808300364de459f937b19360e341a1937d1ce63464343868919ae312401d8ae905a213a4070886110ca20d441c89a311ba1f7c3ec83df0bf20da45db81af02f232fa9bec81f10364df29bdc81b103e4dec9bec6790d8d4dee40d881f0d9a0a449b65379903a2064674881b19d60fdc1f887250e520c4c64d53739122269443f4083903a2064674881b19d6020c39493731935020e40d881f0d9a0a4440c83fb07ee2cfc131808318912cfe40d881f0ce21b1a041c81b103e1b3440e881919d233ac673880f068e0b3c3448b3f01062edc2fc839326be1f7c32189a90e064dde41c8968967f207440c8ce9103e339c34482cf068e203c32f83fd07ee2ba4274870312ce20dc4c587930b3e055459f537390360fdc40f86cd05220fc49b8c7250625082640d881f0d9a207440c8ce919d6203c32f83fd07ee0fc41048089176e4dcc006815526e22cfc64d859f06924d7c392937580260c4a9b9c81d103233a440f8ce70d0a1a1c9a28cd6a6e3207440c8ce90686206c6758729101e197c1fe83f7041202245db815526be167c59f4209903a2064674881b19d6207c673880f0cbe19641fe83f707e24dbc0078209040e326c624815503661ca41a18689167e2edc2cf935ea6df0fec1f88294a6db0fdc1f88312a6d7207c40e8e731c32095c3555369903a20643bf53678f2623de222898f0eaf25ac47b47518eae19b43a853658e3a1dfa9b1c00d00154d861fd83f704b60984007800a996f20f445e4cb58cbe0ff41fb926702a132be2ba8136995b03cc0054c35880a152a56ac0610015230e32f83fd07ee055203dc819103a32dc40d8cb90cbe196403d88c30cf619c433c8e730e4e152c65748c39032207465b881f1036197c32c86c715aa) (ReplayFast.packedGroup 6 0x34341c985f9103a342c40780cf02fa33da06dc6830831033e01888351346206c40c881f1a1a17e440e8d0b101e0484067817501b5033e067800f00fe207c40c881d1a16198c1fe83fb26f21aac6ed8d77032a010c6fb80ed030301746564175819e00c441a89a31036206440f8d0d072617e440782050486095c638817503021c943ef41818cbe19642a280fd00be4d820bac819103e01fc33183fd07f603b457980671ad223b46a84121819e206440f881d1a160724392812104ae207440c865f0cb236b42a28dc30aee0cc43c14121903e20749bc86ab1b7d033e01888351032207c0e487250242071c40c881f006220d40c080cf19ed048640f8819030233dc33183fb07fa01fc0788af311fe206c68685f90cbe19640ba81210a95072640f8819006220d44d1881b1a1a0e4c2fc880f0fbd05d640c881f07fa0fdc32f8155169603fc653866307f601fc0788af319c6494c0ba820500ce31c20e3cce30307206440f866307f60ff403f80f115e6197c1fb81551a4a007c5a541819032207c4d1881b1a1a0e4c2fc881d1a16203c0bec7270fbd049e40f88190cbe0ff41fb8101024d05d640c881f0cc60fec1fe807f01e22bcc32f83f71a42007c093c1551695033e40c881f0cc60fec1fe807f01e22bcc018883511fe206c68685f9019e0486202808300d2138c24240db965a329a067c65f0cb249cc2a540319036206440f8d0d072607ac03f881d1a16203c331865f0cb20ff41fd887f1312033c65380311696167c1a48147028a006c08080f119ee2bcc00e801f18aa338c09081f9040a31c4033812708da036c2a541278592101404184e31209048640783fb07ee0fc4189826301b71c9434287928063197c1fe83f702a2262403f8819103a207c685880f0cc60ff41fd80db19fa16440188af301e220bc01b803918aa1aac1a38d771b7e1e440ca81c88063206440e881f1a16036c67e80cf194e05d4090834700623152090c819103e033c65380db19fa23640f5881b1032207c6868393101e262440e8d0b0b2205d41ef89370cbe0ff41fb83f102aa0484007855106261c943c94121996a206440e881f1a16164440d8d0d0bf207ac03f880f0242308c30d883f0c91048640f88190ca20ff4093807b07520ec46678c8f017a0602018c3fd07ee197c0aa801b1032207440f8d0b0b2224dc430881b1a1a17e40f5880f007a00c467184e70c924ce406f861b1a06026c611812102fa060c00540db9032207c46c881b1a1a0e4c0f5881d1a16203c094812b184601ec19f83b307be206440f80cf194e22740f5807f103a342c331865f07fa0fec1fb815501b605d4579803701da20bc355809b1b7e35dc0ca81c682eb01fc40f8819059a0b2462a92fd18e1036e40f8819007200f457982cd18a9033e46c889d10fe206c40c881f1a1a0e4c0f5807f103a342c407866307fa0fec1a181751696036c31c85910b3633f467193a1025204ac611807b07660f7c0e7809b01da2bcc0e5881f1032197c1fb83d3059a033c62a81cf007a308c09492ee8397206440f881d1a16036c2cd8ce30b2233f431c887f02ea2d2c1a188d9113a206c686839303d601fc4078d59025204ac611807b07660f7c0e782cd01a6315401e8d2081b7206440f881d1a1621fc0ba8b4b0686206c68687290602262443081eb00fe203c32f83fd07ee1e3c3c9815502a2006c2a8838d0016072c4178af3113635f406d80e0913701fc41fc4e31b1a020a06dc01b00fe207c40c83fb07e20fa416682c9058e31546388c8f007a338c14a84e7270a036c04d82b6905f00dc01c937883970ff41fb8819103e2074685887f02ea2d2c32f81cb02a20d0c40d8d0d0e52203c4c4878f11b222741c981eb00fe198c1fd8195039233f4094812b184601ec1d981c707be026c067882e839324dc44e881b1032207c68685f903d601fc40e8d0b101e198c1fe83fb0ebe01ec0938c230c3619240e4809b01a220be0768af2871b206440e881f105e342a0e5c819103a207c685834310363434394880f13121e3c3c9887f02ea2d2c180865f07fa0fdc0e581551b8215441c6482f824a048c67e875f00f51546019803126f10e3640d881d0ea20ff41fb865f02aa006c3ac893711e6206440f8d0d0bf207ac685880f0ca20e3433f853b1b7a20bc2028ce326f200dc57984e70c9211042a8841d0afe33f2417c819103e020c20b806900722bca1c6c6791935072e03f8d5482eb0d0c0f5859f01fe051203fc81b1032207c686881d1a16018c9d18b4b03da167c1a48caf194e20bc95c882f00fe206440f817518464e8c5a581ed0cb20ff41f881af02ae01640bc838d0016333c4d0817b075a20fc681889b0c2a072a1c6c81b1032207c686881d1a1632bc6538729071a01fc407805902f2002c667817b1a0617ac3d587da9b9f07b42fc80ff273120be40f881927462d2c0ba8c23022633f40878caf194e01fc417865f0cb219441fe83f11a52160c07e800b00ae01646ee80ff1b6206dc6c24caf9032207c03f93a3169620bc69493a701ea03f41748dcf195e01ea6e1cdc31b8134a640e8819065e4d92674c1ed270d32be40c881d103e342c32f86511bc2160c941498781e6236e02c800a919f0f7c0a388db11032634440407f9032207440f8d0b27462d2c0098015195e1c941a4859f101e0fec00683f7268a))) (q (ReplayFast.packedGroup 6 0x95c5a6859f13461e4a466c031101e1c0a45ec22b103e207433886a48c87206c40f827d0d990d1e08085f319d100e600d93571036206440e8d0f00620ff4331865f0cb20fec321863f09d2138457a8ceb01da00ec01c8087010a018c62b8b4d18e62f3c1a3838f19d204044c54343806e0b3c018881b1032203c1fe86630cbe0fec6cf84631cca24141a1870109d2138457a8ceb092a03b21a1c03726ae39cc167801b1036206440e8d0f07ee0fc44b4896f12d6238c45e8343169a00f462b8347047a07e441acdbf06260c1465443439106263c68b8e651036206440e8d0f101e197c32883490b3e1e440a387590ab2043c46642cf8062206c40c82cf05a2315c01d8af4806f006c40d8819103a343c018880f19ca13942cd8835169a0d0c6cf8e65088a23e449f896d120a1c0491a82d118ae00dc57a49059036206433186510da212ac26a8cf48687206440d8835169a20746878ce50b3600c42729357103e203c1fb83f10d56093412b803706262bd465482d10686221c36887010d4625a433a896b13462cfa443c6630ca20fec1f48904906b20d4087881b103220746878ce50b3600c4272801b03da0d240a3888711c623ec22249a3a6ae206c40c881d1a1e197c32c83f707e20c4c2a588f799521cac67c483590362064672801b07fa19441f481e5184a4e845a6883511ee376a41ac81910364e845a68ce50036207c40e86ab04ae2bcc40d8819103a343c1a493570062203c1fb83f1062632a44d1883495e7206440d93a1169a19441f483fd03ca3094672801b11ee372a4d1c81b103219441f483fd03ca30941828dad11ef206c40c881d1a1e166c018868709ca203c32f86510692044c67f85870eb223dc3c8498b8a9633e2482c4d5057e206c40c8cf50062324c36d881b103233d440f8c930dee028c6d148f3927e219a476c2d109d2037246cc93f12da2e6a466c58719fd226e40e881f0d45225e02c800d1c59224666b8c56907f0d1c1a48c57007a2d3241bc5530afe33fa41ac4e50d0e166c9b3482f8e221e3e339866e8ef300c440d88190cc6197c1fd83f704c611ac62b874ba6de3392203c5f92732101c3ef45918aea04d22a8c011089a105a203c9ab076324fc44b43a98e2219ba1c6c81f103a1a9219fc44d00890c1e38981cb8cf219ba0e4c67f0cdd020e0418bc9175a059c5b540838106302c0ae8cca838f35dc6fb81951b7d060e264847e82fb4b843814127889a010a041c16102b6308203fc36d04f100c640f88190cb20ff41f8807f006206cc5e5407b889a0102018c031021e206c40c881f1a1a0e4c2fc881d1a16197c1fe83f700f6055c041801b024e33dc0e4859703d60d24080814926e6068a093c08300f6207c40c81831a06177c030865f0cb2049c9588542824f178496a408380f6207c40c81831a06178496a881f103201ec0ab8127010633da093c819103a207c68583fb07d20fc41fb8031021e4bec5a5859f103634341c985f903d61c9c08081a302fa224a041c07b00c2002c40c881f07f60fa41f883f70062043c97d8b4b0cc60ff403f80f115e601ec0c18d030bbe071c671801f1a4201a404181271a75071e32f86590816150a0c1c07b00c200c4087881b1032207c686839303262074685880f0cbe19441fe83fb07ee0fc41f485b7030618e431d86110c2a183c6788c2319fa079404d80b9017e13245798c8f0b02161c16380fb0e361d640c7800b0a3e34a40e392fb16964eb41a486850f221dfc4c482e7106a329c466872901fe0c1a0e3c031021e07ac40c881d103e342c407865f0cb20ff41fb801b0022037c0a8854b10c62d2c39288370692262c3c741838b6e01ec03081570062043c03f881f1032206c32f865907fa0fec1fb83f102a2060c5a580ff0202329c67b847d0926152c3a592732535060e018810f00fe207c40c865f07fa0fdc0a88d55038e2d2a03dc031021e01fc40f881b103219441fe83e903c2308c0c18d0302ba18546b0833f1696044403d81c701fe329c0e58e0305ce1f2a0e5c81b1032207c68687ab05ce333a0e3c819103a207c68583490b3e206c68683930bf207ac03f880f0cc60ff41fd81a3112220d443f89370292192400d80d726fd060e018810f1032207c32f83fd07ee07240c18819103e0fa43288031021e0ff40f08c231036197c32c8113022233f403d81c7039633dc28585e30b061de43e441c79032207c0c181c719ee072e0808db08307206440f83e90ca200c408783fd03c2308c1f8815b199e072c67b833f169604040c187a506f90cfe018810f2741072e40c881f07d21944018810f07fa0784611815b199e197c1fb81c7039305445a541c79032207c1f486510062043c1fe81e11846206c686881d1a16203c32f86590b3e0d24089811119fa01ec28585830bc61d643d281c70e520b9c65341c7872617e43ed935b0f1d060e40d8819103e34341c985f9103a342c40787270b2e1f6c4d3817d906e248429841758a16150a093c81f10320044203840f19c633dc0938182819f207c40d86cc8063206c40c881f1a1a0e4c2fc881d1a16203c1fb83f1006220d44d180cf165a1f7c9b88ca6819f206c40f867d019e1b1a090c0fd0015033e40f88191036343440e8d0b072600c441a89a30bf2203c3ef872719ee1c94067865f0cb230d2067c031106a268c40d8819103e) (q (ReplayFast.packedGroup 6 0x1740d88bcf03d602f4343868919ca315c235803b00360b3c01e8af5169a13a41a4859f01be21944b588830292040407f803919f232a42028205019d02f640d88190cb200dc02b83f107fa071a044c0371036206440e8d0f00620ff432c83f1017a3394343808903864b1c00581c780ba06c40e38bce83870224018881b1032207468780bd19ca1a1c9ab865f0cb203f441a854501b502260088017011102f640c881b103a343c01880bd0d12315c2268089002e4d5c1fe865f0cb20fc40e1800901fa03e465a85450e9606bc5a68cf902022f3a0e1c44d07ee206440d881d1a1e00c405e868918ae00dc044801707fa197c32c83f1258e002c02e81b1179e05543a58b4d020203fc67c81c3195102f62268089002e206c40c83fb07ee0d0c62b82611a8600dc40d881907fa197c1fb8dbf02aa2d3409f8ddb01ea0cb40058133017a08a21a1c0890d06005c01b93571036206440e8d0f00620ff4331865907f608ac10788c3169a335c57a80f1010e4b1c20d80fd0319022640d8819103a343c01883fb07ee098c62b8689106900de40d8819103a343c01883fb07ee00dc0448343071a22146cf86870d12339462b844d04c5221640f881d089636221c6d3570686369404489a28687022401b838d06861154225883fa6ae206c40c83fd0cbe19641fb83f1062605544d1854b19522d3441f8dc086870e34044803726ae206c40c881d1a1e00c432f865907f60fdc1f88313106a32a43448c5704c6096c226803d0686152c5a6883f820633e21c6c0891036206440e8d0f00623394343838d107e20d69ab8e731c26206c40c83f707e220d241fc0311036206467284e5103a343c2cd8037083a1a1c22188f9127e26440449357103e203c1fb83f10d4619d418989a3272e32a21c6c81b103233941fe866307f6006c0778af5019a0e320e1c4052726033a044c1f9006e4d5c40d8819103a343c018881f07fa198c32f865907f6022457a80ef01da003c41f8ce50d0e4dac44293a90385221634180db082e151403c8120907f4d5c40d8819103a343c018844d08aa00ec0e18c570d1239ca044c03726ae206c40c881d1a1e00c41fe865f0cb20fc4044883f03662f3c442844d08aa152c0e18cf91ce637046be81050d12019c6548c57040a31ca442c81b1032022400d803109d200dc20e881d1a1e203c67286870b36110c46c88f8907f006c01884e905a207bc01b841d1036206440e8d0f00c6038443488e311f620fc67286870b36110a41fc03726ae113422a8e510387206c40c881d1a1e4d5c32f86590a9633e46dc85291c82391c3c486431cb1022601b881b10320ff432f83f702aa2d34044806300260e3467281c31a4a007462b874b089636e23a5d3571036206440e8d0f07f60fdc6e18d2904c1190e38d926c8387206c40c8063071a33941fe83f70cbe05545a680cb006e4d5c40e8d0f006219640d08bcf020233e42a5844b038622421c6c81910360ff41fb865f02aa2d3440e8d0f0c8600c2044c81910360ff41fb865f02aa2d340fc9357006219641f881b3107e2f3c08080ff19f232a42a586830112019c0348c7319d608142028c57071a1d2a044c81b10322074687803107ee0fa46908643003a339462b84051aca033a01bc81b10320ff4331865f0cb20fec1fb83f1006e03bc57a8089110a05540d98b4d179e20fc080803919f21a0c443932d2699221e04488191036198c1fd83fd006e03bc57a881d1a1e00c46728687110e367c6a180cd1aed221e44286831135221640c881b0cc60fec1fe803701de2bd43bcc81f103a197c232877919ca4ea49ca47798ef219c468c483f9aaa34940668d848a03125402d80908113206c40c8089179e018c33183fb07fa00dc0778af5103a343c018865f07ee05545a685010c86339423586752531190e2cf84e905a207bc343801f01c2111443488e311f5140640c881b07fa0fdc32f8155169a4d5c331865908ca152c6728cf9003e04046924089903620642808c490016022c044864318e5140640d8819107e339433183fb07fa00dc0778af5000e4d5c40d881907fa197c32c865107ee0fc40aa81af169a261c07d817b003e15142c08d091a7e33e42808cfe907f00dc32f866308ca00540d0c3fd0cb20fc40d780591c5900de40d8819103a343c01883fd0cc6197c32c865107e20fa400d80370d0a1a1c3448ce518ae0b3c231803d007600d45a68af503da0d242cf84e9107e03849d8886710d2219449f88e312d6237c4a08883028e043c0f28c25022633fc2c081a1038606bc07d88da83874d5c40d881907ee0fc45e7810101fe33e465484050626081404c41a19036206432883e907fa043c0f28c25101e19641f88d510366070c0e28bcf07be0684324483f9032206c018881d1a1e00dc3438ce50d12315c01d8af5007a2d34167801b07fa19641f88063107e090c44386d1110a06cc5e7806701fe31cc1028ca8910b00c4274881b103220746878b4d0b3e0d240f6880f0292221449f896d0dfd20fe03180311032206c40e8d0f006e1a1c672868918ae00f45a6868507f60fdc12d803906874d5c40d8819103a343c6948dc280734d5c40d881907fa19641fb83f103660c4c5e780ff195100de40d8819103a343c01b883f006e0b3c1a1845f0072206440d88cd12d225ac4c7881d1a1e203c45e8c57007a) (ReplayFast.packedGroup 6 0x23fa496c9b11259252e4ae8972911b2574446486f92ba21ba426c97f109925064cb89509087265c421493b932a25c249cc995129d19ae4a5866a8c93250432449379276192249ac9390c91237e49b864891bb24d432443df91be0f7a418c8dd07bd000e41880028a0b100c2824509880614220e6c1e90399037e0f780de884f100421341cf83d2073a41ac8191069143e40d850e99032074985483f83ee20fa289c1f70a25140600a850081b7005c06d48ed83de23b25cdc817173531f62d4932c81e307dc07840eb83ee03aa074c1f701d103be0fb80ee81db07dc07641ad83e606b20d5c1f3035506c60f981b083cb07c40f241e183e20782387c81f0e1d05560fa815482a307d40a847a3903a1e8a406c81910191e8640e87a08f3f20743cf479d903a1e723cdc81d0f35077e0f881de83c707c40f1480b9032202a404c8191011201e40c8806900b206440247e990361fa2234c1f708d100de0fa803698eb180499848e187be192498a88e0928719ac5a5894291af235c1ef4c7387be238c4704c7183a2030a269c4d30861319602b80e30125256e07981d1269d236602e88d8858319ac920895a85770aec1f282c091b71ab446d40898802022262fd251114930fe40e88190cbe194461f4c5b89564ab262ac01108d531462008cbe989f1ab43f68998989b4bac10f4423a4ae108a625c81d10321dfc3be83150a9a230a42ec8d510b9216e499885a989315642134c3f8e3a49243bf482780a2209a61dc7890ec923de40f88f718761a343448cd89877207c40e8cef0d16336a61ac5df08fd30be3938c869347206c40c85dd0f8d26064ae8980933725744cd498f903a263a47bc81f103a23da4c7c98f134630bc3438c26984708dc61348bd903a22f46114acb8802109c92888c0917b20745658cfb117930b6200842298472b2c6708689187d2f2e2008e389147080c3358dfd11452f265b588e8918710044614857903e206442b4b6b92fe256a5a5c995114607fa4ccc7b5249626624c7c81f103a263a59fc6ad0fda25fc4ad86e695e733cc64286d919dd2b2e40f8aca95d30cb409d4ae38aaa2562565cc4f19f6337a560c7b525be14224d1c6890d1632024c7cc8d185a1a3463f498b81e6074409d49878ab22562464c8c90f6a23544cf49698a9a25662009258929b10042a9894992921422482c8b1043923de6258c4d0d0e30ea46dc7ed0dcd23660e880c8919b265c4ac48c3a57e087a45ec68718a122e64a6866a91374cf4364489198be1b5c62d488798ca2de40348ac080631b7c36d8030910b2b2c57180ab156521a605080a317d5215e63e8cdd0db23362413c1b70166000c413885690cf07ac08083450291219600f82c900ce4ec23a3c7390e8e19ba41fc2dd01d920d6313880c901f1b8c34487628ef30cac17f83c1026511a627e82e501dd119e233865d08d11d2e27985fd0ccd1c0640b87008a2713ec076450f8e9218143f443fd90360d5c3a0879e836707cc0d943ab8e3a0e3607e852086870e4c3ee42cf802219d4673403782560d3c01b41c78cf6105a0e1c67b083506be2d1862b09da199a0d3c649271e073a0d0c1ef00d217dc0d340cf83d60e3c03381a6817b000c964816a80730d242cf86492716051201bc5a702a100d601c881b103200d401b8057017a0fc432c83fd006a00dc02b9280806b00d40068013107d00e601a9357103620641fd83f10072033c0078295134631cc70c82811af9033e01b805f1036206463a80bd979e00d49ab881b1032197c32c854b19f202f40808cb5169902f601a8db88073198c1fd83fd01e200d401b881b103e197c1f883e900be00e426480c5255e0ae4216846d0ce22ba494d40399032206c33183fb07fa03c457a8779006b00dc04d881b103200c440f881d101e0ff4331865f0cb20fec1fb83f1006a1a1444280bd0072015c02e81b1179e07ac0d080f115ea0b442748b9b12da24fc43380df11da01a467580cf02aa2d3400f810119ca4cb467c41a18cea117c35140cf806e02f401c80571aaa4d5c6e0881b1032196402e83f107fa06c45e78035110a207468786630cbe0fec1fb80f102aa349457a8b4d003a007c034806718ae33946758c73265a4bf447b40bda6ae206c40c881d1a1e0ff4331865f0cb20fec1fb83f10022005400b81b301e20c4c0aa8bcf15ea32a45a680ff1b823494395801f19f2102c67240398072002a044c8b9043900e6044803526ae206c40c881d1a1e0ff432f83f70072370422f8155169a033c67c872b19520ba407a83ab197236b40888c24811300d440d881907fa197c32c83f707e200e422f8155169a033c67c8101179e06840d94039806a19d444d4035806e026c40d8819103a343c01883fd0cc6197c32c83f1011200e405e8cf90b2e070c343868919ca315c235803b006a00f400d82cf00162bd45a681ef09d2037c1a4886512d6220c0a48101179e03e40d741c39b7e206440d80bd19f24d5c73980390a5220d47348017024102f601c80bd019e20d400b800a819f4d5c32f865901fa151205ec039011200dc04d93571036206440e8d0f0062198c32f86590d0e1a246728c5708d61014205803b00360b3c675800b15ea13840f780df10d2238c4a085450a1e144c67f8d090bd24ce201cc089006e026c40d8819103a343c01883fd0cc6197c32c83f100ae)))) (q (q (ReplayFast.packedGroup 6 0x5cc1fd83f707e20fa462093250d5e250e140894298830fec1fb83f107d24c1a0b9c05f093605ca17acabb184e392c1f8881f10361b241fd86c709360a543288663184e135402f8abb1136081c005866f04fa08ac61482f5045130a69ce86af1ada38840278dc104352aee33d929e91372aec6138bcb044a31047258c43188a3994738889b1851311632f866308c63112620cc271c9619443318c2709aa197c2318c41044a2f2c6218c471cca39c444d4c41984e207c40d83fb07e21b34363867d18820a5244dc6af0946206c40c849b08de35dc027889b0f8e312c73b8e750fda236c6498c8b12c21eac962827a9137207c40d866d1135311e32f866308c6309c622d39d131d310e1128e20957719443318c2709aa017c40f881b0cbe0fec1f884810d9a1b1c33e867b052a118c55d81731883310c1128c4527863102622ce071c26385414f898e9887038c1128c411a5e381c11b8e12988331046a182311a65310611782391c51309e40f88190de52aee32f866308c6207c40d84810d9a207440c83fb07e2017c26786c70cfa19e414a81731576038c9ca936d184e311c6218c45188230c436c87291cf12aee031865f0cc6118c04d8abb272a4f0e006804282e70fec1fb8263001a038c048800b02e6030255dc81f103631046228abb09c217d4476848711fe21829e0c6ef10194efe1a887a0a77b001407680eb05c201129ddc60727730e640d853b7802e105a9dac2bb057a0b5411353b38796078a9d6c03d06b205526cccd951b32199a348c7890d214eae21986a6a47f0bf417d835f062a48fc91c53a98192030c9d1c2d701e14e8648d8508a7330ba41054cef852e33ba9cbc00f04254e4e2a984269bb710cc2174dd99bb637641ff538f8aae34ea9c5c133270f169c0aa5385992a4c7a9c0c84d24e14dfe18d821c9ac309f46b053798946109a0b6d2b3111a05b29b9c1e1019137ce1ce82d307fd35ce6b98d7107fd37c66f98df107fd4dc63c48694a61709f4985820ea6df09dc13e820f26d708ac10d4d258e420c3469253678b5a054245ac98111694d962a98424a6c313bc216535f848a08929adc0f521d14d4e18882fa907f13dc41f534f802649729a6c67704ae115435353458a9a109a6fbc0fd05fd026622f8df6812b02640028094a67b498c0ff5339878a0af2998c7cd0f920f2441a532d86a21e7a98ac0fd05f9229e453924d04f14c46226842ea61708ac96c472f8fa21cba982c297043d4bfe11b821ca5fb19d42258416a5f719fc29d841aa5df11143ab8936a5d74ae428f52e384b600fa970cea5267e3a4a96fc015082d4b5693c8e18a59346a414e9024a57f14ec28e92b9800e106a94dc71f0a414a669688426a50b092c941c325044d4a062198412a4e74b44212424984920892936d13f0a5241aa0d4c18903e606a433352598a521412929c7130f1d492e42d88c6a493148c28352418022113420c523586922382739c447085939a6225842c9c3308bc0ff4e03854a09da6fec2a5248537de00893049bc30a746eec31b043d372e45083de9b87128c0da80c89b8348f413b4dbf8e42367a6dec29d043d36c6225842e9b5b148c20d4da58b4a1e7a6d1c5b70a11367e33a866e9b1b10cc29184189b1308bc96c4d8586be0c5417f4d7d86020d7c17c4ca7853a09da1dac7650ec220441da8ca70ff135a607180429acb10f42124d618456083a6acc22b044d35563c487309aa32dfc3354d3fa552141269dc13f023a21dc9594d2586e20bf21bcc37306f134863418b2c86f30de41ff4d1989d24b8a68bc7b70cdd342e30683a7036533fe40086f099fb0aac11f822499f70f1c0f24cf9819a01ca67bc433084933d62a98557219533ce294907899e308e40ff4cef862a08a2675c54d094610c24c6d271254e493493c827904060d7c4c64ce7923622aa672c2b3044920a61148227052e08ac4144ce3852e09da66fc297045120a6414827699bb0a5c66dc6fb0de9335e0669271109a01ca667c72101ea332e19682fe997307fc13b822b052e089265ac059250932be38981c8995b1e244a28ca992f61d92653c83b1369326e341841a991f0d7c13d4c878d06005c20d4c858806000a61ac72106f603e417e4b7f92361412596c01704252b0641189b1a4a210924d2c7eb0ec1265e20188a2932b1c8407a82fe931b0c0417e497f880649a24b9c6ff12e34ddc49b496b8ece14243f585b70f9d20ce201883292bb100c560495183d64c42432c4e710c900e60f68038880f07ac203494f90264d7a1a3c599068d24fe0308c3490cf1664433477981ea1de219fc011067d049e00881268687204c1a14933902a2cb247cc81d16fd238e40e92fe8f2720543c94791902a1e420d2c1eb0349068e0f581a28fef20443fb47f990221fe23ecc8130fb110862008420884b100421240e183de038206ec1ef01b91c0e40b8702829307b40a4414583da05120a1c1ed0285051e0f681468fb7204c3ed47df90261f7a3ebc8130fad1f7640987dc8dff205c37f489991c6226246ac93f11f1228649f88a080072354001487b91aa21ea439c8d510e5214646a885090932354424488f9266223a43cc93310f121c64998870909f24cc42748479266211a487c96b121d240e4b58902924f26344934921931a248247ac98d11e923464c688d0925f269449748ff934a) (q (ReplayFast.packedGroup 6 0x1094015821d0a9a04f418a8136a78b177423e53c38e420bf29cec3c10c5206140f05395a4764944212875f04394e3e18882f8a6fb1c8417d4c2f80ae038c0068c2f01224db61d19332a6d3017c23e532f86a24cb43d1876d25ed4cae3b9932ca65316943d048e386b6238a983c0ff0b26051296fc5f9192a4b943ee836d03490b2e16586fea55f18b41e4877b10114a7e249847aa4fb0b9407852638b66169c3c1524b8b66054234cc6990cdd490e35b866e9cf300340d94c338afa10c25b7c5b30f452c5658a8c3302022dba73bc45b0d5139d62ee871f08fa002428f4e7189424b7a732c7051cc20f343784e618e0a1bd272cc5fd0c06147a728c09701220b740774e4b8e0a1b2a675c85510ea02cc675811e9be7092c1938226806300c46f941a9806206a21bcc03106f11d2e018874a835f00c40d74e4780624ca2720c031265538e6018932e8ccf00c433343ff80620ffa670c5530841320e2008c82994716dc251847e972b338460f4b2799462c9c0808b949c5305745d54c7b809620b263ccc7918f61e9c63b47338e66141c710c91b12e9385667385069c274b1413a4e0b84560842703c3bb0ff1370643b811897c72ed4609815b19792f7e5a88be302c22f7a6dcc237043535de00b820e9adb0db413d4d69886630b26a4d2c504f134a69318e1898e301746384ce19992056c5e34c8f80a234a2641c053249d319642a80b0988b0cb40994c2f801a3192160c2c111b51d866178760987f014c058494988062522613c7ed12b92f2e2ab89489577100493449a380c2177c23e48bda49602ca44dcc0117ea045458448578f4e302a40fc05b092a11ea40ec7590fed206e00782430089196600786588ec31fb43b0481992760822331c00d1ad1197e118821a8cb3090c1074651a586310a321c30504010fee4748c2c87e308c40ff92cb04350fa618a830105f50bd668287a9198d00d642b86fe80632aec3218bcb006a207c40d83fb07e20bd470580310d9a09f414a88f700b611f41f4820924f236e21f4c5b7094638e43588e611346390461f92ad1cb100c617a8c830cda2aec705864300620a5c40d8819093635b414083e91cc2268c3e38e4108de37049578d4887d31ac462242f5806a2aec32182f51c8e38e432f866308c600c414b881f103a206c40c865107f60fa433e8cd70d8e1b2424d827d1ada311435786b11c96398437884cf13461c6415b8e410afe39642a98789117a338412193948c872aec0188297103e206c6138e4b0c8619f464786c70d92390424d827d0d5e100c44d8d6c8c872aec3218e410806309c7258d771cc21ab401a8e0b103e206c45c88ad0cb219b4364827d1b734cfc6dc46599576309c7258d771cc21ab470580350c86390401882970cde19c470387ed0cb1381e7238403128a25ec4668c271c961b9c25184310a9a19646f6c7890ec1190e55d8c271c9635dc73086ad006a00c414b881d1032190c72c87ed0e4619bc3388e470f122a1c4a288cd12f6236c67587609aef2aec6bb8dc11c82268e38f89a29b832aec01882971036206420188b9258a320c33687c90f8e0d7c2f0925b1bd935de55d8c271a931abc7254d29836e02ca648c6af1885323e0188c2707f60fa466b82bd00be1324218851508fd310626488f6984f207c40c84c70de123269688c2c82e7232413d4035806a1c5c40d881f0cf21b1c24d937d07f60fc466b8294806b2aec72840319576352401886791ca100c66a48671157600d40b98c27188200c432cce4b1c8e3964357864326d2390418a840311724b0469492871c4100c66a48671157600d40b98c27103a206c40c86630cbe19643288e4b1c8e1abc3c480310992366402982a51922291c3f688b91cc24b1464787c8988300d466b8abb1881352601a866e9a870a9c10d4d3380a220b2096c12d03c134be14f821a99af19f43374c8d992a237a579c6790e9d00c6018881f103a20645794c61853e087a617c98124f500d640f881b0cda1b1c2498034976f100c9c7403582e630bc112803518c2207c40d866d0d8e198c32f86590ca2126c5db82a51b3130be01a8c271a5e4e7201acc8d0cda206c40f86c70926207440c8c91006a197c32c87170e4639442a08c2e991b1c84336881b103e1b1c66b8c610e3a3232697c66d253d33e663b87a91911335e2498e60991b19b440d881f0d8e1fb42498e589907206c40f86c70936352263fc04b19f12ede02f84c9018a2edc2164c6f8096335a636c6d30cd531866138abb1c95312e0ff8c47a4fa2292614c94512821a524d9d2550439212642488ee931f0a7c9214891a49a496a42bd37713650fde1218224806300c440f881d1032323436b8c9082e7309c55d82f502e6215c33e88f71c960fc41fd8295103e20641fb8c410502263c4488c60931f00c440f881918da1b6463748f780b6126c23d485785ea05cc32f86631576118c613881f10361b24363827d0936215c72586af11ee08949ce8c451aed23de4c7803111ed215e1f883fb052a09f432f866308c630a49ca8e4b103e206442b803118fe1b5c64143f787f60fdc1f883e9264930a67258243045630a2622cbcb1135310e02782769137013c92142f59576207c40e881b0cc6197c1fd83f10ce21a8c36486c70d4a119424d8257052905ce3288663184e135455d8bcb113608ac17a867d1c96) (ReplayFast.packedGroup 6 0x359aa3bc04f03ee07cca3a85011632347c25189e50b6e4f846ab54758b6e279468f846f1632013c25181f703e207cc0fa8049255615342aa94750122355c07a8134a8eb07c40fa8007026a3742a39c4272552140aa38c1f703e6004c0484b1996322dcc0248b0b1b312c660fb81f30092140458c8b0b1c694fae2ab8bd6963307dc0f9850116752af655e801f16314c963fe86f09b33013c6b74d7586224dea68fc1f7009207c40618d1e9ac7011c020800f04b5347e47b8b729863153409a4bd78d5a309a5b9c04f00a6353a59dc6610ca6199432d80531b312ce60fb81f101852a465488e62965f086c594d2b718592c8633081f70cca07d401f80470022118a585c1f703e22b7e26480c2956336742ef8d8a954310cc0204a918bbe37ba4f2c055009e27941fa83ef07f20f9c6b985df1ab927960fb81f30a0237a42ef8e3c8b2307c40fa80f70b2126ce0fb81f1018105d60fb81f103e607d40028007136627945508a9115622c2c0808add15be05d40c48bd715c12b7e0fb81f1156207d4548813515be044c6e84b0b936636d257fc8811ba927964d98db5165226cc00380050cc2194c0fb81f103e6199432d81f516e62bfc58589e5013a056459d8b2f1b3237a459080c31ba2177c2648e3d1c6a16042aa8b3893cb00340098007000a07d44f28d371c122cec5978b211ba24a9c420802b045608bc70f8227062a34ec2a6842f1c6a15641978e54964307d40f98aff03e204d40998175166e04141738b20965f07d40f88b0b03e62bfc0c38b2f02b637a259dc1f503e22c2c0f98aff03122cec5ebc15d1bd12dce594800d002626cc00381f103ea34dc09f801d1ba204d40998315188a153469b813f1ba219841fa81f30cb60fe470f825901122dcc71a81010aea150c61e4b838e2e0bea594c9b31ad52c5e0fb81f5045600740238d1e82eb198432d81749367001c00283f503ee07c40f983f903ea005c00880151aa6347c4d98aa116b22bfc09f801d1aae2dcc0998259044203045948b829367004400a8d1f07ce0fe41fa83ef002e358c4d9822b045e30c46b349b38022005468f8d53162e04fc4d94b29813e353a4d9c00703ea07c400a8d5702660c54008801707ea0fe462293eb17ae096451389b2962f004400a8d1f002e001c00286610ca60fd40fb81f103e60fe40fa89e515222c5c5858259188a355c0158843104602740ac8d4f1aba030c060818904422ca408b8b390bbe11bca238580986300541f383f907ea0fbc00b8d63042a001c3308c31047235d433a86a9044e0cbc9aa932c9863354c0fa8b17027e4faa5ebc00700920fd40f881f307de0fe41f381f5264a005c00a8d6304b2354c68f8d67045e2dcc5eb8b1702b204fc07f8d5d1aae30c40c3946f85ce04ca992c007009219841fa81f103e60fbc32d83f907ce07d49928e1f1a6e004c70482591b6a08bc5b98bd7162e056409f81011bd2374461e818902ea04d2a15c4f128550d2e1a9834b044d51b6336839d07421b3aa35c0130522084aa34c5c30a11519e1b783fea8cb01740e8895b01e6518e0c394618c0206caa2fc4550859517607a813b0266169c2bf872305f60e546fb545b8696516633e8210a75f011401f85a309f6199a380c2d109d21c022c4c3490b3e051c9d780de8b0b16243268584a8af138c2f78934a8ab0d3416a822104c1514e31a81e4a8a303f4391945305fe07741e081e30ae25142a29c72301fa0f1c09881e328a318a4290544f8b86141aa26c5a90b4210baa25c56d08610bbe33682ef04250a36147828907fd0a1e143828d07fd51261e4862d0ef6203264dc3a10a1d1ce600b8493276e326c66b86c70d96112422386050e720a3c33387e9098a1ef423b544780be132423d5421885250849db860301b54d86a0a93610e1d511616c93d7282a10b2a21c4cf08f55106420802886670ccc114543f8aaa1412a19c00f048619641fb8cfd04220ac4a198030a87b13ec077543b8c4a1352a1cc227078a0d2c01854378d060842a19c00f286650d61a78226a86700fc289881aa86311b4217542f879e18d40f1542d848a0d44113542b85ae02ec07654298c4e1f144045427879a4f02a12c63128470f244045421835e18ac06d85a10ccd507e00b8683193611f49db85a90c4a17ec27686668e97188c3a5541d8c5e4ecaa0dc60b0365506630381b29c4338846aa4253801e094c10854178b42161aa0ac4f90e1d503e0078243281d504e1598228a823180c333540f841e0e74108540d848a089aa05c63110154f0631893c0a8130d640995407827e00aa9eac78927aa1a529d6c5b127595016312862b0a41500e2ee929aa803093411253ff8f8a4aba4a9c98112a51d2e2d1874aa7fb0d449df87a30eda072a9fdc4910892199a9fcc34d27e504c61e381310c5e07929fbc6330c6a1be29fac0cb01894fce16d839707fd4fc6283887312394fbe27c846aa7db372469393e983ee07d49f453eb9ace31146ab53e9801e4fa2622c1f103ea31129f4c243007d4f9e48e8504a7cb24749f1c05300054f862aa92aaa5ab08bc10d92d5115d4f7e4528e18a7bb1c8c28e53db8d921b2c1d093d98c121fa29ebc4ef0dda0b6438753d5a5a225529e9c62f03bd4f4608f842710f623ba9e7c5a1279b18ac33353cb8ffa1df29e4c0f506621e0c3e282fea78f001c92888432476))) (q (ReplayFast.packedGroup 6 0x2b7c41b8dee95df1b4438289731a192b4e97b8df4932f07c40f9818b0e3a265c91a83f507f2379c97b8cd71bea096c5778de4932f1c740f881f303160fd41fc87ab10ae1fbc1978de725ee335c6fa825b1bca08c462947ef83ea2d240f881f303160bfc65980f50222371a13ac1f103e6062c7008daf0a1e0a5c358827503e207cc0c58e011b5e4d5c6fd83ef0cb61fa428782970d62345433083f515a637fc3cf87ed0fde37e44cb8d8b16661e9ca6f8c56966707c40f9818b1bf234540f381f519922eac5998cd10bda1e242cf8df512e61c146664ad383e207cc0c58e0126ae0fbc32d87e915a61e9c38e83f507f24bdc66b92351bea096c6f28de7046230e2569c3f907ce0c7c04d94ce84eb2eb452d924504e9265e3f787ed052e1ac40f881e703e607d40298c570f4e2eac5998c0919a217b4050859f198225cc3768ccc84eb09d44cb806715a5537e02494db899e11faa67c2b7246b0fd41f7871d065e0be4a428cd7062536be32983e7101232c60f881f30316234638e866f0cf637a218fc75903e207cc0c58e0107de196c1fc83e703ea1fac28793570fd236bc1b487a9168e307c31081cd113e228446889b50ff61b4415c8215065e32c419e831e9b5f07c40f9818b1bf6300c5d28cc9077618842fc87d5039a227497281a500ce01a46338cbd0d86357638e866e98af29649274af185a21bfa4b9c2d109d225ca577c23118ad2bae2cf923495b71fb43b34ad980b6126c23e4ad3893635724cbc27d03ee07cc04a8d5d00d6019c5cf450f83e207cc0c58e0103ee0fbc32d850f15b21fa438b81f103e6062c4cb82fd0012522c6f4499786020fbc32d81f103e6062c70081f70a1e2b643f48adb0d620fd41fc83e729ba0c446f889971bc9143e0f881f3031638040fb83ef03ea2aa454c8ad715e21ea45778ad30a1e36bc5754ad383ea07dc54c81f3155207c40c594cf15a52b6e13e81f103e6062c0fb94db1bca0a0456d8d5ca9bb03f498a850f0a3d536e1f7865b03e207cc0c58e0103ee2b643f48af58e2e335a56dc49b01292b6656c87ab0f4e2b6a56ccad90f5e2bd2a6cc05b00be35740668d8aa9af017c0fb81f1052e0302a69c257041d215e42b87ab0f52308242bc857180536be0808daea99f03fc6d754cd83e607c40fa8af70b26167c5b0876f16cd108692b84209c0f4d6441e94ce86d7188470341c1838213a416888e107be06640ce88f3273e23b40db814483830b440e0403985a2167c1a48393007207060e081bf03760f7c479939f06d500e61c985f909d20b442cf834911c219240de81b9107a23b40ca8038a92b07c460181f307760ecc04194d519554cb69cf88f30b3a534273ec66103e20d141a08bd917e61d144714aff8cc20fd40f889b7135a1fdc3ac879f0e4a1cfca69476f8cc2194c1fa83e70ede1e84a4a879e8feb535404147db868a0b3400e83df15fe23cca66470183e207cc0ad94d5010607dc55b84e9070a19841fa81e707fa1e8499694c1183e1f2c34287251cfa1f6c4d489ab26ee20ec3fa8700a9ab198432983f507ce1dc43d094952659534e3ed8c1ea9a3007c27394cf829253360ca80e095ff00741668aff0291532e00d846a87571c7407e82ff0ef60eaaa64c7451775157e49a89270abd531e0f881f302ce05843d58b68a98b07dc0f88aaf05a23012714c1f103e6301c0ae8ba8978f07c40f98e28978b07dc0f88aaf09d2137460286e917f92bf60f881f303ea2bf40ae8b0886d723b40ca814486cb07dc0f381f303ea2e945e38bc515522c145e1836506d6204c1a494c385a213a4639896f0dfd30765e2815b183953060ad85f9183d52fe0f881f303ea2c3c0ad8b04a97b20e441854bb82220cf46e581cea97307c40f987af0f522e52a5bc1f103e61e9c714ce29181152d6197871d0ffa1dfc113866f06b619e4197871d0ffa1dfc97385a50f461a5c33754b3892a005440f847d1c8e105aa58c55324b152be00485dd278a146430194ada89a199aa55c5b708fd52a6679917ea6db18049b654a786260be2a52c82b0a0d528e2018ef4a9430a040ff549f88064772a18d4872861329e0298ca6a93b07ac0f7804f00dd526e1aa94998b5a055295ec2a50d5e1b92135c1eb03de07a4135826902d64af405654978c0206c2a4ad2531011524e1ab87450f45524616e80f0a91f0144001548d8a7a14fc333548b892611f2a44c0550005521e21784ed0861521638881caa9070e941698294a9031c643e748bd917a09ea984d4690b864c22a3fc47d09d611faa3ec48d134551ee38987e10f9951e63f4839b061a4c52a3bc011082951d6277870ea693001c0029348a7f31abc33553cf8e2e1d529bdc49508f14d2e1de821327f24dea971c4eb0e3e396438f929b279e147a948c28124fe080c92ec86f115135fe006925c9ad34a7c312847c9a3f100c9484b1981f24d2a4f2c9e509fe198432d85b71a3e128c2378b191afe148ca3b8507122a49442a285430cfe35a420b4825904a24526bfcb19083a347c23784a313ca19841fa81f703e207cc33283f903ea16dca3a8501190e013ca3b8415083619d423592ab0a9a15542a98d571afe04e419b92e2a8ef51d40fb81f30a022dcc003804f03ee07cca3a85011632107468f84a313ca13fc330865303e207d402480c1052e51dc09a81330a9a15fc18a83371186) (q (ReplayFast.packedGroup 6 0x2b5c27181a118ce019c164872507ea0fbc3948c97062607e498641a18e4a07dc56b866107ea0fbc0fe8ab903360b341688c37198a23e4468872926ba325a0cdc1fd157217e40fb8ad70e76331435e8cbd09c601a40cd81f715ae07f455c873b198a1af465e819703ea2cc4330865b112a06840808cc30a8a1c8c921473b8bf2204c0cb81f715ae07d459881f11806031c33083f503ce07cc01c84e911a21e8ca4a8685173625b44b7937711e631cc577833d186e20dc47194d51976020c2ce8621126d07f61f7865b0fd21b04978419b9206121a0cbc0c703e2300c0ac81f715ae07d459883f507de196c1fc83d507ae0e3c0cd838b032e0e4c6338c9719921aec662873b0036007400f81fd186e32ec39282050fd2098c39086988e7707dc56b84e903ea2cc433080e1276223cc2cc859f12da330c46887030d0a524a0fecc67192e07dc56b81f5166229641fa83f90036007400f8c37197620b410288ab04c607f434c873b1c2d2e563ef84e3191905f616884e902f92d360f981f715522e9406382c905a22df435d8ae09693194c1f383a910112b3e35c94b692e313a44b88b9a8faf138c03488df11fe121a297c1f103e6031ca3d8b470206057418f80830c2620440fb8aaf0bda2bf439281e70e7e1d045ff8bef0b3204041a0852e8207031c5a38afd28f61c940fb81f103ce07cc54f8b57063e185404188110fae1cfc3a08ba3171a179c2cc8341020614be6e285c30a5e2b64491891f1aa64d6446f80d702911f5e0f881f316ae0eec30a81f7153e2bf433083f503ea2f1ca5b85eb0fae26844d489af26ee1fdc3fc87590da21e843428b9b174e1a7434d8acf16e12d1ea3d8725018e19841fa81f703e207cc0fa816102ce2a6c57b831f01061ebc30983af168e2da41c387d9134226a44d793770fee1fe43ac86d10f421a145cd8b650d3a1a6c5678b4e968f07c40fa81f315ee1cfc3a08b5f16aa2cd60818dc495c307c40f98bc302b6306a564c1f103e6031c32983e71012020c33083f50f4252fc0fb81f50e0a1a7434d804716662b2400e802315c12cce0f881f316ea056c5ec4ad387522b4a577c01d068a03840cd8c7295a719841fa87a103ee2b5c0fa8b310e0a1a7434d8c37159f011c00e8ac99a9a352c3f68d44863f194c1f3831e91a3031c4688cc69573031c0f881f3172926d61d787f6931f49fc43592a691a307c40f98c1c906f031c0f881f319562fd40ae8b968ff7135423b47f183e207d4003813485eb016c23e40c785ea031c3f8847d08ee001439087cf246a198432983f503ee19941fc83e703ea4f044068275098e19bc66b82250cf6098c23180408fe3031c39087ef8f9a1f3c3e9c6bf1a2d1eae39087ce85eb07c40f9818b1bce07dc1fc83e703ea0bd46f4867b2916124c002805f08ee105c6c582b7094610cc14e87ab00f600fc6f7822b165d1eae6fa8de707ea07dc1fc8d2b04c208dca6c8ab885eb07c40f9818b018e0bd46f4450f8d5e263a1b1c947249a329a13ac67104e90bd633886530cca0fe41f3948b0926001402f8477082e0adc22584d504eb1c1497b87d50f6e1b1a063d35703e207cc0c58275018e1f4c70086610ca60fd41f7865b07ce1fa46fd8cb11bfe20243cf87d51bea1e2417a8d06818f0fbc32d93570fd2031a18fd4851011031e0f881f3031638043e982750ca607dc1f3831f0a1e20240638ac90f562b3a18fc7d304ea07c40f9818b1c02194c1f3836311a22022063c1f103e6062c0638d8b053a0c7a063c1f103ee133c06343638da21fbc0f881f3031637ec68a866107ea1fc41b187a30fab1c143794363858e07c40f381f50faa0da41b187ab169a30946878615013e1fec0e647d5858e07c40f381f518162cd466a8cd30c2a027c1db81cd0faa1fee1a48dca8fdf07c40f9818b1bf619841fa87eb0f5e184c3d38c7918120ee404f81cd114226d43fd87590f3e2cca3e9c27503e207cc0c58e010ca60fbc32d83e71016143c9ab87e90fa61fbc63c87af0fe11fce38d85730a411fc663c87ab19251fbe3f78df88fa707c40f9818b1bf21f4c6ff87ed19161fbe15294d71b151f4e0f881f3031637ec0f881f3031637e438e87d31916308414f87ef065e379a3e9c1f103e6062c6fc87d3054a33e23e9c1f103e6062c6fc87f10fe634540f381f50fa631e46018b3119920b1c14f87d52976379c1978caa8fa707c40f9818b1bf21ea4644829f063f48d46f3427583e207cc0c58e0107de196c1fc83e71b5e143c9ab87e904ea1f4c3d788371bf20af43f6809b063d20de1f7865b1b5e4d5c3f4827503e207cc0c58e010a1e1f4c3d787a90cc20fd441b8d050f3e1e8c4cbc71d25ed20de36883ef0cb636bc9ab87e904ea07c40f9818b1c02143c3e987af03ea1ea45a3836306d234540f38349106e530c680483783e20fbc32d8daf26ae1fa413a81f30316380428787d30f5e1ea460f8dfb0dda1c146768df501421e2418fc31f1bfd1f4e1b1836903e207cc0c58dfb0cc20fd40f381f5132e37fc3cf88370f561f4c42b8a811692341c3c4859f069237d456986d10e0a340c1688d1895a70a5c3588d1503ce0fe41f38df9057a0b0404d861f09ba4e4241bc1f103e6062c6ff8d150cc2194c1fa81f703ce0fbc1fc83e703ea34245a68bcf184a343c2f686150f12167c6fa8ad30e4637c457782bd00be) (ReplayFast.packedGroup 6 0x2ae41b285f1177607c406385f517c618dc5d2838710260ec45b183ad03ea2c140fb8aa903ce52ec5cc94d511a20d2441883df1072228406f81cf0036007c0898bb1178210a463e44ad83e600e455c83650be22eec0f880c70bea2f8c31b8ba5070e204c1d88b63075a07d458281f71552079c05094bb173253544688349106220e448780df0036007c5d88c7d083a12c2203c1f300722e941b680c686cb07cc01c8ba515720e1c40983b103e22d8c1d681f5160a07dc55480c703ce101c3d48083032e2ee4050861f29762bac5cc94d511a1065e3d2865307ce07c40f980c7157200e45d287a90106202440586d10cc20fd40cb948506ca1e8c3b492f6880f07cc01c8ba5070e204c1d881f116c60eb40fa8b05018e19841fa81e70fba26844d589ad135e31cc19e834906822e644688b9129aa020c31087f710761d642cc94c90f3d0ec60f98039174a07c45b183ad03ea2c140fb8aa9018e19840f386470c7e138c27484dd17c62b845dc86bd0d722ae41c881970fba26b46398345067a0d245ba8b9911a21a749fe4197818e194c0f881f307ce1e943d480cf81061ba44054039818e00e40cb83b106ce033a1edc22105710ec60fb81f1018e00e40ad8ab703e6205c4098ae1183e1ae435d8c13012a01a4688419783ee07c4063803902b62adc32981f307ce0b2416382d117be2fac57086bb032e1bac142c80b101a070638c87cc832f07dc0f880c70072056c55b82d115c207cc1648bdf0d7a304c03486bb29822ae435b94bf07ea0fbc3e58857068636044d582910762373c3378bf30e2e0c4a067c1f1018e00e40ad8385297e079c0f983ef0cb6033c31c863d0b2616642cf859d1832305c4688c0d0ede39f40418c7315fe1e94a5c873f0fd1033e0f880c70072056ca5f81f3019e0cf41a4834117ee23445f994d50106037455c94c10f9652e41a189ab134226bc0cb861918321dcc564870115c1065e0fb81f1018e00e40ad8ab703ce20ec27487f715c21d6456440dd8cc20fbc32d83fd0e8252043f440cf83ee07c4063803902b62adc1c294bf0cc2079c0f98665106231cc98f83df12064ddc4d6939f265a30340cb87db019e037447094c10bee06642f98be30292305c35c801b080a2b84236868502f90376063803902b607c45ec8c0d03ee2adc1c2866507f218dc06e86ff15c21a7c38781c115721f7442b86e90dd621a460a41c183ee07c4063803902b62adc0f986bb0d722f7c60980670911037631b809b03e2031c01c815b03ee2adc32981f30cca0f9c36884ad182a13542148c190c32020c405880d0e321f343e98c1300d2121a067c1e700720e1498f819718e626b44189377107207dc0f880c702b62adc32981f307ce033c06e863700ce01a45ef8be30d8a1af455c8ae10fba2bc43d288570da2202a0cbc1f703e2031c01c815b156e0e140f984e309d22f8c57086b90d7a2ae45ef806725bd00e69ab8038819f20c44708839033a037201cc1f516620f6c468859f102a0a140cb81f715ae07c460180c703ce07cc1f7865b019e331401c82d109d2070466483bb037a06e41db83b30fd2020c2c48c77106e1edc00d801d003e30dc65d869928a9033e0f88c03018e194c0f9866507f20f9c06783bb076e020c63b86eb0e1e07f6405880d03371c6497b40cf83ea2cc41ed88d10b3e205414280cf032e07dc56b81e703e619941fc84070d0a1c3c0fe8c73033626b463380671af6025435c8ab90bf21f7a0fec1f516620f6c468859f102a033c0cb81f715ae07c460180c703ce07cc16482c718ce31dc0fe86bd0dd62ae465e80830bf21f7c27186211919101e40a894f0f2633244c986bb18e60b2463343db850a033c0cb81f715ae07d459880c70cc20fd40f3949507b6346c3d1868502fa331447c869b186e011c00e8d4687b7031ca4a8285019e065c0fb8ad703ea2cc40f88c0303ce07cc33c947b1692020c40883db198a0b440e08c730c7a16644d68cc30fbe1cfc66443db83e207cc063867928f62d245698082850b033c0cb81f715ae07d459881f11806031c0f381f307b60cf41a48341106e234464b94d50106188414287410e8a2ae466185f90b3204043ef84071356019c034883b18ce2f8c27486bd19890a160fa8b310692234419e88370cc24cba067c1f51662198439280cf067a0d2441b932f11a1033e1f7865b0e4a0a1466487e903ea2cc433080cf0202330c2a58545034319ec0a2c71f0cdd033e0fb8ad70342319c164819703ea2cc406381e7028a191431e859f019e23441d8949507bd05161f7865b0e4a0a1466487e903ee2b5c0d08c6700ce0b240fa8b31018e19840f881f30cca219465d81450c7e17dc2f993b117c6330c00d801d080a30dc23685410e3e1a620a2c1f715ae07d459881a118ce219465d806705921c940cb81f11806031c33081e7019e33a444983b1003a220461b814511c606e4468881507bd0a1639d88d10e4e330c3948c9703ea2cc41a4889503ee2b5c0d08c6700ce0b243928197018e19841fa83ef0cb60c4c2a581f9080a0a1465d932d11951cee39281f715ae068463382c90e763314409819703ea2cc4063866107ea079c3d1949511f21a6c61b8cbb068a4cb41ef48958e4a07dc56b81a118ce0b2439d8cc500ce07d4598866107ea07cc65e8095112a23443d188f90d362c5c61b489583ee))))) (q (q (q (ReplayFast.packedGroup 6 0xe601a80c70cc20fd40fb81f302c6040c06987a30072052457e8a9f028607ec27484e7174e1a6c5ce41fb83ee07cc54f8b71003a0b340fd80de828707dc0f98a9f16e20074166834503e22d5c1fa86610f461a140f383ef013606dc05081bd174208ec5d38817173605f44b6896f273e32dc0a1823d03f20c0c1898b8c8477194c0fb866503ea1a6c382804709aa349c2be842e83f707dc0f98a9f16e2007416683f50cc21e8c342886311e623d44b68703174e1a6c5ce81978b3a11120a4c3f50cc200d408187a30d0a034c3ac80c703ee07c40f983ef03ea059c54d8af7032e2d3c1a282cd003a07ec5b2869b0e0a011c5ac8d451a8e16742738361117608f411d81f906ca037c431888102920c141898b5486cb08540f881f307f20f9c04d82a7057e2d4a1b0c1f303ee07c454d84e703ea2bdc2ce86530cca23cc46a80df0886026c20e84ab09aa2d720fdc1f103ea07cc063803502ce2bdc0fb8a9b003a0b341a289ef02d2079c40b84e91736258c4b6896f135e23cc65b80e1047a4acc938886f109a07eca6680830f5e26d20fdd39f068a20ec0a485e90bce49fc0fd80748073031c01a816307ea198408187a30d0a00e4471836503ee07cc57e8a9f174e0d845ce436587ea198401a81030f461a1406381f703e207cc0fa816715362bdc5b28b5906c313a45cd859d003e25b446a8444832f00d406381f103e6184c30780830ede2d820b1c1f103e638a40b38b6681a700d433083f502061e7a01cc0350cc20fd40f980391752040c47c4039806a031c33083f503e207cc0b38b67168e23e201ac0c70cc20fd40fb81f300722e94554803505920b341688b7d16ea2b8435b80d311a223e434e80dd87521e82069c039006a031c0f98ba503ee2aa41688ae101a62d3455c82c916fa1af45da85f509c61adc1ec83dd03e22d8c0fa8b0503ce167c06e8147022206ec5cc883b135624cc2568b9081bb00e401a8b4d157207cc0fb8aa905922df40638ba505a22b8435e8bb50bea138c1eb83dd03e22d8c0f3887f1102325449a87dd0c3e065c5dc40d5836e06fc9c6814681a707cc0fb8aa9059a2dd41638b8b05922df40fa8b0507ea19941fc801b003e03540698bb10d3e098c130870f05220acc6a7403583e207cc01c8b6303ea2c140fb8aa9174a031c1fa83ef07f200d41b0809b036e027c0508b8b17720ff40b183d507060e045be8b9101ba23442cf8365028e006c00e801f16ea2ec4102826306261c5c34c436583e600e401a8361013607c45b181f71552027c5c580a117720ff45d2816307022e4406e88d1018e0e0c5be86bb15c2020c1ef81bf07620eb443e8883135e4ddc31e87030d122cca0b1c1f103e6031c01c803506c2026c5b181f71552027c5c580a117720ff4041881107be06fc0db8ba5075a07d4582866107ea079c0b1840711a20d9446b8dd5135e22043fb81470eb216643cf873f1775101e2cf8349119d0ff61fc83e70dde0af20b1c3df03e600e40f88b6303ee2aa41b0809f1716031c0df809b006a2e940b183ad03ea2c1450083f503ce0fe400d801d003e2dd45d8882d07fa234440a834911ae37544d79313080e18f431c80828c7b07cc1fc83e70fee1fe43ae86d11732088415f43df83e600e40f88b63018e00d45d2816314020fbc32d83de86c300d40f98039174a031c0f88b6302c628041f7865b06c20f7e3d287e90cf22d2404187ad24d10d860f98039174a031c1b081f503e600e4582803503ee2aa41ef801d16ea007c5d883fd11a20d2440a8ba5018e07c45b18163140220b400d83ad07ea079c1fc88d71baa26bc98984070f5618e63db86990b13335c131440783ea07cc01c8b0516ea2ec41fe88d10692167c4aa8ba503e22d8c1d68a01018e0fbc32d87e90e4a19e45a48793010618843fc8c6d0d250ff60fa81f300722c1433088e328f61d0439f8b91166a2eea1efc035076207cc01c8ba503e22d8c1d681f7155219841fa81e701be23cc203858911a21e7c1b283fd28f62e4468e838107bd16260f981f700722aa41d880df11e600d45d281f116c60eb40fa8b0503ce20541a4858907be04441c1838117322df45c886c1095b0bac337440783e607dc01c8aa90762037c42f89af11e62e940f88b63075a07d458280c70eb2101c46885890222044c0dd8b9917821fdc3bd8082880f00d40f98039174a07c45b183ad03ce0d9420383df07060e045be8b910d8203743b4866e880f07cc01c8ba5018e07c440b88111a3a2b8404187b706d71acc337436583ea07cc01c8b05067a0d045cc8b9129aa037201ac3b103e600e45d280c703e22d8c1d681f715522ae41b286370bea17c45f18bbb080e12b404187cb006a18e406f885f06d626bc40e463983ea07cc58281f71552007c5d885f9880a39721b5c40703e600e45d28ab9070e204c0f88b63075a07d4582866107ea079c43088f3192a0f7c3ec83490e4a1e7c4684035895a1f2c0f881f3018e0d942038039157217c45dd85f517c62d8c0fb8aa90cc2194c332865b013606dc0508de3177200d426a85910926150a01ac03903e607c45b181f7155202845dc809f1716031c2568083080e0ec45d286d10dda0dac01a8ae0895b07cc0f880c715720d942fa8be300722d8c0fb8aa90ca60f9c2568bb90bf2027c5c586ef2782202c38c87ee8bf300e40f984ad1772) (q (ReplayFast.packedGroup 6 0x7dc54f872500722bf41a4859f102a079c06980d5174e03741eb82c916f21af435d8b9f172a2f1a06ec1f303ce2bf40fb8a9f03e22d5c30a80d5174e0eec0cb84e302062b3c5cf40d585a213a40cb40d383e6031c067947b006a17a42de8b9f09263972067c1f703e600d406380d302ba2a7c57e83ef0cb603542f585e90bce16ec5e38ba30fd2033c00e80dd16e1033e063803501aa034c0ae81f30bd22e7c2f38ba303ee2a7c0678ba709d20b444fb816500722bf41a4859f03e206e404d81b7013e02840a38b811742220c1fe937701061bfc369926881bb07cc5cf81f7153e007c06e8b9d0d32101438f8e3c837307dc0f98a9f09d20b44330865b01be23cc4b68b9b0d0e152c2028b9c81bb07dc0f98a9f0cc2199400d801f25ea2e7206ac1f703e600d406380d302ba2a7c0678ba709d20b444fb861502ca00e457e83490b3e20540f381c112e625c446e864916e21a149d2883d01ba03540b18b810daa49a206ac0d501bd058e01a80c700722bf41a483f507f2006c1309455042a20dc088831c81bb00e4063803515fa167c0fb81f301a6057454f80cf174e13a440a861503ce192441e89710d0a0d240e08b7105a206f41db83b301be2e0441b801b28a9033e0fb81f3006a031c069815d153e185401c8afd0692167c40a865303e2079c1f381fb019e2dc406e89371076240c4d581fd16f20b240dc8b9f0d72058c5e383910f4a1e9c4708083076e202c3758b8083fb07ec0f983f507de1aec5e3893326ba2e320dcc1f703e62a7c035848882c707ec0f986bd0d720e443ee8bc681bb00d406380d302ba07cc0678b7103ee2a7c01c8afd069220540f884e309ba139c5cf8ba1173a1af434f8b7901ba0b2404183bb02c6040a067c0c7006a05740fd81f703e62a7c30a803915fa0d242cf88150ca607c40f383e70382138c26e8b9f17421ae45e381b90f4a1e9c06741b982ba07cc0fb8a9f03ce2bf430a81fb0382138c5cf86b9178e1af41c8801d059a040c3ee81b9134e22040a341fb83e617ac2f48bc70d722e7a0e0c01d059a065e06a8649107a037a081c1f703e62a7c0f3863f09c62e7c35e86b907222f1c63989ad0fb9034e01c80c7006a2bf41a4866103ee07c40f9865b155e2d5c0698bd5003a040c041819702c6138c2748bfb180a1af435c8bdf0f960e3c0338d81068e12842a58bfe820707c40698bd503ee2abc01c8035018e194c1f3810309c613a45e28bfb180a203440586b90381040e57e81f103ee2abc00e82cd03e62d5c2f683490b3e20540f383ef0cb6381c4d6896f0c921704308834317fa2f1c3f487b70206301497b80dc82071a245cd40d383e207dc55780c703e619941fc80d3298a0b241638bdf17d21af45fd84e3032e040c375870e81a700d40f881f316ae17b40fb8aaf0072031c57e83490b3e20540f380d30106184c0a48bf90286058c0cb84e309d213745fd8c0517fa1af435c93d717be2f1c5f4838f0fba0ee49c24197818e00d40f881f30106058c3098b570bda00e457e859f102a079c1f7865b107626ac1a18bc70f561fa20b1c3ef0cb61e943f494b6828707c40fb8aaf03ce1a1434f81428293007c27380e19c0e1922069c03503e207cc5ab85ed03ee2abc01c80c715fa0d242cf881503ce034c07086850206050e4b88c048207194c1f3870503f903860f881f316ae07dc557866103ce19941fc80e1180a1c3c06e86d1178a1bac5fe88dd0c922fa4484883d26b2381c05184b729a2006c20e846b17f1038632983f503ce0fe41f384e912e619243688e07101a202c00d87190b11034e0f880c7006a2bf401c865307ea0fe41f3863b0c22183c5fe8c0101a6037460280e1101a202c3ba877b0f9a335c3e9825b26d20ff411440e183e207cc5ab81f7155e0d242cf86610cca1b442638af112da25bc9968e0729962fe206ec66507f21ba438740d383e2183c600863b0ca60f9c34280d30e063014382880d0eea4bda069c68503e218445fe85c103e62d5c2f68afd0692167c32983ef0cb60f9c4b28967192a4c4c1a18791178e1d643f487d3278209d44064039806a031c33083f503ee07c40f381f303ea00e40ae85ed02c22abc5848c0701c2037447187a311f22fe434280d3180a53142ce8817173625b4996883b067a184c3fa883681bb038401a80c7007205740f88161180e17b40f9866507f21c9433c947b169214bc0418bc70c2652dc1c987df134226bc06e83d3298a1fe434e86d10e1d03763928039018e00d40b0815d03e2301c2978bc7072617b43ef89a926ee26844d781f30cf251ec5a48083296e184c07081f7155e19841fa80dd07a21fdc3ac87a10d0a1a740698703180903763928039018e00d40b0815d03e2301c2978bc7072617b43ef89ab01c219e40f881f5161207dc557866107ea4cb45fc86a101b9038601a80c7007205740f88161180e07d458481f7155e17b40f98bd5003a0384392867928f62d242978083178e52dc1c987df134e22044338bff0e8a2fbc07f8dc481c3031c01a803902c207d40f8815d161207dc557801d059a301c33083f503e61e7c3d180d302060384033806917be2fec36292f7178e1da43b6876b0e32215c44d81391bc5040e0f881f7155e0fd433087a301a61a140fa8b09003a0b3443188f311ea25b43818c050d36065c5fc40d389d2139c602869b17f1) (ReplayFast.packedGroup 6 0xa7c32f47a981fa0bea3c9c6af0d62414a3c8c36d24711dee1af81c08ee7154c297476f88a215a4217476d8bf6180c23e476b8d5e406a3a2c2310e891d862d5879a8e8b0c6c10e88b518751d062db8ad88e7b189c378473b827a00aa39cc5650a391c062db92aa8dff109c36ec4a31b4611fa36ac00d24cd1b4e02d82f508f616dc25194728d8317749e292e308fd1a862fd86668c9316dc12f454988aa10ba2a3c5490caa151a323d2cb0401191614b86f88c7b1264333463b898e18e6216843108f618de3a5847e8c2b01547fa4611894623da2fcc64d0bc517ae2ee8ad88bd31554a4493e68b3b043499f819304fa025a2ccc29f247d16260f787d68a6307b4575452f8806354225bc6ad0ec105f60f7817c84d7015413544ad877a519a244c053117906a6341873882e71ac40b9405980b206a2243c05b296511160f7945688871c8ca3c4407a7d250ca202c68126950ff6341942087bf111c9fd43dd8e324f221ecd41f08f50586275816087af100400143d5869a516a1e9c4931ad10f4602d89b286830d0498343b98cea39da1d8c67f257d0ebe2008c48871b19ec0b4425f8e460e3212ec25f07e60972177c00705dd0eb602f8ade872303dc923438780b64dea1c1c0f518890e0638c92e686cf1c649e543658e2e4e3a1b0c35b11f1037607a80dc818f19f40634039878600e21a3c5ab29250d1602f8b0a868719f4a35433d879e514a18fc35d16dd0c0e2d2932a859b13f493e42858cf639c213ac0fd27b908f61ae924a84770f0ca1441fd8e4637da0fdc683276d07063919314837b4e5434a41b9a6ca065e2a98d3e82d3124c2a841658e0a1a920b1c3950625058632b865d09da105c20a867f0a89052607a82fa828714a468f41038ab21092070c3370451037638e833105f5036638b875281a717fc3f440cf85a60ada063c0130522083a041c2d5078a088415b40398f8a189c40540358ca607c40f983e7018e00d4067816102ce034c041810301b218dc31d861116ba00e45b483870fba26a49bb828503e607dc0f88a9b0da21ba45788b64807307c40f980c701a6020c01a80cf02ce058408180d90c7618dc01c81f515ee0d240fb8a9b102a079c06e87b70fa619bc5ad86c117be01ac243890706ce038206ec3ef0cb60372081c3ef0cb61e94a6380dd863e1fa206cc0c7019e0d9c0f881f3018e034c0418039006a033c0b081f502ce2bdc2cf81f71536205432983e701ba25bc0818bdf07060b2406c863f0bd617a45b48b5b0d722d9437f86d10fa6202a06cc9ad03e2079c0f986490fba03645b4410383e607dc0f88a9b03ce040c32484e309d22d6c35e8b64820707c40f9810281bb00e40638035019e05840f881f503e6059c57b834903ee2a6c40a81e701c22f7c06e81038bd617a45b486c516b5037606381f303e200d4067816703ce00e440a816103ee2a6c0fa8af7069203845ef80d30106167c32983e701ba2da435d86c116ca25cc3688d17101503861c182c918e5037601c80c7006a033c0b081f103ea07cc0b38af70692167c0fb8a9b102a079c1c387dd18e626ac16882c910762d945ef84e30d7a2d6a069c039018e00d4067816103e207d40f9816715ee0d242cf81f7153620540f387af0c260ebc0698b690bd60e1c3ee89ab135a20ec63984e309d20b245ad8b650d7a2f7a069c0cf075e00d430987af0072031c0b081f103ea07cc0b38af7069207dc54d88150cc2079c33280d30bd2179c5ad8b5f0d721b145b28bdf05a20e0c0be8c730d0a1a1c4db8b590ff21fdc20286d70eb6118c5ae842916c1034e0638035019e05840b380d9075e184c3d7803903e207d40f98af70b3e05a440a81e701a62d6446e89af125a1fe43fb87590eb62d8406e84ff0b8903760f881f313de1984329857f08522d7436e926881b307cc0fb81f11536138c2748b5b0d722d92069c0cf075e00d430987af0fd600e4063816103e207d40f9816715ee0d242cf81f715362054330865303ce0fbc00f84e711ba19244d793590fee051c3ac875b021e2d842c187230f9e5372067c039102a00d406381f703e2079c0f98afd0b3e0d2406787250cf251ec069815d0bda2abc5a480830c26036400f84e70292037441d83d7059226ac3ef8bdf0d762f1a06cc03503e207cc06380cf0cf251ec069815d1692020c30981f7155e17b401c8afd0b3e20540f387d7006a031c069815d03e207cc067867928f62d24041861303ee2abc0af85ed0e4a00e457e83490b3e20545fd80d901ba1af45ef838f00ce33a407f8bef068e19bc39e8bfe81bb07c40fb8aaf03ce3014a6284e901c103660f88bfb17f2283c0fb8aaf0b3e20543308665003600745ea882d028603742368989080a247c5ff81010a61034e067947b018e00d457e81f703e62a7c069801f173a03642f485e70b7a2e7c2fc8ba281b300d406381f103e62d5c0fb8a9f15fa034c0b289f7105a007c00e80cf0cf251ec5a480830776185439280390692167c40a81e701b203744c88993107631cc27184e9173e2e9c35e86b9072103764aa83490b3e20540f387930d2631b44b940d983e607dc54f80c7006a2bf4069801f173a00745b881f116ae033c33c947b1692020c1dd86150072167c40a81e705a20b1c06c8ba71702237434f93a502c5034e0f881f3018e033c33c947b1692020c01a8b570c2a))) (q (ReplayFast.packedGroup 6 0x3e48394c5390ee047a624d27b13022b6a4c9c9930a11311e152848887ef4fa41fb47538e221d4a622c04d00a23caa3a9c7950ea530e609f8301021530de2ab8b7e984b0a7c9b7423d84ae115411e80449843089c1748210847b08f435443f7a81e0fdc1218659044e084416983c506960ffa60fc945063648ec6304c1d8992517a60dd35f048a0844a1c820e98330d2c0184be98f021df45f48430982b015414f930b0a1d304e3e38c0d87862032605c3051aa92ffe1188bfe981303d407c90b6980f0f34377940a980b128c3724c0381fa03e47fa4c01853a209a491c13f0215226644c892297ff49546a14bfd8862521c33684c5295d2fee2f08ad897f30a7432f48b1916236f25fbc5e108f9167624d859c85831ab416045898bee1622499c0090c6d217647c85d90ba224ca19ec85d12c1062e19e818a97eb22340b848f988fe23e423e4bf3878a0ada31bc3450c6d2fbe2ab852e97d71e045f4c3c9281518dea2384c9085a18dc2184b6981fa2da25f1c0f520b92f7e21e813f046e00aa5ecc0fd21252f569fb81e096df03f45b74bb18cf62ec25e7c67b1e712f1e2948506978b0d443d14bc3878207820eec66d03b92eee118933c935f03d44d744b591ba242425a4bb9920624da5dac679235d2ec633c913e975b19ec3389094975706d408d41dd8ff2077419e87ce9753015455d4ba18802495c4b94b7d8cfa2df2578c67d0cf6446a300c67915e1023607e8601011a19f44d54b6f81ea433257ec1b716dd0236300808d08022bf45d08ba5060a03f433d9092974319ec5d04afd81fa180457e4ba78cf63e3a5d2c04f0502498257ec67915f92e8e31981e0974303f47c74b9f89464d124d9c67b13652e6607c80fd1ebd180633d8601173203d433e90c89733180404680f501f219ec7a3905d21722e645cec67921d52e66182852925212cd611894a08c0319e4046867d0cf618047b680f91732446a300cb35115603e43008b9920d62e5489f460188023e5479c86011eb52e6e0258fec973315542008009009a2c225cbc28110512e56140933e97230c149484b8d809a0c144c74b8b809e2aea5c0c973255250fa5bec67b1ed92bae33e8aea96f319ec7a34b75a20e133c7f14b718a5250fa599c04d1059023633d808c935b2154057408d81fa19f44d6840101ea439407c913900aa208c42a841d0da606dc24d88f7011a128c5994a598012296423f420b84c2082a5b7c559023d2da607a90e496cf06dc2444b658bc211fa5acc2a5104d2d5e623820096ab01449344b5380a649a25a6d2e901652c2e2008d32935b03d44d649b38cf219c48f449ad8cf619f44d649af81f242e24d6c41d0da626b458590c90cf2126c4d989ae9693128c3804b4784520d341124b358aaa0024968891b0dba2642599c0cb015d2cc61218ce4962f128c4c84b0b8aaa014c20080091613000c582c8ef123a1bfa0bdc55502f625ca57fc22504520d341314afd8cf64782578c67b22fd2bbe118864295d719ec338917a95c319ec8be4adf8a46347a56bc43d1d392b4e19b822682f74aa4284408d800e00240bd809301220e8c046496d860a14a44b6417b800e002417a817b01212b3e22e9476959301547f84ab999ce190a4b6c10b24ba190a369c6d312d92ade45686428bd310042f44aa9997e264254fc52929491b4e54f86d301fa19ec8e84a9f953e23da52cc00914b12a7e36984cf080203e407e867b2272224c8ef46d38cf21b4a52cc0e3135218a406149a9801226a2500c32f0f0126de02a8ec6936b10f411c94069323155421346d393221b4c24d89b50cf6475a4dac9b30cf642424d9c52905ea16dc283891310d649e42cec00700120c142ce46d3932203d436989ad8cf623dc25189ad20b91b4e47b84cf01ea1b4c33d89af91ee128c87589ad95b21c062aa87008da703d40038009060a14a4369849505ea16dc283891310d649e42ce46d38a52126c56c86d30b6e43a43578142904b1554412943e9323264407e89ab8cf645e24c8c679132126a607192750186269e1e581e09323264433d91769327246c9fc499181ea264433d90c893232644a54849b0da526462aa881f092a128c38082f48da7155436949898a5214ba4b9c555084925b633c80f901ea03f44b649718936025a4b6c67b204640ac7e38ff1204a3f7420086018a5217a2046d333011a180417a49678b42150a047c08f0126182c999496587fe4c8c3308580929f0d2c18949358aea10ba499c05b091e199c25d847a920f11fc23d86230bfa178a47cc4c5091d01160038455008923ce1ab87a291a3064c0b748cf872a07f2465c5a10a9522f637d86aa917711ec31285e291430cbc111489b8d62082244acc75012d130626087070de21ee43664893a912220e35788b88c7b0f343bf448f891e18f243fc4c5289521f61de885690cf19b4433486987324cca432c7c110c9219e2b0944d0a3921961cd87e890c711fca3f93cc90c30c94a04822690bf1c1c3784857877e08a241dc2b104520f2437c48398c9619342a548378cae19742a548318ffa1f1a40ec66d0de21acc3e347f98c52077a0a8c34f02a11fbe28e87ef0a411fde1e581e48feb0b5c07747ef8bf6152a3efc56108a210ba3edc3cd10150a4e149828b07fd1f5e07e87d68fb3252c39847d7865e0bea3e9c24d00891eb619681488f57) (q (ReplayFast.packedGroup 6 0x36f2a66ce2328e751cc96754cb862a04caa64c67b0d9d531e0fb81f309360242a62d293111649c2a61c1f703e61402a60c433158150de02f943701852b062008ac0a97f124c0e354bb881e147aa5cc1f703e207d40078133026a00fc18a854d04ae2a82a5bc22f24c9358e1fa81f707f207d46b15481894632225c9c06103112d762db89e5102d2c9628389e510552b0e0308186957f2e4c0808b24954707c40fa9480953b07dc0f88aa315862a740368aad01562afa54ec1f703e207cc54e80ab15352b0e0f881f300d602840348b5095472a8c0348b5c954707dc0f98ac300da2a8aa59c05d031152be15282c0a95b15542ac8e6ca8f751ec71a54958e3619baa49c03505da335aa40c331026551ee721843d1a6d2a861fa81f707f207d4115826115420222a3cc11312b151ce91e8dbc9aeb16dc40b4b8787de196c3e08d750fd12d760f881f3170e027c5ae546b88663222a33d23b1bc1516e38f8cd69c071abc7015457853a0fc258acdb51a6e382433083f503e60fbc32d83f903ea19e43388e4d0a960c4c1318e43060a08e458a54538956109a418c7191061381611c82371c09512e0118a94a873194c32d8cd725e21c8c2f154378182133c15c543383ee07d40204059806a198432981f107de19941f3837d01f20162a14c5b706be00d2a10c71d05f5507e16d8260a8230f0c1be53538e2e4d4aa07c6030a8950261208226a70b18ac2c140478d06005c1279385008d495e39180fd0782495a9fec86b1245233e19788cf0fad4fee313825ea7e3097c98a85a10c56161a9f4c32f27b94f9e02f80c8a6531e8499485ab0a394f7611382d504514f3612382a904494f2e49c868e906b203441a862d04bd4f262d385ad0a394f062d68150a76f1c743bf92df11e7169447953b188c611ac00881c2a467168c91953ab85c203c29d2c3e30d361e84a4287a2a74319dca69539f8b4218143335395878a0efc1f183e106261c5c17f5391878e04dc0ef538f87421fa29c6c13703c124be1b893c28b93237c49785c8a47f4be440650b587460a524d0c2dd05291f7649689a10fb921b6341820e810b021491f44fd89fa42d208cc11910d9101638b831108094e1616e820e823321d408c537b873e06ca29cc5391cf94dde1db81cca6df013c411535d880620b29a5c70927b54d1629493f124fd4cf61588332a6771c5c17e532f81fa1c8c69d92b3062a21bc61c82faa65b17ec313866699630144658532ba95a1352991c017286d4c7e0038212a62b1c8c07e851e9bfb1db46fe53138cfa1b22985c3110d020832983c0fd260d4c261988784a60f15dc97ac3310275218607a8860a5cf43448cf855923114b7e38e832f0f092ba607a8ae8a597233446d45f98bf617e42a252bfa35246bc2949086a553128c94f5291a642178a93ec32306aa04ca93ac5850b0649762d1842ca4af0f1c17f4ba381822e8c06247a98e461ea2925c4fd0e1d491e38e82fea48b18340d852438e3a1c84403523f8c1606c291ac00d02a947a61f69332a16b0b940764405880a0bf273ec7150a3d33fe1e282d907fd13462688cfe9cef055409946a38ce21a8a714c6710e0a385e36586c71c0f0e946ffc6050fd137f62d08862884710f42114dfb8bf6168431186669beb37d420c4df9a8fe4cec23f4df78e9612440d7847e9beb106c3a5851e9be3106420b85a12821379624a84169bab0a7415291c09b9f170c5fa46738ce64d526e5cfc900963cea6e2c08b283534660098d18992f018464b4bfd97fa500a47cc05b11f12466200882c902f100c48c417d902e05f2644c401084501fe358807e97ef1ac464447d78e361f5a0b2c67102c901ee008807a87631c541d84b6580c22fda0f7c06116c903560f780d491cf0a7c35788e69b5f208c91d8dbc9b171abc6fe4d818e32335a6bdc48108ed35b6437810897ab017c15984cf17aa03226b4c2311895354e26384308d5311543544d51894611da60dc6771835353612682269a9719dc3374d47801e08426a2c4c9086118de02f86369a871f8436746a38e0a1a8a44ac00700122252451c6af0502228a69fc13d02713346928923b185a334410d4d338fa234ca3e1c7c30cdd34ce13e86ce9a570c0493f4d1f853e086c34586e49a3b1d942198d1b8f0e1aa20f6c1eb03da042268cc211042609041434d17886625ca68ac5530a0934462678e609a1f2b645a488f697af154c5eb4d0d8456088a684c55718d901fe02a807e9a0f1ac4357920c9a0b1ac487d4d038bfe178a3d8c7ed0f6134060db9308912b2b6424d8291112a0d0a67cc2e101dd33b6316880499d71abc358911099d30a943f6817299ab1c143534cd38a4649fa668c22b2755333624d86ce99932b6424d87c10d9d331e1e7880c983f1abc60f47518fce1d42624c6ad1891331613e86ca98271f84609947a99874f4c0ef84c5086133063de86ce997b49549444cbb809e3cc2655ccab118d08f60db8cea824b04fc08e4045847a152412b8125008932de35886af243932ce2ff86c6996306dc0b84cab9236513a653c2a504f5325e25d84c50cce125c64ac5d308f930563578c1499271abc35890b4991b03d48814c8b901a1f1a644c0551ad931e6316880a98ef03e48974c75916e16dc9d04c6d80a206dc62992b297eb01440db8bf525652fae5f5877c98cf03e407a90c298af) (ReplayFast.packedGroup 6 0x3ec2ef838281ab05d407f8d8701aa375c1f783e70382110c1be82198bba124c9b441cf82ea10041a28dd281ff05d406a8dd71b5607dc0f981f50136073c07f83051b9207043d493230d06005c10994c306be0c54115827d1aae110c6e38195043210044dd8dd3019a01ec6934219832a05d441692a7017a22dc425806f019a027c9f682191b9903fe04d81cf01fe148c0ba8dab03e6530c6ab84431b8e49fc0ca886f13ea4aca221c17501aa375c2ef83bb80c2522a0cccb950502229a07fc17501aa375c6d5819901fd073e0ba8d8703ee07cc0258aa283331c940f981c10f5209d498a83030332073c39581050e5a2f320e7c1f303ea2c9c3938abe83330fbc32d87c10fd103fe0ba8dab01fe07d459181f117e229344b2819901aa375c392872303821ea413a931527fe0c0c4f28ca5194218841dd83490b3e073c44f8881028e007495392790c863724341866e81ff05d406a8dd71b561c940f9865b03ea0c146e481c10f5209d498a830308862b1407f8b410e522d0a562cbbd0e522efa221c7c1088525960ba80d51bae36ac0fb81f103e614046ab8965032a371c07d8a958bbe2e4a4b2c17503ea07dc6d58199019a349c03d8dd3009603546eb81f103e62d7c05089590a9a09d206ac1751b561c9433081f703e207cc32d81f5080613fc294854501aa06644b28d2700f6374c2808d570096000c95388ef123a49e428385b7152a2d7c5c780a1060a30b46e48ab18866036a54ac17503e607dc2808d5703ea349c03d8dd3032a019c6e3933f00c2372423f80db094651aa4b2c17503ee07cc0668aa2833307dc0f981f515a22a9407f8a9481ab196c392866109fe15140ba8dab0a52100c0f881f31b0e03540cc8dc701f201740c485b7164906660ba840303ee07cc28083451aae0664026867500062474a2792f11bc506661fc83e707ea05d41f78dd91a4e19840f9866503ea374c235843d175e326407f8b3681ab05d46c3865b0e4a198427f85451b5614a41fa81f707de0fe41f381f500f602640088965008210cc5578dc700be2c8411581751ba60fd439286610f46006c68981f703e22ce406084a3052e4f5c06a830527da2cbc6e640d583ee07c40f981f5171e2fc45688b23193a328464f81990c36164c1a480d4955f03e49a04aa38a02355a550c7190f012a460ba8de91b2a2fd46e848eb89462562419c5551609203645792790c851a6602885c3102d16462008463a4aa086a207c1f703e60034048438383e207cca594259881e3814713417581ea0e0c12c803503e207d409982e705e605d4002806108c616441f7803507ce0df4978867b162916461fa83f91a960984a2c446384b200d40ba880d08ee128c0f881f501ea04cc002804905e60c5409a854d15460e0c2c8835f0cc2194c1fa81f70cca0fe4a19803f086610a434c825b0afe118c98a853b106623ac71194cd1b7a19a492a48eb954230b47178e271c5623ac4c08c3a90673644a5c8d9a901b096401a817503e207d407a8133000a0bcc1c183f503ee0fe497b880d007e335c12d480d82ea11c412c803507ce0fbc030837d03e207d407a813305ce0bcc55192f703e207d409a866107ea1e8440687e115e5203624986610ca6199432d854b08da147c216857e82eb096401a81f103ea03d409982f305ce04d455183e70706198432981f307de0624005837d08fa11fc40684c70afe05d498a440f845e08dc7084175881e19841fa86650cb6152c92987a12466358ca3d817500c600643f09382901b096401a83e707de07c40f980f503120df423e81f502660bcc5518653101a1f1c35f866e8b2307dc0f883f907ce017c06080c3099e0e0c15c425983ee07c41fc83e7070650dc1c1825909fe16442ee80f50e46177c1f383ef06fa0bfc18a883313ca16dc5488ab11b520db420081f703e6360ca628d4f0a023652548c25901ea2a441c184ff0b22177439185df07ce0fbc1be82ff062a20cc4f284011b5d2a465488259070613fc2c885dd01ea1c8c2ef83e707de0df417f8315106627946c88de71c620db42008aaf25862fda557c1f703e22b1455780ab12b12b160518958952307c407a81f5186120ce5488d9b1cce0db4419425981ea07c40fa8c3104b120ce73386b129991fc69ae88b684b30fe41f38383056e03d4330865307ea07dc0f983ef0cb607d441987f1154615fc12c807b001e00342a182951c3e2d746ce8d731b76383c14e828118ba2c6c0808b76953b2dec0348ac484b320cc330838313ca16dc0fb81f30cb62b9c28080130a862a741fc83f504b20f9c15b8c0f16ba36ec707822f16260a746ce4b1383e607d46158b1302022db2573c38315ce2e14607cb5d1a792e161fc83e707060adc0f881f501ea04cc18a83f503ee0fbc1fc83e716ba36746b9829d019a087c4e18c7b116d2b9e4f285b7153b205c712483381ea07c40fa94cb01ea2a8c07a93a7153a20ca563c8171b392a761f783f9052a19f407a8ad5287120ce07a83f907ce0e0c15b88331b22359c54e847500152a9e5538ac700da2b9a54ec0f5110a11cc005483398ea03d41fc83e707060adc2db800b08e611d44198d9d0a12245491d897b0ece1fac10f829f0df23682419c885106635c2442c1f703e207cc54e8885181e31640338b84981f027c0518c0e98eb0e0c7368e2f1b4e31d46de48339066)))) (q (q (ReplayFast.packedGroup 6 0xfd41f783f907ce205c6b9498f952a1cac1a2803503ee07cc2808b73158e033401a81f303ee14041a28b7303ea2a5454c85e1102e2a54395898f06be07cc0fa81f7151226e401a8501068a2dcc73786b124ee2a34036849315252d0640b8dba967735640124b2f902e34f2592c4a308662c8e33d8493253e001420b4b218b6e522a589c01127352c3e2ac92a912b12bb6a0185dd15cf002423f4aa3898e4a7a12cc2591a8234b41188d30952b2a5401a92a316252a5639192a100692a46249803492d3001ca5d48858a462e02361c0350d063572207c13f256621bc08343d1801e4e820b5c72325ed016638f92f6806b00d402c40bd853a2d9a01ac3d10b6e00d41af80d503ee07c40f9804900aa37a40c4872b000e38f459d804f068a030406184cf1ad638d414b8e4926321554357827d1c262c1202cc3d10b6e07c40f9840f1bd202f402c84a307a216dc23f805b00be22146b5405989460f442db803500b203540fb81f103e60fbc1f38403154638f41a2872b06fa36546f481b708fe27bc4de805b1ad6019c50486c325e102f606a81f103e602f46b5816b08062a8c71e83450e5636546f481b715d905ae00188ef07a216dc06a896902d60d1471a89591322153412f8e3c92d30f442db865b83e207cc207c061088505ae6ca80bd02d635aa1e8c65b1ad62a446ca8057081e38f439583451bd238d41e8847f04be128c02a896887a32a446ca83451546103c71e872b1bd2196c6b589e50bba0f444168e5d052e231c5fb4a91881e38f406a809b0e5637a40db8a908cb7103c71e865b15ce38d2548cb0f15220d7c54a85dd00692c3e2078e3d0e5607c41f783e71436177454a837d141d2b9e06a872b1bd20d146ca81b703e207cc5738aed964627ba573c72b1bd20d145978d948cb7196c2078e3d08021cac6f4804d01fa1774a0180350a9a0d7c548805f11d611fa32dc401081e38f43958a9515ce2a42207c05909fe035432d806100be11cc6f48d95036e103a32dc0590cb613fc0ba86610ca607dc0f88b0f068a38d42c080c301aa15540fb81f308de205c5e0806515d92c3e32d8d950096100c587816b82d637a2587c059164211bc5874b2183e207cc2214b0f8cb6012c06a88170a9a15542188e34910b05ac6ca465b817a35aa207c1f303e22d8c0fa8b0f0cc2196c6da85430202305a05ec49b00b301645b28de9164a09f44428d9500a202f46b5805b28e2103c9e28db51c1234dc71e935d11564cfc6788e4d24a6390a05ec0d500b22d946f488851b2a06dc0288b2507de0fe40318b410b6e00d41af8295164236d471e8195080602f25a0c0d500b22d946f488851b2a06dc0f88b410806286c2ee8e3c968322146ca805916ca37a4597c05102d5221602c888501a92c9602c8b651bd2035459281b71b2a221602f8345110a4da49e28e35094616dc9f08e3c964f01b45464af983ee07cc0fa8ab315f201ac544416b964605aa592c1f703e6025454d8d6a964706546da416b81aa4acc446816a964319f40a28058963b4a5414f882306be48ec58dd26f05fd2c061408c42955b19c49784a9b95362ab2559c1f303ea2c040fb81f5163a019c549416b836e05aca14816c953707dc0f881f315362d6c0338ab2953707dc0f881f300da01ac54d4b158cf2350a589c3ef07ce0df44c74abf80be510a442c05f1671016655f80d503ee07cc1f783e703ea397435888851ad6025402c805b04fa279420782791a6e231c6da813f105a278c201837d0e5638f2579c557102d2ab60fb81f103e62f845a880691559221655f80d503e20fbc1f38ae71b2a22142018e3d0e560df46f481b7141d221655f8ae71b2a013c72e86b1249e0a5c15288851c92128c2638e3501aa013c93893e3249a23bc13c83af050239545618e0895cf013c06a83451c6a017c72e86b10ca607dc0f883f907ce030c06084a3099e0a5c40582b904f6230492883af084e39542a692de95a307cc0fa8af900d22c72380d24f01aa1abc3588da91cf61c0423d847700c216dc5fa8e008e0303540f881f30946131c4138e671c0203e4395806103121c047374885809e49dc4424ac59cc61cac6f74ac38cfa357255fc35f131e1cac54a4aa3880238d254acde906da3972526c1b713eb1fb4511416d836e05b24c7c0350ca607c40f9865b0bc603e456149658aaa205a453d4ad12b1227e426806e8b3f141c6168523250103562cf817501aa1c5c6ef459f82ea03540e58dde888703e40c443838e2a07220e7c0cd138503560ba81cf1aae1c9406a838300b6531a1c1c3f507de4dd20e7c1750b3e361c0e780d506021c941fa83ef062636ac44f844301f20e0c07f85b713ca52946eb444382ea371c0268442913f05d42948dd71ba203f400b939a8b3f167c02580d50e4a05d41fa81f703e60fbc1898dab113e148c2948dd71ba21cac6438dc7090206544dd938100e1227e0ba872507ea03541f783130b3e012c180889f0e56375c2018003123a141c2db9492913f012c44f472b81fa1caa44fc1751b5607dc0f98dc7088622060ca89ba8e5b1c8c66b459f82ea0334693804b01aa0c04392866103ee196c0fa859f0a46152c2a2807b01fa374c200872b088705d42218daa8e5707c40f98a948b3f167c1fa83ef0e4a035418987298926321a2cfc1751ba103560ba80d51ba1110e4c78dc681ff) (q (ReplayFast.packedGroup 6 0xb5ca1e4bdb85c60d341fa4bd388f611dc0308b6697a31ff43794bcd86ee1f3c1e482fe978319742d2842f09a90f861f083ed05792efe226842c977b0b5c0764baf8cfe1c549754b9b879a20225c9c5370cf6106c002847c971f1b1ca4186ca970f105420980070cda147a5c2c5190a3619b495c4b7b8836315420944d1898e11dc3378497091a1ad4218842d09a22dde2d183f896e70e6c1fa4035806a4d4a5b6c2e30d3e50525b3c62903c52d8e2bd843083570f040f24153873221a40d58655246900ce019815284770cbc11d4b61a69206025afc6030b6713cc1fc435d8b660d743cf40df89d2037a2b7c71b0ade14825aecdd5202d215e42b842090db005c1128227264621b44f2c3c513c92d6e38286f096a34a7c33d948b07fe52fa5a7c53307f12d0e2008cbf26c92d0618d855902392cf627893aa967301345cd4b2fa8fe15d431d84c9098a146c3b68700965719c466a46458f6a09ec3f58644964f16bc27683f89623471c11c916e961b07440994b09a0ee08dc83f4b0784623ab2581c8f705292176313885c95f7436486f855321b52be627783f895ef1ee43784ad18a3a188c28f4ac7845e1642328c2810ca12b169c881e2956b52a48bc4ab38ba211f2555c8c7111e05ba168c6e90f8d037e16880de954f0d540a7416d832a05b2551c13502762a6e2d680d48233248c09f8118830b4c1c2bb8259030a097a54cc08d0cdd2a5e314862f04bd2a5610f92d7023d05ce1b681728c1b18341d393329527102447c842e952313ac22b841687a31c5429d8a8880ef00341e8867704ae011403b845588aa010a547c5a10afd2a26544851c9517086c95b8426880b0bfc17d887d072a0fd201ac03508092a2601a8df493cb00d460c498f806a37c247cc035273d229e01a8cfe90c700d46fe485d806a37e23e9c03510c51d2e01a932c8e5700d46fd4729806a37da380c03526551b0e01a8d188d8300d460d46a1806a325a31cc0350c71199e01a885c8ccb00d45fe4661806a23e232dc0350d81123e01a848e8c7700d431d4293806a0a4a329c0352919121e01a8486850f00d414344ad806a12b2146c0350519162601a93ae8a9f00d43a543fd806a0ff20d4c0350351140601a92e2884300d49f943df806a0f7a1ecc03507b100c601a803086f300d41bc41af806a06ba1ffc0351c8d0fe601a866687eb00d41ff43ef806a10c431294870a3a219c35043e7862a153461d43ad800a11ea179c035098a131c333860505e50d1601a84930cf6070c20980050896112422383d30c76522c33385ff05e71b1c36782df28290afe264929e824735343e9812327810966198924683ef017ca6d41f5802e21b433b81fb0d7a1a9a0f9c28905c621b20f8cb6b249a12ac15286af257a09dc37d8cc483cf017c1e941d780ba075c9d4417581ea4bd208bc1d1131603fe09a80d5869e055201ac03503e607dc28080d481af100458440d595222a5407f82f301ae1cac6cd811701aa36742aa82590b6e2b1a06bca950e56035c6b882f31ade03542aa81171aea096206bc2f3152a00d40ba86610ca607dc0f881f307de0fe4030872b04b216042db80d703ce0a5494f84a303ea0eb46088b6100d22ad20fac03503f610cc0fb81f5057e0eb41a28a96875b035436194ac868b07cc0fa8b0300d22cf215fc401022e0354089842083cf035c08b80d515360afc050947903cd0afe06a8a9b057e044c0fb81f3154d0bce20e80d70b6e096215fc1f703ea2acc5938af884b3196c54a41e7956601ac56840ff952a01745b28a930b6e2afc1f386531016035406b8a9500ba2ce425181750ca603fc33081f703e20eb42c0811707f20f9c06082b925be229a06bc0d7022f279454a81f103e6012422140d7931e035c08b8a95006a07dc0f881f3000649c448e924d03ce03e428080611ade061c58c835f1cce1ac428382790a460a043948e0c83cf263c06b8a9502ae2b1208bca9502ae100c56240d7952a01842a680d703ce045c1a2803503e607dc28080d5022607d403d854d07f20f9c15f854f1b622a5407c866507f21c3c1fa8261006a07cc0fb8501152a07c40c48187007209643418b872515096633283f90e1e0fd413081f703e207cc1f78259052a0bca2a7c1f5006a07dc03d8a9507ea07c40f983ef0cca0fe400380171b6206240c3826304b20a54387803905e72aac5e98bdd169e2f6c54c8bd083cf00d46d88d53068a2a540fa803503ee01ec1fc83e7057a2bfc00b8e2c81af2a540f881f3022e035c07c8186822f2a8c01a40d786be2a54395803503e607dc280834503ea01ec0ab80d503e2079c1fc83e7057a2a4c2f08039022e27745838af715122bec4088619013e000c6918d9d1b524ddc6a7891d133e035c2a786b10f664e2428385f111b9045e01c803501aa07dc0fa867b0926162408b870105e62a3a380ca950bc20d7c0fa870100d22cac179c2f30cdd1c0654a872b006a07cc0fb850107ea0fbc1fc83e71a9e35cc04f84030e01162654a872b006a07cc0fb850101aa0fd40f883ef07f20f9c0fa8a8b16222c34408861900d216242a78d729533019c36c8d789527522c01a4a8d8d0635da4c7ca9502ae263c562803503e607dc2808d99102d263e54a872b006a07cc0fb850101aa07d403d834516e62a34597898f027e2d02546ca950e5600d40f981f70a02) (ReplayFast.packedGroup 6 0x1bc270fc29f2051385647b84fc9c270a7c84b4e11853e4052707ce770b0d16261fc85a701da03ac17085889c1b12341fc4e0985ca492a702c4cf03dd380611b91989bfb0a0418b4dfb89e211ea6fcc4f7082d3366493855c95f72bec66c91bb0aaa470a66cc5570ab246d2606c29d054a471a584c5230a5d137627384e909ba3362381c62d1819136e26d87028ec30b6c98d46b78ec21adc5844df785be1c3a6fac5fd0c460fe26f8c403179537be6288ef704623ba26f4c6250ba212ec1fc4ddf880212aca574dd98ae610aa6e9d2731b31367622e80db0b5a0102699c0fd066209642bb80391a6535de3eb832f1b3934ce3918784866b1ff4a084327866a0c9c1fa4c3386160c3c1fa4bdb8bba11da4e9ca4313a613dc5de4aab892619ec99394be847b014411e4aa18ae61314593842e934f017c31d48ed8d5a2cb415292cb1181239603f836d15551cce3998d331193385499f489586aa4d9a42ec05b00262254005445f887a112e4648d9887b70b541e283da87130d640a741f584ae117c0fa4319986615f4550940b0f050c5e697923d19210b2642e88da811308dc21e855512e602244728319062e210493c8939005233c41008693059223b41c494bc8847100421143fb889635da0f8c4ab00920014a5f8493086607c41fd47a18186269c06247718cf22f6a1e8c009000a19fc1e846b7845e08e4846436ba1d6374c872436186b60b8c38786b706c216941b5879d0ee24b7c3d04dd38a52417259bc5ef1bb11e86171835b1ba619f459b477185c60d6c3b487710dd6335c6f3436b86c216ac1b58679279d1cde20f84d9095d0d861ad8361290a1e8235bc6b706d6377c9e787370cdd379e114825a9bc711dc23d80610bc5377e35b835b1aba1e726ecc4df0905375e15886f89ba70b8c12d4c519db245ec11b9166960f314408147619d662c1c755473f8e7e1d8259bc35b04c24e5c12d4add966e512c56e4b378042007459b4dd1a00608bc74e4735845e08c4788436b8e6a1c741b547358d6637443ce87350cdd374635983eb0cde1cd43cd86550e421fa26e6c5ef177137161cf8dc49b93005c3604dc781ee1c8c1968d9d05f536ee2d185a50d4536d60d78416956f0c146aa8231156e25da6d7c48b07f136ae1188b569b53100c1044da788ee1cac2184aa988062aa26d0c7a91b3b361c0fe4d9b8baa2fc26ccc4010cd5365625d8e7298f3079c02f8653097e4a7a3c0c7810efe0f0c63c4d87872a21f49ee8d8697ab017c32d483b97aa133c41d4d918ada14dc1fc481990323552399c529060a1cca049c04d29890246048936d0125361e1a583f49b0713b427d80c29af312fc23d4d778cea10bc2168a910cea263a6b9c42f270a10b24b4c67f0a761c54209896908310e665b0895b073206ca6b8c301264535be046800a817713c405d4d6b904621d408d4d6385f60bf41af831528e5355e2be8d52979306dc61d811f10f626124f2c66d044e084411289e5041d28061578332900f0cbc96d47bb812a1b3c99b860c8f470c6c54a43cd931604cc2b5815486e323645cf898a84a309441074339867208fc1fa42d987ca0ca4130416d9ab20f340b682d90dd60aac1fa839707364c4a16ccd63079a490c6ac82d9101631e4403864d065e2804a0687a30d020c4498f935285b3358c1e6816d06e20b643dd931290bb2f24213416d879a35640b692431ac6217418683f51aae0bfc19788071acf19f49784d5785d24f7242ec2f905fa08846ab416d879a356415583f5061a21743908d2505f208846ab8287074a05b242ec3cd1ab20aac1fa830d1ace0be417e832f00122024325864d10b9359e1e68d5905560fd4186866d1ace088417b828d05dd359e6ac82ab07ea1bbe186828d041905b615986ef03821ff43908c351a4a333c40082f90f9a2a6493a82210b6e10c49918f8d23a2424489b90e32046013c201816c9ac70f346ac828c86e30dc41fa82b91ab30c84a044d57800e4e6205ac24d016902fe3148d4f0bc6017c05f85fd08f52c0e1698b029a9f18a49d949ad809603344d688229a87013420094c48307017c0c14d41800a1054238842c9a7b15cc69bc5211a631474696c431290e18942fd944d07f1349e356866a8ccf016c3334d2391ba24942ae4d198c4a13ac1fc479f8b5e1e7a4c7c62b131d344e33a80110a9202642a8945f0b42180c3158a9107f133fe02d865a88430ef41098211069a1082415c68307ed048e4158504816b089422f801101320b3c091804309ee002c05a80791779329e1548222965b014c6534ab1802e1a0c596820f060208ac49194070a462ac266ac00700122d42662c71b0a3e14742e6856307f132fe2ef849509161244030853307f23274652c633127d32760c881890732506a05dc0bb0fe9326656c88f70c4a126c00a94bf0cf605840e185a926420fe2614c7891851324614f8c9085d70b9c1759330992f124c8724c7589262afa1fec42d085e13ac1fe4c59a8da084a62ad3b302752f6e36586cf0fce2f6a618c849005530ae02d8f5c967b030459e80c8835706240d5818e98371bd45cd86f0864b0c941fa4c178cda177c60b8520983315d41f74c178cda177c03088630a3d0fbe33683ef0a4130462ee851e981f100c02692b297fb14742e681ae97e3097c4319314830b03d40c29451260d2f86196822897bb))) (q (ReplayFast.packedGroup 6 0x13fc3688be301ea19e45ce854706d60c14300822b044e069419082e9065e327c3ce8ca08c030c143218933115616dc4388ad924fe3d1a11ec1f90da630642ce8bcb08061b443368601047a0c5411493b507c20f8c1df8679294d180636982a5183116762ce8bb50b3a26cc3698c19157201442ce840317fe180255cc59d01f22ec22cec0f901ea16745c690b915e22ae46634b8d8da6306407c840300a219c46458bff182d16763698c1901f244ac02882f10a52100c33e9167171a4d749598f7d115621bc2ce4bcb811a2f2c67bc67923ad2f2e66386d31832023407c913700a203d487182f1080620ec0af8bcb17fe08ac14b8225234d337e33e917c99431a2465046018cfa18025bfc67d22f12ae611880f917620bc42948643060a25b44558dab022a2dfa3f8c7f10cbd24ce55c8bc69127233437246d392661b4a428c40311251b4e04686d3107719f48bb46d3811a1b4c07c91368da707e4046809b02ae25ac369840305e23e340ca804d198e07e404d86d3011a3e3407a800905022eec8d3883b23aa220c3578851258a20a403782770652032c14b8ba2984b19e48f74c19811a408c33e90031266306407e9024983324cc60c82f1060a19e48154c19801218ec499902905e21abc20186792056228c0a187411e452f2e0048003104e247425194ab178d2eb633c8c1892d702344b5415f860a190c4558871123614a45e3810d02be4d724b5c0fd23a10bc6046800921220bc484c8bd917c603e4201906b0a9e18ec49984a3212e3f1c0db805112d6421c1978c25045125ae15380b325d222cc5d6865f0cfa41e2322c99d0c890bc60469091001233dc35782f101f241ac5ec840317c619b40048bcb0b6e170c23e909b19be1afc3e642f197b22f8c2ab84030cda0c541788cf9212e312484d8d19128a49ec4bd928f12d53466357909699f30234618909099bf0d7c07c906b17b2100c5f1808d2122002402a8cdf19ef18ec84b4cdf983e1abc9278cdf210d331e3388c8a847b014411e4cbfa56621bc491423d847a208a645cc8b01fa4772645cc8b01f244ea645c08d23a624cc813854f0946322c8f380f521ce100c5ac4c8b811a474c618c0090c75309614b8826982f19f460b4c1981fa478260bd11b1826002404691770c7624cc2a784a3182e100c8be8b592005305e07e9178982703d4864454f885a0024218847f0a9e11ea608cc111c3e404a608c29d054a46b23aac5cd07f11d3e3a787550b564efa5e6cd8705fd06f621e8237128206f25e0c5a90e9504b61e3812c831703cc0c54baf9e4e0a048034b5f883e163c22041eb83d617cc46e411d823a4b5c10f454387f2150c24e87070d8d108617e84212841263e0089311089a2d7c4c7842c96bf058473948f3847208023a1c74311e519460278650965f03dc5974b4180a6362a472c05511c92cee2d78bc086730d3419c417380aa05ca08bc0f3022d075e32781d68333013c0cc4b31865e4eda596c4031b9d067e0cf8d208e6f185c39b47b18d5a1ec258bc0111b39232629488c895231c7498442d987c60b624d8c0fb197d235e07a927c913b16bc9d24875877e0a32203cb31080d1d861a9876086c31a741b048658a762eba415c01110551d4e3578b2c8e271c7c608464180a6380a31ac6751521149633d928a857f017c15f41f3802e07ca1fbc00f07ed011633b804489f717f468c443b81f6305a21bc0f718310f3e2d48b5e871717fc432425981ea096219dc635079e202c33892f9198d0b1e3578c2483db1c4c609403b89f600ec67c41cd946a282405080ab13822ef451741a5a88a08920cfc0170d06070c64d86ce82b310f411b8c311ac9048e3908bcd191504262018122820f4e6c005804100b64ef2032c0070012032406180651bf24e8a011c1a511ee245443a8555004606d408d813f123a100c0018009009e4a7c79c40238aaa24549288cf70045027627d80ea80cb00246c193a88047041c01181a500ca24742018003013a0a14083409d800e023420b801b0012027406480c309ee4e8a04ec08d000e067a032c91d0806000c48a8555122621ac43a8843011a001c004813f023a046c18a89b108661064142852302120564113822b004a032c04e8065018603e478e41a5922a494458b419f80a6013c6f24107922a494458b8023123a100c001891524a2155443a8843020e04fc08e811b033e06940538990834b24742018003009e23dc791419f862a002406180cb1675041e02788f71e71008e718891d0806008c07c948920d5008e718891d0806000c2aa819f0a46149c2948525004652240f64023922a21d42aa813f023a046c1d981e9123a100c00192511aca244c435808d084a2d0421384370046187c0d28301020e05640e69389058d06960f4891d0806069446e9389291207320d2ce451cae1d4c727419f922a21d409f811d02360ecc0f49251122621ac084892302b20cec0f68425084e10ec21b80230c3e07340d29389033e0b1e46e80f91bd507b607c912a834b244c4358915247621d4421813f0212248c0f6811b0716073444e938925ca069432088d70466086c1638024804748ec43a80a70152046c011821a9c632454928800712e638be21994be9bcb379478c4e2d84c609741a682289c570f2c1e281329c4f18ac31686f89327100c4c94e258b120102711c62b0c5a) (q (ReplayFast.packedGroup 6 0x2aaca45841b264231e42a2430386060d443cf842e9767187c2574b898832503c20b4ae5801e083a552cae5154a01ac5d94ae580ce01b45724acd97122b340338c5c97fb25cc6c6943e83b7017c55f81f7099e17f446c80c903b6178a54ac1b7053a2a5211ecf9901f23d6c07e8f8f0b863ce407a8f47011a08f448d9469178e155c7dd866e847b03f47c786b104792f0e07e8bd4974f02343368ba716fa2ff428f4ba7811a19b4a024b7d8eda16a41fc4b79952e2f0a4bcc0511e4125d631580c287cf2df40afcd1907ce19ec67b84051efa08c44ba8ba7080625e46c58f5b02be3ce24bcc67b080a3df41188315043a22bc93c8d8292eb2f3c60c83e692a71abc7c2473187d208021f3cd1919ee254c11883e70cf63e5c7be8f39179a14a47a38c370f120234336897513061cc4180830505f63cdc18a8bcd1876155c799495387ce19ec67b8d191f2e19ec4a98bcd0cf63df479c8529156d254e7a385570ab63ce21f3cba719ee37946ce854d12a608c45e784370cf633dc68c8f471efa0f9c1a58983062a21e44bc843b1eb525e608f81b70c6e3c8a4a9cdcf011a19b428f85cd1b3a19ec4a989791efa2f3c21b831b16f125e64a98de519ee36742a68d19187625e44c292792582190c10e8f3692a72f3c6f2856d0ac20fe425d8bcf19ee367421684331a321e241f389530d2937ae18083150f51373e6f2854d179e10dc33d8dcf1f2e346467b874516f1373e33d8f970a46346467b867b179e3df41f389791276373c6aa4de5979e0fbe04683ee979f33dc6b48bcf06960cbc6cec67b1f2d317e62f8d64979f2f3c33d8f8c979f36746b48d19174e154c5e68b7906960c5461d898312362dc45e74dab8092196a6cecdab1ad234645e68b790cf63e5c7c686711f2215641a58315187625e493c8985080232b46e78d9d0405373e1828f389b5735dc6b4cd691b55367613680029ad333dc6ce8d69250e19e47d08231115e49e43218f3a9ad3367467b8d69250e48ec2008945116e09b44164d23843e128c6914dc58d622aea6cecd9d19ef19c467b4d9d9b3a36ae33d8f7c9b3b0c5433d8d19046202343368f8d05f610041808d8b1eb601549324d8b84624d447cc86b1117222b46c1c6431e71348e14b88d89833023460c4d198cf219ec7ca4c35800e00141bd8c3516ca17846e2818e9a134b3c6c28dbc994f154c6cc891b28d1091e1238ca699f34abca12843099ef19ec7c84c8b88763572565c4ab15961d4a641c05319160c5418d8cf71e9a3e9c07a8c8306be0bfc38b8cf91f61322e6458fb50d6210044584cf999ce3cfa67bc31503fa0d7c6414ce78aa6337e29481089907322c7da86b1053a320a645c29d191603f407c80f51f4e3d847a68553198f06dc3d14c8b80a610044118c8b24a2109c21284a308662c8c7c84ca180c203ec32d4c9f8aa62c12645c54d0aa6500c7d34c2586be1d4a60cc57307dd305e00693a698170a046944bcd865a0d2a5e4c66d01ba0cc45c64b73979a0bea1f3c08d06960f9c1f741518b5a22549b3815107c60fac5e4483f877e2dca043c087107d2f661aa81549797185c20f858f1a452f269be837c976b026c0ab8051015a4ba493889bd2766270a5d8c4f701d50366180830501b247fa2cec3e50b392eb63388e4a973b126c55f4463811a19b41a7835505f502a6029829d08c5029e0279268814b10040528a95023e4f4443b80a92565029620080a511de109c05580a724d5029696083d7014a087a202c32f06974f74046866d080a0d2c17d4b8d8ffa0e0497c87430efd2dfe25583ae957324bc9be832107e9121e046848692ef51fc4bb847c953f0234004929d1ce2207c3b685a9141b13341fc4977892e0fe24b8c36d11d925ae11b8d2e929f100c54f48718aae2f22046c67b0119203602a804f1eb9201e24a8abe8da7132c1fc459d85c22e8a2adc64319ce49622a7c35928690bc61f08afe847b100c335408d81fa02320eec9250ab50236663823d05e21b4c60c80f9011a153c0ee8807226d07762a786d3183203e40ee859d100f014414e87f08b3b002431d913c8a9f07740468009107618ec66f42f185e202348d3800903ba18ec8d642f183ba16742a78807101a077417884c726b50bc63698c19080603e40ee82f1065e08a414b84c7104e44f2178c4c70da63064029840305e207748f8882d12ea309466f85291815203626391de900f201c04680f521c5201e0468807052e47442ce86d31832100c04680f9104e44da403c6d3183202348e8840304520c5407a90e301f20cbc89b8d0923b11676251854f8da6306411e840327ca0234004854f0a9a10c423f85b705e22f1c67b454f811a0bc492c854f19ed08f60ee808d0012477c31d91d083bb08f45d681dd047a03f45bf41dd81f2331c3698c19047a07745ec80fd23520a9c118880d0cbd0776178859d03f208f4182896b03ba128c2a741dd8da6306411e80fd054a44e40db810f0e4a1b4440381dd0da630640db8827141628341f0894e900f1b4c60c80fd047a479435682a50f3b0db4244459d96d208f611e80f917620bc43698c190b3a08f407c8cc7080614a457883050f3a24744bb85050e6235542a68787100e45023cec305000e002443988ad0006043499f804b032609f44b88f5a8c03012c959423d998e08f40ab8c16847b08f4342859d1796) (ReplayFast.packedGroup 6 0x2b642c48183094640940dd8a1f008244e415284a3191e282c42c942710ee288c3ae811e8377100c812846d21ca00043fb8131045246a4608831b18990106201806108fa40942518001008202bc4de8855010e50ac4608a09141609943a94111880601c42b0856908da477c87285a70b46193432a81b503762b642c48183204a06dc89c806108fa010408889c928560a9451c411180e21584201856908da06ec56c90e5030640940db913900c2168c2d381b50c9a19542c4847d00820cf40e284a323be38ec71f856723c616842d2858b080204443d281ed23c207ac2e582cb126229dc47a8789087d0cf6201847d030640948ef82a513a50b2e2f385c88083100c0308f8f01960334a518041000e32720f5c4030306409400084e509ce0a9495e833d0161044620191df1c7638fc8f185a70b42162c334854d23ca33b43f68a79150227b42f381110b8e2b6c496897d11ba2dac27286e08377100c03885610ad211b48ef90e51c7638fc2b391e30b42168c2c581bb099211bc81281b7038a44e42f091e519da1fb45358a7914ce137c6e68b3683774974038c5a70b4216942d1858b0c9a195420184010a9a47442b2856321c647644d391370eea16242db85150bba1fe404d805f08f612c43688dbb23a617c430f81bb00e2299452f8a5d0f1212e48eb890b121219e43a6891f12c61ae4362852b14c628c431f82ca80e3100489b81bb090223dc7c68e37000222043c489eb14ee29c408884b909b21d944868909130623d40f5884f0882007c0384881880223dc7c691371c6e38cc8eb86790e9a1ae43f3949711021a1c2728a7714e22814259890903d522065018a6f14ea27a40ce810109b224f230fc401143e28443c4868723ae287433c86b90e9917c620084030be24742258c40123b6100c8e8856323b215948718e371c66169c2d085a30b1619342a691d519da1fb45398a7914ce27b426c84b1144617c692b81e08963100430f811109622b6c484897d11ba4b742f887b08ff3100420191d10c9a19543ba85890bba476c4d391370ac647642b290e30ff2408c0db888123aa33b44fa48818c9a19543ba8589134e100420191d10aca1fe489b90e3204606dc2d28a1f0a2a158c8ec8dbb23a61e240e591d68eeb10044d39137080647442b191d90aca438c2d085a50b46162c440877517ce36ec26791d30ff2408c0db8a171426287c50885ef166e1e2448089210a552f9e200840323a2168473a91db0ac647642b290e30b4e168c2c591d519da1fb45358a7914ce27b426f8b370bde240447a8921088204fc29647758c9a269c440847d00be1dd24d3c401080647444adc0610bbe2fc2440c401080647442b2856308de4fc23bac401226e100c8e8856521c6158c8ec85a50cba408c26a81df036e36ec50f91d30f12318c8eb458995b2100423f8477000a017c0308c31091a124c2c485a30b4e01040d6877524ba3e3489b90232122033444047758802528c2b08ef28eab14bc6c68b428d7b155c18285291c42496231dc36d1b050e7e07a81d100ba256c0c382f7073e5182268d487197210ba263d2c1258a3422260c4c708da10c42b4857b085a355c3aa84f907f2153431d8061086607342608775092e11dc6d385b7068a142448a93570d7a269c5f384d1192e47da5f3cc9723d9269e64b91f88d7b44ec89f84d1228113ce2798dee88db131c47b846c89e7314467b8239235511b60e684030982131c4d38cc708fe11dc030842d1aa6330c21985a309e6153466e8d750eea30c4236862d0af2389c71182970df61ad435e8d8b23f23e648a1902f23da06dc3d191b307ee460c140948918da2f9c4ab875d0d1d362e20186b1192e3fc47ad865122362b941fb822b015244aa6c1c6b10b8625726bad0ef192e42e266ec4c7092611da663cd53198e073427f84c1098e241c024854d1ae91dde3bb942296974b6410482671695331e030863a992f170c358836d28d2257448b87eb249a1be414b8bf6965b0db45964c5d85fe0e5417d4c1b9b7233743db47558982131c37a86f118ba2e6a0e6cc1b039919162ea8754839b130426381cd08f611dc024805b00c216dc6a986231bc617ec1a291e51f1e44e4358836d2126191494941cd839a131c24b8c97086215a42d941cd9aa6269c60d8d830926409426388f71f1e13048f2848d0eea043c2a68d8b186237d47138e230c5e15e423f82970d6a1af403086b1085a331c23683f722f20a040e686509b17131c92e4d839836130426389a708f611dc02480610b6e354c3118de30bf60d1489c902523ca06dc358836d02e21916446888f118a191260dc4c1098e10b46a985a30ae615b461884770b9a306c1fc4c31892e383260dc4f918352c0e35a9324916b0c6c6ee88b50ecd1306978866d19ae1302268c97b12821e246f6868f0fd61bec37844c1a5e219b4263842d1aa6168c31d8c3109a2176423985d107f213e426086f5160624be1ce892e998f439481291e3227246a49648cc69593014c564461580a6185268cc05300aa3fb267bc22f18a11ede11b869284a309441fa45b3885a10c42bd85b28eeb131c3388e6116b61c1462e8775173619bc3db86c7091a125c2168cb988a20fe23bac4c716b619c46a987750cdd31762638e23086130ee14e8db8986f08fc12083f498330a0402788ad258a32e21a8c05f0926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf44432872912d104ae3d080f127460f949b9412986362a52068c4911b5d01060948041060e0342020c12903461304020862d186204ac2b98bdb0e3e177473a8703097623e43e6412b8082068c236862d1862511ca178129098251241c2840323be44e481282a5025615f43ff90e5276a06dc505412b8082068c094862d098251242c18703132903460948041034611b4260838508060344618848d1bea1314317856d0af6060c8ef9139204a43940db8a23142a1b5c97886b5143903460948041034611b4a2381eb01a2077c09881e307822652068c1eb0346511c02081290cce13041c2800108060eac73a812b23be3e3c81284d7094e034415283f9016217443f188550f96230461243ab83d604a40d183ab17b61c7c2ee84bb11f21f1a1d5c3850a8d04ae0d19447008204a423684c1070a100c73a91df22724094152812b0afa4be487281b71416101415d412b880639d426091df288e409415291e123c604ac55691dc82571e9426084030d0a1e241d5879b14d2287c53b8621148e17bca228483150623f436b892d14e217146f48a7e825301040d1846d09820e14094812b0aea15b42b98c3119da511c9e9852d08ee16dc285864509ae145433c83ad0d0a1e6c25c85668a2b01040d1812b0ada30c429684770a2a19ba25cc6850f36158c25c90e9036e40a225cc52b205a43b415284b88a571fb41d5852b21d5158e2008a131446287c50a8a17102218742cb85ef090623f447f890911be12bc3f68e528a5b01040d1846d025615b41ae80090aea30c4a2393d3098215cc67681290d0a0e1425184bb085211d41fc85e50a721e6c1d685670a5a47c487490290ac647ba2b3d1f923ee43bc81785638f1206dc50f452d8cd214b43f6902d21da0a940db879c8a5b29ac5118a6715022a1c26f81e90b8220542cd84b0875b45048a1913d075a44fa1aecc3112ee0d7423d446d80c20c74286412b870a100c8f2812b26ae11b2095c403070a068c26091df008219a409591e3186215f4a2390e5204a0a94286913906da06dc25c84890a2f16dc6a8450d80c21a8423d44b986da2fdc9798cb088db100c1c291e123ca068c26091df025201043ac846c863b125c2468df50fa504a618e8403070a47743398128863b318c094c1a309820e14020831d025215b46189447134612e423b84a30e464bdc8f391ed204e25c489d44b98082068c094856d1862268ca23831d09820e1400085b70a2a4bdc8f391ed204e44ec1b68ce886bb12ec3224129863a04a409e81a309821d6467683850806477c8f285170fda18dc2b18be101ea0cb471593b4863b068c1c28403063a15cc4cb91dc863b0e1420191e323d64bdc2868515262904ae1c281a3080615e42b691e28253068c26083850082100c3ac8ced097214b48ef91e523ba478428b87ed0ce215ec4f6835d186204ac094878b0f1a29ac5278a230766158c10a8be1044e503418e88d311aa159c53384290d3e23dc5c745678802137c21f4563880618dc81284c123be46a415382bb149514b625c81a3070a15d40b590e686bb27b41ae8a868973043c25c85168a5744fc8f791f7149a40aa28bc1a309821d6467683850082100c8ef91e523ba160c3f684c50c5e07ac511863711ee517c5398bb1204a02844ed44b9821e068c260875919da0e14020856d1862511c4d193d30e464bdc8f391ed204e293489d44b19772120a236cced075b1fb41d5c6850f121e6c5434385838a068a033c38500ce01a4519438593f601ac4f841c5868a124c6ca872b291611dc0028429297d068e0e281a30802100c02091d1092607ac38e857e83d7188c3158476838b068c2008403254247420d1c4010346071424681ed03d6408a165ca53138e01a44fb41ed80be35e20f5c1a308020714a3e9137091a07ac87181ed06be0db48ed871f0bba2f6c3e78995097a51220f6c1a3080215dc8ec81c528fa44dc246864f0cae0b2c2c484a3097a47544b891db1cea07b441b42cb8802068c0e2947d226e16dc28a85dd23b60b2c25184bd12e24752165c4010cd223dc7c682cb118a266c3da87eb0fda217c8ea42cb880201fc1408cd722ed07ae0d18401038a51f489b864f0cae0104334810f036e161c38d81eb059616242db8517196235dc444888d234e48ec4628d088597100433484a3097a122415291d483d71c6c200835f06da476c2ee83ab0f9d07160d180410802191456c81c5092e30c43e9862b0c5a18bc2b8893f00be438c89b9023036e286c51193150a1a07ac1af87af0f9e476a0f5c401226e06dc7c68a0f277627bc0ca9090838b068c20080410c8a2b647c6847d08ee002431583f90a72475c98a84010346268c89b85230a1a42443378b911075068e02084930346191423b862b03772e4c1fc41a3892619ec32b864f02ee142c4318589000a06bca5f41778826106c27683ac8223127422c80718022071a020c5a30b42010433d8493082501062d385a10b16100c03885610ad2159c8f1846d23be044402081bb02ae17848f28ced0fda29e451189ed273a05dc52d8a07070a17cc080852d1132068a0ddc0410222100c03885610ad2159c8f185a10b4a193432a85e3037618dc9e941bb88060c1c8f08a17143e1e2439391dd144219c43de866e8083044420180710ac215a423691df21ca159c8f185a70b4a168c32686550a9a) (q (ReplayFast.packedGroup 6 0x16ac50f81471c2a28720a3c4d90b1e100436d86870e6e160c21f40a1808205e4268893f28a2097c2ea8275079e03f439180df15da124c2018401147a29045058a390c36163c26c82e70142270c27b8645279216ac4f08a4702260d242ae892b12524d643ab8147087e006c343846914890b9e2018401204640bc0e68dd92052201481681b38fda292a051c0ab014626f20cec4312045037e26880df033a017c0d984f72746020409041b3833a017c06f8493080206cc77981790082134457691db127e44dc173834104be09d42db8c7d07920db4528801f13c50f2614b800106be2fdc463888f02e206d406143418082134406f872301fa09d4a4d8a9b05f50b9e24984d1036601040bc893f080244dc57691db06820b9c39180fd04be4f242ea8c3086830db44e342e782f2067402f80c309a224fc173810f16f10b9e0ce8179092606cc02f804113a226e42c989cd0c2e134449f84030802438c2ae80f7026e24ac00582e726b227141a089bb0c16022c9dc419d8082037c0d984d1033a31f413a419d808213440ce85d504bd067606f8441092606cc20090231de601040bc84d1127e4ecc22883c9091e3e340ce80cd0b1e27221e4c17909a224fc9d980df0792110627b87f4879305e42c588f7033b01040bc849303661004811845101be3bcc2688aed23b624fc89b8e371c660a5c2018f8d019a27244e689bd09b2185c0db855d179624a42de819d121e274c4dd8737292e1b441f041b3808205e421840df89ca14b400d804102f2134449f8401091a13741e4858b01be29b453084d9088223c448484b31766026c9d98a1881bf01040bc84d1091a006c215852d0802124c8ea84dd0792037c37582750caa24fc47b81b2879319141fc86030791037e0208179085614b42008493091a13742688aed23b624fc89b84af01bd13763268518895f10048ea829703ee16dc0b987eb0de1037e020817909a224fc00d852d09261004215913701be123447b8bbc81bf10042bc84dd0ace185c257890d122223d441e854914c6037c04d93b30af915e64e489cd09b215e439b458391ea24322bec40109ba159c30b80a1095e28442bcc90d11ea2d7a2b3c403080229b452e8a6f139a163c22088f111f6249441e80df01364ecc50a81bf036e1572296c01b02f20104272842b091a14b22a4c4d916bd14b6249817900821344576893f0da2126c24b85190c9a1f6c13a81b38b1610047c69137080616ac84881ad032a27f44ff89f90af6185c26c81b30881146602084d109cf191412f44e58082134412f804109a217541e7827489a3124c20181790082100421891d0893301046a244538a661912228c9d114da028450c43dfa07e41143f6904287932b9c28d4373832a239219ec53b0e2a14620bcc17908de010420184010926097c8e8414f88061004780909d1f3645140d6819513fe281c4fc8619029e15744948757067a10fa0a7c10f027e07844ee83e3029d0cf627284e714060b344dd41dd8e362a845f5417988de11c45f884c5008210bc0bc8453186105e62628041085e0f7c0bc949f080607348ef84c9204a0a9421984eb09460004a1894a31676126c7c780eb019a270c05889d727ae214c4ea88410d1200a20bcc403039a1314020842f07be477c23884c9204a0a940bc87a508de13ac2a484d1294612643048f8f01d6033419e89c313b21f6c3d389da836707744784179892605e20c5c4031e1247047d4903f019a08dc4df41798992131420181cd08e211bc020852d02f22cbc0c587df167651348f6851b0a3203ec38d87152286077c2b3418b8cca05120bcc52d0992100c0e691df23ca40940c582a50caa06cc3f584c9080640940e691df08de128c00086690dce257c4b0885b258a02cc0bc9139191e4394434866924b6059c5218259284d05e625180010992100c8128669039a477c0d987eb0dce257c42d80b3036a11c4237817901f206420d9c4c9080640940e691df08de128c1e481790f960e9c24d81b282f30004201835f06e60a943a988c110aa02c40bc808b1cf23e3c06694a2879311bc43487cb074e2b640d8418b8af211bc238840323ca132481281cd23be128c1e48451011a1f0c0c544518cd2063c0c4835f036a311a1e4c0410a5a100c8f284c9204a13140e69139285e11440db90e5085e16c409c81350792023491f445188de114450d4579808214b42bc85af085d15e62be804108de11c420191e5262e15e48f184510af6057458c913888a311444f7457d808211bc29686550806479426281b5085e2c9c98b857923c611442bdc9ff140e1d6c5024579950229ec2018a7f262e1d6c8f144518992100c8128e3f1c7607348ef852d0b16131427584a30082000433485ed085e0a9422884530166527ca51885b12be1b9c372849b0c261bf47c780eb0b9203345da452d898a30c220cc4190d56474a214c52d0ada158406884bb085236443228b868a5b39cc2b6856101a214b22b1cd950a5b191423b452b853e2d7228ac447091607ea1d6c8ab109e0eb226bd03f019a3c2225cc487094f00549d3448380264e9a092c98310f2049220cc419150629943458a2a88331064513868714511066346868914c50f460db8a15137a028c50540bd880619a4812913921ca02f48d443ada4be42721d5c45907f10e16003808d0831068e14f88b48263) (ReplayFast.packedGroup 6 0x2c8a08cc0ab02020014060801f0806100438680d9a916114c06c4101815602140e380c1015602140e185a9020202ac00f86d1010a100c0a382bf0a550406042801f0156070c27c80c10802053c08c8100829f017c0a0c2a51c2104661e980aa820316a4055801f080610041fc853701b30a7c8da40c180820a5c112801f0da22db421780ab010a07ec17182970806100406c84ef28ea19ec14294bf0d0a0b3c1258413059a001498e85230eda11f41e9831507f21c0422986530b1603047809185213a47fc0da833b060a053c08c81d121e103665b68b228157007c3688297080202ac08080d9053e469c11282e30802100c8e8808503da05ac3874101803e1b440428101288e3042080c0ab003e1b4414b822500822db421740ab803e02ac36c86df14de040426481408203007c055840308024744150829f23b6469c3f68d7723b102ae20184010156040439191d082030214a238723020102ae05580d9028301040518101803e100c152902481b3007c20082a5204502ae00f86d1010a000420184010cd2026c02f80ab288e07b423d847d1c6638dc8e88645099a16dc2ef82a105460a6c2c58805226e476c5358a8506da13843da899d133e223c96280fd008205c40b7807f279229f430d85f7071e01b44f688e1034e05044a840ab803e02142018401288e474414f8d77234d028e39180fd1a6d01c607b92ba803f01c4200801f23aa100c8ef80a3014212ec3228561010e10ba051c071003e100c8ef804104bd007e00f8403039a100404291d1134644dc15091db157e408c14b94510e4603f414e836d234e50046e38b47045235dc99490e3008247640db825f1432283c50f823b0eb6288a043c5a90b4609d200fc403039a10040428abf20460a5c02080a3003e0a748d3401f8802100c0e691d104be175404289a3157e5144779913720462ba487181b7010e0f444de84bd08ea2df43228a110b5a007c4ef4087880607340428abf08d21bd437984bd17821d2c07785ab05c2021a051c0410802100c0e6827523a101c604280ab00e20b1455f80a3190e0bb433f841b08264a740bb800508f611f406c83b10b46191206cc625013a100c20090311e02461484e8f9b019a036472083f91376174c1a040d9939e100c200909d0caa16bc2d880d913722714080937b13750bb60558071058a028c19980850146321c2018401230a47fc7808abf20620a5c33d84b9213a0edc7cd8305019a271417689c704ca0a744e091b5073a2d1c18942ed85da19ba051c67b010a028c1bf82a10a6638a470b819d0e0e001423581c686ff028c0428abf09720a5c201840120620a748da84010806021455f8f9b06fe0ede075809d09e22c8a1bfc403080242747808085157e40c4066837f0eda181c030834113750dfe0428403080206342a281fb0b564614351828115fe089416d89c08693192c3268544814719ec0428abf052e100c200853b0a7a14fc8188f0119323e6c06687470a86149426593f7059a028c4e64341832a4512162c0ab058a0d04201840123fa14ec2048533054202140208e1709f2139a1a0c401080647f4199c04104e90b9e042804107610b962e68b92858b02140788401010a100c8fe82a10a6614dc29d82c5000a104459183d315f2385a162c085038d0a8604281e180824f14004940280e302ac042801100e2071c2008085080647f40f084590c8a11dc2008085080647f43228b93035e097a038c0ab010a0a840f0807108b2191423b8b930da501c604280708543021400881c70cf611640088085157e100c2009031052e106c291829d236a20ac8c282a108fa0bd423b80611f36132c8a28653213a2e448ff42a197820ffc37c42998a6e19141fc847d03d6002429041e18a662b3a0cec47b08fa12f432240f18cf6104a06fc0410a3902be224944d28ed02ae0578449015502be0c58041052e037c078842f088e10cc0429311033a000420181cd1a8a39ac784903f03c210c411284a3098a12e411593ad27560fe48548fa905320a842f284d7139627444ea8029137213844228843108e04fc97488a512aa43fc05794a10d2a0ccc30d91910a620dfc61b41e1880607340c580411a8a375481f41bb85020dca0cec403039a48520c5c08502f3051c2998449070a219c20941479b2a158c32284c5037503c606f8085080603c40e68429076236546fb870f19aa19ec1a286cf07da500c29b87e881ff03fc09d40f1857e0a5c05080df0806073490a947519320e3417182e5044a062a06fc0411b6103263018b4e8157010421740a1808210c204fc5fd0c06146a042c04102f2134406f825f04ea11cc04280c509ee19142d5804102f2134412f85d504ea0f3c042842b0926037c23980c501fa027c043939b01030b8427b8081005e03c204fc17909a2010449f80df04be11cc2ea8085018a124c2008275079e10ac89b80fd0e46396457684f50c8a4f2484880c90016495c04081e1271a3e340d68331032a4764404857a810f100420c40858082124c0bc8401033a0284020817909a224fca28825f0baa09d41e780fd0e46100c20080ab14da285452e861b03d20edc04f858f139a13dc0438645146a4f242d582c513ce29c40898815069215744958c7306fe0e3c04289fc81570284020817909a224fca28825f0baa09d41e780a3015613dc50c8a110c8a))) (q (ReplayFast.packedGroup 6 0x3c3c8228d95003e3ebc07580cd1386049c11080b0824f021400081150282100c06f80d51e1e41147d780cd1b2a03ac4df80411b62486411b8239238a21b48cb4115802215445df844d2622023425d8037020d035608a80010282100c0e680df01aa365425c80eb029e0104110886d19f2100c21784311b6211249eb93bf024e056c4e889d713aa276c4df86890eb6485a093c403024e3c1c5168a850d122a1a0adc40302ce033481e83df02b6401a0b3c4031f5a3ea47d38f710fda056e11c8a2c829f000406a8d95097203ac08a814119f2100c0e680df003e2d1c0208a4b138610bc6d88a4107be049c0668c811f5a1d6c52341279e121fb47864115865e03560208403039a045415d80d4822b00040a7842e81ab00cc00f89c30162289405e8001024e100c06f808525fa0304010801d1472278422480d481833bb478382311db902f600081270806073406f801f010a005c6438a8d0a2a4c8c97e82bb1bee0d1ca4d8a251386291452389e10d12007478340b18002050420181cd003e021402083db069a4c4451d89c30182138c97e826104ba0b0c16d81f9190e34845178c9b00d64c345244033800212e40008041085e4c4404e40018082037c201814123ca40940e691df003e000421884a309761314019842f017a478c40287ed11b623b44b8895f06be44e442d8061016202cc07c80cb036a06440c385d31a5a3904593858b0b620a8205ec42f065e08a41138c070f0a1e0c3888b3b11c500ce06f8403028210c426284a3204a07348d482bb017a00cc20191e523be007c8f18805036500ce217801f1482037c2018431098a128c0e680010cd2056c87280f90e3a358c56a8be906ae00cc4f08113022a31320adc15b04b102f615d840323ca40948ef801f227225c41b691e3017a28dc0adc23b15210506020843102820d1426284a3028202145b280410806073406f91df03ba056c0f183c1078e26520adc4032272409471f8e3b23be1e9400f8085000219a40ef81bf02b60d7c13d88c1118e2154466888f01621b9427481e1147e29042c681671475078657482ba82cf100c2f7829b126e2374481892d090a1714949415b8806409489c81df037e043c71f801f010a0004200866902b6295452b8a5304f61634460855d10aa249c22280b082b7043c2019139003e059c0ad8b690e422ba412c899527860aec9988a4313e617fc99a41df8806409400f86691416122415d835f199d07762019139204a38fc71d801f010a19a40ef90e5036e323c5098a19142e216c2f7858d12be1b9437384e10c3212c20a0c403039a02140a0847b0eda057625d84c50e010506020814108ea10c20a0c05b000a021402087a50806073423b84bb098a1c042f286550c0a181c0a082bb07c210bc04382d3052a19f436082f2810f1b3c04386cc8283007c2018a491482290c4f9860f0b8a0e4c3ee40df810a037c199815d03c205020aecd450992017c2858478828305041998c9b010a268c0e087a907360ef41be4141803e0a8c06f8403039a02140bc89a30666292415f84bb098a05745208a3b0bea204c12f94510b9a11d43228a0b03ba2df42c585ab0b5a07a430d88051472291c4f081411495057600f85730aea142c9e9880514861c045058a4b0c0e1e9c4f9815d22850afe05080de8547037c020843100820ccc20180df039a021425d84c505760f8421783ef289a34b45be82f30d9e1b1c33080050e161b0414a42a1810a100c2008a7d14f229ac54389ed13b6186c40a811319b2111214dc4030bde4c3a125c71b15a23312048c05b012108ee1e1880a835f11dc0b9c4bd0da505063ad811309be157a06fc01f0802037c15091db010a268c89b804104be16dc0b987eb028203f439191d70666148c5fb88bf127642443f785ab0cde19c441d877d23a60c146aa91d882830a8404289a301be0ccc20091db003e44dc5fb88c51336231c447836d008219e429a909102823e343249292828302143348ad911ee16dc32287b309de1f4436340df810a010415083b104ea097c22981a7015713bc27c8b22810f19c49eb401f810a02ac043801f0542037c0028141020319ec292948b02021b2a06fc01f0542021c055808525f6037c0d3c67b1c2d037e00f80ab010a106c336808d01bd062e02d85370316069c2298dfb0121069e29985370fa6097a0c5c5df0876097c6da838682e3105420d84ed174d050600f82e70155046625f8a0c803f021c055801f0a4903660fd8c87105637242d4846a80db2a7c963401f81b201b42018401010e02ac00f8297010a19ec36583a5054a40c402f83d919320a5416d822481b30464036c0ab003e0a5c201806d044a050415f80d88283062c0554101874a034a036c0ab0cf602ac0208db1010a4c4414b81011c5a0b6c04386ca80cf019c4e589bb00da2702080c0ab010e06a206cc6d10a55030600b8db104b9021e06080ab010a0404002801500220b3406c840b02e2050408c82e5010e06bc2ea8b848233100c20081192369021e05580d909f20214172808707f105c6055810101b2053e205834481b30304055801f0da2100c06c842d099210bc214852a82330a7c00f40d9815604040088015059a0014060801f010a100c20081190cea104c0a084ef01b1050600f8297080203140a041198156007c3688085028e04640784147a8ea) (q (ReplayFast.packedGroup 6 0xf2c45b4593846203a22c7c30101b9163614f8542800300045a5458b800220622c4c0011285029e00080a68b070004694457d800220822bdc001113515e60008600815300040544573800249922b3c0011161158e0008d888abf000465f455d8002302a2a8c0011959024e0008092881f000420745498002349a2a1c001254914fe00089ac8a630004614452d80022662295c0010ca11466000924e8a2b000458e45138002228a287c00126dd142e0008b3289fb000499744f9800231ea27ac00117e913a6000888289cf000462444e580024a52271c001183d0d8e000836289c300045ff44df8002305226ec00118d9135e0008b5489a300045ac44bf80022d0225bc001177512ce0008c008963000493044af80022e9224cc00129111226000948e890b00049fc445d80024f8a160c0010581116600084b688ab00046274451800234ea224c0011319111e0008822888b00049534441800249c221fc001256510c600088b8885f000493d42098002082220cc001128d1046000866a881700044a240038002000a204c00118dd1016000882688070f9498e44018f520f1c0fe43fd8456346a1f7c553102d0f7e00094b687b7000445c88ad045e1cc41d543d1a52e4a321e7c2311ec10f2e000882c878f31741e343c9852e08ac3ea81650fd61e1c3b143c786fa0f8c18943c1967e22ca1dec3010ef50ede2ba839101ee34c21d8c23105cd0eae11782e687470d2c97840858faa021473043938266507409b438f8d060a349ed8d20870f10f45a1437f802e154c341875483f70ff40fd433795a60cdc09b822b0e750b866ac82e086cb4ff448943578aa61d52092c12515b50d1e2028d5c864f0c9c1fa863d04510d0638e832f16e50cee0008b52867330cc99d4333845608941138297062a203a176c14b171105662aa815884af154c21e93d51ac902de29483050c86156c5ab88a90ebe1f6203bc00f04ae517c03b934d08aa02dc27e425b869a096a173c00112090b86146930a85bb19f41fb42d98e461a04188935303821d3c1de87c10fce0df216bc2451ab20c4498581c110ea4d7a165c6291545056609f8158858b19ec6ae42c38002239a15fcd2507e90ae60008cbc854715cc05142a1865221f41b2429b86221a0438b93530e9e0b64196833907360bf213dc71b1a790986000850e84771a8c5ad8787134907ce92692c11a1107a62e7853883c3128c60d41df88ba0eaa00fc7fd06ce16ac00f41dd853e02720e7cf5711e63a020dfc5290ee506ce6c382fa817302e407541b18aea03dc28d41a9887a3e320b3c0011ad5056e1409456829f188c5bb41419e9e3e7c2ac8fb681d3000496c40df8e0a135206cd463032103561158d2e819f18c440240bda29a484c2e1920081631ac487040a1958a04d204ec43d165236e2042c6310eed019e34b874280831abc019c00124d100861df82b8803f1df45e287848003037c20084030002474404e852501560104019806705a609f40108f9b003e02143348c43118248ec46680b12062028414a81fb07b2002406c91b50576033c5f986eb0796227409d878321e2378490040b181be1004201800123a2027429286fb003e02143348abf00be47f4602929e8143019c1d1839701be100c200800123a2027429280ab0cf600cc0108f9b010a13f41f082cb0dda4a7c23b800500c24c84555914507f20db42ec9202813b000406f8401080602743f087e300ce00cc01091d1010a520c00b8c871556151204ec0670d76037c20084030002474433d803300420214a418c8700d31d1c70b406781be0004200840300423e6c03480671a16037c00084010806474404294c880cf0214033406b874e4912034c0330042037c20084030002474416b806900be2ef408880e880d3037c2018401000200cc010942b253e4742019c0df0002100420180211f36474400f8085147600cc1678675013a01a4517806b13860b34365409d8002100c20080df23a2021401982cf1e0219d40108f9b003e001402f8417206202740e7406981be1004201800123a2021401982cf003e28ec0108f9b0142270c03489f307465184a4540a1a92213c494f4033810a007c51d80df0002100420180211f36474433d80330a4a1b2c050847b1a1627cc03489c305ba13c4a4880ed00220d42050c0b101be1004201800123a219ec04280330d9614941d2801f147600847cd8061248a268405040b181be1004201800123a219ec04280330d9614941d2801f147600847cd81fb190e0f64144860500c2017c28981b10143270c03489f28067037c200840300024744042801f147600847cd803303f6321c1ec81f300be144c4e1806900d627cc51783a3283100ce06f80010802100c0108f9b230a0a0400080df080610048e880ab010a007c51d80211f3628bc6fb82df157e13f44e18069216a27ca010c0df0802100c000801d99324742000c4990066028402080d50162000420181cd1b620074010822927ba02f4093c26307c64ed205ec0010082008405882291b62100c0e694450351008600080411b62035400e80850806073412e81fb16da06a200ec0b10806073411382bb0162089c05e8001008236c406a80851b2a100c06f801f13862894060801d0042278451c83450cf616b417940d58002010498840b1800212e40428001022a050420180df01aa) (ReplayFast.packedGroup 6 0x1c3484c870f01123abc0068d6f25f11c3e5f1821c83370c6402d801d03360e062aa872883370c6400e83810e1e01549ae819b115643b407a8c171dfa494c117864323e90e06393831900b600745f18d7f00aa3abc2238003045e2b1c64f8e1307024262393c319003a1cd4393801d0632016c39b8fdd204e015407a821c8e6f085458588b7053a02a432f84f30daa439a35bc215053a02a432f86b70daa418239ac5550e691c9e00e87270aaa0c6439ac05b0e5312645824727863200740cd870f00b640b487686a90daa3bf2388cb0b0de11c3e02d870d8932327a2cfc30119a50f7633d849329164a7c2db84a30b3d0c7e0da813886330c7c1ee870d17863cf418f8bc306320f743868055079622ac6df8fa70462190c1838faa8e1b0c6418f801d00aa017c24c891d0cf6124ca45929f0b6e128c64484332492104a37ed48b253e1bae2db84a325590f7618f831907ba2f0c6df86ea8d170a7c34543dd803a0c7c02f804d07ae327c477935d118e22ac223831905022cd46488dbf0dfa1c34140804d088221349ae88ab00be026c5ca925f09024da423d8ab3157e128c08c9227244a26444ac879716ea15341ee470d842a1adc8588381215d1bf602f84ff002235bc1a8460986be350a18cc31f0c120c645e18f8e8de3231c45b829f0b7a48e218cc609063e007402a805f0932327c7cb8aad1f220c6410e4609863e2f0c3048aad0dd70a0402683cb088222ac463884d166a324485392150dd6497a36cc08d25e11b1e92991e08c13013418f805f003a0f5c5568833009a0f5c64f935d118e22ac3048b350e42439c1408c9101ba0cc45c691e68c132cd48f54599891223ba19ec49327890c7e5568055063e0cf47948f230462166479385dd02623c643048f2c8b332ab418f8055067a3ca47918cd504390cf600e833d0b321b5c81e85dd01fa1c4c0988fcd0a462e4482445998dae409a19ed35d07ae22ac59a90270cf6156c6ae904a863f2ab400e841d063e2f3c97c833d19063eca18fc72100aa0c7a28bc5170a0d156e48e88ef193e001468a8d8d26c913e6390831f853a0f2c45b88c71b7a0c5418f43c38aaa137218fc281095e35f413941298ab204a218cc08d25f10986046814482a30c0425741079f8e156c815401d84c2041c620801c822b01549ae88b71a5d00765568261020e007426082150972304408a80550fe2409a08ac055015208c434691e6820f041c130863700aa130400e8aad0b31041e130815709f2130465781691b2a344c2268011262219b4046842d0016041c262847108ea350418f811515261f1c3e683c302a20c6438144f9803a098431b805526ba22dc2608215155a304432f84f88d770a7432f89b28d171abc2954599a6ba22ac45b88c70b3208c459a87ab01523caa2ccc599015234bc8234599845e1cd435d8e8a89f33e44813868b23cd098627c801d09fe098456c849b173a174464c815725e21c84617808d23aa1664779426189f22ab4363805f25e202345e782610db11bae2408abe89f32ab400e84f900aa4d7445b84b923a62fe481144f9a5e22f3c33d808d09f2408a1ffc015092a207c17a867507fe105a34bc29f0d5e03a227cc4f9095e22dc18086971b791b6636c929f1626133c2ae8f028db3474c36bc281096d1b4e2d185068d8f055c40646bb85023242355c01116a11aa611780a8843b08c49ae8573116e0c0410e8697862a4df22ccc0550b320f7a34ac45d09d11a369ae84848d171abc344c28106c51a1e02a85148cd7528479e46699f52056c81f459986021662332c6af053e158a330c05105710cf611880a8826304c419e45978b2e087200ec01d0adf1abc1e8c05500650ede357828107a2080a091c145011a500c2b685dd0fe61c4c09188f90d7e12ec5ed401d955a198400e84c10c6e0edc81f8231053a197c4579279060e486c32190a8876f18dc26082310bba0edc0a2808d0cca33fc3f9854d0ade41447f28f2b06360a04625456f82b63edc0948f4e803b19842b7801d23f90eb655f84cf1605007600e9031157e133c24083ad11ee3e6a1d6c055166a0a041d6401d82b600747cd456f828a02345ea8cff0ade40d40ad8f9e8adf0514046871319fe2f543348145011a33fc5ea82151ad215bc0ad90388adf17740a2808d0e26500c2d088310ade1f8c61881ae8cd3148c10a8d6902b60c1c81b8ab71f91199e29b81ae8cc319848fd8145011a1c4c67f85231f3a26cc5c8909e8cc308542608637242a411c2ee83b7028a441c0468665036e1fcc2a69227181a1e8a328c32305f51926140827904060d7c18093c28c7f0a9c46d463d8796231a176c281089109861408260807b00f4176462d811a4d8a312c0f50681188e2ac84508c431c8c950461f8f1208e434a461d9232121230dcc5f19e10ede38f83b684930aa41244619983213a230bccef0a31184e3ca8312836703d4390832d0366333a307c3150aa108ee25184330475182618285728c0313a428c88ad06be080418082f68bef093435445f58e2a1e3a2f9c45120e917c6654840a8bdf0cb46a644b1860a12c22f6c67f07510e0691d92510ffa087410d8315052e0e045cf86f88bcf012401945e59282102a2e7d2510815172e2c18ece8b8f2124a0345c58e3a1e0417f45c1a58a10c22dec35f1635168e947843e8b37096419887808b2f)))) (q (q (ReplayFast.packedGroup 6 0xdee07c872106f61bfc31887ce8dff4d441bd8cfb03211b5614084be8d8f014c14e8b4d08811aee7ae880d0aba3b2235bcc3500150ede1db8ff88b7b013c78e457989fe00aa2add4bf038614563f1818c8967247447783dc886b4014260900a83bb01340288f1e822b128c06ac29727e900ae06a819b003a055c0159179022a03bc4038495103e19548c88c2f094636fc76e81dd231d045600e802b22f2066c1da801d0056066c8bc8f71009a1c8428a8c75232100ae39080d51532066c06a802b00da0154390805f003a12649ae8c9f0de2045220acd9903ff246c96885530dfd00ae0cd80d500be007424c8c9f0056001c04681ff06a204520ffc01d01aa1c840cd802b011a001c02a844510d64d7446388b7053e48e410f835f062a0be418083511eda41e4363927e80570154222884126ba22dc02f8499193e23bc35b8721003a1bc40ff8115162631d47708237087a359497f802b1742153418a813d026e434208ad17d022a46021d6c3d7193d07fe8cd9199022b0eb497c40d5833600740ff819b01aa18dc00e9177022a31d48c44115803a45dc8c38115076b001c17ac08d06a1045600e8b130229035600e863701a9045608a8eda84d70a7c2de854283ff18dc8c2419b803a09ac0cd8aad03fe401c3909003092a207c17a84a325e22a642db92ad00aa0b0c9f0900f20162f247ec41ff955a066c135801d03fe12e48bc41ff8e422a640ff805100b600741eb88ef123a327c1ee841486330c541da419b84d6016c00e819b200a130480583192012400c24392b10b3e3a6208ac2370229066e135801d0e42066c21a91850982464415384b316de184420244b380a20f2c04841f3883207cc21844358e42014400e86d90af212e48bb419b8e420144135801d07fe066c8c284c10cde4644046851483371c84028801d26ba066c8be866f011a0242135c01d09662ab41359007003a463c028801d22f20a7421a94bf0866124c0548c89046e128c76e84770ba217640ef4435800a004494f8edd09460272135caad096600741359009086a400a161c29f058636142a14435803a015421a900f087319ec97c443587ae4d7400e8d8f0e421e9464f855b001219fc37886d5201909ae556826b096510568c083b5062a0cc48648555152905d60da817484d7015400e935d015222dc4af870d046e1c441358f6d1d063dd40088e2f0d7509ae02a935d116e257c3868711015208dc6de8315087e21bc463801d04d60ed466a801d076a1c849be8301082a2e3477290830cf6124c00881951b5a043220ac01d15c23b8420a8493002236b21dac72122fa460497c8b8d011a4df2135d35d116e257c3888dbd088221341eb88ef1306231c05487210f4a154c1f78c9f259a4d942df85bb001210e421a83b51a1209aca4e471189561abc68f8c888e1b4d7445b8dbd062a0f5c390801d22f62a64388937d15d646645c6855b23351b561eb88ef26ba260c2a983ef26ca1e242df85bb087210d41da46c7860e2ad235dcba115823d0c2a98f7917924be235bc685003a2bac978450387ae156a259c01d0a06401c8c2801d098246447b8850b116e231c2594503955a140c230459f846e1a5a2bcc4c126ba02a445b88c71a121abc8cc917d071a08dc7704503803a140c80490030982402c08a8237071a3a62281c01d098201549ae88b7118e12cc8cc917d18760e3477044b38e421abc36c8d0888c32ab400e918722ee00748028f6f20f615e428580a910de22dc11b8dbd1db61aac33d8493062a0044004841b0b3e4df220ac7211a1236f43578315210234ac9be43199b7e400a0cdc4c101ab36fc8bb40918d5e007e45b88c71a11007618c85eb0632024400f801d01aa01b48ee80550462164414f8b9d23bd0356036909300aa0f2c45580d5045e190c36340d582ae01b4077864d00b63bd40068d7f24ce26a426780ef01aa066c784872100aa0a7c1e58515116e02346ee92f91e19066e077865502ae126c61740d582ae3afc02a870f08c20f2c2678663116e035487f40ef80b603bc23d847f0bb2123a077c05b099a04642478ab28183128c21140918db2007c18c8cff082a2ab404883cb115603047e59025207a32bc11886432081030620a83cb116e12cc14e84a30cbe207c8ee4091863233fc00e801f155a016c0ab80c11fc2024481240c1882a0a7456380a9042a305c0604091802a125440f816103360bd455980ef012110560ab861484cb1abc26b421d81ee196a0ffcb0b0e421bc20cdc05b0da905be6bf8eae80db005440f816100d903be72891e901dd007e27f831902de005440f816100da0c640b7849505ea17642db8015195e207c25184ff02c2007420e83ff09aa066c9568055093225642238c89123a153491d8433178e105c20a866d0d76007c82a419b863205bc24a82f50b6e207c251801d27c2007420e831902de207c24a82f50bb213fc00a816109aa0ffc25185b7255a016c02a8015088e322491d84330d6e105c7e98bc91f7d05be18c805b003a08540ab872703361c3410e810f0aaa015424c89190882256448e88ab1116128c23f870f0b6e13cc2818591040207fc082826502dd1c3e52c8d7e843b0c6402d8055088e48ec5ce821d000e4d6c3d5926721cd087602a82151afe13cc08a821d23cd1c360cd872701360c6402d8063003a36dc6d9909500aa) (q (ReplayFast.packedGroup 6 0x371c891859d21a1150e2e3912882bf1c8c97b815e88db1584236435d8bbe268c030825f0ac20c720e5cced27f620120afc1cb0dae130407e872300a61d6c8f991b302be47b20e5c6d709821c8c6bb80a31b8e15842b681cb06ba01442ce910f222e0a941b6854286bb10ec260915f22ca1ab41ae866f00b618641f341cb8e4603f45b98329062a028c2b685610a9a10ec6e38d7709821d740e5863509ce42fc0298ceb06da1c0c2188519258a306414b807f1e9e089413e848f0ee1072e26087232216444435781cb0e051d762ce874b0e4603f45b983150146153421d84c122c2014c15286af20ea11442958ed5182e3da20afc6af02bd073607e87230399198618d86608eb71ac4019470180920f2a2b3c6b10acd06ae2ef89a30c7251fc26281aa814b001c0028575290e24d49a184c50dce177c05286448c17128c16041ab8356182c38083f90ac2146a21dc43b0cdd1d5e02a829d0d621d0a272c36d09c91d567f78f21050213a4962807e8e9f1e7c352474d80660124005474b8d620cea3a2c6ad09ad101626e8cef0809049e9ee8127044d0f1e1e382fa82530db4094474386da146239dc0fd0e460b0a39bc3cb0e6722dc46382c68a974f242a5472f8422507c109471186c63584054457d827e15f2387c0fd0e4607ca363c54d09cd0f2618d8ddd07924dfa2ddc5bb0d8e114475484e71d451b1e7ea84e71f9d0bae19083290d8e0fd41d082ea8e07154488684e722290bc61f682f0857f33f415f45b18a461cba052c5b1014101de20c8b6b0f121fb422c833301490116022800f00ee002a2cec0a31b42153418a84dc85b303f416c429b848a0a6a14cc5330531166e38e859a831700540c541a78926069a080c49302010b5616a859c80cb023403244218e3a1082373cb2f26850d4633d83508daf13040914177891605da0a3d415028d1b1e9818ab889e3193459d44918926532205cc4f101710b9624882e48d7707e400e42f389da0bca35bc5290e6507c633d81f08c93025400c4635a20e139c884460789ce3fa22e5c36d08a9171e80884dd21a916fe88584dd209916ee75384511fa515261e585488b1f306421845798836157621985230371130e2618e7287e303d4869416f82de3ce2138c841088909b6118800104da09c41f8451d809e1b5a27cc5b712c9017602e92b089c31064104924d24f2192226cc2310b1112d65b08607073111861618f0884d3118413444b3809e1572230c22f000209c413692d484d309a401944298f8e1c0c3e642698b0609a456343cf8aa6155487643b78b8e25ca1d9c5590e890dee551851c867b014418cd467088d09fe64792ed1321073627486af098d066e2df85bb09b2165425a417d8cea104a0afc29d0462358c32f83010c8d04a614e8518814b15346ed9370807f0c149a2402b8502497a00ec02b0bd600ac5e1802b04c200fc015871f0bba0074290851f0cb6168400280612236124c5ed829909da52fa01fc02b014a00fc00e81dd0e3e177419e80090a421534249817c814b00fc00e802b0e3e17740cd900301fa097c2a6815f039a432409483190149073600e81dd007e00ac2ee825f0a9a256425180ee833700ac00e868515d605120afc4ab25321bc201fc02b007e05e4230403f803a45dc015803f02bd00ae0cd801d007e00ac388911e8337007401f819b039908b635780a6839b18c488f415ba8821112098cf8f0d16477a036ce890d163c2200ec1310e2204c45e18131003a00fc89c815b00da3d7a0adc05f0d161c9c8a94131826217ac01f801d026218c425c9138826318c400e803f02b6177438f81cd18063fc478e85210a3e04c429b8493009e16847e08ffb035e0c141db41cd8e3e177414e84f917323d6c290851f0cb6124c2a684290b4200146158bdb0532128c31a83cf151505e6249817882fb23ac5ed415f839a048a0adcf5f1fea056c39092f722a103be5768bdb0aca15c461840e380a62b8a01fc15f17f600fa045c18101162d8201fc579007e057c25c911a807f057c01f84ff193100fe2bc815f02fa08b4077827f06f642e42aa80e3001a1c3c25184cf132244f447488ef0d5e0a7c5b592c11516230c3738ddd04560c543f5914124c600fa13fc57902be05f413f837b9d8e19945ce913c84ff043c4d78d7e845b0dec0bec57902be08b45648ff1088e0a74054817d046244f489d88f70e0a19c42518cd082fb12ac0be422d84d623dc2518ff102fb1abc14f805306c61b1c22e80a9088e138415c827f076625841168855257a05f461f426ba26e130489e41cf87ae12ca0afc1cf0dfe15e40af8af125e1073e318815f0af2446a0afc6b70dfe057c35b84ff076a1c8435d86b702be017c04d8579162609ac740822f039e34bc3938f62839f3a046ad8d5f116e22bc0ff92791ece367c7b08089039e163c7a0426b82be1adc2bc804f05022c4c390805f079622dc13585cb0e4f133c94f46bb82be1adc2bc84ff0d760bd6589801105e91aee31b86ba8d6f057c35b8711986a2aba35bc5791eb615e4027906b079622ac59a8b952276494c89f437b8af218dc89b409189564a64048415f86f6057c978463180c203e435b437b8c6207bc03085e106f6018407986b68c6315e4388804f09f20f2c4558721166a18c2388c5791fe213e602784f88e1b03cc95846ff89262d92318cd9f1fed) (ReplayFast.packedGroup 6 0x4b4418a897306e24342048c09122ee01842cf86ab1db5027638e84c6812302440ad80f9013a35fc5c58f6c813b119c14f825d00c23b6421e896b013a05c445b84a325a211ec47b8973091a43240bad3a318e102460ad80f9012102ce9f090c88123007415d829f0332024438e90032306377c8c0409181220b0c0278c171e3d024614f84ab00a6024400f854d0aa6155442d80b3230205d4864419984ba119c76c8171887a308a0adc17101f22c4c00e815b1dce10dc38e87171dca3b8c2a9819882b70a7c030815a886f2c4c27f8351002a0ae4741417181f20184355829f02e2056c74c4171803a014c94f83d309aa13bc08087170585045608a842d12b605c21ebc5df262a097c2d080610a6e0a9e4d8843682e346148c7919102e245e480384ab054e027476e818b80c21aaa0b8d18f22f2018407c8b131dba0a7c0add2a9013904562168115003a463488e84e5231104a624a8015031605c440f4115885a04548c8911f003a13948cb4115885a007407e848f022a129c0ad900b22464684622812882b703f424784a7022a1c8c0ad8f5716720b0a0adc0fd091e129c08a81dd0e75045624780fd00be2c4c96383d72332448c7708f75087a08dc0268c8902b604542c843d781fa123c963872307ae44847b984838a161bc21ebc0fd00be002c2478b13258e007424191291dce0f5c7bd44838a72120c76190b7087a08dc26d44838a86103c2418e83037a3de22a1ceb91e860f5e02683d68a73139476190690816210c5ef448f891e45f226dd3c70815123e00e848f230512ee02f8119186211ea247c4e52235120e2858d9888db00742cf8ec31dce114620c924d0f2106f60de840a889f44848cc84e523390f5e11b843d07ae32242c889570db61eda216c42d01f2459c65a80a71ed510de08c8478885b0f4488c442b887a2b02207c0fd0e4615dc6998520881332740be43fd850210221fdc2a50a550e4600283fa86df00442268045262210b43158d730cba0dba13cc28104f10dbe2d386551c490d761e588ab19e10cf618a8b72863306ac01942d9a4f215ea0aec43302b90b5e0ca840e857f314c21f42b9809e0b0a151c1ab014d09ee18d8124849f16241ed8e8483e710c40f992c1219e25ac86841f38636138c70082e683cb3b648be91832192049483c41cb9ef6068c7ba41b1a2fa460c86481a38fda068a0d5c6af0d6213048f9417989ce0fa4289415f9a9210c2074c23701d1057621892c106364dfc1fe85f0826b31cc4b784da824739845cd8b5a814b005c3418736814709f4558409f849e2b92038c6710bed011631b80710e4603f40bc81e50546027c2ba815d0089027e05180a502f2107404f826a8147028c05282a3013e1a547f78fd709c63ff2051c0a50546057c0bc8071014636840d5854d062a0b7409a81231ffa3ffc7e081251d2d048e0298122826b431427390c28247048c09a84511d8d04d62739072824717cc76a40a5854607940bc80fd0e4601c40ab80a50aea01160228391026a09d416c85cd0a95029605284c10246057c0e59052824713040af82a3014a048c3a580512462444418c91ca82470a8c052815f098201c40518da10a9a0c5416e8055024616ec7f2412389ba33ac01940a582be029409180fd0e4601542a482c32041048e052815f02f203f4391874500a21104926875306be0bfc18a82b92365029607e84c100e2048c0518da104f601542a6831505ba02940d886071fd506c626085ba814b01c426080a301fa09ec0d884830246368418a854d0b3a02920d8cda11ab219dc122935f05ae0f844538da50d49029602a80a502262304463897b15b6142c7a940a58b7e445c67582a50e061464188877a808b057421b80f70aea01c4022876f014a521c49a887f0c8a02840d8949b275a08420aec5df00c21b9a04fc4c10bbe268c07d846d127e027c0ae851a8357130407d8061035507366ac82be83331e2422c415f8e3e335c038c17900e1044e1b6875280e30a8c08980712059044e038900300e2044c0af835d098206647fc81cb80aa1d6a0ccc0fd0e461ab41ed8419249a1a2c3c88f1d182e3a5a0afc6d700e240ba089c0710dae0d748178759098203f40af901b1ff2028c6e3805506da1ac46d0854d0ac215b47f2831502260fe432285391f9e16ec8278c1703323caa089cda1062a13046e38fe5014615343ac811282bf03f4391815f08aa16dc12f854d09ce0c5417d82ff1b0e2b643aa415f81fa1c8c1af82ff062a1b1c0514113897610b422785ba80e303f40af80710226177c3f991808227057c2a18113098207343ab9122822701c42a1801d02be130407e8723234246943f985df0d0e44a2038c1e501fa01c42ef89a300c24c5412f8189032215842b6836f091e5062038c42b0a86057c0f284c10226072c8688071062a159a0e5c543085603f439186ad03e5044e00e87590396044c19e912282271ab4089442b92b6057c2a1801d098246840f280fd0e4644a433090d50aea0e44052813504ea04849e484750d5e358c322842b089e526a0f2c72328a2495c65285df07220792089c31b021e085407e8723054e1fb494488b51166153496e825f04ea16dc3da835f05fa225415d8b1f02262fb22a1c15f22ce057c36b84c101fa1c8c0518b731b8e10ec2a683150a86171c2738dc71aee434c2ce91268b8f))) (q (ReplayFast.packedGroup 6 0x7449c5898a8293107404886751aba113c0a4801d22de41dc8b591730d5e06f20a4c44f083a024433a809d0292465c8d28b8b1ef600541ab4149813a113c20e80910cea05240e58e71253a10cc29181cf232206e48cf41cf839e0a7c26d81b9022a449a26dc115223d072e22781490396448c8c8919f06e301541b841cb813a113c20e80910cea05240e781cb000e136c1ab82e689b72dbc25d91948397113c0a4809d0396073e88c916b22e6170c1b68553184d072e14f8115223e3d5c8939069009e0ae467387172249052620e80910cea35740a441638b36037412c87990f2a058a0a4c0f9094e1074227809101f2073c030814923223dd42a9804f01ad052620e844f012203e431881cf013a055c0a49085232e386c70e8f7b0aa6013c4ac8ac10212205c25484a50b2a149c2e441498c6205240e584db20ee12ec82d44db809e018435580f900c2107404884db22d62bec76b90c7087e04fc20488771755136e03084bb075a433225dc5590345072e7b58f711e86154c0e5414980c2052483b907d053e154c95482c88293018426b87ed01f210740488149009e12ec8b5900103a2102225dc0610e1a135c07c8675053e124ca4583d3253e1bf42e984a3200e12ec16481d108b615345518412829301843868f6b1ee23c7c2a9814913123dda26bc4ab054a0b2446d85530ab2257c7b890cd10b61c3461f80cd1db905260a483150ece260c4c292d12582348c213414983a21c5c07c8149131604cc18593868813154c5608109102e10cc29185b70811073e0308675232a467c0e78f791ce210cc963900f0956014c64444c78c7a01fa247c4ab12e1113e247844e892b017c5908092891f1c8c6cf446d81fa1c8c2638961095618fa227c41d012203040d0809c870f3c7c069c04f1231030631080d3070e0304227808d000e0d5a227c009223e2dbc02a8b0e8183034c31080c1231e466422784952011030624980c10aa611b4891805508563b8400881c708662d0a236cc9908da01542a9844f091e125602f86fc891f124c33d842b1d320044584841a88db154c7ab804f085611b4227c1f10df90306249911f089e0154958847b01823b72236cfed16263b0a227c05f232207c4803438781a60e1c212c71d15320d021c3d12700aa18748cf40d38c42018407c8631256210b421280d3233a465c1c38ee6885b03e41a040d381f2034c05384a71ee5034e03080f9256218c431080d30e2e522c94f85b7094610b421e8c2d11d22dac96e844f0dfa4642227c7ed0dc21ec437d87d10a4910b67708edd0fda154c9f0895d1d720d7c66540d3a91604040a382df07da034c248442580c246540e78c991ef1073e02781ce873f494494783dc8253016c094409181220e7c8b4801d0d6246321cfc091073e459c216916b0cf6124c6ae91730aa6065e37e8005297e070c2198523032e1092216d1670d6206848ba439f812200741cf842d0d62113c0e49182889f00748c1801d2346465c00e867b0926357455f91a52022014c6739084886f013421f442d8c421ac400e9182879b124c33d801102220a6420d439f85761abc8b742bb803a02720f0c49329160f4c2f186550cae1db45bd409d8d621abc8d04091812202748b481e122ee41ec00e918d230a0aec8c581c98e2e072215dc1430b6e170c1dd911c83c345dc4ad911d0822142c26b8f6f100e401204ec09d0121056e21e81e0813b02740ad916720ee0b148b981bd8822246c0ff94b1000a45c433f8356813b056c04e808d1aba002420881f303fe0fc204ec1bd013a45ec8018b8b099e3db415d8d7f1db102760de8411013a460400e9183194e446c03081fe813b027421841bd86760e7c1e681bd20fd0e7e162839e837b06f41e68fc316263aaa1e6c411123652c40ff800500be0d5c33f900c873f403c4038b8b1ef10b9e84191a5224e3de417385c301250dc62e183ee85cf46941b6912683e7104448d85550dba2aa20adc15b231e45b48bd801d233a256c89081f3201207dc40385b71ee60db4049907e83e7256c26b912082b7056c8b5916708220b9c76b895b22321aac02d81f285cf4b444ad9119087a30b4251881f03e7142c7b5415b83e6056c1e8911a857710f4104843112724b0460d41f382b607cc15d83d1223d0aee39180fd1626104421884c71fda1aac02d850b1e3d07ce0ad81f31752447a0f9c70f18ea00748088e99087a15ec208843112724b4496081e183c230b20adc95b22f2256c030815b0d563b720adc95b01d20a7463a900681671c741614091885a007404880b3089d045602a87428167024405983d1224502ce048842d003a02cc88e84e5231902ce048842d003a045423681f30166460c0ad841081670074059918283e713fc0088351003a07cc80881f10d5507ce00886ab092619ec0f8841b1fda148c655879082b7246c88d94690a1615547b68c131afd02ce88d90030b8612ac62d93e1016646046098c1704b23db43049078812310b408a8091230e056c8bd419981f2037419881d111ae0f320adc0f900c24ac476f80f92332056c804829f08624b0410f831503320bfc38e919b03e64b1c1cf419986be163402792c71ee5056e00e919d09560a7c21882c1098e1c748cd4091812246248be806102b61aac770415b887a08dc0748297053a056c8054171809e108a0adc41105ce) (q (ReplayFast.packedGroup 6 0x75e29e8412823310c445686430cd5034602f81d7099a04640688c9483af017c0eb80d108f5121648d848489b719ec5c740c380be030c05f847e8987029c7c741719d8205c47a94081818a020411241918a0e4f841b54189832238e40c441b1836212ee2f1805f0c9e13349d441b18c9619542bf80fe81cb00e40d8407d8ade1b4403e80e50c62446a072c6d109b601f431b8631097212ea03ec4f101ca346403e40e589e20274072803300a6400a072c4f101c904ae26184c900be125425c812a8a4f0db491b45218b86172a0d1c557034513f61968be109f74ed443e939505ed039607c809d196a039401944f7865a049c5f044f18c6e136a032c4c9092a12e403244db8116135c318856f2239135e04591770116135c26d44e581f22b5226dc6952009135e66a92c71ede013c2a4918c834b069417193608977077402044b5803a45aa24ac169011a2c4a241c4a3039d01c6a2f807109e21a8223cc1c5291634b41a2446d838a36c20bac17511b10e1e1f18386889f03dc9cd440f870609921f8c45b01e10e1e1f98323029507760ee8b391ead0e0626a83578c9a18ac31980fe81330264032427fa9162d2494f4265a53e0f4c08080ab09a9073e02581ce8117008404587211531030600487288117008407e80c122fa0304010809d22f2460c07c8c13223615542e1836d28d218ec95589170dbe2242010c0c1004245f201cc08b0071091e38a85350e71079698a941704bd06c62ef851f0a4216842c3862b127d035e1968ae903fa15341c340cf90c6148201cc05f0bbe074464e89a2804300e40608021019e035a071c4ab09a1035e864841d1db2038c8018bd501ae460c8b380910976265c8c040e38956014c268911b0bbe4c5412f85230a9a13f483c40d7a19235dc8c085591aee46046d0831503c900860608021182e3db435780390e46103c8c08dc722ce00748c1846d2006038c241911a8043030401c840f2302035c024805300aa013c32d900322363db48c185df06ea008412f91670946153414f82c881af030406b803881c7177c25a931481af1c8c1618dc722cd022e2ef808b134500e601c80c122f9034e0538f74807300e406b8c1701a63dc206bc0e3007203048648555182e3db402781b1000a035a0d8d39b15aa400c13f911a81c7038c01c8c17045a3dc20c3c9970121038e06080e30071052e6198b8281cb014c0278f1e81c7305c7b6804f01ca0fc40c39167182e3db4027814b223618f40714187a3021abc0c3917f19e61dca0c3c32d07e210745c1871705fe0d7c565900300be4e6c123802d03b230ca0a5cc171eda013c03080d6805b04cc09d814b005a25d42bf411d80c22d942f08c9c819f305c0c34039818200e48be407d813a00ca01cc0c1007201f488d90c922f2033c02f838122f101f601c80c100fa400c132911a80fb45e488d805509324d7446380e300fa459a071c01d0f22460a03ec05f0c4a0fc45824039818201f401c40cfa006432425580e2807345e431880610d5e107486485550072459c04881b1053e46048648ed920f204fc4c4811d22fe0c541ab4039a30643242aa8ed90d5e10741a0858523021fb483c81e5027e0c5401c84a3019e20945a294a9154e2e0a01cd0c91db241e409f898922fe1c5c5c182ff08fe2a9c01c8b44830f1abc0538f6c8303154c164407d8c62030403e9183200612ac02982a5089e039638e86250586459a03ec631018210741ba809100fa00840b184a322ce460c14f844e80fb06040608018804306040e8806127ce31c403e80e50042061a227c3f105924602204c1d127ce31c49d184f703d90fc68bc855323010f1e27b84fb18e109ee2ac827a870f0d7c5654375865a07444c58861271509fe25582a504fd0dc62aa898886af1e542e2433d89560a9416441cf819a319422341978aa6124c0cb41cb870e10420dec0610df9034e069848483730184a4581010ba602ac0a38df707da1fa4248416780c21c320a4c3c705fd03060a4842502ce113c060867525e202740dc80151ce210cc0de81cb2246467c65391a083974a742918e71086600540e587732349072e5c081cb0aa61fb431d8c09274d072e1f893a6837b464488f9197232a0154247900715824e6c2ac8b6e837319d497881b905ce06f48918371234106f60de83d1225106f62a987ed0c76029c7ab41b9a32241f488f9197232a3dc4247836d092a401a060c1670292113c06086af2332448c8c8919f092601542a9842b1dc20044a6081c682cf0524318809d018219d46ae814901f20184958841d0c62027406081b90cea113c0de9191233e3b8486892e7039e420409f81671ee906f60a480f900c24ac4318809d018206e433a844f037a465c8d290d51dce072c0e7ce71253a10cc44241cba10a04fc2a98f7b02cf013c0b381b5081106f607c84a7089e05240308631013a03040de81cb0dfa420a0e5c44f029218c404e80c1037a03e403092b10372072c2a981cf014e0cf44c487171eed0cf6741833d0249073e0538f42839701847728f7921a6013c2aa813f12ca2b8c0b385b7094606d464e8478837303e4942832d0ce606e411493dd07c20af4189837505ed06f607c8061256241f48ca8f711dba135c0279007273606e48668559024a04fc4c3831502ce128c1148227036a030c9d1808103d906e607c9285065a) (ReplayFast.packedGroup 6 0x170c1b6805517ae25946ae90ec81ab00247ad81b1135d01be07c80f5025a47cc8ed909b21de450c357805515c6128c03788f71f3101be02a8441109a002414081950a56035403743739a1e26ba1b5d44f268e01fa15fc5530aaa3d4a13cc04f1b8905fe1da802c825b0acca0981f7099e4f9c0bf93f7025909361968828810302049cd4239814e3e920f0c6b10671075e04591848363013c0c8c96519462b8a08fc08b023d062609f8dc1087d034619680d082e3013c0b8417d893e03c2016c63700590456182851281a308a4113829704561802061c559130e370c15f40bd887a374a016c341005a4e6c04080bd0186341c08f80d12406451490091fd0fda0db4274852d258a16dc03f828115b23e6a068d39b0102045406891d4822b045406891d8822b03448ed8521226d030e016939b0102030c65b811507a2454a08ad39b0102030c65b802d022a0f448ab4115822a4e6c04080c3196e022c01691e502fa2b642db845506da44e20bec419249a05f403f82811f1d05f62c78f5e81874e6c040802d022a030c0be92310d6206220bec4f102f9030e08a802d01861abc0c4c43109324502061c6af0aa610bc94780c31b462b62061c02d273602040458553085e4a3c20c884d0862017c00c80c3031214242db847d090200ae02a909b00563e62061c4e7062a089c114802f052e182c061418998323da20bed1f3194e44f20bcc04f04f1045605e802d01a3017c33d81e0817b00b49cd8081022a047c06880bd02f2480c8a2920123fa0db43a0845482f34e6c0408d0702f2438c3388ad911ee16dc26685e30bfe333413e86731be2428c464920e82f34a14500867115b223dc24d8293099a340c36740bd81a24e6c04081151a0e00b400c9401052e02f4901914506da203428c40bda73602040688019022a047c01685ef0ce605e48a680bd21463e8c01f920e82f3341c1b590e281a34e6c0408115023e341c01692c701a2480c8a28f9b06da20340b8c28102bd034606892c72736020408a8d07049200b402f948b07a6124c94f85b70bc6128c2ff85fb0a4a124407886fb04fa0a541ce869b0d3e05c43a88225049a0a5c2ab8509122a245c466924d0dca483403f914882e3453405e921321460dcc7d14115805a05c408a8189005a05c408a81792736020456c88f70ce616dc2518191090905e60c4939b0102022c02f867302f2075a08ad39b0102017c0be8cb72916124c94f8673094617e408080f10df61a7c11282970362454c08a921c8363224c205417da7360204045805f253e128ca4585b7092619d413f817d0d6e416483392d320c905f613f8673095905e635781f30a6d05c6124802d27364a140688a0107ea0cb46a6822900322b6447b80bf099a5172068c02d01a104660ca82810b862392068cb13258e017ca4583d30926178c0d885ff0bf602fc292817d0d3e0892016d39b010200b408c811f01a2438c8ea91d1068247649cd80811a0e155c6f88bef0b6e2b64218817118323cea0b8c5291f1a476c0bc91d681a303449cd80810232047c6838341005a017c963805d047205c41f8c0a71f3505c60b8948b0b6e37c211ccd0721e63d2475e82390b11034608c80d1005a438c8e8939b0102341c1a0836b23b10ee63a08fa286d710bc94785572122496433991d681a34e6c0408119023e4b1c0688f9b213a013c14084b107e247fa068c11900ba4b1c9cd80811a0e017ca45849301a216dc22d8adf01e1093682f814321ed05c60538fa2823f135c8c44119805a4e6c040811902e2047c65b90e50682093460b84c282f31c5c0bc424d8816494400c88f70946093208fc02d2736020408c817100be047c0ebd0e909e207ca0dcc6b12451047e1a0802d02324e6c040808b02e2017c0dc8c17023e1abc0f9411f8d5e047a0dcc01911ee2b6425185b70d5e4f84217928f0a12154c876417186824e6c040805f258e0174249929f0372034425181d7086605c465b844a82e34a7c251827f02e233ac29a417182e21abc1b5417182e244221b5c5cf19c10ce602782ec823f0d041dc93cd0e2e2dcc1948321067100b61a0805f27360cb40e8802d06e904669cd808101160d0428386730232047c0c4d39b0102022c65b867108224b440c488f709464394126c3af23c5062620892d1085e260421880190a7a09346a68315031230647d641898ab23474081411f86824e6c040808b0a0e19cc08c841306d6047c47b8ad90dd647c208fd39b0102092402f80191a9a0c8418a8555160a21ec08f81b5031216dc284928f09e210ba209c3412736020404585070ce604642a188f708262b622a1c67306824e6c040808b0a0e0464124805f0032353418a83210a6e1554582887b023e06d40c485b7132514de35783b9885e10c4947853718323cca08cd39b0102017c963805d09264a7c06884a308b603c42d583b90456150c65b854b02323eac90f804f130d152e2c48f4a8a87522c2db854304fe418c67581432219150ea4585b704fe12b44998f3320ce1ab42c444ad8dfa444a19cc4ad067114f62c78f4a86d7443c675836b0ee514e63a786a68a6f14dc5b880a71f2914de1b5877318323d4a29ac0a71e9d141e1968d4d06e913c635891f283af19fc0eb408180be133c1598081157d121695691f087e34b1c02e849301a231e41f84413894616dc0c8c4850321))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4092823920a21abc25c8f2f009e0a04100824d1fd108e60298203888e494421f928f092619ec1ee8005038e152c20d420195c62c945d041518bce07ca092c19700d1034633d8493073e19bc178871704ca1fa40028605083502be2a9807989ba0c541d140778aae3402038c98f179a01c2034c0d100d2408c1629031254640ec3589039085e4a3c03b85570a1251a42db83bb1fe501de7ef80f5065a01dc2538f2480ef013c5cb4069898201a2038c36f089a263c988862d1ae602bc2d3807900f501a6068815100d2409403b832702a2409403b9029205e40b42a48ac901f201c47e38e9d09fa3f742ab8125062a13ec1144077a05e40a435690271b52102c20c9279127223344bd924d047240b43f68077066640ac100871706021eb47ee8df10aae170c1018ff1062a03e45b94239a05e0cbc1a0822901f20a5c5fb8ff080d311b4068806902a30d1c55692a3204a06cc7ee902d0aae409c81486af060e0e8c307902a81a305441f080d104710b061b6815e84731d2c90140d187c205440688625058a476c8718b2d085a44da068c3e101a2054411c874b23b508e6160823901ea0cb45b983ff010b19d404243b5a6ae4842042c493010908e616080b507fe19cc11c85070d620ed40538f48876b1ac459684048473014c11c850707f50b06160814fa67a0cb411484b9179a124c26d80ab27ae11ec23b8b2317a60014990814f15d10b0625c83b500c21d2c90982c121f512b69ab8264876b0ed41fd83b5006510160538f5c87f734143589213229e0fec2ab85b7080a124c6a843fba4262bcc87d43e18982034606881511a0e0cea160cfa500962c8457940d182a212b4236832701a247948ef91e3054a12fc1608281094623dc7c743278e3a0cbc6f993e904524ed41f0887d064e184c17c40d188da4bdc338871707f6034423c90ec81a306ac27b828101a24d6c27e90e881a3014c0d582a50ade03d4068456fa1de3d1c30882c087f715bc8f891f50d5e0fec7cb8ad9093616dc35b90988adf06ac0298695014e2bcc3a08f9289ef014c41484bf065a43a2256c15100d206ac19d447981ea13f2034c1a500d1112e07a832d0959054622586d1098252d436c81b3254618c413591d121c64764028855715e613742db831515b24df40a88f8c88972ab419d844b0d5e481413f91e688971abc1838631089611e48f7826b23be0d1c1d181b30add112e318844b23de09ac8ef8347074613dc2b7d1f1062a21c4874444b84fe12e4225439f8a4a02ac1cf4479871a1212042c479010915b63a591968acf46042b0d2d30aa6128c64b423b91de261411d454f8d622e0486a454b8866152a2a1c55528d114f608885430a79152e29185178006322448e85168a8752fc555849327621914333453d83420e0ca5f8aab09260e7c9d886050fd2069c1f681468a6f01542de4515890e305a242c111002252fc5558493073e121428a93b08a6b0124355452d80c22d42290d2d1130208ea289c45d193d141e030826489af1ac478a423b8aa64e4c11d936484cb135c13244e78da210740d081f1081d138621e861e89af4a7c08087090e0a1bb457f44cd8d624792256c2290726153c0aa864d0b4e3152042c0850451127e03e8434819f177c067403b80761eea067c715019e39f223cc705171d01a633d8493068a01a4292427f9b2a11b433d847909260d1400281c7289a09fa22ac6d523a9112e2258454890b04443f0839e8897014c140844b079622ac4638cf10c82481222ac05300823e7a225c6d51e05049e0938228882b153466f441380fa402a1dac04b00a23d721b9c07d210109fe1798da6849301140bc41ff81164622096c6af0d6248ba040c12d010100b631b802d03fe1b6404041ff83fe00b4124863123be15bc89c4249805a2ab402f8cd5060e124ca4581ed073e1f943e0930127860c8418941ff805a1b6404081fe84071d9c4bd840a83ff07fc1da802d060e09241a086310366080c13f920b0ade453213fc05f0aae09fc357920524121af4850427f8c62104448d85090b6e2b64a45880d09c23e32101c63121ea42ec357805509c2104c87141ff805a1b6404083b5068200b402f830703fe09fc357922d06e6080c8f843738d5e0d045e691f12916124c17590b284ff18c44bf8341009e01547b392c7228107fe02f86310682105435781ff04060eb402a83728407017c33d827f2916124c25682eb20c507fe20a86af00be1c846678bcd0f5a0c04225820303fe22aa225c27d0502112c6648f928897522c3e08490882b017c20a441380be4b1c33d948b09263d4479982eb8b6e1ada124c3410e4209241758b72876b00b41da86d9010205e21dac08b005a1c8454c8080812b18347048094873f12446fb8524873b0a0430d41bf837e3e521b9c6af227905fe045817980fa4622037c42f073e102a016c637005a04b40378cb702fe00b403780f902f2075e02a913882f300b403781d701f202341b98abb23fa45141b681791aba48020bcc45509d216dc9628ad902f23e6a1b9c06f1576480a0d8c07d2321047e65b8032823301f48be406f8c6e01ba060c07d234101be016812d023e03e407a808d02fe01bc06091d521c644dc1b685c327d603566ae91d8818304b406a80f5011a0dcc6ae83cf0181035607c80d5227a3e4c08c909681ab03e407a808d01aa) (q (ReplayFast.packedGroup 6 0x19c54c807880d30d1c0344079865e1c7462e82ff296a1894a08837d0efe4b7c1f183e50562169445085811bce18ac34e86f680d300ac801802b230213fc01e802b00f201a404280610a2502162a9911b0d32460a034c02b00a213040348079807a00ac0d990c90056014401e80790c6202bc88d4079898206cc67a8631223a01e4865403d805600f4803900f00a24a8c01590110d62072480686d1086a154c4c48fc2807b00ac01e919500e2014406b919700a61ac405a90cd065a08a414b851906da447c0b38084816b00ac02980d7016a034488f40b5805646142ac80d7232e1ac40e4919306da021405a918f0c2e154206bc9ab25e100f603880d7007a00ac95184b905cd00f6038803d01af4a8c068c0f900c24ac425640698e96463201ec069007a19d497880b500e200ac2258cf5216e1a6486a4069807a19d4978807100560ffc0ee850300d100f6038805101ae4a8c06880110056072408280e301ea0cb45e68227045200f41c941058056124ca5f814f038610cc86585230a9d038e86590b7194e435206bc07125460344015851503ba01a4008867b0926044455594bf0aba2dea034d11d00d24632068d2a300e20214028407189820146015841300a201c4015917c80ff027419d4071805601f2028c02b01160144038802b02fd01c6015846d08f2049c03e81b106e60c5477090d1233e014c5db405180e205e2015c02b1aee00ac4ad80d100a201fc81786b1086212647f8407f81a20144015872301fa032c32d8cff009240a435782ed1e4501660f08f2480a300ac6bb802b0e4610ec015805900a2034402980331b8e032c03bc6b121dd0146015805900ee034406580510a9a156412f85b7228213d41b691f880a31c8c33780cb00a201fc39180fd08224b4421384a311ee450c0f083e680ff1ac48a14075808a097c71381e480a3014407140598056256c01580fd0682014c015805900ee1c8c07e807f01ae041419680750f590416391810521d1035ea2880d7020e430c6ef90c4820f0494877848f21d901fe39180fd260617743899403034220d421487cf0a9a01fc1af8acb21d101660158d7700b1038e39180fd09ba0c543d4807583fa3174180837d0ae60efc68640598056256c03b802b0e4603f402c854d0ab2500c03a80e3024a47c203ad403020d0166a2880530e4601640898075020a44f203ac125020647cc1b6817100ea3e4a092c7230209044e25582a528a623a49748c8f020e0cf4273914280b3043c39180fd008a4c0c2ee871319fe500c0d08429106a4fc43e7847700b20c1c1af86c50e7e2b2c8f8913d23ce3e4c8f781b70f120a045f24107a28204160228383081e19ec24980050386385c055829880ef01dc0158dc7008a438c068c621005501de015807701a20414033c32f03fa52d446787d70e4610ec337837d066a0ac496f877f00ce2282082c0530e4603f4022810508761ac48a6836d09ea0bb41dc4105808a032c90940d180561c8c21d802b00ee03443918045020a4a8489b41058e4619bc022810506da1ac427a81710b6e0f9c02d8bf0820b4a848ed40d18eb2032e0a28dc7008a17740f293f11002207203fc6050f5a1d24465407780ee00ac022807f1b8e438a03fc02b008a04a46e390f50daa3d2203bc02b00ee256c0228d0700fe44dc8a48129054a14ac7ae407f80a601141e588c701960a0425f807f2419032e02280cb23aa04a47cf40cb80a60f2c46384d10226128c47b8fa480ef03f40228cff034211547c6407591d623da039c0551fad01a61b6807680570344034802b204a01cc03a862521ca18c4a5a913901c6477a039d1e300e601d63a591e480e718c489c81b321ca156403c402b81a201a40158073084a40b2039c55300e601d47ee80f5065a2dcc11387170456041a03ad02f0d620542039cd931b2e18c47f88ac900e606cc7ee8af315c62e840cd85e880e718c4564868c805700ac2128068805703440158068808706a47c8402b808600ac03085130e9647e2015c05300664d5c01586b123f100ae02984451096111c92880030aa6042464f9393102e49b402d84a30b6e1ac46bd802a80874bc40d98053079e205c2db843f251e141422292791096000c4ac8ac1160a128c219800500b611dc24083e707fa0a04a5084af00ea01cc11581050196010c75741038d5e13c2068c06901a20494081867b25e241143588431258a004428a84e5175e01fc7fa4103820633541a04103802202d40ef867b25e24d5c24984e5029e52fc0e18e1708661bec08191012206441487e857b0f124f2a081c1030d6210c4583848922ad040e91191590b32040a0efc0b500221aac1cf849309721394a5f8049038610cc30281df040232dc13281f11f520ccc87f4265996e0992100c4930bb2520423b412580d2080417840858cf64d5c0428124864f11ac0558e1685e3034403492a3196e0bc425c8f27009e0c9c7f08333865a2e5a193c4b91e4e013c33d8d5d20862ebc74f9045083a1564263861b1fea40f428387171b3d0bc606892a300a6047a132c43108224b44244915316fe455a068c0d100d214d4101424d8d5e1ac48b040d180d208040684239882214842174201840202166df83ff010a367a100c1c9083a4a8c33d8125895a124c00281c3082e2aac9f781a681a301a40928997083a034419783a2824b) (ReplayFast.packedGroup 6 0x43605980a5026a3e640278003021a002404691db04d73574132c3cf1609061e1e5811fa3e61ccc33682c2821b043433e80a50e5a151c09a8215042208ac0548187205d043633e80b3014a04d4180826b0a1e250491d925106120c343968d5d021a0fd408f902f015208ac0e591db1dfe056c8f6411f89ca047a052ccd5026a02cc132939b04e20294101920c84e3014c65d426b9f7a3e9474882991ea909963418232826b02cc3588135011a03e41388211042608ac13e8265047a013c18b8003058224744d7906b04d62dc489f42a58a6e1d6a138c13501ea03e43588301054a08f40278abb04e10a96059813504cb03d407c808d0d6200cc1328055009e07760938f40830f084c14782110842017c93381f7157e133c1c48585030e1cbc23383e307aa0d6c2da82f71862176c0ee4187854a39940c3427b9d0a3e5c7a3827b1f1905667428f4702b23e4213cc6b1014e3e4a125c6b11e3a149c7954197849610c438881971f9d092e3888f18839301540278f34831b105c0c6841a826b1ac43a6411f83ee2afc26782b50bfa1be440185e281db07dc2db80e982863e52059caf510ba02ca023c00f0d063654226849524822e2458b85ad008e03b2059c0b3001e1cb407491e524423ebc34181f52432092c8ac850b12aa35749118789297e124c219841b1c2e1bec34740e981d21cb4173875a81d302cc00780f927361ac4124800f01f24e6c39686830d621c440538f26816709e4260872d016647947d7921d009e0292059c72d01660b9c260811e81671cb42608cb701f2018416380ad1f1e0724027829f016603a409a414f80c2053a13cc72d04f2479434180170496456426f8233243909e635882790e5a0fc213cc2790d621cb403082d681b3074c06c414f8cfa005c03a8493029e0d4420d83490bf21fea13cc72d0d6209e41e88f5e85cf01540278f5e85af08042614135a3c6477471f8e3b042a143c09a923b23be03440ef90252592120a163c2011de9094e1848252854b19dc18482550421028e21f844702be21bc42180a28537005c3418126853314a41b28b7084bf3a2479e825f1f590a1e7938f191e360dc4796409f8cfa027a141d46503a251ba12fc31b0c450436144934a8087010c742409f87ea0a3404f4093809a10dc560886f0a9a065413a825f0a4616dc08683bd012509c67c6913721c63bcc16b909084cb203401941dd86fa0fac0ee425180aa09c20eec37d061a0772071d3151072038a125c0610401033e03080ce825f4e6c032812f1a8909260d8803281bf0d442498aab297e106c2a283490cae4c843f1846b08ee037c292423980a614da11bc055009e3d6a0bac43d0a6104162678abf03ee04140ba4235802e08ce2498aab00ea52fc193841a842f169c5ec40d1a5ee133c0fb8d1116b60a5c3138b9b0ed20342105c0f315a9080624983d883e3479468a91f8826b013c1e5895f118e22dc358829f1a5e32443f6851911b608cc11a82830dc60da409a41e58ede143435084970b65077e03081df08fd048e267812283bf176c09141dd87da0e5c10541cf95e63f720e5cb2b0f3e05920e4c4c123bd01ce0298072836f014c0278f1a8363014c0278f2283530a1c107419b879e14220cbd2c52582013c1634187851a09420bcc31b0755059e2f2869282bb0e7ca0a83ed0fd105461178588829f127422b81c6824f102c217928f24a22ff2089c62f1a89044674882371f69043e022853c820f090c14d41058cba0f1a071c04503c9035e0798374807303cc01c40c1805a45aa015c1f9005500b6016803c815f16a41794027916e4c1200fc01f200600f400f9001003a007c80886b1004e401425c81ca804f007c20e849e803f009c01e801f00d345a403e84c122dd007e01e8069005200742608069013a1c5c03e80c1053a014c28c83cb06da007c07c912280ff19fc0b44069803a01a4013807f22ed01a6034807f898201fa056c4c1068a07140d38db1028e0e7c1f68dfe80d300f4048802700ea05e2013c027083a00f4014c6730121009e013803d22ce02bc0148069007a12d2014c03d004e00a40cb9172805310e40574027803a02ba012c54d062a1114420844125d20334012841f0052009c10b813d063e02b2012c3150096111442080cd039e14fc10b81b51a7e0092065c919116e032c2518b5b1cc21da414b80d1a6d60592065c4470e0a32242198cd10d460a5c3b487d4815f107401e8187007a107404880af00d24604045856d04721ac48c140b589961c143388165165616bc5938c31196625da057c03d083a024403a808a810b1c6c337808504961974245819c810b14cc206819c80f30114008853c80eb124c3828e29020200140e140718ab205745834069807a019e391804500a34bdc048403d80a2019c162803c80cf1884028c02b2006019c034802b015e0144038918480a300ac03480af00a2371c03c405180ea01a4015806700a202bc0424075815e019c015804502f2014c022810f12b64474065918d0d620db403a40af80ce01a401591790116371c86480fd0e4646044ad911b0196460c35884311b3221ec96880ae80eb1d0c27a82970b6e01d2057c3af15fa128c18a82ff18ba50446eb837c80f3433402290ca80cf01e4034802b00ce09240d8406780f201a40158067010b13048c240798056022c20e871d085a))) (q (ReplayFast.packedGroup 6 0x19c0318d7f0e3a022421883db081610449608d351a723aec77c925112361eac2aa8aa912e650fc28484a9094a16542dc92ee81131aec72f8e5b21de3bfc044899723d9019e35d871d00ce017c0f940c38d76003c8ef80c301ba0c040b191dd0462191c3d540c38e3a030c6bf8ef5045e34bc45b8847132e044a061c2b91f1d02de38e86bb1aba02dc06180dd066209640ed839500a20efc156846307e9030e02f80e51afe030a072c05f0d7607cc03340c387b607cc75d40b7973a1c7419c8f8e814b0004205822b24a2345c331408582e23e42033c0671e8d00860078039010a46048bb802922f2008410a801d099e02448c1856103be446a042c71d036d01463bc8b0d06f900e601482c5010a4b1c589803900a2029c7d18e871e7608bc05b8fa107ce4d52028cb8b1626017c02880a5053e1bf4747822f043622dc968891b07b9029637e8fb680a31aec0fb80bf0b6e0afc4a440399626017c01c8f9b1e0208bc6fe872723f900e658986bb01ca013c11680510e2e030c05f803924390146116804f0d76029405f804f1e1208bc028403985b200e2072c05f0d763eb47d78e89045e124c94f8abf09463ea414f83c11a5d029605282810b060a047868ebf08c2246425b88b713060f2478340c3814a0a040a88f0b09623ac2042c00f18ea05fa028c1711b0a165a01cd21b21522e547d4402981fa00e40288383005202140678b9d07a244dc6bf81952279021638a80e5046e00ca033c1e121dd00a600782150051009e18d8919004e030a01cc051001e1c8c00e805f010a019c0ac8d7f1b36061c091819f053e003c00e84310d164b049628f971f3237745fb8f4700723d6a0acc0670e46066c0ac8b9d032e065639183db1dfa2aec27189b700723aea0acc067001e00743918159033e1a2c0ca41598e46003c00e806702b2017c6cd812280cf003c10a8066810b1c8c0df800f003a2c4c39181a903460c540948c7507b602120dfc00f042a367c04841878d7610c4456818709b207848f641879f2a3ce45778f9082b3003c10a84f3049d02162188187258231847464051a90a03f438d8051036e35fc38d949506720f9a028c08500a2003c00e871b1916068c18a815907b626da0acc3ab02b10146007871b00a106de0078051842a0142042c71b079a02120d4c2e500be177c28f8533054d0216007805f010a05fc38d83d701fa04a4019804f00aa0f6c74041a381fa1002042d495011a02120cfd1f303c23e4a0cdc3db1de5065e1ed8ef8804300848bb4195801e3e4c74286651ed9061e1ed868b03c23c520adc00f0031056655d8ef2829f0f7c6f58596826b03dc60b412f832a227c220412ba90a47e208fc0a9207503661bc80d8822f0d64106403b8d06004c0638291094200ec142400f9ace003a088c0f50221027e33e825301ea02cc692809e82273bd48ee909323a22f7c872411186121942086c013035102ce1bb832b132902960528f9a808f011c75740a584be3d2a02ec0ad002e08040a78064801f217400740479df63bcca588efc801f2bd400740358732195408b4025802e335401a400f8e5a009402e8047014a003c1388318801f009402e80a5001e1394059866d19ad02ce3588711054902963968047001e4e6c151823c80bb0094059805d014a043464981110cfa003c0cb4111801e4e6c557808d21222f8c83581c92136425c2a1891b0e650436052805d004a003c0598111021a426a088d39b03ee2abc8488be30b6e07244b240a580ba009400780b30222029408982710796061a052c05d022202cc012867d0e5a003c0528d5d04e2047a088c05d004a02cc088810d0227003c9cd808d047a013c00183cb123a1ccc8ea935b16e247ba088c0b300ba0094007810d014b017c9cd81f724ce023411e85b71aba013c2d180a481db52fc249857880cb1a0c249839f0836381c0cf405d8166009439681f500ba1a0c0078d5d00ca09c434194bf092614b4219841b1c2e17e437d84770946000c6448957240e484c347878924210196007835080bb1d6c3588683001e1cb40248053009e499c03280f900ba0442032c04f00aa1ac40ee880c804b009403280ad026a0094056831880cb1d6c03281b10c6e0092032cac30d6202cc012801700ca00cc260805300aa013c07685371e5e082c0d181b680cb04bc9cd8aaf0256044c03240ed9ec62abc7954025804a005c076909b01da009400b86b10066013c79c40ed804a02cc07680170e5a04d4561811e826b013c7cc411f800624748fb91db0a5207c2076c0ed0166009400b8007023e04d43ad804f0d623e5c0df8f8c826b005c00380dd061a1d6c02a804f066203740d88f5b13160a0c2b58bd8823f047c3ad804f04f63e4a08fc11f009e265c0ac8f8c823f1c74161827881db02cc0128017000a1cb456180ec82230a1c79240ed81da02fc086c1b10eb502fe08281f7157e076c2fe80bf097503b6358810d00a6013c0768f22821b000c1e5891d116e02942db81f7021a47648118de121c504360018264814b2f1c0cd91d6804b04d4052909b014a04d408680f5273609c41e5811f0cfa04d4052810d01ea4e6c059902f0152382c6ae80f5273609c41e588b70006255c48e88ef061240bc0548dbd0456072c08891db1dfe056c01292592455043605281351f32013c1e5810d030f061c8f9808d0e65) (q (ReplayFast.packedGroup 6 0x19bc1228b2b02ca50b42d7879f08ca1da425e8b5a81ab4cf461b8cfd064a089a069c03f1ace034c16e80a481a7359c33e803f10ba4d5c20380c30d623bfa061c4c10cfa08d2052c6af09ad01e636c93030399012e16e802c807f1ac401f804b00f202947768ca11d89029604b912b013244ba04bcca10dfe46a203ccef1238a02648d9404b807e1ac40258ef12366062c89a404b812e130401f804b00e3469c37f912c8097025c01f8631009644aa01fc09700f21304358803f0cf20c1c1d48ef1236646f48e7801101d900fe04b807909821ac405291b31dd2469c03881f7173a16dc7be91af09fe421c95f803f0bd2459c04f90d680e313048d391af1dd2404c061866d011a19f433891ab00e246c460b91671efa12bc18080dd05f6435c18a83c280e3459c038908681871ac497891b2814b025c052809700f2012e2498abf09fe326435892a31f16012c81040a58cf6130435892f1237901e604b84c10d62029463180b700f23bac04c91a6816f47340d091ae80f31c9405b8ef1236601d403c40b7834217742f5908703ee3df48098b0b11562e54a2d801e814b1ac48d492a32389026e26086b1237a46d43898cff17aa148c7bf8145098219f433c801f23722e4484440998022124c167810e812f025c35791ad0d5e026435891cb071a124c167848481331abc35891cb034246b204bc6af1ddd02162608085015a0d143a3839e811308c41178f12810b02b41c880299b2a00a2038c52900e1012e025820280ff1514a07932108ed01ee13e836a80e7003c8c386bb240d01c61828e21296101b603e916e80c7162c6c6853080b311f4a1d847a808f19048db4041917611f201bcd95015a00a61e98653068900360068fef00963d62006c04d12f10006014800d006e011c25c8001112e2b240204047801a00a401b8001112e12e4019805504da307489d40018972003c31b803300a63744000404180820cec0364037806e00a40068059008e0e3403182810d160d8c036c4c12051018e023838d06763c8a02cc00d005200dc0538047071a13047c9829f183a164c7c84047808e016411784c10b1219947c94059814e3a12023c04700b208bc2188001190901660538059067639fa02cce8b099239a2023c26d006500de006802909821aec0228063008e225c01b91e523be114489c40478982011409884c1008a344c24a804700b21a2481e4047846219a46fe804680c7003401484c1008a018c8ef86651de9018e006802909720114031822f0cca16247d44063808a01b201bcd13112e003c10a807f262205a4336808d029200dc03d833f01ce096a02cc0451f1e344c7d3404781523c9a014c00d001e130401484b9023100a6260800f00fa034a013c59707d215ca010c0a71e51003601080270676003c00f86bb042a40bc811800d204a00a48138997205a154c0238c1120520b2425188f70d163c8a023c997205a154c81785611fe210440ef92d126f100a6007801f001a409426c84111e464b4447b805b03e6128c7ee8c2d01ea305c56b400d8e4603f44ad8ac91fe2003497b9026801b003c00f86bb205e0db426c815f08220f6c791827d111e3a7456c805b001a126c04b85b711a1009e010833b001e007c0138029008e40d414f8c990a563c92023c00f003e1aec64c8f2509b240cc01cd35700e900a6007801f0d76009c81d872301fa04a402c4027804e001c04680fd01f203d42088abb25a2246c30a8bfd00e5009e007801f0d7618840138abb04e209b41ff904c804f00a401380390e3a1c5c007801f041249e424982cf008e0a0470c92e0808f32647938f2f037a092a01cc027001e007c0f083db1932124c1678e7e804f009c38e8717007100a6007801f0d7600a438e871700ea00e6208891b007240f47e6904b2962412201cc00f003e09b455d40299b3e009e007801f0412078493c802719323ca2013c2310e620ec2010c0390d760084046802901f203d466a8063004e476c89b90e30b86015457980d4804f03d40468009004e1264135402781f226bc013823704d202944db402781f226bc00480270082011c89e406381f2023400491d116d244e402a80271aba478a023c08d1aba07dc27c8c66807300840468029001e03e40bf803922ee45e488d801d1aba159c8c14039801e05fc07c808d000e085400e81bf100e07dc26780910e2e4a442fc86290131008601480390042011c03191d5053e1a2c7c68d7f0ac63bca031c047014e2e747c6405198ba0bfc09d898b03b20df2023c05100c601c40428d7f011210c420892c11236026c34b885118c208bc7638315008e2c344c582171705026e1348ef88113022434b822f1d76138c77e4089a3e243a40bc8ef8810b029c35d8431258210645b58f971f323e4c2a98b43053e1fb422c86970f5610cc3718787045622f47c84071973a1aec031807103b602fc14b82ad056a006c20c8431249a4b0410f831502962c040fb85b701d205ba038c4cf0d76018c02f81f321da43bc7a3856109b242e40ef90e680c7478c03191df053e1a2c03840638d76018c87281db052e14ac038cf8f1afe158c77a40678b8209da031c6bb23ca0c6c1d891dd173a01c47c7866d03c1014635d800f0e3a02dc061806301ba0cc412c839506be01440b180671afe2f640cc941124c5019e042823109b21a5c7c940638136) (ReplayFast.packedGroup 6 0x4cc09d938706aa045a01fd455167900660d9804700e6006401f800500d611c406c8b15092206842ad406b80e6006401f8005008e03bc06c867b09262aac0e18b1500fd00fe0398019007e03643f087e50e4203d4a4582010f820bf417f8323062500fe0398019008e124406c4019808e02d401f801908fa11ec087866f011a002a01fc0b5157e011c05c830700e60214008801b000a016c06f872125e2335c1f3801f016611dc25e80eb016e01ac0658281257e00fa059c05b008e02e497883e70166004400d8073000a037c05a8abf060e02142e8847501761b342348709056e151c95f81ad0df22a94566826f0f8a221a05dc6b315ed02d605a847308e2017c024849b0926120403980110e424bc466b86bf0d6a0f9c00f87cd0dea0d7c14b828104e6231c4278c7f202502d69338019808e032c0678011003602d424d8d67003102d602380cb019e0214008801b175a2afc23d847d1566043c0b98cd704ba02ec36684690dd21f2405a814d02a6192205ac0470172033c03980b48177004400d8bad0172021423d847d021e335c12e8abf156605cc33784cb019e0c1c03987e50d661ee41c586f30176353c07285a70169039600380a102760d3c18993c2819f19ec249849108364a8400287bd2915032e02380b9060e039406580cf253e001406f40cf808e02e418380e50196021408285d90ba215042d685a1019e2afc05040cf808e02e4183808501ca032c08285d10a8216ac2d0836711ee13040398473019d041618380e503ee11dc24b85410c9a16b42d080a081cb33542a340cb8982011c05c84cb097a032c03984cf010a04143368719021e2b6407287e302e604462d680a081cb124407286ce821f19b42378cc0820b011c05c83072542151a072c471019d032e3958a8f11f220c205cc5dd0e3e03dc077929b0a3e140426584bd11f202de16886cc808f01cc3d280850196002402f805b008e06842ee8713280615c42918565186202e406c81af03d2516c0a2801f210e0f9c8958b91016d02e602380cb0e3e017c66b803c808f032c02f804701ca00f2023c0cb00be0124002827d00e602e433d8493297e106c219852301be1dac07980470da611b42db80af08ed03ce35791c0808f4d7428b88c7008d03a6357913281bf19ec008801b098232bc06f40b981ca032c02d800901d20b7c05c40e98196017c00f805b001202e402483f305a60b6c357807304fa00448d68bd106ba0c1c0e591aa8197021410e80cb05120b4c16f828b01d2522c29287bd254103a6357802d00e646b4016807309822f4406740cb843a01cc065885d15b2326401685b7060e46a4042912b00aa4afc36940cb8196039639080b302220a32067c237234e043c8d440cb81ea02e649782948113022435681fe812f004411786b104d2047a042c631010a004404b809d12b6006c05c80d102061ac43578011193212cc7dc4085812e032c01e8011003e130431886b1010a46f4354903a810b1ac44ad9357012e032c01e801f0c62018406791c5239a46cc33d8085211d033e0088097019609a400f40cb8022006c5ce81048173035c01e4097819e018404b80f315aa217405c867d0bc207bc065811d28fe07440ea81d301ca13540f2866f034a1b2468587bf031d039667e837907ea1f9498986e90f950376027827101023ee2067c6b101e6025c030820110ba004408181ab1f32476c02780cf23ca0eb4001844523f204ac582884101ba153419b843d23d9033e00880cf127e0374251842323d9025e03080e910ba004400d810501ca01c6260885d001e080433e815725f201c404b81b1021f0eb48d840e980c2003c10080d98d5e46b2065c01301e60a2414780d9051902e603080e916ca080405c834d06b2032c1a9834304aa090400780f3026e0c742b481ef0946055c0088071235606c421140ed8d624712074c0b904820396007820101a71ac48d940d18d5e1ac48e540cb81e62c3205cc00f018e080494186af0d6246cc0798011003632842f081ef16ca0474a3f84a3092e06d40e881d501720fe40a680b5203614fc7c240b58022006c26080b5060e119c2a392bf15ba2af461e40a5892614cc078408981164632042d48b09260baa039c00f003900fe54e8c6a802300fc007801d0021009e9ab812c80231ac4008802700e63bfc1c18f1680e71ac404c8c6323ed00e607b8246804f1c9400886b1007e003c01380a51dce3bfc75a807501120c14789826d0ae5009e3588099001e460c01c91f9292a322c38d808d0ce2450c8f680550462009a01cc6b1013200e40b591ec807301148ed800f230614741d98f99026a43ba008c6b1007e003c01c801123060bd400f40118d621abc0088cb723e6034c04280530406341a008c6b10982034406584930cf6326400882cf256a09c420d84330a4601cc826851d1e6101ce1e588b70d620a7432f92190a2e01ca065c6b101a2130481791e523b6032c02d88f709362b6425185b7255a04ac31691f70d6e426a065c0530d623e6422e851d23da19c497b823b019647e2068cb9d05ea3e6428e804f23da0f2c45b80d081a747cc17a9052807300fc05286b101a63c4c01c8efe81a71ac40078ee70a3a3a4464c8efe807f00fc069802d007a2f0c01f80d3005a00f404080e50205039e35781b881cb026410c80a481bb130433e885d080e)))) (q (q (ReplayFast.packedGroup 6 0x268c7968ffb0106412421e80928107009c820902b00ba01d409240278106415c013901d205600f434192f920aa005c100849304fe52fc024841b206e10cc6e485230aa641245c0842b1fce027c7524083a0561e940488fe70112003c00b901d0d82124c0418064811313fc008802d01110246048801f00221e9404b9037053640aa04bc0ad20550246008802b0113000480e4085857a1c2c352407f887a0eda039c07f00c201cc00f8201202501fe0088045202a1044039801f10ba003448c40738e46318c80e8073202501de0088aba80e70044022901500e6407c104893901323a6c6cf84e1203101ce03980fb00e23fba039cfc500e601140c28fdb202a3a6c38d9013094e3c84027850f088a01dc4219279003e26d45ca9019105e407203bc011088a21ac341801701462a241af852318720702039c099202501c602a801880d308e4019405d84c200446d58032804f003c35d801e803b090c6a340198066004600e801900220174013807100d21c8497b807725e219ec03f90d723561554039842a80ff01a401392f10cf60174038801d0982469a03bc0690c62017401380710982007403b91b5225a03f404d407780ba009c0388069003a01dc978867b235101de03480fd2806153467f81a100ba009c26080710e424bdc048801d002246ac1ce8f7c80d301740138071003a01dc03480ed0e464a84069407780ba009c03884c1003a1ac48de406980ee0174013807100d200740c88ba1000a10cca5f80d280ef01740138071003a00640584071810200f2013c05d003a009c068802d0e464a84081402780ba009c0168bc30079009e318805d003a004403880e900ee06840798c9900e6254c607800307964a3c47788ab00fe009c35794a1155a2c4203bc01d01b101766b3805d0022006c649935701861ac484d405d8cfa4bc402e4071803a006435790dc80bb004400c805d19d6006c9ab80c300ed017604b807126ae13fc02e810280e319f40388d5d012e004442e801b09824d5c0618089087e4a3c04292590d6247da042c5550aae4762038c09709fe19f400e801900d2034421f84c11aba4a3c0388afb26ae021492c94692399025e42e80ab002219f400c8d5d015e32dc022872312b6341c6a5824d012e039c02f843d0856108c3c9809309560502057c67d0022006c33793570e46030c26640ab811201a2054c67d0422084c1478c36813b19f40028211042608a412082b10519025e100810281131abc35880dc80e30074030820101b2034c0308e0500e1021600e86b1226901fe00e867b034203cc1ee800517f901ce034801d00a6015402780731e423d64702895280e700745fd88f701d2133c7f74069803a0344358805300d22e748104069803a1ac40278f8a804f01a400ec073003a1aec01386b1214a01fc00e40738022007411786bb098218dc0548792803b003c00e807309820272039c00f003e007404484cf157e07dc2fe8215010a0242013c00f004e0aec013800f003e085403984c103ee133c55f80910bfa02164cb81df0165009e00c80110d76009c67584c104d23412013c08500221aec0138cb7098209a405b4027802204fc11786bb12da1ac4134802709820ed2042c95b008a004411786bb0d62053c02a8269229d01fe134801080b301140fd802c8083371c01640198022006c00c8041000a002402f80590cf6124c0e18aab038e025c055846b010a01d4337838108ee144403f40858032016402080050926070c0e380ab0012004400d865306ae07ac04240ab8926195c32780ab09da069c1c18de2812f01642498041000a071c0e1867b00120064008801b1b2a11b40e280ad015e194c042c2cb08ed016600c81ab00b1020e33e80d519ae0a3c62c40598082017c02c803d0cfa0064002810301aa0a3c186821280b3006402c800f01a50166008804100b6006402f8049010a007c02c86b1211e3e2c81091350502033409740598082017c00f8019012d010600c8011003601640208abf01022e7405f849301a6056c22740418082020c24680b90c8a159413a8085008202e42ea8083091a19142b280f7022102e60418497010a016402080f708fe132c0b985650222146a041c08500b201040ce856501ee11ec26580a1008201640ce80f70171010602c8019010a032c23d847d008212f432a876d010617fc0674083810600f400c80bb01a5033e260867b0a4a1c145bd40bb8106007c00c80bb00b1032e041801f007a016426080190926025c06940bb8982025a041c05900320214008801b001e19f41008cd701a64cf406a83eb051e02ec24b80cb0d922f84376847f120e2d9c2f1864d02aa03fc09c800701062792065c019001e080406980bb092e016406a828f267a335c33e80850022006c35c83a10426083400380cb08fe132c0f1804701061ddc37940cb88de1cf42f140bb80b20064042847d008217fc01680d50cfa0a3c36740b98e464f2205bc6b1240502ce3388b5b1cca189c2f194951011016600c80591a0e00dc081405981660064042841d020619ec249929f00b213bc32b8177020214ec02040b38032040c00c80850022124ca458201006e07b404e8d07016602dc020802d0eda17fc0be80d1092210cc117827d278e4f7a05bd48b09260e0c17284530c8a040407880b588b60572059c44f06a101ae2628b62808f) (q (ReplayFast.packedGroup 6 0x8c03880fd00aa00b400386c1004a03d407c83010622002482c90bd00224302004c0fd00aa00b41888301004601c400386c1004a03e404685570012456c837852924b2244c435892307ee3b32004c0fd00aa00b41888301004601c401280f9001244fc93680a2802314a4051400980aa03f40168d5905d20c3403d808d000e0024107822304fa0a5c157802100a6019a004c05501fa00b46ac82e9061a01ec1888301004601c401280f9011a001c004822b048608140088ed120e201fc8a58059045210cc1578bdd011e15f2011c07100aa03f401680231ab2001c01280f9011a00248a08c6718ae025c180831105d20c348b1807b0a5202148a683f710da01641148ed3040a0abc5ee855f011f023c11c4097800e1b048ae9141011a00741088ed3045601fc8a68059086615f402784871ecd01ee0468007186e0fd410782d30445009e07e8055005a0a84013405599aa0234337800100aa009407c912b009a03f438b872105de4afc03d91b280ab000407c807100aa02cc00c4055800203d407c84872256435c47b8c410982128c01984d1235900c6038912a804b000401280fd00e231da012c0f901fa0234003802d0d82008c0129157242e32348568055184200b411582431e1a111c8f18843280e10cc21e81fb2401009e07e802d000e0c440544025804a03f407c81d70031009607e802d000e1b040128027006208ac1218096806303f40168d59000e03e4046820f042209f41748223052e00c4157861500cd025e04b8f07013e3c2a04bc0f501f203f405b809f214e43f404b9150816f42ac8809155012f0944a03402781fa00b400386c11ab203d421980db03f64d9c40d80f901fa009c0389150804f03e407e802700e24512013c43d00e23b2a011c027065e008a026d1a7009a015456c85b711ee128c39a90d701ea305c774842307de46ac4cb91b0809b459c7be804d050202dc8d987211532025a05bc5c30376421a05ac553236102ce0278f58807700ec01040378c6e00da058c67b0cae1274657818c815f04fc6b6843e815b03d41c340ab80e2256c89640a583ee16dc0524063a35e018c8e4803b18ea00ca031d1af00c600360068c9880c708b47c340118022018a053c01103e50296008894c814700442c5409f802214c204ec01102850266008852e812f00442244075802210ba02fc01104ed00360d082e5092619ec1c1805f0d0a00341cf87e907da0e940a386ca801b004424989a309722afc006405f80ea04941c1849305ca017c0f681e702020fe405a80a480eb004424989a301320e0c33d80450da201d41199131002a10442858f8300ea3e12044c011012e02243928f81018246d47768209127213848df809d00ea470204ec1152115025e39280ac811302647c080c1002210c44568b9521150216008812680f30044218407380222fba034c0330077014c00c403780220922013cd590e3a0cbca10822705f2001c04688570425008ea068311166205b4114402180424d5c01340218112008c20e8021006e00f403c803a80cb005c032403b807a217401181b100ed008e3928021007a19f401d80730046069442e8069000a001c31c80850d961b2423793d907360e9c0c78096810b00f41448207044a4ce41134069802200f442e84e500d1008e01e940d065e008a03cc0171b921c9403240739ace00f2011c03d0cfa0914a06935f06060f140424021898200f416e802126ae01cc0619022804300449ab8027013a00f404f824504560b7433e8021292a03840118e931d3e0dc474a402381c201e47e6903d1fc62dc4011834080f3004403c40218022027401e809f048a08ac16e802120963a9c03cc43d00f10086008935700e600f404f8245004e0274120822b05ba19f40108ea11d26366429880a3123610cc37d94b11d3a0e3c37986f51d3e005c20b80db100613ac06440218022029c9ab8027013e08ac0ba803d0686027c1228020814f4d5c039803d013e0914013822b05ba19f43b093db0df6028c0619026814700442f2869080430044010407988be128c66d8078813b00f404f824504820b7433e82b1044230dc14680a30d863484109809d000e19bc053871507521f9c36786c90e0e0d849eb87512932180c4b3847f026e16dc81681b1039e4092053c03d0cfa027c12082b1051a028c1098007048a088411f822b068200441468d21004e19f410980070816250481690270d221bec364883f05ed028e01e809f05620c3461b409f807a027c33e82250556028c147830d0419028e01e8d5907e9027e1588224812f004403440798022059a033c01100cd01ce03c803c80df00442054037806e00ee01e90230076026c7924037806e00f403790252086005c3608011195e009c01e903d0f1210bc4a58493073e16c4643406f80de40b4008803d0076029c797406f807a01bc1228307018e009c6e481b119ce3f1a037c0110aa600f433e806f204e0c1c01380bd0aa2106474e8315249a090c32c8223018e09f40d88ce280df00441bf803c806f360401e4033a02600440399017012e00cc002803700de4052019c011006601245a8409b809e0062006c00d0065025e008863107a23fba049c0110bcd0246008841081130004039872d00790006008800081074d4c1978329020e0b82013d02b004e410402290370132124c25c8ea51fa2) (ReplayFast.packedGroup 5 0xc4007820100c200e489640218032013c42e8f8c8017001c005885d01363e6a005c031001e0094030800b0042008c4cb91ba804719dc6ac8347048a00f49078f0521f2428c294940d062a0ca40868fa3009e02bc4a78189032616dc0da84428043002c0128021068e018410091d88043003c011803100ca469a005c025001e00840319089000e01d4947800f00621d6404b809d24b216dc8d3854d15f6002c01a4021804a00c4017802b013201e42ab802101ae438a015c02b007500be291804121221a0c015929d005d0106291852923ae1a0c94e809b1f41008622e8020804b008c038800f225a452c1a3914d20da14a4012803d2176155c0848053101a01647f9403d865a5032012c0710062019489b402380e2003c31880250e4244b48a583470046352c8a68c37228e41b429480a31ae244da01ccdc9000e124ca5f8aab08d6193c0b080b1252211da018c0010062001c0254031a34e019c034402f9b960062015c007005a005c02a4027805600ca003cc630c42256c0138007046e01da003c62112b60004018895b10ba001a013c00112b6011c0548041007a009c003803906420ca41498679005e126c66685f5012a1b2a003c03d004e001c0058057005e35dc391805d011e038c24d88f706420ca42e68293008a333436680870ce238245d1404580ba4e3c1c581c0800f00f4391805d065a001c047404190ba02a201cc03d0e4601743d4807f03fa0c2c04f837d0806088a003cd770e46017402287ad065a02340288039015a0c3c0fe800724ae0df2017cd770e4601740b58cd718c60104950866f007a0d2c013805719ca0acc190802f01c6098c2eb82e328461bca054c95b008a203400c4047808a02aa01fc005040e00fc023406581860192050c09b1ef9027e15482af07e9025e0078068811b2a5c2b8808c805f504c67282b302420ca416a8ba3005e2bfa003c0071c1d011e00380468107001c041408f800e0522028c00700a10236003837a810b001c050407f800e317203dc0071939019e0038b1280b3001c9a74055800e4e6a013c0071afd00960038d248047001c9814009802e002200ec007182d004647b84088017001c96340098126002c003c0f901fa001c0128055005a1b0403880230022155c004913b20de009c8ad8cdf009e12e47b04009804600940088557000e03f402a802d011a0024108822b003a01c407c802700b2019c29183850866027c76890710afa013c2438f6480cf009401180730021016693680988023001c07e8055005a023400482110456007401180710d82009407a80f9135e42f475b8011004e4302008c09f04ae10cc0fd90ba8013))) (q (ReplayFast.packedGroup 4 0xc02a80130032013c0408f928007009c012800300320124027826700aa004c11b8023002618c47cc8f390016006c33e8043006a3d1c0e88011007e128c56981811f2d000e013800b0036009402a80050026008c0178043009e000c64f8030805f004c002801b0016119c017804f046e3ce401a80d71e8d00d609f8555106605ec43d85b7023611f40da807a805f004c002801b0796231c02f8297005e081c1124031801610f41a391ea805f0a5c64484a30db603141668c6880530084007867d07ee008442e8e85009e0034013c85d006d0096003885d01363e3a011c083068e356433e824526be503429c83290dde229a007c02110ba003c0504021800e00040169166803b009456c85b70972016c011800b004207e4026912b00f201d4053845d251e435c0138509003a066405a40258142008c010800b00ea01bc947925101260f72011c4c1013600840118f3707ce3e146ae8f8909d201d4439928f004a018c1828529013a4964051810b00e616dc2a68f83027a3d140c181e500d60212012c09b01223df43808028804731040344021800e46a400381f9097219ec6ae92f126ae470c0448062801b01dc005c007001600b4006809b00410036003800b005a00048d38007001600b4000800c804300047bf400b8042005c005868100e2) (q (ReplayFast.packedGroup 2 0xe001802b002a3dac027800d000e000c01580151ed6013c002806300da41dc060801f082a134a002c0030bda0024001802b00fa0014000916e800b0014260800a8013002400140058002000c0028019002e00ac0298055006500160008003005645cc00380010182022c052801e8007003c01080290076) (ReplayFast.packedGroup 0 0x4002801d000500160028007005900160fc8003801200040018055003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41597 : (runProg 6 (evenMask 217) (s41597,get4 s41597 0) p41597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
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
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h74 h85 h89 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s41597 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3251,Z7082,(R u1 Z14 1)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4171,Z7780,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5262,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2378 112),Z6346,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z286,Z3434,(R Z7211 u74 74),Z286⟩,⟨(R u21 Z1101 21),Z4707,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1924,Z5548,Z1924,Z1924⟩,⟨(R u113 Z2557 113),Z6716,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z472,Z3674,Z7380,Z472⟩,⟨Z1307,Z4912,Z1307,Z1307⟩,⟨Z2084,Z5864,Z2084,Z2084⟩,⟨Z2865,Z6849,Z2865,Z2865⟩⟩,⟨⟨Z658,Z3855,(R Z7529 u34 34),Z658⟩,⟨(R u32 Z1520 32),Z5104,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2237,Z6098,Z2237,Z2237⟩,⟨(R Z3049 u115 115),Z6964,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩⟩,⟨⟨⟨Z160,Z3317,Z7106,Z160⟩,⟨Z967,Z4247,Z7831,Z967⟩,⟨(R Z1787 u3 3),Z5306,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2411 48),(R Z6412 u34 34),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z309,Z3465,(R Z7261 u74 74),Z309⟩,⟨(R u21 Z1162 21),Z4758,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u118 Z1969 118),Z5635,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2674,Z6742,Z2674,Z2674⟩⟩,⟨⟨Z539,Z3710,Z7405,Z539⟩,⟨(R u89 Z1388 89),Z4981,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2135 u97 97),Z5956,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6888,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z690,Z3873,Z7563,Z690⟩,⟨(R u96 Z1558 96),Z5140,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z6154,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3103,Z7006,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3351,Z7155,(R Z189 u67 67)⟩,⟨Z1017,Z4399,Z1017,Z1017⟩,⟨(R Z1840 u34 34),Z5378,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u48 Z2463 48),(R Z6544 u34 34),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3519,Z7304,(R Z347 u67 67)⟩,⟨(R Z1200 u85 85),Z4802,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2009,Z5730,Z2009,Z2009⟩,⟨(R u118 Z2778 118),Z6777,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z568,Z3764,(R Z7451 u34 34),Z568⟩,⟨(R u32 Z1425 32),Z5039,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2183,Z6006,Z2183,Z2183⟩,⟨Z2985,Z6917,Z2985,Z2985⟩⟩,⟨⟨Z740,Z3991,Z7614,Z740⟩,⟨(R u96 Z1601 96),Z5178,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2311,(R Z6224 u74 74),Z2311,Z2311⟩,⟨Z3141,(R Z7038 u74 74),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3393,(R Z7182 u74 74),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1040,Z4567,Z1040,Z1040⟩,⟨Z1864,Z5430,Z1864,Z1864⟩,⟨(R u112 Z2483 112),(R Z6568 u34 34),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z379,Z3619,Z7331,Z379⟩,⟨(R u96 Z1244 96),Z4863,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z5776,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2808 u51 51),Z6802,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z628,Z3825,Z7485,Z628⟩,⟨(R u21 Z1474 21),Z5067,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2217,Z6044,Z2217,Z2217⟩,⟨(R (R Z3020 u51 51) u57 57),Z6940,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z773,Z4067,(R Z7751 u34 34),Z773⟩,⟨(R u96 Z1643 96),Z5213,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u101 Z2341 101),Z6288,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u118 Z3189 118),Z7061,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3260,Z7089,(R u65 Z28 65)⟩,⟨Z926,Z4195,Z7791,Z926⟩,⟨Z1752,Z5266,Z1752,Z1752⟩,⟨(R u112 Z2388 112),(R Z6362 u34 34),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z290,Z3443,(R Z7218 u74 74),Z290⟩,⟨(R u118 Z1134 118),Z4733,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5579,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2646,Z6724,Z2646,Z2646⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3680,Z7386,(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1335 89),Z4926,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5868,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u118 Z2870 118),Z6865,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z666,Z3859,Z7535,Z666⟩,⟨(R u32 Z1530 32),Z5108,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨Z3054,Z6969,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3322,(R Z7133 u34 34),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4299,Z7839,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1796,Z5331,Z1796,Z1796⟩,⟨(R u112 Z2431 112),Z6428,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z316,Z3493,(R Z7274 u74 74),Z316⟩,⟨Z1180,Z4763,Z1180,Z1180⟩,⟨Z1994,Z5652,Z1994,Z1994⟩,⟨(R Z2678 u115 115),Z6747,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z545,Z3721,Z7410,Z545⟩,⟨(R u89 Z1397 89),Z4992,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2146,Z5968,Z2146,Z2146⟩,⟨Z2959,Z6895,Z2959,Z2959⟩⟩,⟨⟨Z706,Z3877,(R Z7590 u34 34),Z706⟩,⟨(R u32 Z1573 32),Z5145,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),Z6166,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3109,Z7018,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z194,Z3359,Z7160,Z194⟩,⟨Z1022,Z4415,Z1022,Z1022⟩,⟨Z1846,Z5389,Z1846,Z1846⟩,⟨(R u48 Z2471 48),(R Z6554 u34 34),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3525,(R Z7310 u34 34),(R Z352 u67 67)⟩,⟨(R u32 Z1215 32),Z4815,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z2016 101),Z5745,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6784,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z591,Z3771,Z7457,Z591⟩,⟨(R u32 Z1432 32),Z5050,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2187 u74 74),Z6020,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2991,Z6923,Z2991,Z2991⟩⟩,⟨⟨Z746,Z4011,Z7627,Z746⟩,⟨(R u96 Z1605 96),Z5186,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2319 u37 37),Z6238,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R Z3153 u117 117),(R Z7044 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨Z262,Z3399,(R Z7188 u74 74),Z262⟩,⟨(R u21 Z1046 21),Z4611,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1868,Z5469,Z1868,Z1868⟩,⟨(R u49 Z2500 49),Z6632,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z400,Z3645,(R Z7358 u34 34),Z400⟩,⟨(R u89 Z1283 89),Z4875,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2050 48),Z5815,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2821,(R Z6808 u34 34),Z2821,Z2821⟩⟩,⟨⟨Z638,Z3829,Z7492,Z638⟩,⟨(R u21 Z1481 21),Z5071,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2224,Z6052,Z2224,Z2224⟩,⟨Z3026,Z6945,Z3026,Z3026⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4107,(R Z7756 u34 34),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z5224,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),(R Z6310 u34 34),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3207,Z7066,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R u48 (R u32 Z3274 32) 48),Z7094,(R u65 Z65 65)⟩,⟨(R Z933 u81 81),Z4215,Z7795,(R Z933 u81 81)⟩,⟨Z1758,Z5279,Z1758,Z1758⟩,⟨(R u48 Z2403 48),Z6378,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z295,Z3452,(R (R Z7248 u34 34) u74 74),Z295⟩,⟨(R u118 Z1140 118),Z4741,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z1955 101),Z5585,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6730,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z518,Z3688,Z7394,Z518⟩,⟨(R u89 Z1342 89),Z4936,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2115,Z5879,Z2115,Z2115⟩,⟨(R u113 Z2921 113),Z6870,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z670,Z3863,Z7548,Z670⟩,⟨(R u32 Z1534 32),Z5122,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),Z6118,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3077,(R Z6995 u34 34),Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z181,Z3327,Z7138,Z181⟩,⟨Z993,Z4331,Z7851,Z993⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5342,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2435 112),Z6446,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3500,(R Z7281 u74 74),(R Z323 u3 3)⟩,⟨Z1192,Z4774,Z1192,Z1192⟩,⟨(R Z1999 u37 37),Z5700,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6757 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z557,Z3737,Z7417,Z557⟩,⟨(R u89 Z1402 89),Z5007,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R Z2162 u34 34),Z5978,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6900,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z721,Z3881,(R Z7595 u34 34),Z721⟩,⟨(R u32 Z1577 32),Z5152,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),(R Z6176 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3126 u57 57),Z7024,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3380,Z7168,(R u1 Z205 1)⟩,⟨Z1028,Z4515,Z1028,Z1028⟩,⟨Z1852,Z5405,Z1852,Z1852⟩,⟨(R u112 Z2475 112),(R Z6560 u34 34),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z357,Z3575,Z7316,Z357⟩,⟨(R u32 Z1221 32),Z4831,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,Z5750,Z2020,Z2020⟩,⟨Z2787,Z6790,Z2787,Z2787⟩⟩,⟨⟨(R Z614 u74 74),Z3794,Z7468,(R Z614 u74 74)⟩,⟨(R u96 Z1446 96),Z5058,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2201,Z6032,Z2201,Z2201⟩,⟨Z2995,Z6929,Z2995,Z2995⟩⟩,⟨⟨Z761,Z4027,(R Z7734 u34 34),Z761⟩,⟨(R u32 Z1628 32),Z5193,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u101 Z2329 101),(R Z6254 u34 34),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3158,(R Z7050 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3418,(R Z7199 u74 74),(R Z269 u2 2)⟩,⟨(R u21 Z1058 21),Z4639,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z1901 101),Z5505,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6660,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z405,Z3652,Z7363,Z405⟩,⟨(R u89 Z1292 89),Z4897,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2065 112),Z5834,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6817,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R Z644 u9 9),Z3842,Z7498,(R Z644 u9 9)⟩,⟨(R u89 Z1499 89),Z5077,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2228,Z6074,Z2228,Z2228⟩,⟨Z3032,Z6952,Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4131,(R Z7764 u34 34),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5240,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),Z6322,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3225,(R Z7072 u34 34),Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R u112 (R u96 Z3300 96) 112),Z7101,(R Z87 u74 74)⟩,⟨(R (R Z958 u17 17) u51 51),Z4231,Z7822,(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1762 u97 97),Z5298,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2407 48),Z6392,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z299,Z3458,(R (R Z7255 u34 34) u74 74),Z299⟩,⟨(R u21 Z1151 21),Z4746,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1959 101),Z5610,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2670,Z6734,Z2670,Z2670⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3703,Z7398,(R (R Z533 u3 3) u9 9)⟩,⟨Z1377,Z4945,Z1377,Z1377⟩,⟨(R Z2130 u97 97),Z5942,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2930 113),(R Z6884 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z678,Z3869,Z7553,Z678⟩,⟨(R u96 Z1548 96),Z5133,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),(R Z6132 u34 34),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3087,(R Z7000 u34 34),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z185,Z3335,Z7143,Z185⟩,⟨Z1005,Z4383,Z1005,Z1005⟩,⟨Z1826,Z5371,Z1826,Z1826⟩,⟨(R u48 Z2457 48),(R Z6536 u34 34),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z335,Z3506,(R Z7297 u34 34),Z335⟩,⟨(R Z1196 u85 85),Z4785,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2003 u37 37),Z5707,(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨(R u118 Z2774 118),Z6765,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z563 u67 67),Z3760,(R Z7446 u34 34),(R Z563 u67 67)⟩,⟨Z1411,Z5015,Z1411,Z1411⟩,⟨Z2168,(R Z5991 u34 34),Z2168,Z2168⟩,⟨Z2978,(R (R Z6907 u34 34) u74 74),Z2978,Z2978⟩⟩,⟨⟨Z736,Z3975,Z7602,Z736⟩,⟨(R u32 Z1581 32),Z5167,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2301,(R (R Z6196 u34 34) u74 74),Z2301,Z2301⟩,⟨Z3134,Z7033,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3386,(R Z7173 u74 74),(R u65 Z225 65)⟩,⟨Z1036,Z4535,Z1036,Z1036⟩,⟨Z1857,Z5422,Z1857,Z1857⟩,⟨(R u112 Z2479 112),(R Z6564 u34 34),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z372,Z3615,Z7323,Z372⟩,⟨(R u96 Z1236 96),Z4857,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z5764,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2796,(R Z6796 u34 34),Z2796,Z2796⟩⟩,⟨⟨Z620,Z3820,Z7473,Z620⟩,⟨(R u96 Z1456 96),Z5063,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2209,Z6040,Z2209,Z2209⟩,⟨Z2999,Z6933,Z2999,Z2999⟩⟩,⟨⟨Z767,Z4043,(R Z7739 u34 34),Z767⟩,⟨(R u32 Z1636 32),Z5203,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u101 Z2335 101),Z6270,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R Z3180 u54 54),Z7054,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z277,Z3428,(R (R Z7205 u34 34) u74 74),Z277⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4671,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5540,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6692,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3658,Z7368,(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4906,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2073 112),Z5852,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6844 u34 34),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z650,Z3850,(R Z7524 u34 34),Z650⟩,⟨Z1508,Z5091,Z1508,Z1508⟩,⟨Z2232,Z6086,Z2232,Z2232⟩,⟨Z3041,Z6957,Z3041,Z3041⟩⟩,⟨⟨Z883,Z4151,(R Z7768 u34 34),Z883⟩,⟨(R u96 Z1655 96),Z5258,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),Z6334,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3235,Z7078,Z3235,Z3235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3257,(R Z7085 u34 34),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4175,Z7781,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5263,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2385 112),Z6348,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z287,Z3436,(R Z7213 u74 74),Z287⟩,⟨(R u21 Z1103 21),Z4711,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),Z5550,(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨(R u113 Z2558 113),Z6717,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z3675,Z7381,Z475⟩,⟨Z1324,Z4915,Z1324,Z1324⟩,⟨(R Z2105 u9 9),Z5865,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2866 u54 54),Z6852,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z659,Z3856,(R Z7530 u34 34),Z659⟩,⟨(R u32 Z1521 32),Z5105,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2238,(R Z6102 u74 74),Z2238,Z2238⟩,⟨(R Z3050 u115 115),Z6965,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩⟩,⟨⟨⟨Z161,Z3319,(R Z7128 u34 34),Z161⟩,⟨(R (R Z984 u81 81) u115 115),Z4251,Z7832,(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5309,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2428 112),Z6414,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z310,Z3488,(R Z7263 u74 74),Z310⟩,⟨(R u21 Z1163 21),Z4760,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1977,Z5636,Z1977,Z1977⟩,⟨(R Z2675 u115 115),Z6744,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z541,Z3715,Z7407,Z541⟩,⟨(R u89 Z1389 89),Z4984,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6891 u34 34),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z694,Z3874,Z7565,Z694⟩,⟨(R u96 Z1559 96),Z5141,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z6156,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3104,Z7007,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3352,Z7156,(R Z190 u67 67)⟩,⟨Z1018,Z4403,Z1018,Z1018⟩,⟨Z1843,Z5379,Z1843,Z1843⟩,⟨(R u48 Z2465 48),(R Z6546 u34 34),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3521,Z7305,(R Z348 u67 67)⟩,⟨Z1201,Z4805,Z1201,Z1201⟩,⟨Z2010,Z5733,Z2010,Z2010⟩,⟨(R u118 Z2779 118),Z6779,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z586,Z3765,(R Z7452 u34 34),Z586⟩,⟨(R u32 Z1426 32),Z5040,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2184 u74 74),Z6008,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2987,Z6918,Z2987,Z2987⟩⟩,⟨⟨Z741,Z3995,Z7616,Z741⟩,⟨(R u96 Z1602 96),Z5183,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2314,(R Z6228 u74 74),Z2314,Z2314⟩,⟨Z3144,(R Z7039 u74 74),Z3144,Z3144⟩⟩⟩,⟨⟨⟨Z247,Z3394,(R Z7184 u74 74),Z247⟩,⟨Z1041,Z4575,Z1041,Z1041⟩,⟨Z1865,Z5453,Z1865,Z1865⟩,⟨(R u112 Z2484 112),Z6574,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z380,Z3620,(R Z7353 u34 34),Z380⟩,⟨(R u96 Z1245 96),Z4868,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z5785,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2809 u51 51),Z6803,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z632,Z3826,Z7486,Z632⟩,⟨(R u21 Z1475 21),Z5068,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2218,Z6046,Z2218,Z2218⟩,⟨(R (R Z3021 u51 51) u57 57),Z6942,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z774,Z4079,(R Z7752 u34 34),Z774⟩,⟨(R u96 Z1644 96),Z5217,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2344,Z6290,Z2344,Z2344⟩,⟨(R u118 Z3192 118),Z7062,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3261,Z7091,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z930 u81 81),Z4199,Z7792,(R Z930 u81 81)⟩,⟨Z1753,Z5267,Z1753,Z1753⟩,⟨(R u112 Z2389 112),(R Z6364 u34 34),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z291,Z3445,(R Z7220 u74 74),Z291⟩,⟨(R u118 Z1137 118),Z4734,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z1951 101),Z5580,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2647,Z6725,Z2647,Z2647⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3682,Z7387,(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1337 89),Z4927,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2110,Z5870,Z2110,Z2110⟩,⟨(R u118 Z2879 118),Z6866,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z667,Z3860,Z7536,Z667⟩,⟨(R u32 Z1531 32),Z5110,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨Z3055,Z6970,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3323,(R Z7134 u34 34),(R (R Z165 u2 2) u3 3)⟩,⟨Z989,Z4303,Z7841,Z989⟩,⟨(R (R Z1812 u97 97) u115 115),Z5333,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2432 112),Z6438,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z320,Z3495,(R Z7275 u74 74),Z320⟩,⟨Z1181,Z4768,Z1181,Z1181⟩,⟨Z1996,Z5658,Z1996,Z1996⟩,⟨(R Z2679 u115 115),(R Z6750 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z548,Z3724,(R Z7413 u34 34),Z548⟩,⟨(R u89 Z1398 89),Z4993,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2157 u34 34),Z5970,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2962,Z6897,Z2962,Z2962⟩⟩,⟨⟨(R Z718 u74 74),Z3878,(R Z7591 u34 34),(R Z718 u74 74)⟩,⟨(R u32 Z1574 32),Z5146,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),(R Z6170 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z7019,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3372,Z7161,(R u1 Z195 1)⟩,⟨Z1024,Z4419,Z1024,Z1024⟩,⟨Z1847,Z5393,Z1847,Z1847⟩,⟨(R u112 Z2472 112),(R Z6556 u34 34),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z353,Z3533,Z7311,Z353⟩,⟨(R u32 Z1216 32),Z4817,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u101 Z2017 101),Z5746,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6786,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z600,Z3773,Z7458,Z600⟩,⟨(R u96 Z1440 96),Z5053,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2188 u74 74),Z6022,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2992,Z6925,Z2992,Z2992⟩⟩,⟨⟨Z747,Z4015,Z7629,Z747⟩,⟨(R u96 Z1606 96),Z5189,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2321 u37 37),Z6240,(R Z2321 u37 37),(R Z2321 u37 37)⟩,⟨(R Z3155 u117 117),(R Z7046 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z263,Z3412,(R (R Z7192 u34 34) u74 74),Z263⟩,⟨(R u21 Z1051 21),Z4619,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1869,Z5474,Z1869,Z1869⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6639,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z401,Z3647,(R Z7359 u34 34),Z401⟩,⟨(R u89 Z1284 89),Z4884,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2058 112),Z5816,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2822,Z6809,Z2822,Z2822⟩⟩,⟨⟨(R Z639 u9 9),Z3830,Z7494,(R Z639 u9 9)⟩,⟨Z1482,Z5072,Z1482,Z1482⟩,⟨Z2225,(R Z6062 u34 34),Z2225,Z2225⟩,⟨Z3028,Z6946,Z3028,Z3028⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4111,(R Z7757 u34 34),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z5230,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),(R Z6311 u34 34),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,Z7067,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u48 (R u32 Z3280 32) 48),(R Z7097 u34 34),(R u65 Z67 65)⟩,⟨(R Z934 u81 81),Z4219,Z7796,(R Z934 u81 81)⟩,⟨(R Z1759 u97 97),Z5280,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2404 48),Z6380,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z296,Z3454,(R (R Z7250 u34 34) u74 74),Z296⟩,⟨(R u118 Z1141 118),Z4742,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z5586,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6731 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z519,Z3697,Z7395,Z519⟩,⟨(R Z1359 u74 74),Z4938,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2116,Z5891,Z2116,Z2116⟩,⟨(R u113 Z2924 113),Z6873,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z671,Z3864,Z7549,Z671⟩,⟨(R u32 Z1535 32),Z5124,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),(R Z6129 u34 34),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3078,(R Z6997 u34 34),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z182,Z3328,Z7139,Z182⟩,⟨Z995,Z4335,Z995,Z995⟩,⟨Z1818,Z5345,Z1818,Z1818⟩,⟨(R u112 Z2436 112),(R Z6533 u34 34),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3501,(R Z7288 u74 74),(R Z326 u3 3)⟩,⟨Z1193,Z4775,Z1193,Z1193⟩,⟨(R Z2000 u37 37),Z5701,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨(R u118 Z2771 118),(R Z6758 u74 74),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z559 u67 67),Z3756,Z7419,(R Z559 u67 67)⟩,⟨Z1403,Z5010,Z1403,Z1403⟩,⟨Z2164,Z5980,Z2164,Z2164⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6901 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z3884,(R Z7596 u34 34),(R Z723 u74 74)⟩,⟨(R u32 Z1578 32),Z5158,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),(R (R Z6193 u34 34) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3130 u57 57),Z7025,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3382,Z7169,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1029,Z4519,Z1029,Z1029⟩,⟨Z1853,Z5411,Z1853,Z1853⟩,⟨(R u112 Z2476 112),(R Z6561 u34 34),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z359,Z3578,Z7318,Z359⟩,⟨(R u96 Z1229 96),Z4833,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2022,Z5751,Z2022,Z2022⟩,⟨Z2789,Z6791,Z2789,Z2789⟩⟩,⟨⟨Z616,Z3797,Z7470,Z616⟩,⟨(R u96 Z1450 96),Z5059,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,(R Z6034 u74 74),Z2203,Z2203⟩,⟨Z2996,Z6930,Z2996,Z2996⟩⟩,⟨⟨Z762,Z4031,(R Z7735 u34 34),Z762⟩,⟨(R u32 Z1629 32),Z5194,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u101 Z2330 101),Z6258,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3164,(R Z7051 u74 74),Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3420,(R Z7200 u74 74),(R Z270 u2 2)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4647,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z1906 101),Z5508,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R u113 Z2550 113),Z6664,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3653,Z7364,(R u65 Z443 65)⟩,⟨(R u89 Z1293 89),Z4900,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2067 112),Z5836,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6839 u34 34),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z645,Z3847,Z7499,Z645⟩,⟨Z1502,Z5078,Z1502,Z1502⟩,⟨Z2229,Z6076,Z2229,Z2229⟩,⟨Z3035,Z6953,Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4135,(R Z7765 u34 34),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5242,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),Z6324,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3226,Z7073,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u112 (R u96 Z3306 96) 112),Z7103,Z141⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4235,Z7827,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1763 u97 97),Z5303,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2408 48),Z6397,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z300,Z3460,(R (R Z7256 u34 34) u74 74),Z300⟩,⟨(R u21 Z1152 21),Z4751,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z5624,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨Z2671,Z6735,Z2671,Z2671⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3704,(R Z7401 u34 34),(R (R Z534 u3 3) u9 9)⟩,⟨Z1380,Z4952,Z1380,Z1380⟩,⟨(R Z2131 u97 97),Z5943,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2933 113),Z6885,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z679,Z3870,Z7555,Z679⟩,⟨(R u96 Z1549 96),Z5137,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6134,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3099,Z7002,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z186,Z3337,Z7144,Z186⟩,⟨Z1014,Z4387,Z1014,Z1014⟩,⟨Z1827,Z5374,Z1827,Z1827⟩,⟨(R u48 Z2458 48),(R Z6541 u34 34),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z336,Z3514,Z7298,Z336⟩,⟨(R Z1197 u85 85),Z4789,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2004 101),Z5712,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u118 Z2775 118),(R Z6769 u34 34),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z564 u67 67),Z3761,(R Z7447 u34 34),(R Z564 u67 67)⟩,⟨(R u32 Z1414 32),Z5016,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2170,(R Z5992 u34 34),Z2170,Z2170⟩,⟨Z2979,(R Z6908 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z737,Z3979,Z7603,Z737⟩,⟨(R u32 Z1582 32),Z5173,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2302,(R Z6206 u74 74),Z2302,Z2302⟩,⟨Z3135,Z7034,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3388,(R Z7174 u74 74),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1037,Z4551,Z1037,Z1037⟩,⟨Z1858,Z5423,Z1858,Z1858⟩,⟨(R u112 Z2480 112),(R Z6565 u34 34),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z375,Z3616,Z7325,Z375⟩,⟨(R u96 Z1238 96),Z4858,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z5765,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2797,Z6797,Z2797,Z2797⟩⟩,⟨⟨Z621,Z3821,Z7476,Z621⟩,⟨(R u96 Z1457 96),Z5064,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2210,Z6041,Z2210,Z2210⟩,⟨Z3005,(R Z6936 u34 34),Z3005,Z3005⟩⟩,⟨⟨Z768,Z4047,(R Z7740 u34 34),Z768⟩,⟨(R u32 Z1638 32),Z5204,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u101 Z2336 101),Z6272,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3181,Z7055,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z283,Z3430,(R Z7206 u74 74),Z283⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4675,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),Z5541,(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6698,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3660,Z7369,(R u65 Z450 65)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z4907,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2074 112),Z5857,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,(R Z6845 u34 34),Z2840,Z2840⟩⟩,⟨⟨Z651,Z3852,(R Z7525 u34 34),Z651⟩,⟨(R u89 Z1511 89),Z5095,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2233,Z6090,Z2233,Z2233⟩,⟨Z3044,Z6958,Z3044,Z3044⟩⟩,⟨⟨Z894,Z4155,Z7776,Z894⟩,⟨(R u96 Z1656 96),Z5259,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),Z6338,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3236,Z7079,Z3236,Z3236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3258,Z7086,(R u65 Z20 65)⟩,⟨Z920,Z4179,Z7783,Z920⟩,⟨Z1749,Z5264,Z1749,Z1749⟩,⟨(R u112 Z2386 112),Z6350,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z288,Z3437,(R Z7214 u74 74),Z288⟩,⟨(R Z1121 u54 54),Z4719,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1946 u34 34) u37 37),Z5563,(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2628,(R Z6721 u34 34),Z2628,Z2628⟩⟩,⟨⟨Z478,Z3677,Z7382,Z478⟩,⟨Z1327,Z4916,Z1327,Z1327⟩,⟨(R (R Z2107 u9 9) u57 57),Z5866,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u118 Z2867 118),Z6854,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z660,Z3857,Z7532,Z660⟩,⟨(R u32 Z1522 32),Z5106,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2239,(R Z6104 u74 74),Z2239,Z2239⟩,⟨(R Z3051 u115 115),Z6967,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3320,(R Z7130 u34 34),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4259,Z7837,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5312,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2429 112),Z6422,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z314,Z3489,(R Z7264 u74 74),Z314⟩,⟨(R u21 Z1164 21),Z4761,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1983,Z5637,Z1983,Z1983⟩,⟨(R Z2676 u115 115),Z6745,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z542,Z3716,Z7408,Z542⟩,⟨Z1394,Z4988,Z1394,Z1394⟩,⟨Z2140,(R Z5964 u74 74),Z2140,Z2140⟩,⟨Z2946,Z6892,Z2946,Z2946⟩⟩,⟨⟨Z695,Z3875,Z7566,Z695⟩,⟨(R u96 Z1560 96),Z5143,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z6160,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,Z7008,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3353,Z7157,(R Z191 u67 67)⟩,⟨Z1019,Z4407,Z1019,Z1019⟩,⟨(R Z1844 u34 34),Z5380,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u48 Z2466 48),(R Z6547 u34 34),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3522,Z7306,(R Z349 u67 67)⟩,⟨(R u32 Z1203 32),Z4806,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u101 Z2014 101),Z5743,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u118 Z2780 118),Z6780,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z588,Z3767,Z7454,Z588⟩,⟨(R u32 Z1430 32),Z5046,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2185 u74 74),Z6014,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2988,Z6919,Z2988,Z2988⟩⟩,⟨⟨Z742,Z3999,Z7617,Z742⟩,⟨(R u96 Z1603 96),Z5184,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2316 u37 37),(R Z6230 u74 74),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3147,(R Z7040 u74 74),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z249,Z3395,(R Z7186 u74 74),Z249⟩,⟨(R u21 Z1044 21),Z4579,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1866,Z5455,Z1866,Z1866⟩,⟨(R u112 Z2485 112),Z6580,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z382,Z3642,(R Z7355 u34 34),Z382⟩,⟨(R u96 Z1247 96),Z4869,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z5788,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2810 u51 51),Z6804,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z633,Z3827,Z7488,Z633⟩,⟨Z1476,Z5069,Z1476,Z1476⟩,⟨Z2219,Z6048,Z2219,Z2219⟩,⟨(R (R Z3023 u51 51) u57 57),Z6943,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z775,Z4083,(R Z7753 u34 34),Z775⟩,⟨(R u96 Z1645 96),Z5219,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2348,Z6294,Z2348,Z2348⟩,⟨(R u118 Z3193 118),Z7064,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3262,Z7092,(R u65 Z62 65)⟩,⟨(R Z931 u81 81),Z4203,Z7793,(R Z931 u81 81)⟩,⟨Z1755,Z5272,Z1755,Z1755⟩,⟨(R u112 Z2390 112),Z6366,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z293,Z3446,(R Z7221 u74 74),Z293⟩,⟨Z1138,Z4736,Z1138,Z1138⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5581,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2648,Z6727,Z2648,Z2648⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3683,Z7392,(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1338 89),Z4928,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2112,Z5871,Z2112,Z2112⟩,⟨(R u118 Z2882 118),Z6867,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z668,Z3861,Z7538,Z668⟩,⟨(R u32 Z1532 32),Z5116,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z6112,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3056,(R Z6992 u34 34),Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z178,Z3325,(R Z7135 u34 34),Z178⟩,⟨Z991,Z4311,Z7849,Z991⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5336,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2433 112),Z6440,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3496,(R Z7276 u74 74),(R Z321 u3 3)⟩,⟨Z1184,Z4769,Z1184,Z1184⟩,⟨Z1997,Z5671,Z1997,Z1997⟩,⟨(R u49 Z2692 49),(R Z6751 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z550,Z3733,Z7414,Z550⟩,⟨(R u89 Z1400 89),Z5001,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2158 u34 34),Z5974,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2965,Z6898,Z2965,Z2965⟩⟩,⟨⟨(R Z719 u74 74),Z3879,(R Z7593 u34 34),(R Z719 u74 74)⟩,⟨(R u32 Z1575 32),Z5147,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),(R Z6172 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3120,Z7020,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3375,Z7162,(R u1 Z199 1)⟩,⟨Z1025,Z4443,Z1025,Z1025⟩,⟨Z1848,Z5394,Z1848,Z1848⟩,⟨(R u112 Z2473 112),(R Z6558 u34 34),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z354,Z3564,Z7313,Z354⟩,⟨(R u32 Z1218 32),Z4819,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u101 Z2018 101),Z5748,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6787,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z601,Z3774,Z7459,Z601⟩,⟨(R u96 Z1444 96),Z5056,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6026,Z2189,Z2189⟩,⟨Z2993,Z6926,Z2993,Z2993⟩⟩,⟨⟨Z748,Z4019,Z7631,Z748⟩,⟨(R u96 Z1607 96),Z5190,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u101 Z2326 101),Z6242,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3156 u117 117),(R Z7047 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z267,Z3413,(R Z7193 u74 74),Z267⟩,⟨(R u21 Z1052 21),Z4627,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1870,Z5484,Z1870,Z1870⟩,⟨(R u113 Z2508 113),Z6646,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z403,Z3649,(R Z7360 u34 34),Z403⟩,⟨(R u89 Z1287 89),Z4889,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2061 112),Z5830,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,Z6811,Z2823,Z2823⟩⟩,⟨⟨(R Z640 u9 9),Z3831,Z7495,(R Z640 u9 9)⟩,⟨(R u21 Z1486 21),Z5074,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2226,(R Z6064 u34 34),Z2226,Z2226⟩,⟨Z3029,(R Z6949 u34 34),Z3029,Z3029⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4119,(R Z7758 u34 34),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z5234,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),(R Z6312 u34 34),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3222,Z7068,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u48 (R u32 Z3283 32) 48),Z7098,(R u65 Z68 65)⟩,⟨Z936,Z4223,Z7819,Z936⟩,⟨(R Z1760 u97 97),Z5287,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2405 48),Z6388,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z297,Z3455,(R (R Z7251 u34 34) u74 74),Z297⟩,⟨(R Z1142 u85 85),Z4744,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1957 101),Z5597,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6732,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z522,Z3699,Z7396,Z522⟩,⟨Z1360,Z4939,Z1360,Z1360⟩,⟨Z2121,Z5895,Z2121,Z2121⟩,⟨(R u113 Z2927 113),Z6880,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z676,Z3866,Z7550,Z676⟩,⟨(R u96 Z1546 96),Z5125,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),(R Z6130 u34 34),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3080,(R Z6998 u34 34),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z183,Z3331,Z7141,Z183⟩,⟨Z997,Z4339,Z997,Z997⟩,⟨Z1824,Z5362,Z1824,Z1824⟩,⟨(R u112 Z2437 112),(R Z6534 u34 34),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z329,Z3503,(R Z7289 u74 74),Z329⟩,⟨Z1194,Z4778,Z1194,Z1194⟩,⟨(R Z2001 u37 37),Z5704,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R u118 Z2772 118),(R Z6763 u74 74),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z560 u67 67),Z3758,Z7422,(R Z560 u67 67)⟩,⟨Z1404,Z5011,Z1404,Z1404⟩,⟨Z2165,(R Z5989 u34 34),Z2165,Z2165⟩,⟨Z2973,(R Z6902 u74 74),Z2973,Z2973⟩⟩,⟨⟨Z724,Z3885,Z7598,Z724⟩,⟨(R u32 Z1579 32),Z5160,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2292,(R (R Z6194 u34 34) u74 74),Z2292,Z2292⟩,⟨(R Z3131 u57 57),Z7026,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3384,Z7170,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1030,Z4527,Z1030,Z1030⟩,⟨Z1854,Z5414,Z1854,Z1854⟩,⟨(R u112 Z2477 112),(R Z6562 u34 34),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z365,Z3613,Z7319,Z365⟩,⟨(R u96 Z1232 96),Z4848,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2028,Z5752,Z2028,Z2028⟩,⟨Z2791,Z6792,Z2791,Z2791⟩⟩,⟨⟨(R Z617 u74 74),Z3799,Z7471,(R Z617 u74 74)⟩,⟨(R u96 Z1451 96),Z5060,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2204,(R Z6036 u74 74),Z2204,Z2204⟩,⟨Z2997,Z6931,Z2997,Z2997⟩⟩,⟨⟨Z763,Z4035,(R Z7737 u34 34),Z763⟩,⟨(R u32 Z1632 32),Z5197,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u101 Z2332 101),Z6260,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3165,(R Z7052 u74 74),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3424,(R Z7201 u74 74),(R Z272 u2 2)⟩,⟨(R u21 (R Z1064 u17 17) 21),Z4659,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z1912 101),Z5531,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3654,Z7366,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1296 89),Z4903,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u112 Z2070 112),Z5837,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6841 u34 34),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z647,Z3848,Z7500,Z647⟩,⟨(R u89 Z1504 89),Z5083,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨Z3037,Z6955,Z3037,Z3037⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4139,(R Z7766 u34 34),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5247,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),Z6326,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3228,Z7075,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R u112 (R u96 Z3309 96) 112),Z7104,Z158⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4239,Z7829,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5304,Z1765,Z1765⟩,⟨(R u48 Z2409 48),Z6399,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z302,Z3462,(R Z7258 u74 74),Z302⟩,⟨(R u21 Z1160 21),Z4754,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u118 Z1962 118),Z5632,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2672,(R Z6738 u34 34),Z2672,Z2672⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3706,Z7402,(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1381 u25 25),Z4957,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2133 u97 97),Z5951,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6886,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z680,Z3871,Z7556,Z680⟩,⟨(R u96 Z1556 96),Z5138,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z6142,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3100,Z7003,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z187,Z3339,Z7152,Z187⟩,⟨Z1015,Z4391,Z1015,Z1015⟩,⟨Z1828,Z5375,Z1828,Z1828⟩,⟨(R u48 Z2461 48),(R Z6542 u34 34),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z340,Z3515,Z7301,Z340⟩,⟨(R Z1198 u85 85),Z4792,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2006 101),Z5720,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R u118 Z2776 118),Z6770,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z565,Z3762,(R Z7449 u34 34),Z565⟩,⟨(R u32 Z1419 32),Z5023,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2176,Z6002,Z2176,Z2176⟩,⟨Z2982,(R Z6910 u74 74),Z2982,Z2982⟩⟩,⟨⟨Z738,Z3983,Z7604,Z738⟩,⟨(R u96 Z1599 96),Z5175,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2305,(R Z6208 u74 74),Z2305,Z2305⟩,⟨Z3137,Z7035,Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3390,(R (R Z7178 u34 34) u74 74),(R u65 Z231 65)⟩,⟨Z1038,Z4559,Z1038,Z1038⟩,⟨Z1859,Z5424,Z1859,Z1859⟩,⟨(R u112 Z2481 112),(R Z6566 u34 34),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z377,Z3617,Z7328,Z377⟩,⟨(R u96 Z1241 96),Z4861,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z5767,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2801,Z6799,Z2801,Z2801⟩⟩,⟨⟨Z622,Z3823,Z7477,Z622⟩,⟨(R u96 Z1458 96),Z5065,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2211,Z6042,Z2211,Z2211⟩,⟨Z3006,Z6937,Z3006,Z3006⟩⟩,⟨⟨Z771,Z4051,(R Z7748 u34 34),Z771⟩,⟨(R u32 Z1640 32),Z5207,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u101 Z2338 101),Z6280,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R Z3182 u54 54),(R Z7058 u34 34),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z284,Z3432,(R Z7208 u74 74),Z284⟩,⟨Z1095,Z4691,Z1095,Z1095⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),Z5543,(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6710,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3671,Z7377,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z4910,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u112 Z2076 112),Z5859,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2846,(R Z6846 u34 34),Z2846,Z2846⟩⟩,⟨⟨Z652,Z3853,(R Z7527 u34 34),Z652⟩,⟨(R Z1516 u85 85),Z5097,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨(R Z3046 u115 115),(R Z6961 u34 34),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4159,Z7778,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5260,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),Z6340,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3248,Z7080,Z3248,Z3248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3259,Z7088,(R u65 Z21 65)⟩,⟨Z921,Z4187,Z7786,Z921⟩,⟨Z1751,Z5265,Z1751,Z1751⟩,⟨(R u112 Z2387 112),Z6352,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z289,Z3439,(R (R Z7217 u34 34) u74 74),Z289⟩,⟨Z1133,Z4727,Z1133,Z1133⟩,⟨(R (R Z1948 u37 37) u54 54),Z5571,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2645,Z6722,Z2645,Z2645⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3679,Z7384,(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1330 u25 25),Z4920,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5867,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u118 Z2869 118),Z6863,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z665,Z3858,Z7533,Z665⟩,⟨(R u32 Z1523 32),Z5107,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨Z3052,Z6968,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3321,(R Z7131 u34 34),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4275,Z7838,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5330,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2430 112),Z6426,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z315,Z3491,(R Z7272 u74 74),Z315⟩,⟨Z1167,Z4762,Z1167,Z1167⟩,⟨Z1987,Z5649,Z1987,Z1987⟩,⟨(R Z2677 u115 115),Z6746,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z544,Z3719,Z7409,Z544⟩,⟨Z1395,Z4989,Z1395,Z1395⟩,⟨Z2143,Z5966,Z2143,Z2143⟩,⟨Z2958,Z6894,Z2958,Z2958⟩⟩,⟨⟨Z697,Z3876,(R Z7588 u34 34),Z697⟩,⟨(R u96 Z1561 96),Z5144,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6162,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3108,Z7016,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3357,Z7159,(R Z192 u67 67)⟩,⟨Z1021,Z4411,Z1021,Z1021⟩,⟨Z1845,Z5381,Z1845,Z1845⟩,⟨(R u48 Z2468 48),(R Z6548 u34 34),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3524,Z7307,(R Z351 u67 67)⟩,⟨(R u32 Z1209 32),Z4807,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u101 Z2015 101),Z5744,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6783 u34 34),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z590,Z3769,Z7455,Z590⟩,⟨(R u32 Z1431 32),Z5049,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2186 u74 74),Z6018,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2989,(R Z6922 u34 34),Z2989,Z2989⟩⟩,⟨⟨Z745,Z4007,Z7619,Z745⟩,⟨(R u96 Z1604 96),Z5185,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2317 u37 37),Z6234,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R Z3152 u117 117),(R (R Z7043 u34 34) u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z261,Z3397,(R Z7187 u74 74),Z261⟩,⟨(R u21 Z1045 21),Z4587,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1867,Z5459,Z1867,Z1867⟩,⟨(R u112 Z2487 112),Z6598,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z391,Z3644,(R Z7356 u34 34),Z391⟩,⟨(R u89 Z1281 89),Z4870,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2048 48),Z5813,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2813 u51 51),Z6805,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z634,Z3828,(R Z7491 u34 34),Z634⟩,⟨(R u21 Z1480 21),Z5070,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2223,Z6050,Z2223,Z2223⟩,⟨(R (R Z3025 u51 51) u57 57),Z6944,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z777,Z4091,(R Z7755 u34 34),Z777⟩,⟨(R u96 Z1646 96),Z5221,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),Z6298,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u118 Z3202 118),Z7065,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3264,Z7093,(R u65 Z64 65)⟩,⟨(R Z932 u81 81),Z4211,Z7794,(R Z932 u81 81)⟩,⟨Z1756,Z5277,Z1756,Z1756⟩,⟨(R u48 Z2402 48),Z6374,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z294,Z3447,(R Z7226 u74 74),Z294⟩,⟨(R u118 Z1139 118),Z4739,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u101 Z1954 101),Z5583,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6729,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z512,Z3684,Z7393,Z512⟩,⟨(R u89 Z1340 89),Z4932,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2113,Z5872,Z2113,Z2113⟩,⟨Z2891,Z6868,Z2891,Z2891⟩⟩,⟨⟨Z669,Z3862,Z7546,Z669⟩,⟨(R u32 Z1533 32),Z5120,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),Z6113,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3075,(R Z6994 u34 34),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z179,Z3326,(R Z7136 u34 34),Z179⟩,⟨Z992,Z4315,Z7850,Z992⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5337,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2434 112),Z6442,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3498,(R Z7279 u74 74),(R Z322 u3 3)⟩,⟨Z1191,Z4773,Z1191,Z1191⟩,⟨(R Z1998 u37 37),Z5692,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z6754 u34 34) u74 74),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨Z551,Z3735,Z7416,Z551⟩,⟨(R u89 Z1401 89),Z5002,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2159,Z5976,Z2159,Z2159⟩,⟨(R (R Z2967 u50 50) u57 57),Z6899,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z3880,(R Z7594 u34 34),(R Z720 u74 74)⟩,⟨(R u32 Z1576 32),Z5150,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),(R Z6174 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,Z7021,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3378,Z7167,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1027,Z4511,Z1027,Z1027⟩,⟨Z1851,Z5404,Z1851,Z1851⟩,⟨(R u112 Z2474 112),(R Z6559 u34 34),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z356,Z3572,Z7314,Z356⟩,⟨(R u32 Z1219 32),Z4824,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u101 Z2019 101),Z5749,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6789,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z612 u74 74),Z3793,Z7460,(R Z612 u74 74)⟩,⟨(R u96 Z1445 96),Z5057,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,Z6030,Z2193,Z2193⟩,⟨Z2994,Z6928,Z2994,Z2994⟩⟩,⟨⟨Z749,Z4023,Z7632,Z749⟩,⟨(R u96 Z1608 96),Z5192,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2327,Z6244,Z2327,Z2327⟩,⟨(R Z3157 u117 117),(R Z7049 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3417,(R Z7196 u74 74),(R Z268 u2 2)⟩,⟨(R u21 Z1057 21),Z4635,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1899 101),Z5487,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6650,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩⟩,⟨⟨Z404,Z3651,(R Z7361 u34 34),Z404⟩,⟨(R u89 Z1290 89),Z4896,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u112 Z2064 112),Z5832,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2833,Z6814,Z2833,Z2833⟩⟩,⟨⟨(R Z643 u9 9),Z3832,Z7497,(R Z643 u9 9)⟩,⟨(R u89 Z1498 89),Z5075,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2227,Z6066,Z2227,Z2227⟩,⟨Z3031,Z6950,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4123,(R Z7763 u34 34),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z5236,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),Z6314,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3223,Z7069,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R u48 (R u32 Z3284 32) 48),Z7100,(R u65 Z71 65)⟩,⟨Z941,Z4227,Z7821,Z941⟩,⟨(R Z1761 u97 97),Z5293,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2406 48),Z6390,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z298,Z3456,(R (R Z7253 u34 34) u74 74),Z298⟩,⟨Z1148,Z4745,Z1148,Z1148⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5603,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2669,Z6733,Z2669,Z2669⟩⟩,⟨⟨Z531,Z3701,Z7397,Z531⟩,⟨Z1368,Z4942,Z1368,Z1368⟩,⟨Z2122,Z5930,Z2122,Z2122⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6882,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z677,Z3868,Z7551,Z677⟩,⟨(R u96 Z1547 96),Z5127,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R Z6131 u34 34),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3081,(R Z6999 u34 34),Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z184,Z3333,Z7142,Z184⟩,⟨Z999,Z4379,Z999,Z999⟩,⟨Z1825,Z5368,Z1825,Z1825⟩,⟨(R u48 Z2456 48),(R Z6535 u34 34),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z330,Z3505,Z7293,Z330⟩,⟨(R Z1195 u85 85),Z4779,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2002,Z5706,Z2002,Z2002⟩,⟨(R u118 Z2773 118),Z6764,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z562 u67 67),Z3759,(R Z7444 u34 34),(R Z562 u67 67)⟩,⟨Z1406,Z5014,Z1406,Z1406⟩,⟨Z2167,(R Z5990 u34 34),Z2167,Z2167⟩,⟨Z2975,(R Z6904 u74 74),Z2975,Z2975⟩⟩,⟨⟨Z735,Z3886,Z7601,Z735⟩,⟨(R u32 Z1580 32),Z5164,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2295,(R (R Z6195 u34 34) u74 74),Z2295,Z2295⟩,⟨Z3132,Z7032,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3385,Z7171,(R u65 Z221 65)⟩,⟨Z1031,Z4531,Z1031,Z1031⟩,⟨Z1856,Z5417,Z1856,Z1856⟩,⟨(R u112 Z2478 112),(R Z6563 u34 34),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z366,Z3614,(R Z7322 u34 34),Z366⟩,⟨(R u96 Z1235 96),Z4854,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2030,Z5760,Z2030,Z2030⟩,⟨Z2795,Z6793,Z2795,Z2795⟩⟩,⟨⟨Z618,Z3800,Z7472,Z618⟩,⟨(R u96 Z1452 96),Z5062,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2205,Z6038,Z2205,Z2205⟩,⟨Z2998,Z6932,Z2998,Z2998⟩⟩,⟨⟨Z765,Z4039,(R Z7738 u34 34),Z765⟩,⟨(R u32 Z1633 32),Z5198,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2334,Z6266,Z2334,Z2334⟩,⟨(R Z3179 u54 54),Z7053,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z276,Z3427,(R Z7202 u74 74),Z276⟩,⟨(R u21 (R Z1065 u17 17) 21),Z4663,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5537,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R u113 Z2552 113),Z6672,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3656,Z7367,(R u65 Z447 65)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z4904,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2071 112),Z5849,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2838 u115 115),(R Z6842 u34 34),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z648,Z3849,(R Z7522 u34 34),Z648⟩,⟨(R u89 Z1505 89),Z5088,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2231,Z6080,Z2231,Z2231⟩,⟨Z3038,Z6956,Z3038,Z3038⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4147,(R Z7767 u34 34),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5253,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),Z6328,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3234,Z7076,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R u112 (R u96 Z3310 96) 112),Z7105,Z159⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4243,Z7830,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5305,Z1770,Z1770⟩,⟨(R u48 Z2410 48),(R Z6410 u34 34),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z308,Z3463,(R Z7259 u74 74),Z308⟩,⟨(R u21 Z1161 21),Z4757,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u118 Z1967 118),Z5634,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2673,Z6741,Z2673,Z2673⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3708,Z7404,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1382 u25 25),Z4978,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2134 u97 97),Z5954,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2936 113),Z6887,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z689,Z3872,Z7562,Z689⟩,⟨(R u96 Z1557 96),Z5139,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z6148,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3101,Z7005,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3341,Z7154,(R Z188 u67 67)⟩,⟨Z1016,Z4395,Z1016,Z1016⟩,⟨(R Z1839 u34 34),Z5376,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u48 Z2462 48),(R Z6543 u34 34),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z346,Z3517,Z7303,Z346⟩,⟨Z1199,Z4799,Z1199,Z1199⟩,⟨(R u101 Z2007 101),Z5724,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u118 Z2777 118),Z6772,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z567,Z3763,(R Z7450 u34 34),Z567⟩,⟨(R u32 Z1420 32),Z5028,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,Z6004,Z2179,Z2179⟩,⟨Z2984,(R Z6911 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z739,Z3987,Z7612,Z739⟩,⟨(R u96 Z1600 96),Z5176,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2308,(R Z6212 u74 74),Z2308,Z2308⟩,⟨Z3138,(R Z7037 u74 74),Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3392,(R Z7179 u74 74),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1039,Z4563,Z1039,Z1039⟩,⟨Z1860,Z5427,Z1860,Z1860⟩,⟨(R u112 Z2482 112),(R Z6567 u34 34),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z378,Z3618,Z7330,Z378⟩,⟨(R u96 Z1242 96),Z4862,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z5775,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2807,Z6800,Z2807,Z2807⟩⟩,⟨⟨Z627,Z3824,Z7484,Z627⟩,⟨Z1466,Z5066,Z1466,Z1466⟩,⟨Z2212,Z6043,Z2212,Z2212⟩,⟨Z3009,Z6939,Z3009,Z3009⟩⟩,⟨⟨Z772,Z4055,(R Z7750 u34 34),Z772⟩,⟨(R u32 Z1642 32),Z5211,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u101 Z2339 101),Z6282,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R Z3184 u54 54),Z7059,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z285,Z3433,(R Z7209 u74 74),Z285⟩,⟨(R u21 Z1100 21),Z4699,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),Z5547,(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨(R u113 Z2556 113),Z6713,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z471,Z3672,Z7379,Z471⟩,⟨(R u89 (R Z1306 u81 81) 89),Z4911,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R Z2864 u54 54),(R Z6847 u34 34),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z657,Z3854,(R Z7528 u34 34),Z657⟩,⟨Z1519,Z5100,Z1519,Z1519⟩,⟨Z2236,Z6094,Z2236,Z2236⟩,⟨(R Z3047 u115 115),Z6962,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4167,Z7779,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5261,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),Z6342,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3250,Z7081,Z3250,Z3250⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41597 ok41597)
