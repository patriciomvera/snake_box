import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s21972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371909862027747311674) (lf 57349) (lf 57349)) (node (lf 4094124061) (lf 107761535320076) (lf 4094124061) (lf 4094124061)) (node (lf 1827037) (lf 1107996566926999602) (lf 1827037) (lf 1827037)) (lf 3375425)) (node (node (lf 44533509398537) (lf 747686058359308302) (lf 44533509398537) (lf 44533509398537)) (node (lf 118211393167559) (lf 747675606824828942) (lf 118211393167559) (lf 118211393167559)) (lf 9298240007368016167116) (lf 3449251)) (node (node (lf 99517413531813) (lf 1157562554194542628) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 108856349179926) (lf 1695823) (lf 1695823)) (lf 140204310421719) (lf 7896026202248525037592)) (node (node (lf 3288719405) (lf 9076428662987640897544) (lf 3288719405) (lf 3288719405)) (node (lf 135254427492550) (lf 16375513170) (lf 135254427492550) (lf 135254427492550)) (lf 3162371) (lf 9298275992726942973982))) (node (node (node (lf 4764917767) (lf 9298276018015710412876) (lf 4764917767) (lf 4764917767)) (node (lf 4228341791) (lf 76971317280780) (lf 4228341791) (lf 4228341791)) (node (lf 16242262244) (lf 1098986069003223108) (lf 16242262244) (lf 16242262244)) (lf 3457353)) (node (node (lf 116560313417880) (lf 111055640731670) (lf 116560313417880) (lf 116560313417880)) (node (lf 119310502125705) (lf 1125977980355887118) (lf 119310502125705) (lf 119310502125705)) (lf 139654084772014) (lf 5756068777307456864272)) (node (node (lf 12215238823) (lf 108862456250418) (lf 12215238823) (lf 12215238823)) (node (lf 14966972615) (lf 129749620506646) (lf 14966972615) (lf 14966972615)) (lf 16712114361) (lf 6862963500321660567580)) (node (node (lf 168228903354419) (lf 1098953083653898248) (lf 168228903354419) (lf 168228903354419)) (node (lf 16711885013) (lf 9224119724561060380708) (lf 16711885013) (lf 16711885013)) (lf 3211529) (lf 9298122878036193493036))) (node (node (node (lf 15944059559941) (lf 9372081014206750490710) (lf 15944059559941) (lf 15944059559941)) (node (lf 1564833) (lf 1125976880844521484) (lf 1564833) (lf 1564833)) (node (lf 16711983273) (lf 1126034055449444434) (lf 16711983273) (lf 16711983273)) (lf 3359063)) (node (node (lf 14563877001) (lf 17248583748) (lf 14563877001) (lf 14563877001)) (node (lf 128657491869899) (lf 1062927584633438222) (lf 128657491869899) (lf 128657491869899)) (lf 68727597867061) (lf 9150296708473952649232)) (node (node (lf 19998818348) (lf 108860308865094) (lf 19998818348) (lf 19998818348)) (node (lf 14027432081) (lf 11140743206) (lf 14027432081) (lf 14027432081)) (lf 9372081034554964132026) (lf 8043564129339985739806)) (node (node (lf 65424633258007) (lf 747672310437429256) (lf 65424633258007) (lf 65424633258007)) (node (lf 1126021967399051466) (lf 9076689887159191650340) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3440925) (lf 7896161325630509187124))) (node (node (node (lf 1171471) (lf 1157533965012746248) (lf 1171471) (lf 1171471)) (node (lf 1459212463857270853) (lf 108861181181966) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16846250187) (lf 3285391)) (node (node (lf 999903581619609742) (lf 16510099574) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 121509793849541) (lf 16375513110) (lf 121509793849541) (lf 121509793849541)) (lf 9298262528114529304756) (lf 9297996761853464100880)) (node (node (lf 130304812884109) (lf 141303082745938) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832804037) (lf 129755526299716) (lf 14832804037) (lf 14832804037)) (lf 2089087) (lf 9297996769550045495326)) (node (node (lf 12416639129) (lf 9002902895471056437256) (lf 12416639129) (lf 12416639129)) (node (lf 16980353229) (lf 9224471006431507546150) (lf 16980353229) (lf 16980353229)) (lf 3195179) (lf 9150566945342316298294)))) (node (node (node (node (lf 4630585349) (lf 9372026955618059157562) (lf 4630585349) (lf 4630585349)) (node (lf 4094009373) (lf 134149814779916) (lf 4094009373) (lf 4094009373)) (node (lf 1826977) (lf 1099008059235991602) (lf 1826977) (lf 1826977)) (lf 3506497)) (node (node (lf 7674638256168252850316) (lf 1157536164438687758) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 14362984647) (lf 747675608972312590) (lf 14362984647) (lf 14362984647)) (lf 9298226494919463764140) (lf 3219847)) (node (node (lf 125356406571173) (lf 1157533967026012198) (lf 125356406571173) (lf 125356406571173)) (node (lf 52232104534031) (lf 134148203626518) (lf 52232104534031) (lf 52232104534031)) (lf 1144050661371822294) (lf 9371864807339775852568)) (node (node (lf 7583703085) (lf 6124958618387998687240) (lf 7583703085) (lf 7583703085)) (node (lf 5973401673) (lf 135255768875116) (lf 5973401673) (lf 5973401673)) (lf 3252619) (lf 9371765739143089799212))) (node (node (node (lf 40133852274697) (lf 9150548947436481200212) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819325111) (lf 7453367388276404027404) (lf 12819325111) (lf 12819325111)) (node (lf 1876133) (lf 9002920943954426413126) (lf 1876133) (lf 1876133)) (lf 3293515)) (node (node (lf 30238650327047) (lf 141303082745878) (lf 30238650327047) (lf 30238650327047)) (node (lf 13490495625) (lf 9002893891570336563214) (lf 13490495625) (lf 13490495625)) (lf 1974385) (lf 5829873768000938803216)) (node (node (lf 97318121824421) (lf 129753177489458) (lf 97318121824421) (lf 97318121824421)) (node (lf 8191291231262545068174) (lf 107763145932836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69827377979451) (lf 9371765730346996776988)) (node (node (lf 64324987412517) (lf 107761266884616) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 90165456814116) (lf 1794139) (lf 1794139)) (lf 3408145) (lf 9372026947921477763116))) (node (node (node (lf 42334217674757) (lf 9372063014101892137072) (lf 42334217674757) (lf 42334217674757)) (node (lf 2105533) (lf 78068681195534) (lf 2105533) (lf 2105533)) (lf 16711753897) (lf 3318163)) (node (node (lf 1279072873855819788) (lf 17248600134) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 51132458688581) (lf 9003074035555431710734) (lf 51132458688581) (lf 51132458688581)) (lf 1675405039931916340) (lf 7895981161854204739600)) (node (node (lf 3020201997) (lf 1098987169387544646) (lf 3020201997) (lf 3020201997)) (node (lf 185823237144659) (lf 137450094542886) (lf 185823237144659) (lf 185823237144659)) (lf 68727732084845) (lf 6862999530218191224862)) (node (node (lf 104465954168998) (lf 882780298319118344) (lf 104465954168998) (lf 104465954168998)) (node (lf 8389369947) (lf 9076897052742051069988) (lf 8389369947) (lf 8389369947)) (lf 3408159) (lf 8043618185729653817398))) (node (node (node (lf 43433863553039) (lf 1157554855733985288) (lf 43433863553039) (lf 43433863553039)) (node (lf 117111747322053) (lf 134149948997646) (lf 117111747322053) (lf 117111747322053)) (lf 62129722466349) (lf 3457393)) (node (node (lf 270361) (lf 141298250432548) (lf 270361) (lf 270361)) (node (lf 130305886871693) (lf 90163309215766) (lf 130305886871693) (lf 130305886871693)) (lf 69827109511255) (lf 7896161305839299887120)) (node (node (lf 8707709976289488437388) (lf 141304022384722) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 65426915254355) (lf 111063962566726) (lf 65426915254355) (lf 65426915254355)) (lf 17114783967) (lf 8043708244528061857822)) (node (node (lf 16711622809) (lf 1125974681821265928) (lf 16711622809) (lf 16711622809)) (node (lf 8523603999) (lf 107757643006002) (lf 8523603999) (lf 8523603999)) (lf 3326251) (lf 9372080996614564446262)))) (node (node (node (node (lf 1006706695) (lf 8043735291414593568844) (lf 1006706695) (lf 1006706695)) (node (lf 12685107373) (lf 738667308058443788) (lf 12685107373) (lf 12685107373)) (node (lf 2105561) (lf 8707755023276515573828) (lf 2105561) (lf 2105561)) (lf 3227973)) (node (node (lf 1745049) (lf 1157560353694859278) (lf 1745049) (lf 1745049)) (node (lf 12101460473106039095364) (lf 9224119712466432475150) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16175161519) (lf 3342715)) (node (node (lf 3691372583) (lf 141298384912422) (lf 3691372583) (lf 3691372583)) (node (lf 114912858300559) (lf 1107993268392067094) (lf 114912858300559) (lf 114912858300559)) (lf 1144050111280234678) (lf 6420178592157042720796)) (node (node (lf 11879702701) (lf 9002650693891923230728) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 137455463252086) (lf 5973385241) (lf 5973385241)) (lf 3326211) (lf 9298077842039919706156))) (node (node (node (lf 110512261177481) (lf 9371927890719907987540) (lf 110512261177481) (lf 110512261177481)) (node (lf 17114325175) (lf 891789697536802828) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 1107994367903809606) (lf 16443547845) (lf 16443547845)) (lf 3162451)) (node (node (lf 10256777031044749778950) (lf 11007172644) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 50033081294923) (lf 8707754993589701623822) (lf 50033081294923) (lf 50033081294923)) (lf 13577380161132188794928) (lf 7895909104260166680592)) (node (node (lf 101716168335497) (lf 1157536168062566468) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 129753378816036) (lf 5436465169) (lf 5436465169)) (lf 1702429936701104186) (lf 7822338307344378200092)) (node (node (lf 12416622757) (lf 129751499767816) (lf 12416622757) (lf 12416622757)) (node (lf 67626072694859) (lf 1125990074983792676) (lf 67626072694859) (lf 67626072694859)) (lf 3211543) (lf 9150404811357684154414))) (node (node (node (lf 112710479126669) (lf 141303082745889) (lf 112710479126669) (lf 112710479126669)) (node (lf 2105521) (lf 78070828679182) (lf 2105521) (lf 2105521)) (lf 136354744303784) (lf 3473761)) (node (node (lf 990895282853224588) (lf 1318994) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 59928820162629) (lf 11006148630) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576181) (lf 6863008529720864587792)) (node (node (lf 59926403915789) (lf 1157560357452955718) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610195) (lf 671794) (lf 64327403610195) (lf 64327403610195)) (lf 139105067245805) (lf 8855256897381701435422)) (node (node (lf 3825655849) (lf 1098953083654127624) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 91264968441894) (lf 8389369933) (lf 8389369933)) (lf 3227941) (lf 9298077847537477845046))) (node (node (node (lf 95668115996815) (lf 10805673996) (lf 95668115996815) (lf 95668115996815)) (node (lf 125358554316997) (lf 738668407570071566) (lf 125358554316997) (lf 125358554316997)) (lf 1639371844329504812) (lf 3178869)) (node (node (lf 1319065) (lf 1157536165915082788) (lf 1319065) (lf 1319065)) (node (lf 130306960629957) (lf 91262820859926) (lf 130306960629957) (lf 130306960629957)) (lf 8523800663) (lf 6420178589958019465240)) (node (node (lf 3154436111) (lf 1157560360539963508) (lf 3154436111) (lf 3154436111)) (node (lf 65426781003799) (lf 135253218738246) (lf 65426781003799) (lf 65426781003799)) (lf 1056895) (lf 7896161313535881281566)) (node (node (lf 11585104751533025091634) (lf 9395421196) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070879) (lf 909835981346619442) (lf 14967070879) (lf 14967070879)) (lf 3227955) (lf 9298077849736501100602)))) (node (node (node (node (lf 1543626759) (lf 8855419052257054507084) (lf 1543626759) (lf 1543626759)) (node (lf 16980091061) (lf 9076545758776975998988) (lf 16980091061) (lf 16980091061)) (node (lf 9445732885817342951584) (lf 909834882371895364) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3211591)) (node (node (lf 12147990681) (lf 141298384551958) (lf 12147990681) (lf 12147990681)) (node (lf 13490512069) (lf 78070828908558) (lf 13490512069) (lf 13490512069)) (lf 17114685647) (lf 3359103)) (node (node (lf 100617059377319) (lf 1157562554328760358) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 1098987168514752534) (lf 113813078204559) (lf 113813078204559)) (lf 113643749955258445950812216) (lf 8043492070646436053020)) (node (node (lf 11879686289) (lf 882780298318888968) (lf 11879686289) (lf 11879686289)) (node (lf 14564384969) (lf 747687703600218148) (lf 14564384969) (lf 14564384969)) (lf 3482023) (lf 9371873825534146887724))) (node (node (node (lf 109962438246537) (lf 9371927891819419615318) (lf 109962438246537) (lf 109962438246537)) (node (lf 466993) (lf 9224263826554996965388) (lf 466993) (lf 466993)) (node (lf 974887) (lf 9224434995226674561094) (lf 974887) (lf 974887)) (lf 3293523)) (node (node (lf 10330573028833030774806) (lf 1318962) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 181425459019851) (lf 909805195557945358) (lf 181425459019851) (lf 181425459019851)) (lf 16846348531) (lf 6862900443329807499280)) (node (node (lf 12416524453) (lf 1157560357318737988) (lf 12416524453) (lf 12416524453)) (node (lf 14027448525) (lf 11140481062) (lf 14027448525) (lf 14027448525)) (lf 140204713140459) (lf 6862963501421172195358)) (node (node (lf 1499191) (lf 6125057697579801018376) (lf 1499191) (lf 1499191)) (node (lf 138003676356811) (lf 7453376408669798318116) (lf 138003676356811) (lf 138003676356811)) (lf 3424537) (lf 9150422825756193669166))) (node (node (node (lf 112160656195725) (lf 1157515273314795528) (lf 112160656195725) (lf 112160656195725)) (node (lf 46734412161093) (lf 90169483231246) (lf 46734412161093) (lf 46734412161093)) (lf 16846266603) (lf 3178861)) (node (node (lf 10551960982613844549654) (lf 15839010924) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 59928551661581) (lf 13288128534) (lf 59928551661581) (lf 59928551661581)) (lf 9298276040563618513108) (lf 7822257235954015617040)) (node (node (lf 130304007577741) (lf 1157554860163170378) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327672045637) (lf 16778215474) (lf 64327672045637) (lf 64327672045637)) (lf 9445872513900345131196) (lf 7896044219945569435678)) (node (node (lf 8120639529) (lf 9002893888271801679880) (lf 8120639529) (lf 8120639529)) (node (lf 14832853197) (lf 9002893904764476096550) (lf 14832853197) (lf 14832853197)) (lf 3211559) (lf 8855401025763917086774))) (node (node (node (lf 113261375897743) (lf 1157559254048997388) (lf 113261375897743) (lf 113261375897743)) (node (lf 4899528711) (lf 738668409717555214) (lf 4899528711) (lf 4899528711)) (lf 139104396091565) (lf 3252619)) (node (node (lf 1315079681447624741) (lf 1157559255659610148) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8707854109071898132676) (lf 1098969576328445974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140204444672243) (lf 9297870665461944008728)) (node (node (lf 12819226791) (lf 7305541231908302716936) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068487) (lf 134153975529546) (lf 135804653068487) (lf 135804653068487)) (lf 2105599) (lf 9371927861033094037534)) (node (node (lf 137451705696443) (lf 909804095509020684) (lf 137451705696443) (lf 137451705696443)) (node (lf 17114587343) (lf 1107994367903711282) (lf 17114587343) (lf 17114587343)) (lf 3391797) (lf 8043735281518988918842))))) (node (node (node (node (node (lf 17314136068) (lf 8855419042361449857082) (lf 17314136068) (lf 17314136068)) (node (lf 8389107771) (lf 108861046964236) (lf 8389107771) (lf 8389107771)) (node (lf 1827033) (lf 129749620506674) (lf 1827033) (lf 1827033)) (lf 3408193)) (node (node (lf 82209907429036952849072140) (lf 882794047180668942) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 117661570236615) (lf 7231871352502177021966) (lf 117661570236615) (lf 117661570236615)) (lf 9298240007368016167084) (lf 3473785)) (node (node (lf 125906229502117) (lf 1157532867514368038) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535523139655) (lf 111055640870934) (lf 44535523139655) (lf 44535523139655)) (lf 140204310421687) (lf 9371765728147973521432)) (node (node (lf 3288719401) (lf 639585915353808904) (lf 3288719401) (lf 3288719401)) (node (lf 1108007568621101254) (lf 16509747282) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3187075) (lf 9372080983420424912926))) (node (node (node (lf 4765048839) (lf 9372062994310682837068) (lf 4765048839) (lf 4765048839)) (node (lf 4228309023) (lf 1098955282677383180) (lf 4228309023) (lf 4228309023)) (node (lf 1941733) (lf 1107993268392181828) (lf 1941733) (lf 1941733)) (lf 3162443)) (node (node (lf 30238650343447) (lf 141300800765974) (lf 30238650343447) (lf 30238650343447)) (node (lf 13490512009) (lf 7305793436785970806798) (lf 13490512009) (lf 13490512009)) (lf 131957100495022) (lf 5829855753602429288464)) (node (node (lf 1384489) (lf 141300800766002) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 137447141425174) (lf 122609439662223) (lf 122609439662223)) (lf 9445854497302812229816) (lf 8043555121041219354652)) (node (node (lf 168229171789875) (lf 90169080578056) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564368537) (lf 882795691481907236) (lf 14564368537) (lf 14564368537)) (lf 3244301) (lf 9371909854331165917228))) (node (node (node (lf 24740957921293) (lf 9298239996915272777818) (lf 24740957921293) (lf 24740957921293)) (node (lf 2105535) (lf 9224470992137856385036) (lf 2105535) (lf 2105535)) (node (lf 15369576617) (lf 1126035154961088594) (lf 15369576617) (lf 15369576617)) (lf 3359067)) (node (node (lf 972878685320454280) (lf 13288128545) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1679437) (lf 1098956382189273102) (lf 1679437) (lf 1679437)) (lf 66528305913909) (lf 9297870661063897497616)) (node (node (lf 19998916652) (lf 141300532396102) (lf 19998916652) (lf 19998916652)) (node (lf 14027399313) (lf 129753513033766) (lf 14027399313) (lf 14027399313)) (lf 9298289549712696230074) (lf 8855220868584682405918)) (node (node (lf 65424633159703) (lf 8707610875103090622472) (lf 65424633159703) (lf 65424633159703)) (node (lf 137453719216330) (lf 9224263839749136498724) (lf 137453719216330) (lf 137453719216330)) (lf 3473693) (lf 9298140896832749518900))) (node (node (node (lf 17043571204103) (lf 1157536164036034568) (lf 17043571204103) (lf 17043571204103)) (node (lf 1459208065542299652) (lf 111060204470286) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1941613) (lf 3375473)) (node (node (lf 1318945) (lf 16778535034) (lf 1318945) (lf 1318945)) (node (lf 130305886871749) (lf 16509747222) (lf 130305886871749) (lf 130305886871749)) (lf 9298276040562678857908) (lf 9371783738148436525072)) (node (node (lf 846773498580074636) (lf 134151224066130) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416773) (lf 134153572876356) (lf 16443416773) (lf 16443416773)) (lf 14093889002893308837950) (lf 9371783745845017919518)) (node (node (lf 16711622839) (lf 9076689871766028861448) (lf 16711622839) (lf 16711622839)) (node (lf 6376087639) (lf 9224480013630762303526) (lf 6376087639) (lf 6376087639)) (lf 3244331) (lf 9298140897932261146678)))) (node (node (node (node (lf 2483134469) (lf 9372080998813587701818) (lf 2483134469) (lf 2483134469)) (node (lf 8389107757) (lf 135249326424076) (lf 8389107757) (lf 8389107757)) (node (lf 2105565) (lf 1126034055449444402) (lf 2105565) (lf 2105565)) (lf 3522881)) (node (node (lf 7674638256168252850312) (lf 88520216166414) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1646665) (lf 8707610878401625505806) (lf 1646665) (lf 1646665)) (lf 9298240007367613317292) (lf 3244411)) (node (node (lf 1368103) (lf 1157536166049300518) (lf 1368103) (lf 1368103)) (node (lf 12322848423588720623686) (lf 891820483057057814) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 1144050661371822262) (lf 7896161310237346398232)) (node (node (lf 3288670225) (lf 7231763262812585050120) (lf 3288670225) (lf 3288670225)) (node (lf 8120901719) (lf 137454792163436) (lf 8120901719) (lf 8120901719)) (lf 3260675) (lf 8043618180232095678508))) (node (node (node (lf 40134926082057) (lf 9298122900026426048596) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819325103) (lf 882782498282045452) (lf 12819325103) (lf 12819325103)) (node (lf 16443613413) (lf 9224281872839343685702) (lf 16443613413) (lf 16443613413)) (lf 3342667)) (node (node (lf 47830836371463) (lf 134151224066070) (lf 47830836371463) (lf 47830836371463)) (node (lf 14564270217) (lf 9224254820455253835790) (lf 14564270217) (lf 14564270217)) (lf 1657395039200706608) (lf 6346382602065745772560)) (node (node (lf 92919941079177) (lf 141303082745906) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465229) (lf 108862657576996) (lf 5436465229) (lf 5436465229)) (lf 68727731871803) (lf 7527109337371195686940)) (node (node (lf 64325255864357) (lf 108860778528776) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 1062939679261081636) (lf 51133398278219) (lf 51133398278219)) (lf 3440913) (lf 9298276000423524368428))) (node (node (node (lf 42334217805837) (lf 9372081028500401651824) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515681) (lf 882783596853772302) (lf 1515681) (lf 1515681)) (lf 136355549839560) (lf 3375457)) (node (node (lf 1279072875734892573) (lf 13557309514) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 59928551710789) (lf 9076861011850404134926) (lf 59928551710789) (lf 59928551710789)) (lf 1675407238955171892) (lf 8043555114444149587984)) (node (node (lf 7315234853) (lf 1157559257941311558) (lf 7315234853) (lf 7315234853)) (node (lf 185823505580115) (lf 13153894450) (lf 185823505580115) (lf 185823505580115)) (lf 114852675792889672658288700) (lf 7527082316872943042590)) (node (node (lf 1107989974287311014) (lf 891787497708077064) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869853) (lf 882796790993535014) (lf 6241869853) (lf 6241869853)) (lf 3490079) (lf 9297996782744185028662))) (node (node (node (lf 43433863536647) (lf 1157559253780561928) (lf 43433863536647) (lf 43433863536647)) (node (lf 116561924391109) (lf 135249460641806) (lf 116561924391109) (lf 116561924391109)) (lf 68726792233005) (lf 3482023)) (node (node (lf 270353) (lf 882795697723179044) (lf 270353) (lf 270353)) (node (lf 130306155323589) (lf 882795691481792534) (lf 130306155323589) (lf 130306155323589)) (lf 69827109511223) (lf 8043744265628499492880)) (node (node (lf 1433647) (lf 1157559260491448428) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 13288226886) (lf 52232641470535) (lf 52232641470535)) (lf 17114783935) (lf 8855364983772758523934)) (node (node (lf 1531963) (lf 9076861008551869251592) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 1062957271447273522) (lf 14967070935) (lf 14967070935)) (lf 3506477) (lf 8043681238323460374586)))) (node (node (node (node (lf 1543577607) (lf 9150539935839179931724) (lf 1543577607) (lf 1543577607)) (node (lf 16980091067) (lf 7305649320498383061004) (lf 16980091067) (lf 16980091067)) (node (lf 1777825) (lf 9002902928456405270596) (lf 1777825) (lf 1777825)) (lf 3260741)) (node (node (lf 1482909) (lf 1318934) (lf 1482909) (lf 1482909)) (node (lf 12101460473106039078920) (lf 882783596854001678) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 17114734799) (lf 3391869)) (node (node (lf 3154436103) (lf 1157554857747251238) (lf 3154436103) (lf 3154436103)) (node (lf 14027448519) (lf 1126007667169984534) (lf 14027448519) (lf 14027448519)) (lf 2039929) (lf 6641539521041959993372)) (node (node (lf 11879702697) (lf 9126985736) (lf 11879702697) (lf 11879702697)) (node (lf 8120901705) (lf 747687701452734500) (lf 8120901705) (lf 8120901705)) (lf 3350935) (lf 9371864818334892130348))) (node (node (node (lf 110512261243017) (lf 9298239993616737894484) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226783) (lf 8707754992490189996044) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 1126008766681727046) (lf 16443547813) (lf 16443547813)) (lf 3195219)) (node (node (lf 10256777044238889312262) (lf 11140382753) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1486237360290627659) (lf 9002902898769591320590) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1974509) (lf 9297861653864642740240)) (node (node (lf 12416524455) (lf 141300398178372) (lf 12416524455) (lf 12416524455)) (node (lf 7583965261) (lf 134151425392676) (lf 7583965261) (lf 7583965261)) (lf 1702428837122097210) (lf 9371864809538799108124)) (node (node (lf 12685058213) (lf 134149546344456) (lf 12685058213) (lf 12685058213)) (node (lf 12765696389844770185298) (lf 7305793448880598712356) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3277079) (lf 7600896323561772761134))) (node (node (node (lf 112711552868493) (lf 1157502079175065608) (lf 112711552868493) (lf 112711552868493)) (node (lf 2105505) (lf 1062927584632946702) (lf 2105505) (lf 2105505)) (lf 136355549610152) (lf 3490145)) (node (node (lf 34636696838159) (lf 1056850) (lf 34636696838159) (lf 34636696838159)) (node (lf 44535388872717) (lf 11140382742) (lf 44535388872717) (lf 44535388872717)) (lf 139104664461525) (lf 7896026197850478526480)) (node (node (lf 90673421238059478307602444) (lf 1157562556476244038) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132995625029) (lf 15838576690) (lf 51132995625029) (lf 51132995625029)) (lf 139105067245757) (lf 9297978755151535980574)) (node (node (lf 3825655833) (lf 7305793433487435923464) (lf 3825655833) (lf 3825655833)) (node (lf 6241755165) (lf 1098969576328544294) (lf 6241755165) (lf 6241755165)) (lf 3260709) (lf 9371864823832450269238))) (node (node (node (lf 113260302041231) (lf 1157516373094875148) (lf 113260302041231) (lf 113260302041231)) (node (lf 1630279) (lf 7231862345302922264590) (lf 1630279) (lf 1630279)) (lf 1639378441399271468) (lf 3277173)) (node (node (lf 1319057) (lf 90170758676516) (lf 1319057) (lf 1319057)) (node (lf 121509793800333) (lf 882796790993436694) (lf 121509793800333) (lf 121509793800333)) (lf 8523800631) (lf 6862900447727854010392)) (node (node (lf 11879702695) (lf 1157562559697469558) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 137452242026566) (lf 65426780905495) (lf 65426780905495)) (lf 1056893) (lf 8855419026968287068190)) (node (node (lf 12752224443) (lf 747674506507763724) (lf 12752224443) (lf 12752224443)) (node (lf 14967038159) (lf 108857154650162) (lf 14967038159) (lf 14967038159)) (lf 3277107) (lf 7896134307331279798330)))) (node (node (node (node (lf 2617368583) (lf 9298140910026889052236) (lf 2617368583) (lf 2617368583)) (node (lf 16980091053) (lf 9224119711366920847372) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 9076707919149887209540) (lf 1925349) (lf 1925349)) (lf 3293511)) (node (node (lf 14295474329) (lf 17247387670) (lf 14295474329) (lf 14295474329)) (node (lf 110514274869385) (lf 1062927584633176078) (lf 110514274869385) (lf 110514274869385)) (lf 17114685615) (lf 3383707)) (node (node (lf 100067236446375) (lf 107756703334433) (lf 100067236446375) (lf 100067236446375)) (node (lf 14966972619) (lf 1107994367903711254) (lf 14966972619) (lf 14966972619)) (lf 13872528070710259286072) (lf 8855148809891132719132)) (node (node (lf 16174686377) (lf 891787497707847688) (lf 16174686377) (lf 16174686377)) (node (lf 16711885015) (lf 8707610890496253411364) (lf 16711885015) (lf 16711885015)) (lf 3514795) (lf 7896161321232462676012))) (node (node (node (lf 109962438312073) (lf 9150666042126304673878) (lf 109962438312073) (lf 109962438312073)) (node (lf 96718788214909369626001440) (lf 909804096046317580) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 581671) (lf 9224471024023693590598) (lf 581671) (lf 581671)) (lf 3342675)) (node (node (lf 84628054252200188107210760) (lf 2105394) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 120410416455883) (lf 8707773007988211138574) (lf 120410416455883) (lf 120410416455883)) (lf 137455464251635) (lf 7600770206279531741200)) (node (node (lf 11342749833) (lf 1157536168196784198) (lf 11342749833) (lf 11342749833)) (node (lf 14027448521) (lf 107763280150566) (lf 14027448521) (lf 14027448521)) (lf 9372081034555501134042) (lf 8043555122140730982430)) (node (node (lf 34638307680295) (lf 738665109035188232) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126021967399051466) (lf 891802891676336164) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3490073) (lf 9372026949020989390894))) (node (node (node (lf 112161729937549) (lf 1157516372826439688) (lf 112161729937549) (lf 112161729937549)) (node (lf 42336097181701) (lf 91268994875406) (lf 42336097181701) (lf 42336097181701)) (lf 15906726091) (lf 3244397)) (node (node (lf 10551960982613844549646) (lf 17248911468) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 100344827939109294114897932) (lf 13556596758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9298276040563618513076) (lf 7896044212248988041232)) (node (node (lf 103915460010125) (lf 1157559258209747018) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308438262711230546) (lf 108864805060676) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9445872513900345000124) (lf 8043618172535514284062)) (node (node (lf 8120639513) (lf 9076680864566774104072) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 891803991187963942) (lf 16980353243) (lf 16980353243)) (lf 3424553) (lf 9150548930943806783542))) (node (node (node (lf 1187857) (lf 141296773808142) (lf 1187857) (lf 1187857)) (node (lf 5302181895) (lf 9002749776382260445198) (lf 5302181895) (lf 5302181895)) (lf 132507057627309) (lf 3277175)) (node (node (lf 1315075283132653572) (lf 1107975679092113444) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8117504253868195217548) (lf 1107976775717404694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905775538359) (lf 6862972505321892069400)) (node (node (lf 11745419407) (lf 7453115184498247565320) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568621101254) (lf 135253487173706) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2105597) (lf 9150666011339979096094)) (node (node (lf 16778756283) (lf 90169349013516) (lf 16778756283) (lf 16778756283)) (node (lf 14966972575) (lf 111056177938482) (lf 14966972575) (lf 14966972575)) (lf 3424565) (lf 9298113878533520130106))))) (node (node (node (node (node (lf 872488965) (lf 9298140900131284402234) (lf 872488965) (lf 872488965)) (node (lf 4094074909) (lf 9395912716) (lf 4094074909) (lf 4094074909)) (node (lf 1827025) (lf 134148203888690) (lf 1827025) (lf 1827025)) (lf 3440961)) (node (node (lf 82209907429036952849055752) (lf 1157532865903755278) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 13826064583) (lf 7305658328797149446158) (lf 13826064583) (lf 13826064583)) (lf 8855504637150434525356) (lf 3506553)) (node (node (lf 125355869667493) (lf 891803990382395425) (lf 125355869667493) (lf 125355869667493)) (node (lf 44535523139599) (lf 5503336470) (lf 44535523139599) (lf 44535523139599)) (lf 135805995245751) (lf 8043618169236979400728)) (node (node (lf 3288719377) (lf 78074452492296) (lf 3288719377) (lf 3288719377)) (node (lf 135254830145734) (lf 16778215506) (lf 135254830145734) (lf 135254830145734)) (lf 3195139) (lf 9371765736944066543656))) (node (node (node (lf 1122313) (lf 9372081008709192351820) (lf 1122313) (lf 1122313)) (node (lf 4228243487) (lf 1125976880844259340) (lf 4228243487) (lf 4228243487)) (node (lf 2007269) (lf 9076861041537218084932) (lf 2007269) (lf 2007269)) (lf 3244363)) (node (node (lf 47830836387863) (lf 10805198870) (lf 47830836387863) (lf 47830836387863)) (node (lf 14027399365) (lf 882783597793673230) (lf 14027399365) (lf 14027399365)) (lf 139654084542638) (lf 6346364587667236257808)) (node (node (lf 22542605918217) (lf 10805198898) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165199) (lf 91270471270436) (lf 13893165199) (lf 13893165199)) (lf 2056315) (lf 6862972507520915324956)) (node (node (lf 168229171806259) (lf 91268592222216) (lf 168229171806259) (lf 168229171806259)) (node (lf 16711885001) (lf 891802890870865956) (lf 16711885001) (lf 16711885001)) (lf 3293453) (lf 9298140892434703007788))) (node (node (node (lf 42333143965709) (lf 9372026973210245202010) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548465) (lf 9529638926) (lf 1548465) (lf 1548465)) (node (lf 16712081577) (lf 9224480052113669275756) (lf 16712081577) (lf 16712081577)) (lf 3391835)) (node (node (lf 1286173) (lf 13288874054) (lf 1286173) (lf 1286173)) (node (lf 44535388921925) (lf 1107963581578231822) (lf 44535388921925) (lf 44535388921925)) (lf 68727329169461) (lf 6862963493724590800912)) (node (node (lf 19998916654) (lf 1157554859894734918) (lf 19998916654) (lf 19998916654)) (node (lf 50033618231379) (lf 134151559610406) (lf 50033618231379) (lf 50033618231379)) (lf 9372076526007534436538) (lf 9150368773764572102686)) (node (node (lf 135802102669479) (lf 9002758780282980319240) (lf 135802102669479) (lf 135802102669479)) (node (lf 137453853434058) (lf 909817290185850916) (lf 137453853434058) (lf 137453853434058)) (lf 3490077) (lf 9372026952319524274228))) (node (node (node (lf 25840603766799) (lf 88519813513224) (lf 25840603766799) (lf 25840603766799)) (node (lf 1459212463588810756) (lf 9530130446) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 68727060930637) (lf 3408241)) (node (node (lf 270367) (lf 17249026170) (lf 270367) (lf 270367)) (node (lf 112713566560397) (lf 16778215446) (lf 112713566560397) (lf 112713566560397)) (lf 2023543) (lf 7822338300747308433424)) (node (node (lf 1062952877965025444) (lf 141303619682386) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1098999269854716100) (lf 135253084520516) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 17114816759) (lf 7822338308443889827870)) (node (node (lf 12416622761) (lf 9224263824355973709832) (lf 12416622761) (lf 12416622761)) (node (lf 6376087631) (lf 891820483057057842) (lf 6376087631) (lf 6376087631)) (lf 3260715) (lf 9372026953419035902006)))) (node (node (node (node (lf 4630618117) (lf 9372026963314640552008) (lf 4630618117) (lf 4630618117)) (node (lf 8389107741) (lf 137448349712396) (lf 8389107741) (lf 8389107741)) (node (lf 1810593) (lf 7453376426261984362564) (lf 1810593) (lf 1810593)) (lf 3178821)) (node (node (lf 7674638256168252833928) (lf 141296774299662) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 40136939708425) (lf 9002758783581515202574) (lf 40136939708425) (lf 40136939708425)) (lf 17114734827) (lf 3277179)) (node (node (lf 3154452519) (lf 91264968343585) (lf 3154452519) (lf 3154452519)) (node (lf 114912858300615) (lf 909834881834975254) (lf 114912858300615) (lf 114912858300615)) (lf 1117028513516011702) (lf 9372026936926361485336)) (node (node (lf 7583703081) (lf 7305550239107557474312) (lf 7583703081) (lf 7583703081)) (node (lf 5973385289) (lf 135256305746036) (lf 5973385289) (lf 5973385289)) (lf 3293443) (lf 7896125292435443646508))) (node (node (node (lf 79791760605864921497911300) (lf 9150566961834990714964) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819292335) (lf 9076680866765797359628) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1062958370959016006) (lf 15906676933) (lf 15906676933)) (lf 3490125)) (node (node (lf 47832447049751) (lf 141303619682326) (lf 47832447049751) (lf 47832447049751)) (node (lf 7969930299079227113608) (lf 7453376396575170412558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13577380161132188794928) (lf 6715317483540607893520)) (node (node (lf 11342766245) (lf 141303753916466) (lf 11342766245) (lf 11342766245)) (node (lf 5436465225) (lf 111061680865316) (lf 5436465225) (lf 5436465225)) (lf 69827243499579) (lf 8043618171436002656284)) (node (node (lf 64325524299813) (lf 111059801817096) (lf 64325524299813) (lf 64325524299813)) (node (lf 52232909905995) (lf 1098968476816916516) (lf 52232909905995) (lf 52232909905995)) (lf 3457297) (lf 9372062976718496792620))) (node (node (node (lf 9887797121270329483268) (lf 9372081032898448162936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 2105529) (lf 891790796242731022) (lf 2105529) (lf 2105529)) (lf 136355549839528) (lf 3408225)) (node (node (lf 10478164998020239958028) (lf 17248632906) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 42336231399437) (lf 9076897040647423164430) (lf 42336231399437) (lf 42336231399437)) (lf 139104933028083) (lf 9297933711458680799248)) (node (node (lf 7315365933) (lf 1107994367903711265) (lf 7315365933) (lf 7315365933)) (node (lf 185823505596499) (lf 13288128562) (lf 185823505596499) (lf 185823505596499)) (lf 114852675792889672121417788) (lf 7822230222052832739358)) (node (node (lf 135252682408119) (lf 909801896485994504) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241820749) (lf 891803990382493734) (lf 6241820749) (lf 6241820749)) (lf 3522847) (lf 7896107283534492270646))) (node (node (node (lf 9961593105863934074886) (lf 1157560353292206088) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 125358017413317) (lf 137448483930126) (lf 125358017413317) (lf 125358017413317)) (lf 1639378441600868428) (lf 3506545)) (node (node (lf 1319071) (lf 1157532867380150308) (lf 1319071) (lf 1319071)) (node (lf 114912724033677) (lf 891802890870751254) (lf 114912724033677) (lf 114912724033677)) (lf 8121147479) (lf 9372026932528314974224)) (node (node (lf 3288719399) (lf 1157560360003092588) (lf 3288719399) (lf 3288719399)) (node (lf 65426781003847) (lf 129755660517446) (lf 65426781003847) (lf 65426781003847)) (lf 9445881521099733975230) (lf 9150512888952648220702)) (node (node (lf 8254906427) (lf 78074720927756) (lf 8254906427) (lf 8254906427)) (node (lf 14967070927) (lf 1098986069003108402) (lf 14967070927) (lf 14967070927)) (lf 3162419) (lf 7822338323837052616762)))) (node (node (node (node (lf 2617319431) (lf 9298113888429124780108) (lf 2617319431) (lf 2617319431)) (node (lf 12685058221) (lf 7305658327697637818380) (lf 12685058221) (lf 12685058221)) (node (lf 2105553) (lf 9076689904751377694788) (lf 2105553) (lf 2105553)) (lf 3293509)) (node (node (lf 1745053) (lf 90170758299670) (lf 1745053) (lf 1745053)) (node (lf 114912455614661) (lf 891790796242960398) (lf 114912455614661) (lf 114912455614661)) (lf 17114734767) (lf 3416479)) (node (node (lf 3691307015) (lf 1157559255793827878) (lf 3691307015) (lf 3691307015)) (node (lf 122609439695047) (lf 909835981346619414) (lf 122609439695047) (lf 122609439695047)) (lf 66528440393817) (lf 6862900449926877265948)) (node (node (lf 11879702673) (lf 738665108095549448) (lf 11879702673) (lf 11879702673)) (node (lf 8120901657) (lf 7231871364596804927524) (lf 8120901657) (lf 8120901657)) (lf 3416479) (lf 8855364991469339918380))) (node (node (node (lf 92369178460297) (lf 9372026969911710318676) (lf 92369178460297) (lf 92369178460297)) (node (lf 17114325167) (lf 9002902897670079692812) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 9003074066341757288518) (lf 15369543845) (lf 15369543845)) (lf 3227987)) (node (node (lf 10256777044239291965446) (lf 11141390374) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 181424653697099) (lf 9076689875064563744782) (lf 181424653697099) (lf 181424653697099)) (lf 16577896691) (lf 9371648630159615164432)) (node (node (lf 11342766217) (lf 1157554859760517188) (lf 11342766217) (lf 11342766217)) (node (lf 7583965257) (lf 135250937036836) (lf 7583965257) (lf 7583965257)) (lf 1702429936633724986) (lf 7896161312436369653788)) (node (node (lf 16443154597) (lf 135249057988616) (lf 16443154597) (lf 16443154597)) (node (lf 12765696389844770185290) (lf 882795692421578788) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3293463) (lf 8043618181331607306286))) (node (node (node (lf 112711552966797) (lf 1157503178686709768) (lf 112711552966797) (lf 112711552966797)) (node (lf 9445588753034933305504) (lf 1098956382188781582) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1117024664285675688) (lf 3514795)) (node (node (lf 52228882882575) (lf 2105426) (lf 52228882882575) (lf 52228882882575)) (node (lf 59929625468997) (lf 409622) (lf 59929625468997) (lf 59929625468997)) (lf 139104664461493) (lf 9371765723749927010320)) (node (node (lf 97318390243469) (lf 111061479604298) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135158341) (lf 16375513138) (lf 64327135158341) (lf 64327135158341)) (lf 139105067180221) (lf 9371765731446508404766)) (node (node (lf 3825639465) (lf 7453367386077380771848) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 882796791933206566) (lf 8389369885) (lf 8389369885)) (lf 3309861) (lf 9371900852629469298742))) (node (node (node (lf 113261375783055) (lf 1157533965281181708) (lf 113261375783055) (lf 113261375783055)) (node (lf 5302198343) (lf 7305649321597894688782) (lf 5302198343) (lf 5302198343)) (lf 139104127639757) (lf 3309941)) (node (node (lf 1351717) (lf 141298250694692) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 91264968343574) (lf 130305886822541) (lf 130305886822541)) (lf 7986667575) (lf 7600770210677578252312)) (node (node (lf 11879702671) (lf 76974940848136) (lf 11879702671) (lf 11879702671)) (node (lf 103367511432038939215052822) (lf 13556662346) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1056889) (lf 9150566932148176764958)) (node (node (lf 137451705696443) (lf 76969169567756) (lf 137451705696443) (lf 137451705696443)) (node (lf 17114587351) (lf 1062958370958917682) (lf 17114587351) (lf 17114587351)) (lf 3309875) (lf 8043708259921224646714)))) (node (node (node (node (lf 4764852231) (lf 9298239989218691383372) (lf 4764852231) (lf 4764852231)) (node (lf 4228341815) (lf 882782497342373900) (lf 4228341815) (lf 4228341815)) (node (lf 1990885) (lf 9224281871739832057924) (lf 1990885) (lf 1990885)) (lf 3342663)) (node (node (lf 14295670937) (lf 141300398063638) (lf 14295670937) (lf 14295670937)) (node (lf 114912455614601) (lf 1098956382189010958) (lf 114912455614601) (lf 114912455614601)) (lf 17114456239) (lf 3473791)) (node (node (lf 11678318759) (lf 107760797122610) (lf 11678318759) (lf 11678318759)) (node (lf 122609439694991) (lf 1126008766681628694) (lf 122609439694991) (lf 122609439694991)) (lf 13872528070710125068344) (lf 9150296715071022415900)) (node (node (lf 32439284441139) (lf 909801896485765128) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564384921) (lf 9002758795676143108132) (lf 14564384921) (lf 14564384921)) (lf 3547567) (lf 8043744281021662281772))) (node (node (node (lf 900812294652559497) (lf 9372026971011221946454) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1564861) (lf 9224281840953506480140) (lf 1564861) (lf 1564861)) (node (lf 16175112393) (lf 9224480031222948347974) (lf 16175112393) (lf 16175112393)) (lf 3391829)) (node (node (lf 10330573028833030774792) (lf 13154656324) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 128656686547147) (lf 9002920913168100835342) (lf 128656686547147) (lf 128656686547147)) (lf 2007157) (lf 8043492064049366286352)) (node (node (lf 6789194545579406164104) (lf 108857154650145) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948559) (lf 108862791794726) (lf 16174948559) (lf 16174948559)) (lf 9372081034555501134010) (lf 6862972508620426952734)) (node (node (lf 30239992635415) (lf 738665111182671880) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060556427466) (lf 8707755005684329529380) (lf 122060556427466) (lf 122060556427466)) (lf 3375389) (lf 9371765743541136310324))) (node (node (node (lf 112161730035853) (lf 141296371384328) (lf 112161730035853) (lf 112161730035853)) (node (lf 46734143692805) (lf 9529868302) (lf 46734143692805) (lf 46734143692805)) (lf 2056427) (lf 3309933)) (node (node (lf 122056529404046) (lf 16375881844) (lf 122056529404046) (lf 122056529404046)) (node (lf 114912724082885) (lf 671766) (lf 114912724082885) (lf 114912724082885)) (lf 9298276040563618382004) (lf 8043618164838932889616)) (node (node (lf 130304812884133) (lf 1157560357721391178) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262711230532) (lf 111063828348996) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 9445872513899808129212) (lf 8855274911780210950174)) (node (node (lf 12416639157) (lf 7453376393276635529224) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 909818389697478694) (lf 14832804045) (lf 14832804045)) (lf 3522857) (lf 9298122883533751631926))) (node (node (node (lf 9346855575561) (lf 10805690382) (lf 9346855575561) (lf 9346855575561)) (node (lf 5839052807) (lf 9076536752677232869390) (lf 5839052807) (lf 5839052807)) (lf 139104127590605) (lf 3408249)) (node (node (lf 1315079681179164676) (lf 1157560355171254308) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8707854109071898132620) (lf 1125991174495322134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204444672183) (lf 7822230218754297856024)) (node (node (lf 12819226767) (lf 630578720125583368) (lf 12819226767) (lf 12819226767)) (node (lf 122060287959238) (lf 137452510462026) (lf 122060287959238) (lf 122060287959238)) (lf 2105593) (lf 9298239963929923944478)) (node (node (lf 16778772667) (lf 91268860657676) (lf 16778772667) (lf 16778772667)) (node (lf 17114587295) (lf 1062960569982206002) (lf 17114587295) (lf 17114587295)) (lf 3359035) (lf 8043744288718243676218))))) (node (node (node (node (node (lf 2483101701) (lf 9371927876426256826426) (lf 2483101701) (lf 2483101701)) (node (lf 8389107765) (lf 129751768203276) (lf 8389107765) (lf 8389107765)) (node (lf 2105567) (lf 135247849734194) (lf 2105567) (lf 2105567)) (lf 3473729)) (node (node (lf 79724190736521) (lf 891801246435426318) (lf 79724190736521) (lf 79724190736521)) (node (lf 14362935495) (lf 7453232281387094294542) (lf 14362935495) (lf 14362935495)) (lf 9298240007368015970476) (lf 3187075)) (node (node (lf 125356406538405) (lf 891803994342080550) (lf 125356406538405) (lf 125356406538405)) (node (lf 43435743043599) (lf 129749620244502) (lf 43435743043599) (lf 43435743043599)) (lf 140204310192311) (lf 7822338305145354944536)) (node (node (lf 3288703017) (lf 6051171642093026263048) (lf 3288703017) (lf 3288703017)) (node (lf 5973401685) (lf 134156257230956) (lf 5973401685) (lf 5973401685)) (lf 3227907) (lf 9372026945722454507560))) (node (node (node (lf 22541666230281) (lf 8043744303011894837332) (lf 22541666230281) (lf 22541666230281)) (node (lf 8523341855) (lf 7305793435686459179020) (lf 8523341855) (lf 8523341855)) (node (lf 1876165) (lf 9224480030123436720196) (lf 1876165) (lf 1876165)) (lf 3260747)) (node (node (lf 47832447000599) (lf 17247649814) (lf 47832447000599) (lf 47832447000599)) (node (lf 14564270277) (lf 8707745986390446866446) (lf 14564270277) (lf 14564270277)) (lf 139653681889454) (lf 6862873421732043227152)) (node (node (lf 10920724719606218145800) (lf 17247649842) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14966972559) (lf 11006263332) (lf 14966972559) (lf 14966972559)) (lf 69827377979483) (lf 7896026204447548293148)) (node (node (lf 1482805) (lf 9127215112) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 909817289648783396) (lf 16711884953) (lf 16711884953)) (lf 3211535) (lf 9298239971626505338924))) (node (node (node (lf 42334217707533) (lf 9298276025712291807322) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548449) (lf 747675606019391502) (lf 1548449) (lf 1548449)) (lf 16174882985) (lf 3539291)) (node (node (lf 1279055281669775372) (lf 13288611910) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 59928820162635) (lf 1125977980356149262) (lf 59928820162635) (lf 59928820162635)) (lf 1675407239156768852) (lf 7527046280379342618640)) (node (node (lf 1417261) (lf 1098987168514752545) (lf 1417261) (lf 1417261)) (node (lf 1522266157846528083) (lf 135251071254566) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2072701) (lf 9297942726354516951070)) (node (node (lf 135802505322663) (lf 9076545756577952743432) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869909) (lf 1098968476817178660) (lf 6241869909) (lf 6241869909)) (lf 3359007) (lf 7896044233139708969014))) (node (node (node (lf 43432789811215) (lf 141296371646472) (lf 43432789811215) (lf 43432789811215)) (node (lf 1459212463857246212) (lf 129751902421006) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 68727060930605) (lf 3441009)) (node (node (lf 270365) (lf 1157516374705487908) (lf 270365) (lf 270365)) (node (lf 121509793849485) (lf 747687700647411734) (lf 121509793849485) (lf 121509793849485)) (lf 8523817079) (lf 9371864802941729341456)) (node (node (lf 1062952877965025420) (lf 141303753916498) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761367) (lf 137452107808836) (lf 1761367) (lf 1761367)) (lf 17114816703) (lf 9371864810638310735902)) (node (node (lf 16711622825) (lf 1098953083654389768) (lf 16711622825) (lf 16711622825)) (node (lf 6376087583) (lf 909834881834975282) (lf 6376087583) (lf 6376087583)) (lf 3309867) (lf 9372062982216054931510)))) (node (node (node (node (lf 4630814725) (lf 7896161338824648720460) (lf 4630814725) (lf 4630814725)) (node (lf 12685107381) (lf 6125057699778824273932) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 891820483862380612) (lf 1777873) (lf 1777873)) (lf 3195205)) (node (node (lf 1482905) (lf 1107974028549603342) (lf 1482905) (lf 1482905)) (node (lf 44535120437257) (lf 9076545759876487626766) (lf 44535120437257) (lf 44535120437257)) (lf 16175161551) (lf 3309947)) (node (node (lf 2751782919) (lf 91270270304294) (lf 2751782919) (lf 2751782919)) (node (lf 14027448523) (lf 1098986069003108374) (lf 14027448523) (lf 14027448523)) (lf 1144050661371592886) (lf 6346391615862070296604)) (node (node (lf 7583703057) (lf 639585919380340744) (lf 7583703057) (lf 7583703057)) (node (lf 8120901717) (lf 137455329034356) (lf 8120901717) (lf 8120901717)) (lf 3318163) (lf 8043699245025388494892))) (node (node (node (lf 79791760605869319544422404) (lf 9298140914424935563348) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819292319) (lf 7453376395475658784780) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1098987168514850886) (lf 15906676901) (lf 15906676901)) (lf 3457359)) (node (node (lf 10256632915856673923078) (lf 141303753916438) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1663051) (lf 891790797048430606) (lf 1663051) (lf 1663051)) (lf 1657395039200477232) (lf 6862891436130552741904)) (node (node (lf 11879653543) (lf 1157533969039278148) (lf 11879653543) (lf 11879653543)) (node (lf 7583965263) (lf 11006525476) (lf 7583965263) (lf 7583965263)) (lf 1702429936701104218) (lf 8043681221830785957916)) (node (node (lf 11363716799950966136868) (lf 9127477256) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 67626341195859) (lf 1107975676205875236) (lf 67626341195859) (lf 67626341195859)) (lf 3522833) (lf 9372080991117006307372))) (node (node (node (lf 95118293082253) (lf 1319041) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450145) (lf 909805195020648462) (lf 1450145) (lf 1450145)) (lf 131956697792680) (lf 3440993)) (node (node (lf 14832345229) (lf 671777) (lf 14832345229) (lf 14832345229)) (node (lf 59928551710733) (lf 9224470993237368012814) (lf 59928551710733) (lf 59928551710733)) (lf 139104664576213) (lf 6862999522521609830416)) (node (node (lf 7315234829) (lf 1107994368642302022) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 13556596786) (lf 1744981) (lf 1744981)) (lf 114852675792886373586534460) (lf 6863008537417445982238)) (node (node (lf 1107989974287311014) (lf 74772294025224) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8389369941) (lf 909818389160411174) (lf 8389369941) (lf 8389369941)) (lf 3178789) (lf 9371846809433940754486))) (node (node (node (lf 9961593105864873598982) (lf 1157562552315494408) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 125358554284229) (lf 6125057700878335901710) (lf 125358554284229) (lf 125358554284229)) (lf 1639378441600868396) (lf 3539313)) (node (node (lf 1319069) (lf 1157533966891794468) (lf 1319069) (lf 1319069)) (node (lf 130306155323533) (lf 90165456699414) (lf 130306155323533) (lf 130306155323533)) (lf 66528440148023) (lf 9372080975723843518480)) (node (node (lf 3288719375) (lf 1157562559026380908) (lf 3288719375) (lf 3288719375)) (node (lf 47834326425623) (lf 134153707094086) (lf 47834326425623) (lf 47834326425623)) (lf 2105473) (lf 9298086841542593069086)) (node (node (lf 8254873651) (lf 7305550241306580729868) (lf 8254873651) (lf 8254873651)) (node (lf 17114587355) (lf 1107993268392067122) (lf 17114587355) (lf 17114587355)) (lf 3195187) (lf 8043699252721969889338)))) (node (node (node (node (lf 4764803079) (lf 9371900864724097204300) (lf 4764803079) (lf 4764803079)) (node (lf 12685058205) (lf 8707610877302113878028) (lf 12685058205) (lf 12685058205)) (node (lf 1712289) (lf 9224263857341322543172) (lf 1712289) (lf 1712289)) (lf 3342661)) (node (node (lf 1745077) (lf 141298250317846) (lf 1745077) (lf 1745077)) (node (lf 119310502125765) (lf 909805195020877838) (lf 119310502125765) (lf 119310502125765)) (lf 16174932143) (lf 3506557)) (node (node (lf 10846928735012546469894) (lf 1157560355305472038) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 13893198023) (lf 108857154650134) (lf 13893198023) (lf 13893198023)) (lf 66528440393785) (lf 7600770212876601507868)) (node (node (lf 11879686313) (lf 747672307484508168) (lf 11879686313) (lf 11879686313)) (node (lf 14564384981) (lf 7453232293481722200100) (lf 14564384981) (lf 14564384981)) (lf 3449251) (lf 9298086849239174463532))) (node (node (node (lf 109961364504713) (lf 9298140915524447191126) (lf 109961364504713) (lf 109961364504713)) (node (lf 499769) (lf 9076689873965052117004) (lf 499769) (lf 499769)) (node (lf 974919) (lf 9076861042636729712710) (lf 974919) (lf 974919)) (lf 3277139)) (node (node (lf 1253401) (lf 11141128230) (lf 1253401) (lf 1253401)) (node (lf 181425459003467) (lf 9224263827654508593166) (lf 181425459003467) (lf 181425459003467)) (lf 16846332147) (lf 6420178585559972954128)) (node (node (lf 11879653541) (lf 1157559257807093828) (lf 11879653541) (lf 11879653541)) (node (lf 7583965201) (lf 137449960325156) (lf 7583965201) (lf 7583965201)) (lf 140204713140467) (lf 9372026939125384740892)) (node (node (lf 1098981675520925860) (lf 137448081276936) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 138003542139083) (lf 9076680879959936892964) (lf 138003542139083) (lf 138003542139083)) (lf 3408153) (lf 8855274920576303972398))) (node (node (node (lf 94568470151309) (lf 10805641224) (lf 94568470151309) (lf 94568470151309)) (node (lf 1613893) (lf 1107963581577740302) (lf 1613893) (lf 1613893)) (lf 1941739) (lf 3539297)) (node (node (lf 52231030431767) (lf 15838576673) (lf 52231030431767) (lf 52231030431767)) (node (lf 51132458639373) (lf 13153894422) (lf 51132458639373) (lf 51132458639373)) (lf 139104664330421) (lf 7527109330774125920272)) (node (node (lf 130304007577765) (lf 141300800831562) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327403610181) (lf 16509747250) (lf 64327403610181) (lf 64327403610181)) (lf 9445872513900345131228) (lf 7600896314765679738910)) (node (node (lf 8120639541) (lf 882780299258789896) (lf 8120639541) (lf 8120639541)) (node (lf 14832853205) (lf 8707745999584586399782) (lf 14832853205) (lf 14832853205)) (lf 3326245) (lf 8043744286519220420662))) (node (node (node (lf 927837191354318991) (lf 1157554856002420748) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 5839069255) (lf 7453223274187839537166) (lf 5839069255) (lf 5839069255)) (lf 139104396091597) (lf 3342709)) (node (node (lf 10773132750418941878276) (lf 1157554857613033508) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 130306960629901) (lf 1062940778772611094) (lf 130306960629901) (lf 130306960629901)) (lf 13798732086666477617206) (lf 8855148807692109463576)) (node (node (lf 105015105872015) (lf 630578717978099720) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415303) (lf 129755928952906) (lf 135804250415303) (lf 135804250415303)) (lf 1056881) (lf 9298140884738121613342)) (node (node (lf 137451705696443) (lf 891789696731103244) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967038111) (lf 1098987168514752562) (lf 14967038111) (lf 14967038111)) (lf 3326259) (lf 7896161328929044070458)))) (node (node (node (node (lf 2617434119) (lf 9372026965513663807564) (lf 2617434119) (lf 2617434119)) (node (lf 4228341807) (lf 891789696731332620) (lf 4228341807) (lf 4228341807)) (node (lf 1990891) (lf 1062957271447388228) (lf 1990891) (lf 1990891)) (lf 3408201)) (node (node (lf 14295670941) (lf 141300532297750) (lf 14295670941) (lf 14295670941)) (node (lf 14564270279) (lf 1107963581577969678) (lf 14564270279) (lf 14564270279)) (lf 139654084772046) (lf 3506559)) (node (node (lf 12215189671) (lf 141300398063666) (lf 12215189671) (lf 12215189671)) (node (lf 13893197967) (lf 111056177938454) (lf 13893197967) (lf 13893197967)) (lf 16712130805) (lf 9297870667660967264284)) (node (node (lf 1378133375436881971) (lf 74772293795848) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564368585) (lf 9076545771971115532324) (lf 14564368585) (lf 14564368585)) (lf 3383707) (lf 8855401020266358947884))) (node (node (node (lf 1155085) (lf 9298276023513268551766) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 1098955282677645324) (lf 1564857) (lf 1564857)) (node (lf 16175112361) (lf 1126010965704982602) (lf 16175112361) (lf 16175112361)) (lf 3424597)) (node (node (lf 12416393353) (lf 13154394180) (lf 12416393353) (lf 12416393353)) (node (lf 128657491853515) (lf 9076707889463073259534) (lf 128657491853515) (lf 128657491853515)) (lf 68727597867093) (lf 8855148803294062952464)) (node (node (lf 163831125229612) (lf 108862456348742) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027432137) (lf 111061815083046) (lf 14027432137) (lf 14027432137)) (lf 9372081034555501002938) (lf 7600842271570151194654)) (node (node (lf 65424633258023) (lf 7231871349203642138632) (lf 65424633258023) (lf 65424633258023)) (node (lf 137453853442267) (lf 9002902910864219226148) (lf 137453853442267) (lf 137453853442267)) (lf 3391773) (lf 9371864822732938641460))) (node (node (node (lf 918828892453732493) (lf 1157532865501102088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 46734412128261) (lf 107761669537806) (lf 46734412128261) (lf 46734412128261)) (lf 1925323) (lf 3342701)) (node (node (lf 122058542678175) (lf 17248977012) (lf 122058542678175) (lf 122058542678175)) (node (lf 114912724082829) (lf 15838576662) (lf 114912724082829) (lf 114912724082829)) (lf 9150688575524852891828) (lf 8855274904083629555728)) (node (node (lf 130303739076749) (lf 1157562556744679498) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368581) (lf 13154009156) (lf 14564368581) (lf 14564368581)) (lf 9445872510601273245884) (lf 9150422816960100646942)) (node (node (lf 12416639145) (lf 891787498513547272) (lf 12416639145) (lf 12416639145)) (node (lf 16980353237) (lf 1062940778772971558) (lf 16980353237) (lf 16980353237)) (lf 3162411) (lf 9371909859828724056118))) (node (node (node (lf 44531361898509) (lf 1157515273717448718) (lf 44531361898509) (lf 44531361898509)) (node (lf 12027664488512367419398) (lf 9224110705267177717774) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 139104127393965) (lf 3424633)) (node (node (lf 1315079681447600132) (lf 1125990077601628196) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8707854109071898083468) (lf 107756703334422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905775308983) (lf 7896017195049270280216)) (node (node (lf 855780697969049742) (lf 9002641686692668473352) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 135254830153943) (lf 15838576722) (lf 135254830153943) (lf 135254830153943)) (lf 2105585) (lf 9372026940224896368670)) (node (node (lf 4094124085) (lf 9395650572) (lf 4094124085) (lf 4094124085)) (node (lf 106390194915959185433296928) (lf 1098989367538040882) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3350935) (lf 9298122885732774887482))))))
set_option maxRecDepth 524288 in
private def p21972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e42be87e70af61fa42b783cf012e02543de872903ae33fa1c1c5790afa1f9c2bd87e9097e130425587d4847302ec01280990af215f43f3857f0fca15ec3f484150816119c1c1878919f21b5411c82ff007e0154394838b0faa0f3c148861f898212ae04b87bc879f15e42be87e7072a024438142918af615e43f4820d07aa03ac2be87e70ade0a421c5c57b0af21fa410683d501d615f43f3856f097e0e3c148c51d095619f211cc5790af61fa41c1857d0fce15bc12b82690faa12fc1c783cf0a3a19f42ca863d06b9035e2bd85790fd215bc203825304860f5410683ff0476035c06f8754817702642bc857f0fca15ec3f48415081602ec23384650f121f4c1c1838b05220bfc01f805300aa1b5439480eb031e0f5410682390b5212ae2ca85bf01990e0e2bc857d0fce104412681db0706030e0618702871715e42be87e70faa0e3c2bd87e9097e15fc3f280bb08ca1f4c2338789013215bc12882490a3a19fc2cb85ab071633e443586d5084a063c271823902d20404226438b8af215f43f387d5071e15ec3f484bf0ade147433f85970b5615fc3f280bb08ca1f4c233878901321054205838b04720aa417f4239807e014c36a80eb047102ee04c85790afa1f9c2bf87e50af61fa42b78869071612ac33385970cfe0e0c05d87d5097e0e3c28e40bb8af215f43f3809910d20e0c151857f0fca0e2c25586670b2e176c4a280bb072a1c0c01987850876049a1c1c1d903b61e1401987028177026443485790afe1f941c584ab0cce165c33f85b910a215f43f3857b0fd215bc28e851b09820e0c3de80bb013a1c0a255c5790afe1f942b784aa871706340c7878500621b521c1c4e5013215e42088407054625141c183730fbd0a4604c85790afe1f942bd87e904d21f4c23282a910d108e619b80848133108c22b85790afa1f9c2bf857b0822102c203848101320e2c1c78393072a1f7c3ea87cf0e0609a41b2809d09b612d41bf40998afe15ec22b84810af215f43f387e90822102c04c84bd097e13043ea87bd06ca027404f825704d21c0c39487cf01d20f5410682390b2a16fc06542398af215fc3f283350afa1f9c0ed80e90ade104420385b70c3e19f405c82910a360dcc272837f0fbd026623185790afa1f9c2bf87e50af61fa42b7841504a6094404c872901ce0f541068cff0a9e08e40ec81db0d261a5c3c287030b2a166c33285c50962033419a8337007e1f3c36a8033011902662bf857b08ae120424184630af215f43f387e50ade340428e867d0cfe1a142ca85970b361a4c33385bb01321c0c07480bd004a33e436a818f066e12c204cc57b0af21fa42b7809b01321f543de83cf040e153a680c1db03ae1c0c04c87bc99ff08341ea851d0a9e33f633e8cfb8d2a1a4a67cc41504a60944029808c99ef003c679826699eb15f42bf844c99e7185c2eb80fe99e31754677c6490c2933b620f841b0afa15ec0da84da99d70f5406640d18816094c12480d08a8311742a04ce983de31a2673c57f0af6115c2404ce5869a18de00186370cc2162a671c3b1069533860cb81010279337e11d851b0c5a18122f5c5eb019932b6203857919593376214810499b7109c13843d187fe0f441ae4cd98bf206ba34cc59f0d32158a66bc429020d334e25b842099930cec1f68cd31992106415d839f04e1335613483dd05f5334e1eb83d904e1334625c8c96999f00041b7827e99930cec6648418999b0dc40e08700999712d428540dd81da0372664c297065132b6194845f0941195e0f781a48ca7167432b462d8b2e19fa2f5c3ff0b7e1a5432640c7995a031a1e8c64d0d2a18f2105c59b0ca60ffa0a9c20b02a50b6e201832882a70f44235815305b617ac32a862c8b631a242d84cc7824204f2475c8ed11d60952662c42704dd330e1b181b6998310d40844cbf832e08540808162997b09a41b248ff91fe240412a4cbb81e2030c2088254997303340d785c10d0217ea65bc4b9084132d60808215036d32ce22c8cb188461082657c459084132b62e2823b0b361822655c567094108a611481f2995319842f24ca7828e0502652c2c30569328e15a8c5798ae050a650c4270841030e07880c2993f0d2c64ec2b71937178c31a4c99897232622fec69b0bf9326621a8c9788ba1082288c5650a2115c62b2845d093d158e2b88562992b1a542df4c938aee12bc11d86690cd6181a648c6270571323e31a868b8cf21a2a646c3ff0c861a6c3254c8b85320a0a644c4330841190634d8640990f0d2c31cc6390996163c33a4c858bbe1966343865898ff10a463f4c83828232062ef85830cb211ca63fc1b5021116ce33085b28c37192430d4c7d98f605122c3c587000517a60b881448b27164c2f44c7b8bce1636001858f0b1931e615c8c570289169e34485a68c4b102c20383bc8bc719e431245898bc603ec2c485d08baf164c2eb4c7785ca09c263acc610bbd31ce62986309897000c62580fe98e3068c633834a98df192431c4c6d8cc218da635c299089531a61a681a518cf18e432485f498cb06f44574c638bda318634385ce98bf06a40d14c5d8cc217ca62dc2b70006189433c858698b3003c07d4c578bce18a6324862898ab188c629c6870c1931460438074989f03f4626c0031897173c34385808c331a2430c4c498cf2178a2ecc6890bb1311e19a818d095d) (ReplayFast.packedGroup 6 0x113422581230516339c2c780f70b52136c25a8939018a12c40e584551205031649a80c5079d16a602784250afe15f4226844b0516339c091858f01ee24d430183cf8afe15ec2bc83cf0b56212a07bc25102461094027857d0af615e420a82530c1a136c26c809f034e06d41a780c500ba02342d488f710ee03dc02580470d6916a6128824902d20f3c2d4460d896e12d420f88db009e0b2c2058407049a090c1df81cd057e01544ae81c11145163e027857d0af6102c203892b123e0b2c2c7892311d206d467684db057e12dc1df458f809e15fc2bd8579001e18341a782650c2a163c2ea80fb125611a4235884a8c1b15f42bd840b080e136420f84b712560b2c49183bf057d181e1d88ce881ef003c07b8cf104c9121e495896d049a090c2434603836a03122fcc939059625722eec37d0a1116be2d78465109216e6277883c8b5f15f42bd8579109a13bc420409f8afa15ec26d809f09b116ae23487ae8b5315ec2bc857f109610541298251049202340b486ef0f5e011c2348876879f15fc2bc83ce89c724b46328916879f119423587a8847315f42bd80950126025a070c57f0afa105420882ad0895034e1b18238809f15e42bd8825009e0a442bf881f01a6119c062879281a7013c148857d0af2208c2bd8825049a092406981b7079e25aa069c0e10246034a26ec42508990386148804f11ee15e42be88230af6209426e8817097e25ac04b823904b2069c49a828b001e038413144dd852224ac02788f70af215f4411857b104a0d3c26e8935001e099c080860d034e13042c1896b0bda18c421284db096a12dc4b0896d12de0d241a584ef0a56069226ec291009e15f42bc88230af6209424587bf09820d8c4b5448b849a09246614103855209b2080c26701c333c407e40d3884a33d2061c57f0afa04d4226409b8b3a16ba027c04f19ba026c027857d0afe040a04dccd7009f030c2bc857d104615ec412804f098212fc3df88170202027c02e404f818600fc07a857d0af2208c2bd882501361b9c027873300ba0f5410681010f7e075c0738cb8809f030c14885790af620942bf881f009e1e4c2338c7f12d5026e14885790af620942bf881f013604043c98467036a25aa04dc57901d6030c01f80f50afa208c2bd88250f7e081c0eb80d30e1206bc2fd85970b82026c6758732813715f42bd809b012e237a069c57d0af2208c1ca81d70af62094103857f103e0cdc0c780eb018600fc07a856f080e094c12181af0bf216542d485b70c06020c05c823b00c2034c070876681870a442be8579104615ec412857f103e122c3df84dd09c6040406187930e66119c4b5809f097e205a271c42919e913762bc848b036a1efa061c57909161efc148857b104a15fc40f841504a60944080813b0f26023406186e6896310a42bf857d025a1132245c429052215f42bc88230af620942bf824d0486069c260848b12d6136c49584b5089a25b40968487890e244a245c249052209442bc857f103e15ec412846702ce1e4a243c1cb08ab06fc02a43cf89821efa081c10308990e4e1318cf101f50e2e2158ce6870716fc34a85b68523108c67341898b3219a206bc48b0836121a062c25104920592061c0c5028e119c021805f10ed02ee2be85790a1502663358620812f138c20e84dc810b108c22540558af215fc3f280970f9e0cd42be87e70af61fa4042878908ce15bc0c484b10cd2166432886070cce165c2dc80c3013225ac26087bd01761c0c0ed80e900aa0e4c04f80b901ae1ca2042c5790afa1f9c04b80990af61fa41288249010a13043de81650afe15f4081810108a909a62ce85dc810b15e42be87e701761c0c0ed80c30afe1f9404b87cf07260cd404c857b0fd215bc20a840b12d6147423286830fa6166431082690526021412b82fe84d315e405d8703012e1f3c012802919f21b5205dc0550af215f43f380970f9e0e4c04c857b0fd215bc1288249052209a404e809b0f7a1ca410381d70a3a02ec33e81690b2a03d466c426980aa15e42be87e70af609a43f44291818601542bc857f0fca15f43f380990af61fa43c4846712d609a6260809d0f79030e2bf857d012e030a042c03f0af215fc3f2857d0fce025c3e78393066a15bc0ed851d0cfe165c05d80e90b561ca402786d5031e021205dc03f0af215fc3f2857d0fce025c3e783930af61fa42b78cff0522119436a80530fa5015604b8cc50af615e43f4857d0fce1f5425f857f0fca025c3e78099082a102c12680bb0fa60bfc01f825912d6119c3c4805300aa1b54394838b03b2075c3c28cb50f7909662bf857d0187109422540bb88ca096449a4097813215e42be87e70afe1f942bd87e90176030c3e98465012e1f5425f896b047224d4212844d0012138c09181a7125606842f681b50b0623dc2e780fc847310c413840978af215fc3f2857b0fd2030c3e984650afa1f9c30f8096818715fc2be8411081608e40618269089a10941b240c38af215fc3f282390f0a02ec012857b0fd21044126838308ce1e2467c86d5004e030a1c1c57b0af21fa42be87e70faa12fc161809912d6109431e4239847202641c1896b0586110c1e7863d81760a2c04c85790afa15ec208840709c613640d384b512da258449581a10bda160c30684ab126a0a644a2837b06da1f7a255c00904c50f3e11c8383012f)) (q (ReplayFast.packedGroup 6 0x1f2429387ca8b3714b429581688b2f15ec02787f10a4e1fba2cac2cb1181134e03380690e81133e40d881908ce1e3a0ccc4cf09a61082044c19901110cfe19f83d9083112be2bb84ae89af135c1ef855a8207109c081453f885a09b2245c457094d032e07382010195094e23f80c482d315ec2bc82530816101c124824303e6037c40587830172122c25c853d02d214fa2c1c4b90a7915be2bf857d053219fa28cc2e500b11416172805a8107063c19b808289df12d426ec4250841122e2bd85790afa21342088407049a090c1bf81cd1082015427780ad115d0f3e14d826c871712d41c5834f09b10e3e34b83838caa17121aec4b5084108e6124824303e506be218842082d311841de40d78afe15e4068c16b094902ee2ce85cc817323940f788ba813f15fc2bc849e804f15fc2bc809f004e034439b4027813e15ec2bc857f109615f4424841504a609441268249048605a40468cbb0dda1c3405c804f008a214c0138787017621e426087c5197e035c1e78876817315e42be857f109209441218249049a05a465d870d03b60e5420a8253013e023437680b90af6212c10683d5035e12fc41a8cd5101a00a601480bc835f105404f80b908160bf423185790afa15fc424825104860924126816919761c340ed83950af6212c2b78cfe82d315e42bf802506ba20d40b4870d0af6212c1ea820d0afa21241ca8382817b039c05e4169817215ec2bc857f109608341ea80e7013e15f4424856f082a102c12882490c4202743e280cb0b8217142cb859b0bf61a5c0d7854f01ea118c0b4823886bb15e42be857f10920e3c2bd884b097e02e410683d501ce027c2b784150816032c2e085c50b2e166c31f869706ba153c12b82fb009e02ec16c88788707039c0ed80bd817a0e0c065435b8492090c0fa41f981ce0ed4321859f0b7a032a05cc2af0afe15e405c88450af215fc121840704a6037c3bf83e70af6212c10683d501ce092406585bd0b3e190c1da85250a5619a205cc57b0af215fc425820d07aa039c05c870d0c42032c46f85c50b361a5c26e40b98af215fc12184070172094c06f877f0af6104420580a5014620f402a81f9077e0dfc23085050a7907e605c85790afe090c203825301be1dfc05180a50afa21241ca83a90af6212c10683d501ce07ac0fc848b106a12fc06585c11176165c634863f06b5122e2bc857f0486101c05c825301be1dfc2bd884b0afa21242b7841108160e540ed80a5014620f402a837f077e139428285250842146425e84c106ca1f1421a848a8a3308341ea854b19fa14620fcc249048611840fc451d8a0a108226ec20d07aa15bc2058407097a185212cc43504dd08e617e83cf009d06be26081d7035d02e605c85950b7e15e42bf857b109608341ea81d981ce032a066c0e7019902e62bc857f01ce15f442485b703b21c341ca81db017107662bc857f04721f1433e857d109209441268249048632ec310809d115a20d41c784dd03b21e1c019825889bb15e42be857f109215bc310851c847316dc2bc857f0afa212411c870d09ba0e3c048883489bb15e42bf857d1092075c2bd884b098219f42b7851c8473075c07383950171027e2bd85790afe212c2be8849007e187c38680e9072a076c26e86b509ba15ec2bc857f109615f4424809f0f8a130411c88ac89bb15ec2bc857f109615f4424809f0f8a1304349877f0c3e1c340ed8395007e15bc1268243014601540e684e50a3219f42ca85bf0b06137439b458381d20f542d544dd8af215f42bf88490af6212c04f87c5098208e446f409f8cce15fc2be824d0492027c25884dd036d027e126809f0cce092425881b6813f048c0d385790afe1a4c3bf857d1092187c38681db072a03a42bd884b0ade093412184bd036a02ec3818583014601540e684e5096a146433e8595084a027c39b83d5041a180a2c1c5790afa15fc42481db072a03a42b780b91136225c44e85bb001e166c07e86850b9e14642c184e50bda16e40d047038af215fc349877f0c3e1c342be857b049a090c218848b09b212d40e68055014616e236ac57d0af2332a2dcc5790afa15fc4248411080e22bc1bf85b88d6b1cdc1ea85ab070602e2349c40704a6090c06f466983ee2022333c5790afe187c38686670afe15e42038253049a090c06f877f0146072402a46678cd2199a33fc427089519a644c866910f615e42bf8325050a127c22b845f0532228c45484150816227417c82cb009d19a62bf857904a2090c030817102fe1eea333c8990876227a31ec57f0af2105465684a48c4315ec2bc857f109615f442484bf098220d404e87c48c3f15ec2bc857f109615f44248091011e20d404b84bf11bd18561df85250a95183607383e70bd5180e2b78415081616fc34985ab0a9e00fc23182fe8b8f115c24145af8afe15e40bd84a08b5b115c24f45ab841a0332042c57f0afa02122ccc5990b5916a634d85c689c71044203837c88ab115c25040c5885a09c205dc0d3018a02ec21280c2871715f42bd8579096a142428584db06ce06e40d3834918ce068205dc04f0afe15ec2c780550176107420f84b50902121c208840706fe115427140bb8b1e01540278411080e02ec1bf84e308aa0e2c243458f849a090c0e444558afe15f42bc85ae81ef25144b0836d12d90316027857f0afa15ec1268243084a) (q (ReplayFast.packedGroup 6 0x152e15c8c9b06950cbe08d84f705321fc41428301065e0ad43138c6d05320d9c1a4834f198913de21b8b2a86a711740d7432f8532109c0c6c2c304d9046e1a9814b0a96046c21b832f09ee1a140c682cb16b505ce0b9812f023913de0078b5a865f0d4c2a5811b029613943aa87e30d0a063615b83ab02961a1415a83010b1206e4292845d0ca6174407d80ff024604740b581410bbe1964238847309520634197820709ee12bc26086648fc7003c00387d513511d5616583530a96052c3aa85890372117426e8b630d262d2a26ec4b709b91d5627287550fab04d41518285050e00ec190839d06fd1d5600382cb1351046e1b8836d0faa1d540a5845d0ca618443f1868502362c2a3f1c00f16151d561b3828906021a243aa47d585961d561b88ad68ca3001c4cc454b86a6152c3aa845d0ca11f4e0e087be8ca31f540a586530ba210dc21384e50fa603ec091811d023e05ac0bc8141039a177c0f186590ca211323e9c4270296001c3e982a913551d5622e81af0296194c2f883670fe20db41b884f50ea9152e1a9814b0a960b0c3f1480d8c6e0d223f1c4e5084e20342f38c6f0fc60d22406c45d084e052c0a0816b023a04840ef81cd0ace128422387d28fab109c0a587d48a9711740d783670fe20dc41b684f50a9605ac0a0880d0bc9205e1a7834a8a9711741b387f109ea0dc41b681af0a96174c406cc5d0eab2c043df8b188a970474091875516990536238846d029a152a19ac21f001e3184629865901fe03ec131847103fe07540c183351925202e2c9814090130a54142480185320a1239bc1250e6d1ffe003870c86a710e41a947f398da0d323f8c299050d0d4e1a987e9886e2cf23f2c1a901fd1f8e1a782708f970a8c14c87c486a71f2c1a98b248fbf109c662826d072e0f7420c47d98736148a3e7c3a906990d4e22e852502961f3c25b87df0fb20a141808b3b05960d4c65147d982960a2c15187c50f922f2c5ec81a90fb21a323efc7cf083a052c22e87d585321f4e662826d069e0b0c1a486530c691f3e22e814b19421f3c14283010faa1f4c65182cb17961f660e08af28fa711743e947d588ba052c65087d50286328c2f282cb18ba06945e547d588ba32843e9c52516760d4e0a582cb001e194c15a87c90ba2184431180ff01f6099c32c81ff06aa0d4c23884730c0a19962a58cfb0cc91f3e22e814b19420a2c15187c516761f2616587c88f970dc456947c984c6194c30847c5801e001c4df47bf835206823decc5300051eee0a580fe8f5f05c40a042b185860ac432d834f068d1ea605985b30b151e4e008858c8f1f16342fa81a08aa712dc22e85450a86159c2a982548f1314dc210412982e604a408e47878c9617b2179c2f304e112ae16584aa8f0b069c0d1477f932a0024575476786da0dc457647558bf62dba39bc00701f506760dc812082370b2c0078267068a0ada07cc1b9033a046c09180f88e670ae41b3830105111bb616586ed0d111ca614286350602178c15c470d802616322d2c5a50bcd1c260bd811c8e070b2c344800f0ddb194c1808611050a0a2c13146b5864a0a12329cc490bc619340a082b508e205ac32945898242047c0b581230b111a6e34680ff037217440908c4902d605022e6c28b06020a122c4c589028113de251849f02d615840a084f70b9a179234ac01100fa00142c385a300991a062c685d50bce1a02349c1a90d1b068463180fe8d13052c165800f0d0a0ad2343c6110c9a11ca342c6230c5631842c9868181f619e60a08673824605ac08e4671801603ea0d7c4b7035d19ae22e86548cc30d541a4465b886a09c232ac4b71911194625484708c9312b4306c18907fd17fe07385ea818f039c063457787961832275c4eb004d146e2ba851a8193039c064454b8ae6152a2a7c5730a9d15362b9854c895b15dc25645cb8caa172a2c2c5ff0b0917de2ff85f68b6b19242da45a58c921692317c66b0c5d191634a86448c871a6c321464f8cc219ca326c6790cb5168e33c85a28b431a242d0464b8d0e19c21ffc65107fd182632783fe8b2319341ff45818c960ffa11dc6090475000e2c080028b0b164400144d78b0a000a06cc0e501b1036e07280da81d715ec26b408981e60222041c0eb0105032e1e580ca8cff0794670467d83ca32d2046c0f30119022e079808a81bf03b406f46058aee311a2afc57b0abd148e2be85228adb15e42b6455d8af615722adc57b0ab515662bd85588aaf15ec2ab45db824e08ec30286810bb519ee0d285f30285194e25483010945182e11d83ff0ca6182a300c23b03e217f43004669834a199e0a285f3995217ca31fc3250511016e043805a81c3030c07046218372069230fc43712e518563ac87f300ce1b6a2c5c58b0005160e2bd85790b05180e0f58c688bf706a407c45cf922e10ec4a845cd8cc219ea2e2c6610d1916764a9859d12e517062dd8908838724240e1889e8b3b0db44b443c18816101c1e040558b3a166c2bd80550b3a14a43f145ab8af615e42d5859b1002149c3ff45ab8af615e42d587fc86e70dcc2e2895086e70dcc2e044eb8afe15f441d84eb0fb117164a18371113d0dce1b68373114d17064b3836f115d16fe29a8c8f069916ee44c836f122116e6294852718f116de48881bf124d16ae41b85291071167e489896d037e24aa2cec57b00aa) (ReplayFast.packedGroup 6 0xd541328845068d24fe2178420927b00c404549398312170a496c3b106991a6634c8662924f0c04159492187622062487c12b0239243622d82e90579241e0f7867a88ab15fc2bc8454910b116c15e4883809e149c15b41959106221420c408d80f201cc0ca808c920b31bc1a6419d82d6067246fc105020e051c0d3860c91ab0a2c14348c18372047a45dcc7b028522b60968839109b047c41ec16b037219a23c2c78502111d560068688888f00643444129842a064412a406b8872111c035812902361d540968b408eab046c21484e5115a10a43aa8bd5112e0b2c0a085df104a19640048471138212a442641af8a8a14f41ed81e28253111c035811b086e04a4096883d0ea904a621a8105028e05042f38629035e24fc4a1812917b522a646a88d104a9229e22e8179195504a60948435020a041c08e811f042a05e40ee82549137225c0a04447886e111a3f3cc7b02811ec61aa84ca888f10e403588a7088e046c21487b10fce2f340b9812d096205e408f8107020a077410a892104a91f9e08d84290fce2cf23d8c11b0852139433587b1113604b4454489b97962f4c165887b86aa21e643d86110bc60ad4180887905111ec621487b10fcf04b408f81b911751ec63f387b090470d545a247e788520d9c27a84ed09e20a2414388bb064a1274224813702fe08b43f34447914e111c08d88391679194e0018c530e05111e08d883908521174035866b088e2f2c5e982cb06aa21ec30885e30ca6226c15a4447823619ac41c84470f632cec5a282cb1045111e22e8429107213941b384f509da0a1c45d8139088e112425087b10ace072a45dc107020a069c0a385f3834217cc0a048a7823610a427288a7115f04b4456c8391153047c083817903ba0732453c83d1679228e0d38106913f04ec083489d991a0eca44dc301028e128c1428447020922662f182b680d705ac08d883900d610e43f4484187520d2a40fc1b519ad1f261a0808880d705ac08d806b107210e408d8429107a207c5ea8a8908ba0c943e4481f907a046c21c84e5113a210416582b506020a241b3889b103d2106541832500f20a1414483f7053e0dfa035c16b023620e40b5884108722d0408d8439113a226416582b5060201ac142828905160a8c1b387e3103e00241aa866b1389227621c811b0c46314c44c82cb10f6226e1aa866b1689226621c8b3a8f930a14251828b0546111c4e080090f92225e0a3810490f70984145828710f30d9c40f487780121f8a428c14f00992136214813b10970a8c2274849869221161458367050d210608d8839107b046c21a84390ade20043f881af05320d9c1f9862704b209b4636834f072e0f7419c8349121e106241cc12d023920de16182709017202c31546218c42048241ac2a9198910fe21f84a28f97002400985868e070b2c13346ed82d6051234bc0130d13161c3f185e30b9919960d2845398ba162a1e3c31310110cd662680fa851f151429d82130abd07fe00381190b11078e10c855e83c3125c229418d83c6148a0a6c1c10349046e147811b029a046c0c68bb5059611742728437177607fc15a8301050a0a8c0f089bd18a6002419a817b14f200440014335823a111c25141ff8bc60cd40bd8a790faa26f400481fe866b188c62985e3023a04d44de800909560a2c142832514f207fe008858683c30a2c1518334831b046c0c641af884e0a643e58284831b23cc47a84370cca2eea0a6c4e5031a053421b845d021606bc0a58941127a303c165800f0f92194c2e8861101fe03ec13381ff098a32020d7c45d029606bc376814b0b1206e43498be8835f003c00387d513ad05360c6843708ba052c0858525035e250449e8c2f181e1094165800f0d12194c34287c90ba2184415b828b065a03fc07d826707ca048c0ff83c7071a082c22785df0d2e12a432c814c835f11740a584dd0e0630820c6c43708ba06bc0a584e5106a107441b818d17e606a434d800713be0aa409a826f023e00ec228835f03c2148a0c6c14b0fe20a642b7828506020c4c190818d10720ad241dc1b90d2520e631586850b26001c0a08cc504da05ac1cb83dd023a106409a886481f305040d0816b01f120de22e81af185e25944b186658cca1fc241ac45d194118360a185f30345182e14d8286866b12ac4de428f88720a3c08d8b98865f1ef4133428f8236052c19782cb001e10dc21c8835120e241422e86530f92174430880ff01f6099c1c681ff0bce177c3148659056a0adc238832d07ca0f1c306860483ff0e340ea82cb0296050c0a081ff043e0cd40c186230bb60ad415b828f07ca0f1c3054835801e0b2c412814b0282050c00782cb121a117419a87c90c461732412c5e719de18a413185cd8b9a0ad2197c11b065e1d523efc1e70a451d5621b843917b50cbe197811b0ea91f2e1808ca504d91d5621c8bd5121e2444332c299050a0fcc18987de865f052c08d8289050e1fc41518325065e179c21c8a830f961e4c4df432f82820c945ea81711549046e19786650eaa046c21b8b2b08ba1374599882386aa207e1a486350c62178c62982b50b9a098240ccc9d06991f8e3de82628ecf117426e432f865e046c594475582360cbc1658b288ccb046c3b38665065e046c1b3828906020ad43118c53050e0a8c145837115d612ac4ca466582360cbc165837115d5)))) (q (q (ReplayFast.packedGroup 6 0x101c068832904a209341248243018612c42d7845d02d2254c43788ff002e073a0b4c415080e034419485af08ba0d6c1e0841f0822101c1be88150561035e068816901ad0ac61b985aa82d3105420383290b5e05ec090841f0afa15e412682430bba0732068c39301a2035e4848411080e0df42dd816881a30e4c07380d1121215f42bf8027089a115409d885b002e10542258411055a0a2c06b81410bc2179c30c8c6f0b762444158827e81a30e4c2bf857901a2039c0a085e70c520adc04f845d12320ec44884455810a244c013857f0afa112c145844d0246094412688e7027a052c154869912050e4e013857f0afa11342bc80c30962129404f845d02d605ec08c841f0a1602141c981c308aa052c21b894488ab10dc477439384920944042816501ce11541c98855060e218222ac0850afe15ec2bc880b0f2a1e643cb84650b710e4e073833511de0c1c43f4335800e16220e7c007066907260de81a0838702143a7416982d2173c21b824d048605a40e784eb010a15ec4a281c308ce1f72073c0270392039c49d80c310c6005c25888f1000e15fc2be844d024602144ac814b06690726073808512b2009c2bf857d0af615e40e4811d09421294091841f08ba257c22584b10ade0a2c14088f1126214240a5895d072631643ac85d11892050c27384f10a5220fa0e4c08512b2039c013857f0afa1134258856f023223c4498814b1939039e2be8579049a090c48580e7191a10e44ae8325013e107c0e4850a82d315f42bc824d0486072428740e784a2090c0bf857f0af212844858251048605fc2bf8579083e18f425280270afe15f42bc843912ba258c284402781ce009c2bc857b0836107422a853d12be05a44ae857f0afa142c0dc84a102d6248c2c9c1ef0cd105a601380e70af215ec20d841d08aa14f44af808512b215f41288249084a10a44ad88f102ca15240a5816909ce1eaa22ac0e7083615fc2bc849f004e1154013835b0af215ec20e841b0a760ea40f5857f094205ac24f8301082a101c0308329028a179c21384250852255a22ac889064a16bc64640e7804e021420a840b0f1a106c2bc857f093e0c0420e84a102d6115421480e710160ad42f5862b0b2605143cd859a81cf021421388db004e039a2cdc1eb0b36165a3cdc02707811e3621382f88b2f15ec027881b0a52165a267c57f0af6133a34cc2cb072516e62dc896e8c3f003c131459d8c5a1822276c35504c90dae62e81a081ef315c15b40279286106c5e9802680db318407f4027883a15f42bc8027102a254403680f709e213b43d640f7810a25140a5842911dd01b62038411083a009c40a837b010a251434c840b084e1094214892f06ca252c477835502961e6a013c41b0afe15e4250841d102a02143d08027083a20540a58437085223f2013c4070822107420d881506f605ac03686990afe15e424f831f0602187c1b6836f06d6224400e81410bc2169c03780f70f1a009a07bc08501ee107420d857b0af211943c6804f057614ec2ce8549084a25c23c6c2270ac61a7c2e580d88c3f15e420d857f093e10742bd879f0f461e9c232878d057614ec3ce85270c3d1e9e04287a1886e25b2036c41b0afe15e4250857b0afe1fec3d3857d0f5605a420e841b0af21044203816b102a0dec3d084e9093e0c7c448830100d91fee2148427084a102c20883650d321074042857b080e1fec49a896b06aa20541bd80f7105520562be85790bbb104420385dc8ff7106c205841106ca1a6420e857f0af615e4128824d0492090c0a588f911d6127c1aa883308d2205415d853b105e17ac2cd81f50ff51d3e4b6814b11f91a66042857f0af625843a78943111a1a643d34943810a0944124842902c922363a7841b17a6250c2bc857f093e0c7c446808512c212840b5830100da1a660a5842911e901b60b4801d028217842d3806f00da10dc11383e9031e0cdc34c84ae8e9f2594042896108362f4c4a1854912d21d3c21b896692cb10944b248cd8c9a11c23acc02708ca05a23a7c41b0b051bce3ac874f014e1bca43ac2e5057921ce01a8443006d217e0b280568bd70214128824d0492090c4b7814b11fd165625c837e81cf1654466404b81ce082402585ea90b30d9c1a645c7801e099a22ac57b0af214ec29e83a903d631e2148c12b02090216148828b01090a4622a816b0afe15f42bd825104920a44216856f08960aa422b84830902051c17a81630962171c430887512120504002801518f5171e21d887310b60504002801718f50a462bf857d0af610542088423089a112c091829101c20ab409d845719ce120c16181470b8e0e4c473843b11dd171e070892f0876240a148c291058615f42bf8423089a115463281190962112c151857b10b223b442f80070b8e162242cc57d0afe108c2268c650962112c15181230af621642e3c1470b8d216622a816b07262164004814104c6314c2ef4393801e0e4a64ec00f0b11323e6398348991b24ec21d890a991310ac210480b90160ad24abc629057223c44ad893112ae003c4a04c6588aa15fc2bc8251048605fc22b8325093d311e22b842097b7314c1324bd58afe15e4128824302fe0c7c24f45838492090c0f9858297a715fc2bc8317093d2ed62418123028e3162580c5c50bc9275e0f5853c92e71fcc30949638502112a4a0cc6f19de) (ReplayFast.packedGroup 6 0x177625c84590a89173e15f83390581122622c84b70aa2150a20cc15f085e100c17a848508321222271c00909c50a3e230828e852f0a5c13745c388be0b022e0c35b07da0afa05fc0bf006916ee14c8427089d0be620b840d05f216e607980ef00b116de1b88c688b5f06a42d5c549190d169607980ed00e5168607980ed063201ca2cfc8c5051a215a2cdc43b1189166628f84da8b2f076406c85a90b79163e462843711c112be285848d089507760f281dd023d100e0af8108870b0a8c1424381831e0cdc25742c9870a100c1c0415b858a0b24304415782ba055c042415582aa056c04244a5869231cc13244a386320af21b9c2890946129422e83728b07118465b425384a6025a2bfc45f0afb0c7c15e457b86de0d222bcc11f045a0774013456f886a041a2a9c5410a8a12dc2af4231846215b2287c4350cb60afc136839f07da0f5c19d809e82330a1414483eb023114161d8854a89ff04ac27344eb82f60482274c3dd013d139e0828215020d138e146826289a30ec426144cf826a047208cc3990231130e15c8c9b069912c61708297013d12ae1fd83fd094d065e0cb82110109121e140850888d303cc078812b006911561338c730695106610c847701d6196a20ac483090a0864208c3e10ab5102e1fb80dc880f0fcc04f43c18aca14221ddc2cb05690e4e27f818c87170e5c1bf437387ea08c4283856c86b70b8c442433f843611fc2ae43358aba095622e84dd0abd082e2e5820b00fe036a128c14f10a216940a0424989a20864210845d0ab908e617a826c846b12cc0fe8235093d07f625984a283f7108c22b82f7038b12cc24241c388be0b9c15e41298266071408f4027804e04a20c4c0270aa50466013833e8187009c664409f804e1062042c02704a900b60fd823d03f9009e016809f08c2009c2bf857d0af22f4c2508bd5089a12c40618119010a062421b88ef048621820c4c02d013e11842bf857909422f542be8027089a046406184b10b06070c47e833510d90216016809f08c22f4c2c180850f422512070c14b0bf5027e0168239083e15fc2bc84a117aa15f4013844d0232030c258809f031207bc07088e910ba090e0a5833481c3062404f808503de24aa04fc239083e15fc2bc84a102d600b45e98085013e251421b896d028a12d41ad85e512d624ac62e8c5e813f00b411c841f0afe15e42508bd502d6027c18f8bd3004e02142be82510492113422584b101860384091824302ca0d6c0a5813f0bbe318433880fb000e1414429435b804e15fc2be844b051600b411c841f0af212845ea844d023212c40b5809f063e0c045e9887f11de007421b814511fa1784287861906ce09fa126c3671209090e20a8251127908e6016802703ff117c21041f598ce068a0c4c18912a600b422f8bd2831300b4013857f0afa15e421d8919089a12c4061845f120217ac43781ff0941039e172810281af053c0a0402d805a15ec2bc862504721502016c02d11c903460338065101502e61c181d880ab033404185990b85013e0b58620805f12dc64b402d81ce02e402a82cb005a1054205808501a215bc17c85250af6101c128824902ca013c3c8814b077600bc47a405584a2034401680b90ade149407380850816101c124824311da0eec499891f03ea05941d881ef02961e2a027c02d04a2034407380b90596105420580850ade0be402785270a4a101c12481650776133a016c0b909620154016818901ae152421c891481af1054205808501a215bc17c80e70596013c2be857b01ad0626068856f0872240a016c055096202e420a840b010a03442b782f9004e15fc2be844b0546113429280e70af61044203802d126e15241dd836512660ec440d8843108e20bc23484c30f4a19fc3e1402d81ce03442b780270afe15f4225844d02460a2c20a840b010a0be405c84b100aa14942bd84070596062401689150a920eec017891083131054205808501a215bc17c80270afe15f422582a30a4a039c2bd840710d615241dd8867005f0ec440d402d8596002425580150c1e18442d085e3005e00b4441857f0afa15ec40e882103b60e5419b818f0a3612bc0c4868280ab02e406884b10b1e1b5420a840b010a15bc17c852501ce15ec20383bb00aa0ec41268967009e16dc29387d080ab0344258858f0daa105420580850ade0be4073835b0b2e015416585f9120606fc48f435b8a4a0d6a05cc52501ce02142be840b080e0eec4b083b1017212c41c5892b0b1e0dcc4b6859f090e1f8402a84e90c050e2e073808512c20ec42058525080e0eec068856f126a15ec2bc841112d60d941aa8831105e14a41ad87f88173039c04289610762102c2928407077603442b78935004e15fc2be844b054621a4004844d024615ec20888f7071617542f380fd034e02e44b5836506aa20bc260882c8173009c2bf857d0a4a15ec2bc84db083e02e437684a08717039c042857d0afe009c22580d1054615bc49a83b110d20024145857b19de18a44a08265057225ac1a7830109b2107c04f4373804e15f42bd838a856331bc1a5424d810a25841658932839f0ae41808859051105a63458c49028611ac29940d789ce2082068c0d108762322068c0d101ae24641e0835b09c617042d540d781ce0214489802708ba108425c806b122d034606b857d0afe009c2268123082a)) (q (ReplayFast.packedGroup 6 0x3bc2098409049603cc12080f10442018c35083cb040203342de85a90bfa190c06c81f1076618942b288e106fe0734666406380d20f9c2928055048e00fc01a840d00c6232c230855300fe0f2c10080cd076a190c2de407f84420f9c292824b01e603bc120807f076a191c05d80d9014a028c35886ad0a0e073203fc0f301de091c20683c90e9e1aca031c8d903321892020c055007e00d407780690826102407980f10d4a1b1436586ab04420f9c02083cb040203342de85a901b2029436486250aca0dfa02ac03511b203cc1238417081a093c4388167029e015417e86ed0d8d01560778035049e091c0b388d910e2053c07986c50d96010429286ab04020f2c03483e7055e07e2020c0f3048e10342ae88e30a561b3201ac0350082232c161845f057d010616180f301de0abc02c86ec806b03bc46c80f3006a051c0a7805710e100d6076806901e600d446580d102de21f201ac0ef11b201a40798247049e01040b3803f0a3222f401a8857001201541f38255055e018403885a1118a138c3088c490c9a04fc239847103da020c04d864680ab03bc01a885711b203cc12782470082059c28c88bd007e01a4209841700c621f42d088c50b3e0ab4271872f0c221934239847107aa015410087ea80c7002406d4035849e091c020816501e603c409d8034808303bc034833110e20cd403f81430e42179c020836910fa018c2c64335866221c419a8369863e169219ac0ef0e46010412a433181e603bc02b425590fa036e03280630fcd01fe03483e704420abc46c807f10fa036c2e4864503da320c038c0f301da01c20f6c3c90a560ed203fc87100d20f9c15788d900ca01fc0a085e70bbe31bc32c84730a5607b423088e2849304ec08241ed91c6213c12580e3048e093c12085470792150c1da84b70972190c46e88a911c216041a88369069107661d888a883a7109428f844a8397109428f844c80d30cd403441bf91b2232c0ccc56500d623820b7c5a5060201c440540cb83b60e5466f40698cfa06fc0cc816f00d22364209824b0aca11744708543083a12dc29188dd040212a407980ed089a112c0e580cb0eea1b041e58381127207620e5c24b048e06dc09684391169032e07980ed03961ddc36183810cda0e0c06541cb882603b42068465098212fc3a58cbd0e9906fe0cc816f00d212a407688d90826092c2b2845d066a1d842a18467083a12dc39c852311ba1d7c26084d50e910666312816f81da238c46c816f0a92237403484670812091c1278241037e072c3ad87390e7a149c0cc8762839710240768247049e090429585290e761d043bc81998ada126c0cc41bf81da238c46c816f0a9223740348467081203cc123824f0482072c29585290d7a1cec3bc80b90ada06fc3b441cb81da238c46c816f0a9223740348467081203cc123824f04821d6c35c87390a4e02e43b187570ada06fe24c8199896a1084219816482df03b4471840d048e1574034867d0eee1d8429682010f0605bc0f680ed01e61d64361416f81e203b437c81d303b61d4c27e8780817305ac07980ed0602072a034c0ed01e6091c20680690aba238c05c81990eee1d84361852d0f061254249816f03961d1a0ccc0ed081a091c034855d11c602e446c84090482152446e81bf0eb6149c0cc8762837f102407682410a5614a43bc81998ada123427740b98eba1dcc295877c80d303b403486250172125424e876a8173189403480ed01721cfc249874281731894034867d01da03bc123840d01e2117405c816f0efa06642af416f81da124c19a876e817311742b280ed109e104c12580f301c603c42a383d5041a150c25b852302de124c3ab86f50d7602e43b6416f841a0f5407980ed01c603c437b875d0d7e1dec05cc21f030a076c05c823a80d305bc312830101e603b40df849500ee21f412486c300d21d1a124c247081a09520dfc0ed0efa14e40df41cb80ee1c3a0dfc40d048e03b4124877c82df151c2a0830101da104c12580f30aca11744708543096e22e4291816f10fa01dc24a817b116a072c0df875082df03b433e884f01e60cc40b786b90eba01a424a873c866303cc07686bd0ee61254269416f841a0f5407680e301e20f940b786a306621adc24a86f10d521d1235bc20d07aa03b407180f10dee1dec354c3950b2232540ec46a381e603b435b84950d7d05be10680f301da038c078821f00d21b0435181db01960e0c0b7823a8cfb03b407780f30e2a1c64354867d0e360cd438f852b11c6150424a84930e2101c60b580708cfb03bc076867d066a1c7a388c71100ee1c5c387c06910f909262af80ef01e206661248199014119f625480ed01de1c6438a88d90826092c2a3852b08ce238c38785410aca11742a1841d096e148c46e871d09821c4c26ac67d0899092626a82488eb30cdc0c780e319250dee2b2841308120dea312c247081a11742a944fd8826102412084fd0c4a06320e5c24b0482072a3a7c74f0abd0cd6206824706691d3e20482410a7213bc312459d8aea076c1ca859d0a351bb64658871059e236236ac24f048e03bc079885e8d3329d4341c43b14dd19fe142828905160d9c252465b829203ea31ec3eb06f902c607480e506de02c2312c7670ad90fde1fb80de8c430b8c15f460f8296050a304cc7501fd180e25a8c888bf3086c2f5c19102c5) (q (ReplayFast.packedGroup 6 0x129a0f8c2e7013d07b61df802883b7052c56041d985ce0a3a000c001003e061452641bf883629d453d831706aa0b041c283a9130e0d2c004863682cb0ea40b24199950a063e18b82bd02330464160418986aa003c0b74185862e19fa0b7c02106de20320b2c2c3057d058e161828b0fc503ce31b834a819703a4065404b87a6012a077c0e90b3903b614a84b081d7143c15e40e38052062206dc00b0cb502c601080b081a30b8c2e040cd88b61882064c43106c609ba063c45703f902f61f5838a8177115c11a40b989721442056c4b90781028e11783f6813710bc201408187360e4a03fc3e1067d01de21a826c80d3086c1ef855c80cb12cc226405f878a10041e1404587b6156a020c19102fd00d622b8602805300d402080450051010e0d48639069100a61258413006a0104244852311c200a44388247049e0904454806911260dc403f805f117a010c03b405f81da03bc01a804108b200a4438805f1196122446e884f08261034078825700ca0d94407870b10521dc43fb88270e6a0b141ca82010aed01fe120824701da03bc125824f115201a444988e106e2104c01a80410912148c22c802910e2017c46588dd109e03cc20680f105860bd440c88bd06ca0eac1d6806510521ba43b887f70e6a1c2c28b85150442080405e85ff0102031a034c41308120dfa033c4230966112a021c42d053208e2014c04108261024021806909720dfc44980ef006a010424488dd007e019c021806911720904123824b049e22a425c88e10826148c04d807f01e603c40e081cd0fb61f1c39386d30e021f5c3e681db0a2a08041e5802880ff105c206807f05f5026e20b840d05f60d9c1b687f11189010e02080c9083a12e4470804304da01fe14c8077886e2312021c24b082600d4020848901da03bc03388cb019212e42918241048e093c45488dd109e03cc071840d01e222f41b282cd001a01943f688110dca1cc43b2870704ce204c10083e70756010c11083950c22076c1058c49047606140a040718aca1512033c0350082116415f80350082122446e84590496091c127824105860b8c45e800d00ca099c3098c6d00d212e445488e105820d241b6806680d300d422c85430a8a116423e878880cf0c5c46240658496091c127824106aa22a202ac42308b212cc65880a50a6e1202022c5650bb9010602088e3008a00d422b8055014603b40798561117207bc3ad85350dba019434780b910fa18a43fa831f0572232a02ac0690f69010602a80ed11c600d422b840901e6090403380410ada22e40f786b900e224fc28085030db61b44056889280e322e446e824b01e6091c45881b703521b3a033c04501da238c01a8409049603cc123824f048202ec2b6807100ce21f403b831f0135019e4278463008e13e445c81ef01da038c07780f10e7a1bec39283e700ce0f2c3d9849300fd01c603880c9808e00d2038c0ed01e2140428188b903de224c379807100ca21f205dc035014b115c051c4b30941020e18f85c2808f115c658404591c622e40f78047008a010401a88b902d6020c45a8667034a06f4449408388ae22e446e816b02f621f40a285e518ba020c20e81a318be069c458840308d221c403e8856808f05ac07688e3006a102412580f3048e093c120856d09361274023887d117207bc0a285e518ba180c041850111520a2430a88c506de224a041c8dd117224fc62f88b0808f1024120856d02f622d4023849b196200d2023c5010c7e166a022c04101da238c01a846301e212f402a8083083e22e40f7875b0e0a201c022822707d2200c19b80470942198c0b585a901b2028c3344047831e12b2022c0ef0e5a00d423180470f1611e423d88050fde0f5410680450149011e077872d006a118c0238209008611dc40283d5014b153c1c780cc810700d42158c47006901fe3db87b9072a063c19b864880ab238c02a80350496091c1278241013610ac22d842080c7116c02fc2e9057d011e0a380f301de017c438804700861caa02ac0350496091c1278241083e12d445c88a90762232c02a82bf028e0ba4438814918fe22c202ac8e1120e0704449404191c6018c02a8041117203cc07680ef01e207bc35c86a70d5e1b8c36783e70796089c1028597014619ea020c247081a03b407788e301e6018c05d855b00aa213c01a80e3049e03c407588b903de1ae436286a70d5e1b641f3847f08f20f2c1c880410dbe0ccc0da859102c6325401f80c880c701fc4714055828e03bc4718035049603cc123824f04820154458814910e2017c174809a80ab091c20688e301e602ec2ad814718fd010636b852d0dcd00d60778055006a051c0798056806b00d402a82c30b7100d6123824f0082059401a80f3081a018c2ae88e30106029405dc0bb0a56149c37140bb8dc214b437740a58106238c20682470aba00d446c8409048215b405280f3096a02ea052c03511b203cc05280bb91ba152403486e0814b092c123824f048210cc210845f01370764465408391c600d403fc0f30dba01a60f788b880c7018c312806908c20b0401a80f30496091c12782410aca0c5c47088c506f61bac1b688a880d306fc3124063806a01a403180f301de1abc46c81430bbe196403f820d08e501fe07980ef0d5e0f2c07886a707ce22e433d82230146165a031c06907ce149402a803f006a) (ReplayFast.packedGroup 6 0x6dc1228215041e017402b81e305be0b9c1dc808b013e0aac17e41b783ba06da080ca59001e069c1b581dd0bda18c404981b7042a017416185c70202185c09185d7023e076c0dc857b03422922106c5490a65082e07f84730c9a17420e8cab7001e2ac42a484cb03a219da036c06d04aa08341aa820a821f1074187406d884602b4036869906da003c0d38381150a2ac455687030596185c080810f0b0901b6056869906da069c1c0806d15650e2e63383488703069c1c043838aca06ba036c00f070201b45584381801e10ec11c8a8b06f717543dd41e3883a106c15f854305ce078a1b6ca8908762aba1b5c00f034e318462980ff0b8e051c1b4c2c3012601721b2c43b14e902b60568a6906aa29921a3c28d0fc50d065608355159105e60e3817902410cfe54c835515390cde02e834100ad07c616f81f0866b04d408f42a185420a1a140c2c10b9e101a10ec22903e608ac09042098aca14ea0f0c28103c106160a58cf30e05058607e836b0ba505660b08159010902b600080ad0846061452c820915722b0c5608a990352032a104c88b0836063a101c5d70bee08720c2c18514d1032e00787030596185c0658100830b061452c84230406185c30985f718da0d241b382870886047c0dc87bf14b9080e00785c704ca0824145828706ce010c533418594b2003c0c240ef83520872065c5f7066902b60008a59001e032c5618423158202b455c87030c2e175c0ed40ad955e108c5608437158a2b0c12b841b153206a4077819906ca0e5c1d080ad04062b1c0dc854903421e1c26540ef955e2a6452880210352003c3de8aaf001e106c2e3826505860a2c13b828d057e1f044c7863d026a0e7401d40cb8002296407780ca861f159428540cb94c2108c00780cb157a2b24381861318da15ec52a42d584720b462ea85f5043b0cd407e40cb886e108c00780cb030e06a411c85f50cea068426481b90a260c3c101c41d0a1a142c1cb82d4830f082452482d10b8d032e21b8423001e08e42ea85f50cea29740d48c5f01fa03fc26487b10342080c0c385130aea06e410e80cb0dfa0cdc187cacb061e010a19bc41d0a1a142c1ce82d587ea0df2168c61318da15ea077ca59084603bc5598ab1152a003c0d4806d80da171c30b81d18bae1eea036c41b05860afc1d4834b190e18c4235806c808706a40078349008618c46308c5301fe11ac2e340ef801e03bc0b78a5481df10dc0078257083a106c0e8819906ca0e5c1d183a101de06a411c85d50bea19d407e80ff0342068c26487b1030e06e410e82030aea1434065830f0dfd08e66778c6f047103be211841d14922a6c54f802106de15ec056850d0a1218cc31a86311542155c0dc85610b621a2c62985490166171c41f852f05a20b541d780ee83a307441b78a4483a3003c085841b069218c431d8c6118a617dc2e3826505860a3415f82bd07da037419b81a9008606840d180fd01fe1d342b9821d040607440c380e50bb50cde0b78a48866b048c46081a0861f10dc1b78a5685fb04d401d429f8882142a11dc63b0c2e08e61a4827704c9089e14e8284838729ec1aa8a7883330f5c1ee82be800300040e18001044e066411c843914b508e65478abf001e108c11d8aca833300040cc81c3838610e411c425595660d545574239951a0d5454441c3959a0d5456241998472089c000819904aa0d9c21c841b05f6223c55a831703860b04141829f087a027c1f7849e84ab066420d8439156a2b1418b82c1057a0ea41618255068d066620d8881033108e6000823885f70c3c16f82bc851f0c043e782c0847310ec11c42558c62314c2e34239886e2a3a113c00114de10e453e400188460002100c617044d07e60d480fd18c217b462f40018402000452c81f915722a24560800f05962abc0a58223001e0882111c0030b1a31842f3823883f308140fc4221904a044c0a041f9801e07e45468abd04762b220fcc1f90442095454d822314a50956007823b8e06184430b8c490bae08e60a58141021a03ea110cabb04422a5a11ac2a3050d089e46a82648447003c0e4c01f08a606a40e44221801e06a452781bd03421a4c2fa85ed19de192c2e3846b0f6108060008201041b10ec54441db9532076c3f241f99516052c54382cb001e1c0c0fc86110aca1934548854908e5080621182010aca082c1aa8683087607e6007841b150e2a2c0a587030c2231242f1814103f20eea100c201041710ec54642018d06108c007843b0401082654b82cb153508061aa8a8715222a2c1d88703059606fe44c8610800300040df8a79001e2a2454c8ac3155e0c5c4868a5103b606f434941fd83de07660a586090c1d06fe21d8a8900030804000856503b20ea452d81bf03fa08161aa8a6883fb106c1a5863118a6171c16182bd062e2982000c201083607f40df800106aa2a745598acf062e07bc4868a55159206f41c2814b034a264463187368003000421182048003003c20d8a95062e0af400082c30f7a171a0dfca7b06aa06fa102c41b040a0ea415f82c105860c5c2e38ab3156e2ac430981a90a92193c3d8420588360d2c3188c530b8e0b0c15e831715662adc2d78ab0837f00040df42018876296a0ecc06303b107f65378a8d15022a441aa81a903de068c63885f5075233bc15f82c30b8d076620e841b03b20afa0fcc30102d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c22000c001005610a45974039829e050a000c00100562b72000c02b016a049c05a80210056000401c8a208317108c2128c08816b00840c581a9035602d4112c00b044902d60158001016906ae0c581a90042003c0d582258292312a0d5c02b000228120c5c02b009905462128ae0824f109c5f440b5884e28aa02ec423084a2e1a026c425170100e601583410baa108c007800318a6161c2d18c0305b205443f184e3009a19c41458039139d01462118c02805700ac028805d084e2bfa015c05100ba10a42138ba30876109c212802106de014402e8001083628745f6891d12362f2c0a4800b0b12135c2c380030b0a312c0dc86190b623124630863b035606b43d480b50282036c147802b044a060c2ed405180ba000409389f5001a10a4211842515d22c1c17482d903160142093c05d000210a42118425004210ec19f800d04d216142c3800306aa185c32f85a318c230245d6812701b6052c0ea8c4a867f288c0c48a1085d30d5458442df86aa15ea134c00d02dd0176214826900ba109c594426985be0174006826906aa09f62128b3284d309a413cc27d04f2129216fc05d000227ea134c41b065e1614161863b10820afa0c5c27d065d0176000818b0016108c212842700b9062e000818b084a109c0808ad704722b820c5c43b0baa179c2118425084e01740a480db028203fc091816b035204745a2405d93e22804503805d1411049e0a882d901f611c430f84e3009a062c302812704d219ba11cc355047101761b780428003109c000405788462faa01bc16b099d0006000803716bd0006000803705d20b7c0008425006e2c1401085850c2e00dc139842900ba015c16184e3139d0b7e000803705be0ba6007842917510b7e2148001006e02b45d485d50bce108c601814b0f5e03ec0a0867317a10b560dc84ea800310a40004217921e04ac4264001884a09cc16f805d05d20b0c02b8001006e0cfc16a843b042e2e6216ac00f03520b541a085d501fe052c5bf4341801e163219fcbc713ce003c00b834685770aec0d2430f8b1a0b4216fc425006e2e04597800f035202b4168801d08762e642118c4b02962f7a160c43b1725082e21d8b9880f7151c1054039824601ec01c404f8bce17d402781448557052c2ea85e704ef19e462c425b8bce1eba079c43b15e502b600e858c806f10a4079827300ba0b94000843b04b612f402b803708360c7c16080ad07522bcc5ca87c506de0084672425b88760b9401b842517b2085e18f80ac81e710a4079801d006e10ec213842316762d845948b4b0352052c6258007135204d408f811d037205ac2f940f3884a00dc060c42716c500de21480c115a2030420d8037057a0c0415f8273042e10941b783a9003a0d34319863b0c3209fc2c2825b014103060608425001e106c01b82bf075209cc10b801d15c20d5407940c186de003c20d8037057e0ea41398217003a339201bc42504e6085c01b80c115a1098609a81f1823e20f408e40c184e6085c212803705860074050c43b06de2ccc1aa834918da18cc30985b104c20a2c1468b25134604d408f82fd037202dc05940378142003c161801d006e09dc3f14037801e0b0c00e805106aa22ac3f1828b051a00dc4d040a186de0b0c0288355001e007446e87e305160a3401b89b280a3323c2e34037883616142c68ce50c7617541d4834905820d3c18d81f1018200dc01d8051024602840d380fc851f0a3c13f4217884a0aac02e800100ae003c18f80ad08360b041d482c30876085c1aa89c509c62be4309836f0fe50aae212805d0586000402b843b063e02b44dc8195802e0a3443b40ad883605ec21f870880bb0aac000404386aa010a000c425032a109402e84270001017602e8057015a0b7c1728a5e85bf106c15f83a9084e262c5258017000e08ce1b78ce481e3175407f40578836015c2be8087083608cc43982c101e2030418742ab883615f202bc057032b01742138aa280af106c19f82c305ca0ba417382df000201745548a4b154e0dbc02b819506360b041d483ef07720d3424f8aab0c6a12a42a4864d08d9015e06082ab05fa015a19fc41b057e0ea4213800100ba29cc5498aa9149606a41b7834d0c7610ec2fb8a8303420aee09a88c084670aec119400180022a9219bc5f70d210c3e18e81f085ef233430842d5802e00844cf4233810e08cc1f8807284ab05ec6284233810e3144039823301bd085e20d821585820af41d482c308a902b62138a7280af10ec5414001815a017402b800083c70bdc04f41e199de18a42e6861e81030e1409a811d023e02040f041db829603fc2ea8cef18de06de424826480af015c04782a305f9015e02b81b683b300542c241d185961a220e1c2c1057a0fac1ec83be80db0a8c01d405d815a017403641878d0a0ada0c2c14b1895022e2fa8c5e80af085c10a8337048a085c10a808b00ad0176211805c820300842c6405d80ba04041a081c3001e09540d3841d083610dc562833f03b207f40f58383158d040602e83550682070c0078255034e107420d8437159a0cfc0ec81fd03d60e0c567405d884601740d3810114ea2ab4558800f0309040602e81a714b2003c080800f05aa061a080cac114a22ae4010865281270ec42d5405d8846017453d8ac3156629542bd836b0c6101760d3810114ea221c0e8808f0126) (ReplayFast.packedGroup 6 0x41c5aa438383a20be40ee82cb009a01ac43c835507050e3e0e882f903ba0b2c02681bd08720dec43c835507060a441c6c08f136d0e0e668866b1719077600f804d169e06f421c8b7b19a2023c4d6800907062de41aa867f064a2df40ee8a628707023c4d68009096a0e0428f8b4f009a19fc1a784df034e1e3a1c0c4ef091e126425a81d30a3e121a083c1b518fe041c0a384730a8e112404b42ff912a063a17cc2f905fe0c5c22f81c305110bfe02682f908c2108425c843911f6063a17ccad103a201345968b27059606f421c8b3519a22cdc148c3b103de069463485f506ce18a44938288845b11746688421096e2f220eec1710b250746026822d05220e0414881d1045a013404781dd0012004c0b1429185f20746116804d03a208b4026829105fe0e0657a88a506d90bfe02682ff011e0772148c22d009a2bbc5cc82ff137a0e141518135023a125c227422d85220c5c0c7822d070a0024432429196ea0b2c597808f06f626ba047c13b19ae023c03641d183a22f12116c317031e058c1c2801510c9058e18b845f050a058c15e40698a3e042426f806909b50776432836d138107464aa836d17b9064600f81d0825713fc487812b0522047c0838191045a0774042437b8012005434443738182296a1b6c839025a041c2bc810486d720e4096816b11350556096815485f323cc0c74167864a05ec1b984ea82ab041c08284e7023e04740ee819102ce08b417c8154831f117c0c7428f809a33420edc547034e1382026c00103b6013456c41db809a076c56a425b8036096a0edc04d03b6108c56f41db851e003c0268add084a2b841aa81a903b50a3e026828e868f31ec2f443418036161219fc8b1031e2cb202ec1bd0f1d0136214804d00ba2cba191c1bd0cc90bfe004801303a10bde642847085df10a45dd41e385de078a133c2d1055507260b880a182960502028c3bb18aa1c0a026c04d003e017400081c917e6003c0288a9901422fec21181d11805014602e81c9124a00045f9841b0846300c133818f17f5013602e81c917a200045f9804d097a014400982f680a3003c340814b00a10bde5e88081139d07260e4805d08462dfa174c5d70bee03ba0e4c00f009a06a41bd81c905d20b4402e8b7485d3013417481c900ba028453242e980320bda0e4c00f039206a400782e903090bde0d4800f03090ba6007800100262cf44d58135029620ec08f42d185960782163c2c30c3d0a861bc83230511013602e804c84cf003c165844680bb108c02e41bf87b60ef204cc1bf04cd0176214805d001e0264598405d81320a8402e84bd06aa06dc2c2801f00260ad65a1808113610a8604c800116d9017604c805c82630de4190828881970d5406540bf826202fa13bc14b04ed096e2c6825a8527007c197426b85ee099a111c21b0a79026621480988143106c0154059810e016204cc09904460b2c135887b014109ae0008b4c8447026423182570836088c135800f024e2e9a135c099084a09ac5ff8355036e161400f8013179e2734040c081046909e612b8463024d09ae23182570836049a111c001083610945fb8355174a2fc4007818b029617542f380fb0282048c086816b023a2f3204cc429013105960518b4481970c9433f407586ce18fa018c32502f61c2403a8031050902660658099059621ec0d5800f02ca007c111416581320b2c06581ab001e111c2128b45014629a2065c09905960004595842502ca2dbc00f83550352032c59e416580022cac0078425065e0d545b7415182ca099a04cc42902a20262015c5a1005506de31d8617036d054613581510002106c59588b1031d09ae1aa80010836003c021836704d633bc0c5826505160a1c5b4426b83520dea0c5ccef18de06262e3816582ca0d2a051c63f02f613ac19280a300f1049e18b818f057a103420b86d505fd04660a580f9801e0064001858718c2312413b40c18032161204cc127084a106c0008b6f11ba063a02bc377054100ae25183190231000621480990002015c0158423160d015e02b80010056014202bc0010056062c213818900ad02d631b82de8163108c5fe4001800202660158b268003109c015809915fe02c40008add001e0d5413c80b4800300040158b02816300ac2128b08813300ac5a580b10056000404c818917f502660158001013102c601080b4814310945aa4099884a2ffa015c427085200ac0508b288057109c01580a115ad00ae01580a1084e108c5b0402b8876028413580b1018206a401080a10132109c0c28007135200ac52f409985a203040d4802101420c1c0c280f90c3618a46378ccf057215ec1c683ab075a0d3c04c40f9829617542f385f501f2183a135c42716bd02c62138b3a813316d405886290c360c1c08087ff199e0ad414582c3058e09ac1498099117e0ffa168c0a10002109c5ae40f1895215c2060c0a1084a0302050c429014203c42118b30851f10a4568427d83de0512050c0f1085202820d5c42904f905462148b2c81e303c456e842301e22dfc01080b501e200045ba40f188460a3c56f800f029605440d481ab01e10a3e007828f04d20172147c36f0042000402180b5024d09d663782d084d30d540b740a1884a000459682cb15a200840508b2e8357003c11c4127884a2de205ac00f0b0a185c31582cb056a09d430f402b826a)) (q (ReplayFast.packedGroup 6 0x7745688adb001e081457084b302ce29143b38ae503de092c0f88011026a264a102c00f06aa0ba40db41fb88c200aa0eec1cd03ba00cc0fd843916f507ee0ee82750066081421c804d011e115c25981fb06aa21e416182cd090a057c5054205887208120eec1dd167e09d40ee803300622d1c5a18371011e26940048013049616145a4863b08b219544118348851f0054004820284eb07740198ae3045b10e4569420580622e220fdc9b5171a0024009866b04962e420fcc3bd00510776019804d115d017600f805c816f07bc053406d816e01b20e5c45704f1070e41c812d0922072a051c0090e1900ce01980a3001e0024597808f135d028e019804d00622dfc0fb8b85014607bc0538b4103e2048c0e18b8103f223440ee41f983f22cba0eec0a7168201341b641c3806600c401a8b7e82cb17dc0db40a7803e0c8a019c0a70012003c006804d0066070c0268421096a07740b280cb03f6023c4fd41fb8262015c0ee804d084212e4116820506020c4c28288cb165a027c0af81fa840b04c402b828505120a741b385010692129c31a816b1892329c0fd8331013d05961aa8b33011e26ca065c9ad134625d443c815f06d2026a053c04d0066028c0e1804d084212d425c82750032032c5368a63040a029a065c04d084212e425a8275003e032c0268421096a059213ac2750b0a098c5c740a7814e19fa13cc3250c7e12cc280849e84eb092c2c28b7904c70d540db425d859a21e2125c3b10407161410140338066003c004845703b908b61c68b3683bb00c4598808f136100ce22b8033006226c41c2845d064a0e040ee82b48407339431587328067115c0194201828e07ea019c28f006603d4051845f00622e2c009802516ee0ec40f787cb0b1a080c62485f5168604a4097c1a5028a07c40dc816b025e331a019c031040200cc22b8b308067115c019422183de1992019c0a3002600c40198b4308be14940188b770762080e0ee807519c900ce22f803284030a3c22b8b8a8147028c00780091326023c56841e195a2264c0958ad283170ec40f78c788147028c56e411d8c820dd2051c04d0146108425a84b9023a062c57281e115b62b841d88355035207bc638418b84022b845698ae506aa06a40c582030bea19d431d81a30f6214ac1a5420195b62b845698ae507620d540d48275069507765c581ed14cd047608e8031009a07745908aef03ee2c8c0f7808f133e00542c685e70bea051408881a483ef12e465741dd851e047402680a3084212d40f081dc83db006c0f7834683c300ac1258a4483bb2b945688adb15c2023c1d8835513260d2c00a86368147013420f8c470145047608e8ad283a30904206824703ee07b208ec04d11260db4568411985162f6a053c3b10602152a051c03115bd010e0a6801908a500c60218b51014e2ce405180430062003c0a5820104b60472053c043014e2b540188267023204765a7802b14b9029e0218b510147010c22f845d169e07845ac40438086029c5ba80a3006203d413c40a7808600c410082671681028e05180430442117c5ba40a380862d040e880308087047421c80a3045a097402140a3809a029c21084b703ba098c018825d01462cfa131c03103c2099c5a441dd80622b4c133825d15b504760ee811d15c600c40078263003e0a440b18b7a85230884131c1dd023a098c5bd8031001e2b8c015812714d5098e026842103c22e4425b822c8497006c0b141278032058a021cb3f16f20d54021411d8062013421084b50972003c07a846304ae0474100812704950476018814b009a108425a84b9001e08b41258263031617542f380ff18b206a40918b8f168a04740f7816b027d098e0268421096a0d545a2802b040a03e4570425d84ae118c01880f5024d092e5be8b79035207f2116c0310596099c411887883bb0774116822108be2dea0f0c3b103c108b60ee8031168e074613381d083bb029c018800f029608840ee867f04b6117c1928a6283bb00c40a58221083e0d3c1aa845f001e013456d8b79037a1a340d381dc844300c4100c14b001e0b2c1108688808700c400781a90086080c1b3820083c30b2c018800f020e0c0415986230c4e314c6368263108a0d32083c28505120a2c1b389730c3d029e018800f014e19fc180805103a22cfc18c8107036d029e1a78355014e074422f8b3e80f7069c03d41d18062117c56d80a38232028c53140a78062052c20f800f009a0b2c13381e1168a175432e80ff03b611ca018c0a70062095c231812788be049a053c0a70061073602681c2814f029c026824e820f0dcc56940a7809a0db409682410496047c0e6831708be147414440318062029c083803115a6118c026825703a20554165808f05f226920e8c463009a095c0aa8b3e825711a409540a788c600ce026825702a900c6568810703a2013459682cb164a0dec0188a59003221e4344835504ba00cc035822c80672c9c59b805f005a0ec40f78291103207c43f580a700661c121bdc9a305f3002434b4287896a0772083c04d0216041c127c31708be063c14484210482093c20484130b4205fc1bf8501094d070e18b845f031e0a2421081c30812104c2ca4107820e0be456d82cb011e0dec4c941dd8a3e137a083c38f03a20be40ee82cb009a0e0c5ac83b110320adc43c83670c460d3c1aa82870cb2) (q (ReplayFast.packedGroup 6 0xec415b41d185be109c0e842fb8022089212bc00504ad0be600780fc85ef0b0c3f142f385c614fa174c007024a313a0f9cc5f000e114a0e8c1d10b0607ca16fc8d1005e22f2163c2991989074620481d0856b12e465941f9885233420f9c409048e103412081f303f103ee00a80fa83c312e40f0402983e600a20e7cc6f0c52073a14bc29d05e60a5c04f429d86be0d8404f4291884e11420cbc42919ae065c084418d874a063213dc1ef164d0926214824884f32da45b5826987622dca131c5910c8a0ed212dc4350209095e00d858c849f0bdc0a04239800a096a10bcb6716be0ec45ae4215966e2cbc1d88b2c84232d045a483b1167d082621184b3090a120410d83df0ab507d62138cd083c3117410441cd859a0ada0e3c26f04da0e5c27441c38ad2142a0dfc2e504d9032e1aa80ca834b0c7c10a404f884a013a0b3c42502cd0196211806481a3116c068417788be0bea0aac439146d05460b88668827f06fc29e412f842207ca096c28b058d04ae21b8b9e824f10a41b6410188c2137207dcc4d0e6d032e31d861702a1022e09d8cd6809f12d42cc402f8196013c017813e809f03e456c802f81f200bc07d8b4c805f013c007804d005e032c21b843b0349013e027808b01f7032c127404f811610ec21b80cb009e01340d28b470ece049c5c6408b81f22d34017c0f9019600bc0458b2a805f013c026802e81970134668804e811703e45b8804d01f500be01780f916e2032c5b7404f809e2b94045804f16b1022e045843b009e01345a48101166e238c1b64101809e022c21d8b49086e2e44010800f024e2e3c01a8b8b01d31634155408b81f22dcc027c0f9009e022c5a6843b02562ce2045c04d009e003c004808b01f22b6421d81e08117013c004800f01f2013412b808b01d20dbc21d845708be09a40f78155020103a60f780e88117013c004800f01f201340f780e9086e10ec0d28101115a0134097808b034e07d416f41018012003c59281f1026a268a074c04d165626ac10b81cd167903962668482816f09ec2c240b5838e05dc09040af81ca03a4057408b89de2d12027c0b7009e2b540f7843708762b8c569808b15c213bc01a81c308be2b7c568810115b5022e21d8ad315aa013411c808b0bea2b440d1812d1145013e05b836f016a013c22b845f16a6098c5a7404f816a02dc21d81ef016e0dbc22b845f009e09a65a18b3f04c70b2c49041018296062205ac0b702020084026843708422d5c25a80b516a904060f780b7009a10dc21d8421020209a413c84b5034b098c5a3412f964a227c4d24101809a108405b81ef01ea022c21d843704f212d45a381010bce17d40d281b9023e04cc09a812e811708e4045427988762d14027c101009d098e4578b34849f10dc5ab413f886e2b8a093c2df05d218ea07dc439115e2cf205bc0f901f62cac05b8b3d009a23141b640fb81f22d340f780fb027e2db40a5812703130ec416580f6827f115c07d412788be2da207dc0f9169a07bc56c812716da07f40a581a916de093c59e818916e205342f685f118c2312407d8673027d093e21c84ef16e1049e07c8b4d03de2b6402680b7167a06245b880cb03820dc40a6812716de181c2fa85ed07522da46778c61057e011c25982c30c3e0a2c225844f099a2ed205bc0f9169a02dc56c418981f201341ae8b6f06aa0ba40c4863b06960ec45b44205863e031a0e6c1bd039906261aa82e90c2e18ec0c441dd88be0d720edc17b018d010e27a84f1008606920e6c67b0276225a0b3c4b50a3e13620b2c43917f1058e62e85c50346076c2994127838216da083c45f09dd03e6018803301f2041c0b18165025612cc0b38b4f024e29720b2c0f9006601341278b4e81f300cc0b1816501f22ce400f81cd001e0024593808f134d0736259804d08ae1084344843905862d5c2428279028e096c52e40f982ca115c026812b0966059c52e80190b1a1a242f382c306d61214593814701f104ae026800f00122c9c09589a682cb00c45a9416380662b52083c929031e2ff2060c4b3089d010e19b853480670304021803308722e0a060c10700862d0402188d100622dfc00780c1009a063c22b82b316ea0ad45324107820e10e40218163165d028e05185f482c700cc021804d115e2d02083c04300662e0a060cadd0087010c21c804302c6007c083800f006600c402680b70b0a098c0604163808610e40198ae2820f010c21c803303ba2cd2065c37106aa0e2c3e940c197122e341488b908087041c0ee8033006201340218b25168e2d0c0e0837101822d141488b490c0e093c59f40c1801e0d540b287d28087041c0ee8033018200cc0e68031053a0814007816306e207040268421001e00c417c84b701960acc17f8b7d14c607bc02142ff86e207043038a6d001e013415a40cb81962e2a17cc205001e00c40268b79170e0acc53482b5803203e43448147058607120b1c031009a2e345c4829117220acc535801902c6092c5bd42b38966059a14ec45708be11745c58b8903820dc4065c60716ed030659a8371038200c4598804d08ae108419f8607166e12dc0188b3108ae0cfc157804d0966059c52c80c1001a00245998355019604d442540c1818206dc1aa8b3284eb12dc659410783ba09d422f831705fe170c15e83a90586041a148c45919a509d6569803115be) (ReplayFast.packedGroup 6 0xe7e21b8b6a8733046c5a1437d88762dc21bcccef0119083e1078b8286b7046c598433d82362d82118c0a50462031a129c43502ae105466041e988ae10620efc1b518fe0d8c12941d583aa049c0f441d5965a075419e81df16f2109c6688b7d169e07a404889ad059e2da400b81fd83de07ca0efcb2d03aa07a404889ad000e0cf401a8b77169e0d4c5be81fd034e077a19ecb7b06b60cf21bbc135054603020c6c0c1031a01921b4c0c100ca063408f42f788560bdc07f42918ad2029210fc1b503bf0d8c0d641258352049209ec4b50a3e13bc09e829103be087a0f4cb3f03d20d6e16781d596ba00bc5ba4161851a0752092c007024a06f40b041e988762da201dc03b03d2114219ec43716d1089e04f8313044d0c860a4800b11750c76535830716f50c5e21d8be4862b0ec45a8423187f208c2176cb5303de2e2a170c3731921086e1d8829904da0b1c10cc2c3069e0adc64d8ce283e31fc440080cd86ce0c042684045885a116c0f880cd090a086c022407f80fe157410c8cc0858b2d340f78b7280ef0bb403b427f86f209fa0cdc2e1033503ee00380fa8513003c004899480332b5c00c8a5e8463140c118428794ca2d440f68b4084cb2d9c121c1ef169508de0f78150841f10e45a04199989a066203dc1ad00f6059a021c3b103de010c0f783b10c0e13cc2df4155841e10ec0aa420f943210dc50a420780320d541b8880c82330d5408c41d7867e0b2c3434119869618c408c8728809b06a4026415b83ca0b140ad85910c5a33ec103851b046e075c2a684ca840f132426382070a9907962b98575098d071e0f2820e80a7014c3e441c587320df20dfc457084607120ccc3470ce6036a09fc00118ee06fc43a8199073e0c7404f40b3827e007c059413f827e291c00a8982827f006c00c813e81bb102c06e83fb05110616008830e827f00444cb40b38032004c4c4404d82960e4a000c427009a02cc0008ad681c30ea404140b3809a2d2a036c41d083604fa000c04d016610a403681b9037a2e5409080011766047c2218285083a07040e38bb6816701b40de81b901660cd40268b3a816701b40e081bd0372108c0268001083a03846088bd701663092070c06d037a06e4212804d01c227641218bd881c306a402680e1137e1f14009818481c3047c090812302d603842e88c49014102ce08f81210882110c285849d050902061d4807080db09942128423009a0a1c18a8b6316c226a43df8081029617bc2f685b118c22d8c4d48b3b0bf608d400f812306ce01b40594315809a00045ad430380321e3a143c26500261094003804d06422d8a132c429009a2ca209fc1310aca04fc038422f845e037a10fc41b095d082622b820882ef0ee40bb4181884a06020f8c42d062d07560078264835b109414341838a3e12d421284d904320a1a0c0c1330a42113207fc421099a1202046c00f029617542f38c5901fe050c0a081d5030606a40d6821f0c01009631d8017004a1612039c0730119009600381810c7617dc31a8c49004a00040938b27086e05cc59a8cd102522cdc0f7865703e205140dc816b198d060621d802f167610ec002800706de18d43458c49000200bc4fe8b39164a10dc1b68b47167e33445a4821103de13442998921028a050c181818102a50c3619e84a682a306f40a8427f86ee027a025c32b009508ee1b48afa823b04742c040278456009a01ec2a9106a022c09d803c81a3161430e862b04fe08ea04ec42d05c60d6c068827104da0cec140403d813a00f2137c2cd0131074609d82a903a103b618a830d050209bc0768270873b001c3c9434387c211d42ae41d3880a103c1be419b85ba027a09ec51f0836074c228819b02790c46186880880e70cec1a18072857b0c4415e42cf884e0b3a190c1a90f1d0c4e1908312872f049c007800913450e560d98084872707bc3064345826e0412035cb8316fe01ac5ba42db881e0b6a13fc27f068a0ae21c8c427063308d441a83cf070a0e5c1ee83f30632027a1c7c2e50afd0246154809110690bf617a8102848b08f4122817e859f1fc4400829905f909660d4800b02921a3211fc193027a08fc0bf42518ade00ec04e825880fb01f4167825084df09b4137833905010e365dd81a9185d0e2e002858a8707159422e84a0870312042fc848483cf109c63585bb03ce1f643f842a7854e33121bfc1ef182d07a61d381e90a450dee1ba8bbd029e284a1bac14b029228ca107c20f045602121b9cc5d18da17140d1834b098a14ca179c35b085a033406182f286db117c17280ea8183108c060436b8a6a05142b0816b09150c4e189809e86d310ec58d43478292002c3f3433f801e1c0a198ca0d03de27fa192c1490296281a191c001084101c625c845d00e10c6619c82a504d90bf61f9826d067200a216fcb3b053f10e45b2429d970a07bc5a84297860e13420bbc177076e027a0e3c49d053d00a601481c6850300a414e425b80520a5a123c0290501065e014819683c700a40f141278052049a0c7c029031d0566014815882af00a40ab40ed805203b2075c02901d5009e0148026818700a4061409f8052027a042c029010902661aa809884830d5464f409181220bf20e8c25b085201dc23d844e80530744014858e817b069c6604029848e090401481d105be1fc405e82c6862f0b8c22d848085ff)))) (q (q (ReplayFast.packedGroup 6 0x2d2c00c8b5b00762d9c56b836f052e181c16a8a5e807703ec00c8b5b00ba2d2c0ea8b290076013c0288b610296012c00389a915ae0dbc267833502f606e452f867b060e07ac04084c280972d840a58ad7004205bc625834f034e06a40d68b628033017407d8b4b03aa2ca401d804f00da017c10b8b67005a099400c8b610486073c2f3401995ae2ca445f805b14be037400c875b040603540058007026200d450089a916c6015c11381a906e6078c067839318e2189c3f7872d06a2012c15c405b95ae2ca405a82a101be1d6c04282030016001c50089a900b6021c05f815880db013c02e80fb16962ca401d805116c2052c668806d03d60874109867b028607840dc85e70752093405c4085815202ac3034051856a00ee02e803b00a20214051c43716c9021602781d5010a10dc5c4800f059606544da813505561c240568a6a810b10dc00781d5014602144da81350e120304535828b003a0342042c017051a0342028c051007701740ea803b02a22d6c0428b7316e2010c5a6408596e2013c0ea811b16da07542598b4d0846003c0b9815b07520214099818106d102164538b4d08b202142aa8483028e04bc0ac858901c6280c0dc825916dd056e22c800f02b6151c2a88b6f06aa06a4643415b8902120c1618147030d054602e804f03aa03ec5b2815102b62d9a0b3c011000e03f20adcb6515ae1f541b889a9125a001c0098636825306a40944151867a09d45b18b4b035205441598a5e82a30ddc4d48129800e061207dc02f00b900ee02e8b2916562cd40ea8b2700760d6c0218b3680772c9c027803b166e07bc159837714b2268c008839701f900ee211827501f60e5c09a82a3007503ee11a81b70b0a0acc1bb8a590022268a02ec04f00ba2d7c07d8b2e80b7015c15081e300b503ee0ea8129170a003c5a8829d01f62dac56e802101f903ee5a88b8504ce03ec5bf81a9006a2e02094c1d509721494007815116d6056c5bf84b9025211642b280a502f205cc56e816b010a008463e855513ad056e46988cf065a075c5c0415184ce32cc5bf414d802603f208fc1ef01fb08840ce8c7c80f72b64162814c80d7046c03d405d80ba01aa051c30103b60c7202ec05d009e2d7c5c18b51053a2b743ea814d014626ba07dc00f03de03ec0dc819f0bda17c46308c4901fa19cc13e40fb823e0484091816b05f231d413e40b7800e26a2049c1c10605017602e806a80f710dc5b6406b873e2e0a02ecb2f009e1d9c5af806b17022d445c18377135e2b7405187d280a310dc59a404f83aa079c027805d00f601445a48b2503e22cf403a8b4901f62d0c5a28b39035202dc0498007069e20d44d2413d82860496580820c81f702dc005800713fa0bf44d240b7876202dc1a7883519b62694161801718b502de6718505016e18ea03dc04f167600bc028405d83ce013c02e81f51675017602781e7164a014425c8525116e22cc0ea805d168a0d5419f8cb3168501760ea832d04ea2d0a028cb41009f013c0f381d500ba10ec0fa807b00a209a45b98b4d00ea2dbc0d480fb002a0ba2028c39100a20494213821b03a904965ac8ae5136e04945c7407b884e01ea07dc9ab016720d410c81028133052407d407b966e086c595407589de034c1b181830686059a02ec04f03ce10ec5978b6b07220a6456e89af027a2e040928b5080a30e4414c813c809f0144027805d042e2d2c1088b6715ae06f411b8ce900ea297a02ec04f00a2079c03d81d5035602cc0a8800f00ba0ec40ad8099032102ce0598119076210ec5a682c516de072e0d4835518e102ce007805d008e072c12083550a0a338c180863b070a02cc2c2424196aa07b4534405d801e2d645c781a900ba2b920d5c07b006a0754007832d03230bb45a980a715bd0266165809882c718dc671407b83aa08541078b3700f612d459983550482338c16182cb0c6a2cc462481cb037e29640a387ae80f72c9c0238b310596090459981ab04f60adc3138c6d102e058a027cb5f03aa014403d81e7165e2e145bf814b009e2e040268b5082a310ec5b98b6d169a052c026804f16dd046621d8b7280f7079c0288b2f0742003c0238b8503960a1a028c1e700f6014415a8b6105a2052c5a580fb1352084422e84b90546108435a806d15ae297c0f5815081e312e4658405183ce01ec16881d5056a0144292843b118e230c5b6814b009e2dbc1aa833e80a3079c15a81d5001e1494272876702b60d5408c80510596052c18080f104d5056e0078b8703222b8208cc35511ae2b7c00f81190526000c2c283ad0756314c325863b02b613b41c48348867f0de419f432d8296013a168c02f165108d61aa8275166501ee0f3876716be2cbc5c083a109720754659807b16fd075e165808d19de18a419f861f07760adc1ab8359065a0f9444e407b91a6233c29282d10119013e165800f00f60d3c0eb8cf70a8e069c027421188762d6a107c43b1655079e1be8b47041e079c4d283910fd1079e1be8b47164a083c0ea8b4103ce2d2410887e90532001c35a823514b5079e5a387e9168e0e940f38b4709660e621d2c27507310df621c820f059e0df21d1ccc500ce03041af87de86cf10b462342df863226d2107c20f05bd090e121860e841f00bc1074235840600444d2823505460d9c394892c825b048c0a380c1025a06fa1d0c43b16d5) (q (ReplayFast.packedGroup 6 0x2840ce8b4d033a2984008801280ab07bc0ad401181ba067402a80110292060408d4011821a03740ce805502ce064c08d8159121a018c1f6818d005e277c00881ef030d06361f6837f13a600440c3c8bb04020efa0acc11b0326061c0178c2d13be07bc0ac418783260dfc60889d302b3052c00888ba821b01540ce80dd16e60524086815900c60ea41628b5b03962daa0acc04d16d9052622f805a821b065461740dd81ba060406e819d0322043402e897881bb067402a80dd0122046e60b802f186503760ce805514722794008839d0baa052434a845f0586089406d81a9024630ec0698c1705b230e425980dd00c902c6259838080ab01540588ba514e22ea40ac8ba3031e04fc08d89bb0022061c5d5827508b2108c5d68cb7175e081c5744187974e0b2c3448ba682b302c402a82cf174902c602a8b4d0ece056402a80b1031e2fea058c055031e04fc54b89cd0022061c5fe818d016207da0c6c18f027e27340038bff18020b3c5f382071605061e0c78187059e2f9a0c3c13f139a001c07440a1833a2caa049c135031a0cd202ac013033a29840ce8b2b08c200046698461000232dc0ce805500b60284607838d1862003c0498b16814300bc60981a90252274c09a8335099e06e40b581a10be23124050818d182101562308001196e067402a8187033e0cd46178a31037209620c3c187005e304c60a81a901262c2a02ac19d012201520cfc38d13be0bec5184187801e002c513405588c2016c0c8805506ea061c5b7419d831e004a0cac02f1825064e007800713a50646005800712f1061e0d4869a82df0bd40b7415d8002068c63885f5069e18a40ae418580f2004a0bdc091137501e60bd84eb063e117c03c84ab045d060e1b78ae8830307bc130416983de195c2fa85f10c52312434582b9056e0c040b4836b177905e62178157090902060408011002a29ba0bbc3370cad05ce01c800518f5059e218816682df0d8c062416786c631da0aec837056d056e0a4860c82b30abc00940bf801602fa0a8c1ef007105360a38c5d0f0904fe0478012822b0454089866882670034137413187021044241412f801200344bd410d829216240dc890680ef0a5403b40ff821a03fa096c6510efd046e08d800f001226ea08dcba3000e2722087c10f130e003c4c5410f800e0024539410d801200344bb40ff9392001450e40fd81fa276c006898081fb00140048a2c81f706c466b40f1872a042205ec5f50bce07bc0a181a3028e02f2071c4b308ae10a40df848102ba156a06fc01103f9037621580fe80d312d403440d581920e8a022c2e30089021e0438b2e80ff0f8403f40d18326071a067c0f5003101a621480688033006400940bf8b1a175405f40cd8b0a185c625812d189d030e1a782b0817f0d1c08680da80e3117425c8565044601c205bc45d0aca0c341c140718aca12e422e80710a7a0f6c2af40b588762eea00cc019031e0e82055c43b17e500ae0c78bf2803300640c7820e80330064015838f00af118402d402b887600aa01dc03b16c900ae054800f015611840158056815702ac007843b015102ae21d80b50156006c0b8858d0bce10e405080010b062e2205ac0a9015611841a080cb087202d2055c18f14c1006621d8018810f00bc57540198032063c59540198876021c05581fb08c210e400c8b708157021c23080ab005610ec50140ab8876002c043846100562d6c02bc0570155021e21d8086816b118407882751719021e043818f1699021e0c78087035202ae3b38b6e8153063c5ad40879406298400d8224810b118466880b9021e0e6c0bb82bf05ce091a040c01b130d01ee0c78a7480ab1184171805480db0b9415e813e80d700544c6405b85ca21d415f8427018609b202bc35503490156259842307020152028c4391829013e21c8c308097003c05b401989723282009c019009e0754028805b00ae012c035807b00da024404083b1002600841b78233052e181c00382d51309004e0f780911356004c0f9807516dd0206048806d136e001c3ff85d50bea01d40778b8e80db2b9456c806d0122264a03dcadd01222e140f78b6b004226bc0f98075170101ae02581d500ae016c0278b5115aa2d645a6831500420dbc11984d10016001c180830713fe269c12a8a5c80bb07bc0b3405b80a2006402781d515a22c9c02b8b37165e085402d8b2b00d601744d1406b80b62cac0098203000a27ec09883c70002096a02dc36f0c0e0a5c0dc84eb14b1015e00c81f500a3006402781d500b600b402b8b3516ae2e44571805100be01ec1648b7106de01aa03dc07b00ba26d203dc1ef000e0532028cb57172201ec0288b7080f72d5c5718b9103de02045c6804d18be2e242fa842d0ffe0b7a035c1ef07621ff202bc04b00b601ac00c804f0122015c21b8ad900f626ac3ff85f4810310c418c89af000e2e1456e829d029a26ba028c05100db07bc003801701f901ae02584f680bb0a6c30580cd0509016e00c804f03aa012c02d8b3516e22d5c02e8b8902960d4c5c681a9012226d400380171895017613a8b8d035201440038017044a312c505814705ea06fa02dc06b09ee09d4048805700b606a402e843715b207043c780131355017600384371355016e21b8b6e80af10dc5a64051812226d2025c2cf003100ee2778b62803303ec02e804f03aa) (ReplayFast.packedGroup 6 0xb9402c809518ed02460d48054811f02fc501406f95662a540268ab6808b27844e5804d13c9002e037800b087601ec037804481130bac152853e80df032440f844903bd011601b81d103d210d422b80470966038c12984bb058608f405d856b0ab60c04052848302d605f40a381411016179c0228aac80d70b3c21d8b6c80c310e421d8c3680470064030809d166100761b980150715006600e801908c601bc035802308c601bc03e82cf087601fc01e803b00fa00f416781ef011206f432b85f10d1603841064089933600540b9838f13ed00f616789cb002a0e3c01e8a1e80ff10ec1678b1d13ca007c1c78a39007b0b140b9403b963227840f7801f02e60e3c51a4023807a118c037806b086a10e421d807f0076008c55b8a95131a07bc1b6817313dd01fe1678ab480fb04ec154825080d70b3c035843b04f20b145a68ad900ae2dba035c2cf0231008e011806a80af06f40bb820c80330184167843b08c6006402b8aed174a07bc0de838f06f619ea030c2cf00c201d4007c10b0872003c5e04061859e015c05a8061076210ec5d28bbf03de0dcc0b485e5022209f2030c43b1771015e21d8bc280a7044432b4045945e095c4ee401d80c2007400c402d805a201201ec1030492014c01e401d803a118c03782cf00ae01f421c804480df0d8c064881f01a606d4224807f012d011621d8237162e05c40f781450bca317411b84350036068c2c981a7037604240458147008a30a44f0836d02e628d2022c171028a17942e285df0cb217842d3801b0a920114298847308de0ebc2b183330d3a1a7c31785cb06160364037407d887605c45f88bf70a920db422f8a1f029e035c2ef865908e60b0c075405788760074167806118560db451c814f047227940818249007a0b74044403b858e0d8418880ed0075007621d801d059e013c21d801d059e01f40b883b1011e10e40f681ef017a253c4a680450c5231bc02b408f88760074167816480fb10e461e401d8876024400e82cf17e601de11b8b16803b024421d81711866023c14c82c713d20d7c1b0807d148201dc00e4091843e10ec0b8809103e20ec404981ed03de02f4022862918de25244a3805681272fdc162804481230b3c5b9407d800a01f2046c28902590216001823e810301ec0cb406d871e052202dc06d00b501ee09c80fa80c70614001401d862609fc1414019803a29e4001801d14de0d9400e800314de006400e827300f600740318a7f000629bc15783b1027e043c040820280f701ec53b4063803a29fc0c781f114ed00de2168036803b0074050405d818606b202bc3b103160adc671892d06120c141e6838704be0f42025c3b10165011609285e8807709fc645403785e20d84138401d8006082c001843b003a00ec1a98036807710ec0018ba10076000c21d829706de2b9a01dc003087600740078107172d00e60728064803b000c105843b000600dc001800f03ea000c105801d000610ec01bc02f17290076001820b006e000c00e843b17422e745cb81ef060e0ec4170401d806e000c21d801d0292283a00ecba103de00744dc8ba1173a002c0818b9b0586152401c814f1901007600e817300162e6a01bc0030581004614082a7013d003e21d812a8007000c01b800f174600bc5d4400f800600dc5388ba9002200ec5d38307001e2ec40c184d0807700dc001800f0022117c538805b02f600745088bb1008a2eac216836705c600ea022c27b02e500de001803714b100ee22b80b100c500de0018037165200bc59740378122004c0a48037000627ec0018005134500de00780110006007408f8b36802f0c6c0cd400f8022000c21b81f51669000e01b800f0006005c5a54003802600dc001803b002e003c132826080770044230803b09720c8a01dc037001e004400b80a2806f00dc01d802f14c900ee01b801714bd00de0018037002200ec00e84570096011201dc0110076000c01b8017086e2fbc01a8044807700ec0094045808a011a01dc03b000600dc008845b003a00040ff8045009704d425980c100ca0a2c17b4045826a0cd404984fb00c900ee00180370022005c05685f50076099415d403b800209d46688092806f00ec00b80030022007401b8be901d2300a01bc02f17d6052c05685e7006e050201dc013008a117c00b8011015a10dc2ea85e70bea03bc01d827716fd0116008845f002e02b42ea85f501de10dc017803a802f0244001400785ea082406240038006005c00389a6802f000c0088013134e011422f8016808b2974008801d0b0a185c5aa8045169603745a840458022297400e801308be016c0cc89fe802f10dc2778b56801712cc02240038006001c005804b002625d417982e51362015c4db804d01a626ca001c0110006004c5328985002e29a421b810714d5005e00b8a6d03de013462f8a670bee116c17980cb14bd005e00b81a9044a27b43c784370372021453540038026004400e800300ba26bc5af88d3119e163421b8b8308be13bc5c081a901be03340468b7e80bb000c086802f02522d8c02e810116cd03761aa81608007004400e800301ba0d8c2188c7704e20b0c17183250b0e1a54624814302020cc206ec01d061e06a422f819901b9000e00e845f0b16000c62e8c6101de26cc218835d086e26d2086c9a9005e26ba06ec05b1411018e11881208023))) (q (ReplayFast.packedGroup 6 0x4a006c00d00222ce200ac0111682002c5af80f9074100261678001096a147c0e180090a19000e00d801f003a000c00c8015161a00cc58a40158032007c00a803315b1005600e80870032000c5858b5f027e018c046899915a60054067824b1625007e008800d15e1007600d806300162b4a00cc06308762b4a001c011045a063c11d8019013a0074001801f000233440ee8023024e2bc2011c01908be03ac161805b024e2bf45a28af713e615240a78c8102a1007e0318ae68007007400c800101ea000c668845f03ba2bc457e8b4500b606a402a89f2803b002c00c401b800a049c56940198032006c0178b0500662c5a00dc019031e2c2a00cc43b0032004457a4019805e03cc008c12700c5000e03c8002801f13bc5f0400d801a063c0028012801b009c01780aa8013074c0e28028800b0034002843b005610ec21c818f002203d41778c31186607740f78c2f001e00240418b17185a0ea402b400f802230cc03b8aae801b001421d802f031e002c5ad4009801e0812002c00d036a31fc008800502be002421c801900d2301a00cc00b002200340da8009087210ec00d8c7f000a057c03480331861002600680050872004463f815f036a01a45ab801118fe057c0da8069011610ec21c81470016006400e801f03de01140c4800913d5007e62280311879007621c8c7f028e00440058c2703de19ec0de8b10803300bc60d4005801a06d42198011000a10e400e8019180d00760da80110016022c00d8023008a0074621401b803a308a002c005001a31fc0a381b50022002c04584390036007c017843300322fba00fc3b103de01140a180fd00ba179a00dc02f00350016008800b000a28ec5fd8c19007630fa002c00d18fe051c0da80110016022c0178004803b00d4034400594522f9c60e89d503de005400288ba803312d46238068801b10a400c8b51001a006421d803316d50066017800d801a004400c801b03aa0034008800b003a308460f8be90a9207bc00f81b30ab2085c02f802c803f04240a382170279007621d800b002200fc07a83b1003a069c00f8beb17da2f940e782650d1e083200ec3b1001600440848147003a2fac5f68265027900761d881ef0cf6050c0de85e5003a2c3a00fc3b103de068c30685f50be218a4624868b05fe0ae413e8533065605b40a9401982be006404d400d8852003200ec1ef06e50036008801d003e10ec01b8c0b17ee30145ff8a23076204fc00681cd13a2076431540378876007c00e803914422fcc09f89cf002a00dc5fd40398022002c1aa81d50072289450f813f01fe25dc00a8162803f0074008843b003e00f46208a3f001a011201ec01103aa00f45218a35076204fc147897e807b0b3401e81ef07620bfc07b814d0c4d00f60088b8e803f007421d8011003e00f45188a41027e008c022403d803a10ec00f803d00220034020804583de04540f78221022231f2020c2cd001a30cc09f8689002a27a201ec011187e28ec01dc1ef001a029c58f401f80220d5400f8039141a07bc1d88ce306e618ec2f285f700a609f201cc355002204cc12e8278803f004400f8a2f147a04fc0f7812f014e27e200fc039003e005458a813f133900e60068355065e16142c582d305ae18ec30b86770b66317421c8661069613b40f283e3071200e40de8657015e098a01cc8a1023900de16687548033115c00c401d8022002c10b843b003a2f945f38be915fe04fc00f80ff0405007621d800b16c6002c500800b16be006c0f7801d07620dcc31385e505fe09f40a180490226162a00ec0110016303409f89d5042e007200dc00b16ce0046214801b002210e46688c06803700bc00d402780160c5a011c00d001225f2008c0110066006e0fc800b053d00463b38011007210ec00d804f001610ec0088039006e006e21484b90aca009c0f5801b004600ec1c14011885200442c1843b009e0044005843b0852160c01bc02f00a1004603d84290016042c01b8011008202ec16d8cd1008900de21d803d006d0116291806500ce04ec19d82ac808310a40ab834502fd00f622e84290aca009c00d8023016e129c19483f3045202e201cc07b085200e42b38157020a042409b8394807708a4285844511bd0046259845d014a0044063856706520ce40bc4039801e0292013c565097211740d780710211008e03d84290456020406880270209003e03d842902fa05d40ab80f08017002c01180cf084e0b3c668800e80470b3c011843b006f10e45b840239932002a00dc23d0366020200cc4b30829004606383f90149002e00c8011059e002a008c019011200dc008810b008e12cc00d83270b5a15a41fe84bb01aa05bc15480728037022401b8011085a115c02384b300360d8c0b7883500460fe40528245010a019426685eb0905008e25984570176031c02080850071006e259804708ae10b400384bb052209142f581308033006c07a801900d5006e00982cf004610ec00d8061187201d40368c35146602445fa401b884e008c1678013087610e4085801b06c601d463b883502aa02644f1401b884e008c1678013087600ec154810301ce0b0c00d8059003e2b6200dc14b003605c40e4824f0bc2177c25485d918c2113c09180db022e287c0de89f68077052c21d80450e6e174462481c900de01fc01e804d00750166037808f0002) (q (ReplayFast.packedGroup 3 0xe00780150006004c0128003002a0dbc00580010af624b41a6834f03aa0ea413882a7002e170a003c00b059e00140088b3d001e001c0088003004200340f78321000a00240ea800b00362d1403a84370031006e00681ef0642002c0028011009a07cc4e180e7142d00660368a1880130054006800f00860022007c011000a2d22003c00b000a00440068003013a07540098021086e00245f18457006a003c00381a9044a286a004c003002a0dbc0058005002200341d881ef009624b4303815d004a06e40d489c50012271a009c0050022002c1678b3c801700540028011005e2cea002c00b0876001400a802f0152) (ReplayFast.packedGroup 1 0x2000c668800b059e00140088b3d000a004421b8b468007000c003800b000a004403e8b248007000c00880051349))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21972 : (runProg 6 (evenMask 217) (s21972,get4 s21972 0) p21972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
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
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h13 h21 h50 h51 h57 h67 h73 h74 h85 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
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
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s21972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1522 32),(R (R Z6936 u13 13) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2472 112),(R Z7710 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3614⟩,⟨⟨Z372,Z6118,Z372,Z372⟩,⟨Z1796,(R Z7096 u89 89),Z1796,Z1796⟩,Z2781,Z3861⟩,⟨⟨Z920,Z6400,Z920,Z920⟩,⟨Z1977,(R (R Z7344 u75 75) u89 89),Z1977,Z1977⟩,Z3037,Z4996⟩,⟨⟨(R u32 Z1203 32),Z6729,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R (R Z7471 u13 13) u77 77) u105 105),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3317,Z5310⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5814,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1575 32),(R (R Z6985 u89 89) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7751 u105 105),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3656⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6261 u75 75),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1853,(R Z7127 u89 89),Z1853,Z1853⟩,(R u119 (R Z2835 u115 115) 119),Z4733⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6498 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2020 119),(R (R Z7378 u75 75) u105 105),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u116 Z3093 116),Z5091⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6776 u75 75),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2280 112),Z7500,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3352,Z5497⟩⟩,⟨⟨⟨Z258,Z5862,Z258,Z258⟩,⟨(R u96 Z1646 96),(R Z7021 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z2669 116),(R Z7831 u105 105),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3716⟩,⟨⟨(R u74 Z606 74),(R (R Z6312 u13 13) u77 77),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7153 u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2959,Z4781⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z6575 u105 105),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2071 112),(R (R (R Z7416 u13 13) u77 77) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3155,Z5230⟩,⟨⟨Z1376,(R Z6811 u105 105),Z1376,Z1376⟩,⟨(R Z2345 u77 77),Z7537,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3454,Z5632⟩⟩,⟨⟨⟨Z300,Z5996,Z300,Z300⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7073 u13 13) u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 Z2724 113),Z3823⟩,⟨⟨(R Z775 u75 75),(R (R Z6342 u13 13) u77 77),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1955,(R (R (R Z7304 u13 13) u75 75) u77 77),Z1955,Z1955⟩,Z2997,Z4857⟩,⟨⟨Z1141,(R Z6636 u105 105),Z1141,Z1141⟩,⟨(R u74 Z2180 74),(R (R Z7448 u13 13) u77 77),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3211,Z5266⟩,⟨⟨(R u96 Z1445 96),Z6853,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2388 112),Z7631,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3519,Z5699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5749,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1533 32),(R (R Z6943 u13 13) u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2476 112),(R Z7724 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3618⟩,⟨⟨Z403,Z6140,Z403,Z403⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7100 u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2785,Z3868⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6416,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1992,(R (R Z7350 u75 75) u89 89),Z1992,Z1992⟩,(R Z3046 u115 115),Z5028⟩,⟨⟨(R u32 Z1216 32),Z6735,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2247 48),(R (R Z7481 u13 13) u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3322,Z5453⟩⟩,⟨⟨⟨Z159,Z5840,Z159,Z159⟩,⟨(R u96 Z1599 96),Z6993,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7773,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3668⟩,⟨⟨Z529,(R Z6276 u75 75),Z529,Z529⟩,⟨(R u116 Z1860 116),Z7134,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2840,Z4751⟩,⟨⟨Z1016,(R Z6514 u89 89),Z1016,Z1016⟩,⟨Z2025,(R (R Z7401 u13 13) u77 77),Z2025,Z2025⟩,Z3109,Z5137⟩,⟨⟨Z1316,(R (R Z6783 u13 13) u77 77),Z1316,Z1316⟩,⟨Z2295,(R (R Z7515 u89 89) u105 105),Z2295,Z2295⟩,Z3393,Z5505⟩⟩,⟨⟨⟨Z266,Z5870,Z266,Z266⟩,⟨(R u96 Z1651 96),(R (R Z7057 u75 75) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u116 Z2674 116),Z3756⟩,⟨⟨(R (R Z693 u10 10) u13 13),(R (R Z6316 u13 13) u77 77),(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨Z1929,Z7164,Z1929,Z1929⟩,(R (R Z2970 u50 50) u57 57),Z4807⟩,⟨⟨(R u21 Z1101 21),Z6591,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7422 u13 13) u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3163,Z5236⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z6829 u89 89),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2351 48),Z7564,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3462,Z5658⟩⟩,⟨⟨⟨Z310,Z6012,Z310,Z310⟩,⟨Z1749,(R (R Z7079 u13 13) u77 77),Z1749,Z1749⟩,Z2750,Z3829⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6360 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1960,(R (R Z7309 u75 75) u89 89),Z1960,Z1960⟩,Z3005,Z4883⟩,⟨⟨Z1147,(R Z6652 u105 105),Z1147,Z1147⟩,⟨Z2192,(R (R Z7453 u13 13) u77 77),Z2192,Z2192⟩,(R u119 Z3254 119),Z5287⟩,⟨⟨(R u96 Z1458 96),(R Z6868 u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2411 48),(R (R Z7690 u89 89) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3525,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5797,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1547 96),(R Z6948 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2482 112),Z7736,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3635⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z6164,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R Z1839 u52 52),Z7106,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u119 Z2817 119),Z3872⟩,⟨⟨(R u51 Z954 51),(R Z6424 u105 105),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z2007,(R Z7360 u75 75),Z2007,Z2007⟩,(R Z3051 u115 115),Z5059⟩,⟨⟨(R u96 Z1229 96),Z6745,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2255 48),(R (R Z7488 u13 13) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3327,Z5479⟩⟩,⟨⟨⟨Z186,Z5846,Z186,Z186⟩,⟨(R u96 Z1605 96),(R Z7002 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2556 113),(R Z7780 u105 105),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3697⟩,⟨⟨(R Z534 u9 9),(R (R Z6294 u13 13) u77 77),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1873,Z7140,Z1873,Z1873⟩,(R Z2866 u52 52),Z4762⟩,⟨⟨Z1023,Z6540,Z1023,Z1023⟩,⟨(R u48 Z2039 48),(R (R Z7406 u13 13) u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3127 u53 53) u57 57),Z5158⟩,⟨⟨(R u74 Z1347 74),(R (R Z6788 u13 13) u77 77),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2312,(R Z7521 u89 89),Z2312,Z2312⟩,Z3424,Z5529⟩⟩,⟨⟨⟨Z288,Z5934,Z288,Z288⟩,⟨(R u96 Z1656 96),(R (R Z7061 u75 75) u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u116 (R Z2678 u115 115) 116),Z3761⟩,⟨⟨(R Z721 u77 77),(R (R (R Z6322 u13 13) u77 77) u105 105),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1936,(R (R (R Z7293 u13 13) u75 75) u77 77),Z1936,Z1936⟩,Z2979,Z4838⟩,⟨⟨Z1114,Z6596,Z1114,Z1114⟩,⟨Z2139,(R (R (R (R Z7437 u13 13) u77 77) u89 89) u105 105),Z2139,Z2139⟩,Z3189,Z5254⟩,⟨⟨(R u32 Z1418 32),(R Z6836 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2362 48),(R (R Z7581 u89 89) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3491,Z5678⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6042 u13 13) u77 77),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7084 u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R (R Z2757 u50 50) u53 53),Z3842⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6372,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1967,(R (R Z7321 u75 75) u89 89),Z1967,Z1967⟩,(R u51 Z3016 51),Z4923⟩,⟨⟨(R u21 Z1160 21),Z6704,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2205,(R (R Z7459 u13 13) u77 77),Z2205,Z2205⟩,(R u48 (R u32 Z3274 32) 48),Z5292⟩,⟨⟨(R Z1489 u13 13),(R (R (R Z6917 u13 13) u75 75) u77 77),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2431 112),(R Z7697 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3557,Z5723⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5807,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1558 96),Z6969,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2487 112),(R Z7741 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3644⟩,⟨⟨(R u74 Z497 74),(R Z6244 u75 75),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u116 Z1847 116),(R (R Z7121 u89 89) u105 105),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u119 Z2827 119),Z3880⟩,⟨⟨Z967,Z6448,Z967,Z967⟩,⟨Z2016,(R Z7367 u75 75),Z2016,Z2016⟩,Z3075,Z5068⟩,⟨⟨(R u96 Z1241 96),(R Z6769 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2273 112),(R Z7494 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3335,Z5487⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5856,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1636 32),Z7008,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7790,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3704⟩,⟨⟨(R Z588 u10 10),(R (R (R Z6306 u13 13) u77 77) u89 89),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7145 u105 105),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u113 Z2930 113),Z4773⟩,⟨⟨(R u116 Z1030 116),Z6564,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u112 Z2058 112),(R (R (R Z7412 u13 13) u77 77) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3133,Z5211⟩,⟨⟨Z1360,Z6793,Z1360,Z1360⟩,⟨Z2335,Z7531,Z2335,Z2335⟩,Z3434,Z5539⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5976,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1723,(R (R Z7068 u13 13) u77 77),Z1723,Z1723⟩,(R u113 Z2712 113),Z3810⟩,⟨⟨(R Z747 u13 13),(R (R Z6330 u13 13) u77 77),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1943,(R (R (R Z7298 u13 13) u75 75) u77 77),Z1943,Z1943⟩,Z2993,Z4852⟩,⟨⟨Z1137,Z6612,Z1137,Z1137⟩,⟨Z2153,(R (R (R Z7443 u13 13) u77 77) u89 89),Z2153,Z2153⟩,Z3206,Z5262⟩,⟨⟨(R u32 Z1431 32),Z6845,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2376 112),Z7594,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3500,Z5694⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6092,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u51 Z1775 51),(R Z7088 u105 105),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z2775,Z3854⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6392,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1971,(R Z7329 u75 75),Z1971,Z1971⟩,Z3026,Z4935⟩,⟨⟨(R u119 Z1192 119),Z6722,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2232,(R (R Z7465 u13 13) u77 77),Z2232,Z2232⟩,(R u112 (R u96 Z3300 96) 112),Z5306⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R Z6924 u75 75),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2435 112),(R Z7703 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3564,Z5733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z5743,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1523 32),(R (R Z6937 u13 13) u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2473 112),(R (R Z7713 u89 89) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3615⟩,⟨⟨Z377,Z6130,Z377,Z377⟩,⟨(R (R Z1812 u97 97) u115 115),Z7097,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2782,Z3862⟩,⟨⟨Z927,Z6412,Z927,Z927⟩,⟨Z1978,(R (R Z7345 u75 75) u89 89),Z1978,Z1978⟩,Z3038,Z5001⟩,⟨⟨(R u32 Z1206 32),(R Z6732 u75 75),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2240 u75 75),(R (R (R Z7472 u13 13) u77 77) u105 105),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3318,Z5312⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5815,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1578 32),(R Z6989 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7752 u105 105),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3661⟩,⟨⟨Z518,(R Z6264 u75 75),Z518,Z518⟩,⟨(R u116 Z1854 116),Z7128,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u119 (R Z2836 u115 115) 119),Z4734⟩,⟨⟨Z989,(R Z6504 u89 89),Z989,Z989⟩,⟨Z2021,(R (R Z7382 u75 75) u105 105),Z2021,Z2021⟩,Z3101,Z5097⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6779 u13 13) u77 77),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2281 112),(R Z7512 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3375,Z5498⟩⟩,⟨⟨⟨Z261,Z5864,Z261,Z261⟩,⟨(R u96 Z1647 96),Z7035,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2670 116),(R Z7832 u105 105),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3733⟩,⟨⟨(R Z616 u75 75),(R (R Z6313 u13 13) u77 77),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1924,(R Z7155 u105 105),Z1924,Z1924⟩,Z2962,Z4782⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z6576 u105 105),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2074 112),(R (R Z7418 u13 13) u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3156,Z5231⟩,⟨⟨Z1380,Z6813,Z1380,Z1380⟩,⟨(R (R Z2346 u77 77) u105 105),Z7538,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3455,Z5645⟩⟩,⟨⟨⟨Z305,Z6000,Z305,Z305⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7074 u13 13) u77 77),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2734,Z3826⟩,⟨⟨Z777,(R (R Z6346 u13 13) u77 77),Z777,Z777⟩,⟨Z1956,(R (R (R Z7305 u13 13) u75 75) u77 77),Z1956,Z1956⟩,Z2998,Z4858⟩,⟨⟨(R Z1142 u85 85),(R Z6642 u105 105),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u74 Z2182 74),(R (R Z7450 u13 13) u77 77),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R Z3236 u55 55),Z5267⟩,⟨⟨(R u96 Z1446 96),Z6854,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2402 48),Z7632,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3521,Z5700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1534 32),(R (R Z6944 u13 13) u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2479 112),(R Z7731 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩,⟨⟨Z404,(R Z6142 u105 105),Z404,Z404⟩,⟨Z1818,Z7102,Z1818,Z1818⟩,Z2786,Z3869⟩,⟨⟨Z936,Z6420,Z936,Z936⟩,⟨(R Z1998 u55 55),(R Z7353 u75 75),(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R Z3047 u115 115),Z5036⟩,⟨⟨(R u32 Z1218 32),Z6738,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2248 48),(R (R Z7482 u13 13) u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3323,Z5459⟩⟩,⟨⟨⟨Z161,Z5841,Z161,Z161⟩,⟨(R u96 Z1600 96),(R Z6994 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2553 113),Z7775,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3670⟩,⟨⟨Z530,(R Z6282 u75 75),Z530,Z530⟩,⟨(R u116 Z1864 116),Z7136,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R Z2862 u52 52) u55 55),Z4753⟩,⟨⟨Z1018,(R Z6516 u89 89),Z1018,Z1018⟩,⟨(R u48 Z2032 48),(R (R Z7402 u13 13) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3115,Z5139⟩,⟨⟨Z1322,(R (R Z6784 u13 13) u77 77),Z1322,Z1322⟩,⟨Z2300,(R Z7517 u89 89),Z2300,Z2300⟩,Z3394,Z5506⟩⟩,⟨⟨⟨Z267,Z5871,Z267,Z267⟩,⟨(R u96 Z1653 96),(R Z7058 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u116 (R Z2675 u115 115) 116),Z3758⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R Z6318 u13 13) u77 77),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1930,Z7165,Z1930,Z1930⟩,(R (R Z2971 u50 50) u57 57),Z4808⟩,⟨⟨(R u21 Z1102 21),Z6592,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7434 u13 13) u77 77) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3181,Z5238⟩,⟨⟨(R Z1408 u89 89),(R Z6830 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2352 48),(R Z7578 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3465,Z5661⟩⟩,⟨⟨⟨Z319,Z6020,Z319,Z319⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7080 u13 13) u77 77),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2754,Z3830⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6362,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1962,(R Z7310 u75 75),Z1962,Z1962⟩,Z3006,Z4889⟩,⟨⟨Z1148,Z6680,Z1148,Z1148⟩,⟨Z2200,(R (R (R Z7454 u13 13) u77 77) u105 105),Z2200,Z2200⟩,(R u119 Z3255 119),Z5288⟩,⟨⟨Z1466,Z6876,Z1466,Z1466⟩,⟨(R u112 Z2428 112),(R Z7692 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3533,Z5712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1549 96),Z6950,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2483 112),Z7738,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3637⟩,⟨⟨(R u74 (R u73 Z491 73) 74),(R (R (R Z6234 u13 13) u75 75) u77 77),(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R Z1844 u52 52),(R Z7118 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u119 Z2821 119),Z3874⟩,⟨⟨(R u51 Z955 51),Z6432,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u119 Z2009 119),(R Z7361 u75 75),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3052,Z5060⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6764 u13 13) u75 75) u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2259 48),(R Z7490 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3328,Z5480⟩⟩,⟨⟨⟨Z187,Z5848,Z187,Z187⟩,⟨(R u96 Z1606 96),Z7004,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2557 113),(R Z7781 u105 105),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3699⟩,⟨⟨(R Z536 u9 9),(R (R Z6297 u13 13) u77 77),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7142,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u119 (R u116 Z2867 116) 119),Z4766⟩,⟨⟨(R u116 Z1024 116),(R Z6544 u105 105),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2044 48),(R (R Z7408 u13 13) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3130 u53 53) u57 57),Z5164⟩,⟨⟨(R u74 Z1350 74),(R (R Z6790 u13 13) u77 77),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2318 u13 13),Z7522,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3427,Z5534⟩⟩,⟨⟨⟨Z289,Z5956,Z289,Z289⟩,⟨(R u96 Z1657 96),(R Z7063 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u116 (R Z2679 u115 115) 116),Z3762⟩,⟨⟨Z741,(R (R (R Z6323 u13 13) u77 77) u105 105),Z741,Z741⟩,⟨Z1937,(R (R (R Z7294 u13 13) u75 75) u77 77),Z1937,Z1937⟩,Z2989,Z4843⟩,⟨⟨Z1121,Z6600,Z1121,Z1121⟩,⟨Z2141,(R (R (R Z7439 u13 13) u77 77) u89 89),Z2141,Z2141⟩,Z3191,Z5256⟩,⟨⟨(R u32 Z1419 32),Z6839,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2363 48),(R Z7585 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3493,Z5679⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6052,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1765,Z7085,Z1765,Z1765⟩,(R (R Z2759 u50 50) u53 53),Z3847⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6374 u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1968,(R Z7322 u75 75),Z1968,Z1968⟩,(R u51 Z3017 51),Z4926⟩,⟨⟨(R u119 Z1181 119),Z6712,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2209,(R (R Z7460 u13 13) u77 77),Z2209,Z2209⟩,(R u48 (R u32 Z3280 32) 48),Z5303⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6919 u75 75),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2432 112),(R (R Z7698 u89 89) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3559,Z5726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5809,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1560 96),Z6970,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2507 113),Z7746,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3649⟩,⟨⟨(R u74 Z498 74),(R (R Z6252 u75 75) u89 89),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1848,(R Z7123 u89 89),Z1848,Z1848⟩,(R u119 Z2828 119),Z3881⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6493 u89 89),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u119 Z2017 119),(R Z7368 u75 75),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z3077 u52 52),Z5069⟩,⟨⟨(R u96 Z1245 96),(R Z6770 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2274 112),Z7496,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3337,Z5488⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5857,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1642 32),(R Z7009 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7795,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3706⟩,⟨⟨Z590,(R (R (R Z6308 u13 13) u77 77) u89 89),Z590,Z590⟩,⟨Z1899,Z7147,Z1899,Z1899⟩,(R (R Z2942 u89 89) u105 105),Z4776⟩,⟨⟨(R u116 Z1031 116),Z6572,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u112 Z2061 112),(R (R Z7413 u13 13) u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3152,Z5217⟩,⟨⟨Z1371,(R Z6795 u89 89),Z1371,Z1371⟩,⟨(R Z2342 u105 105),(R Z7532 u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3437,Z5583⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5980,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1725,(R (R Z7069 u13 13) u77 77),Z1725,Z1725⟩,(R u113 Z2713 113),Z3813⟩,⟨⟨(R Z748 u13 13),(R (R Z6332 u13 13) u77 77),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1950,(R (R (R Z7299 u13 13) u75 75) u77 77),Z1950,Z1950⟩,Z2994,Z4853⟩,⟨⟨Z1138,Z6620,Z1138,Z1138⟩,⟨(R Z2159 u10 10),(R (R Z7444 u13 13) u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3207,Z5263⟩,⟨⟨(R u32 Z1432 32),Z6846,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2377 112),(R Z7598 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3510,Z5695⟩⟩,⟨⟨⟨Z353,(R Z6108 u75 75),Z353,Z353⟩,⟨(R u51 Z1784 51),Z7092,(R u51 Z1784 51),(R u51 Z1784 51)⟩,Z2776,Z3855⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6394,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1972,(R Z7330 u75 75),Z1972,Z1972⟩,Z3029,Z4968⟩,⟨⟨(R u119 Z1193 119),Z6723,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2236 u105 105),(R (R Z7466 u13 13) u77 77),(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R u112 (R u96 Z3306 96) 112),Z5307⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z6932 u13 13) u77 77),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2436 112),(R (R Z7705 u89 89) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3566,Z5736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5745,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1531 32),(R (R (R Z6939 u13 13) u77 77) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2474 112),(R (R Z7715 u89 89) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3616⟩,⟨⟨Z379,Z6132,Z379,Z379⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7098,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2783,Z3863⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6413,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1981,(R (R (R Z7346 u75 75) u89 89) u105 105),Z1981,Z1981⟩,Z3041,Z5007⟩,⟨⟨(R u32 Z1209 32),(R (R Z6733 u13 13) u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R (R Z7473 u13 13) u77 77) u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3319,Z5362⟩⟩,⟨⟨⟨Z141,Z5816,Z141,Z141⟩,⟨(R u32 Z1580 32),(R Z6991 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7761,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3665⟩,⟨⟨Z519,(R (R Z6266 u75 75) u105 105),Z519,Z519⟩,⟨(R u116 Z1856 116),(R Z7130 u105 105),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u119 (R Z2838 u115 115) 119),Z4736⟩,⟨⟨Z992,(R (R Z6506 u89 89) u105 105),Z992,Z992⟩,⟨(R u119 Z2022 119),(R (R Z7398 u13 13) u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3105,Z5104⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6780 u13 13) u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2285 112),(R Z7513 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3378,Z5501⟩⟩,⟨⟨⟨Z262,Z5865,Z262,Z262⟩,⟨(R u96 Z1649 96),(R (R (R Z7053 u13 13) u75 75) u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 Z2672 116),Z7848,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3735⟩,⟨⟨Z671,(R (R Z6314 u13 13) u77 77),Z671,Z671⟩,⟨Z1925,(R Z7156 u105 105),Z1925,Z1925⟩,Z2965,Z4802⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z6584,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2084,(R (R Z7420 u13 13) u77 77),Z2084,Z2084⟩,Z3157,Z5232⟩,⟨⟨Z1395,Z6815,Z1395,Z1395⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7539 u105 105),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3456,Z5649⟩⟩,⟨⟨⟨Z308,(R Z6002 u105 105),Z308,Z308⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z7075 u13 13) u77 77) u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2748,Z3827⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6348 u13 13) u77 77),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1957,(R (R (R Z7306 u13 13) u75 75) u77 77),Z1957,Z1957⟩,Z2999,Z4869⟩,⟨⟨(R Z1143 u85 85),(R Z6644 u105 105),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2183 u105 105),(R (R Z7451 u13 13) u77 77),(R Z2183 u105 105),(R Z2183 u105 105)⟩,(R u119 Z3248 119),Z5278⟩,⟨⟨(R u96 Z1450 96),Z6855,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2403 48),(R Z7688 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3522,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5785,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1535 32),(R (R Z6945 u13 13) u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2480 112),Z7733,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3632⟩,⟨⟨Z405,(R Z6144 u105 105),Z405,Z405⟩,⟨Z1822,Z7104,Z1822,Z1822⟩,(R u119 Z2815 119),Z3870⟩,⟨⟨(R u51 Z943 51),(R Z6421 u105 105),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z2004,(R Z7354 u75 75),Z2004,Z2004⟩,(R Z3049 u115 115),Z5053⟩,⟨⟨(R u32 Z1219 32),Z6739,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2253 48),(R (R Z7486 u13 13) u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3325,Z5475⟩⟩,⟨⟨⟨Z164,Z5844,Z164,Z164⟩,⟨(R u96 Z1603 96),Z6999,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2554 113),(R Z7777 u105 105),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩,⟨⟨Z531,(R Z6284 u75 75),Z531,Z531⟩,⟨Z1866,Z7137,Z1866,Z1866⟩,(R Z2864 u55 55),Z4756⟩,⟨⟨(R u116 Z1019 116),(R Z6528 u89 89),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2035 48),(R (R Z7403 u13 13) u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3121,Z5143⟩,⟨⟨Z1325,(R (R Z6785 u13 13) u77 77),Z1325,Z1325⟩,⟨Z2306,(R Z7519 u89 89),Z2306,Z2306⟩,Z3395,Z5507⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5872,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1654 96),(R Z7059 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u116 (R Z2676 u115 115) 116),Z3759⟩,⟨⟨(R Z697 u10 10),(R (R Z6320 u13 13) u77 77),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1931,Z7170,Z1931,Z1931⟩,Z2973,Z4811⟩,⟨⟨(R u21 Z1104 21),Z6593,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7435 u13 13) u77 77) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3182,Z5240⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z6831 u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2359 48),(R Z7579 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3467,Z5666⟩⟩,⟨⟨⟨(R Z323 u5 5),Z6024,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7081 u13 13) u77 77),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R (R Z2755 u50 50) u53 53),Z3831⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6364,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1963,(R Z7311 u75 75),Z1963,Z1963⟩,(R u51 Z3007 51),Z4900⟩,⟨⟨(R u21 Z1149 21),Z6684,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2203,(R (R Z7456 u13 13) u77 77),Z2203,Z2203⟩,Z3260,Z5289⟩,⟨⟨(R u21 Z1481 21),(R (R Z6886 u13 13) u77 77),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2429 112),(R Z7694 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3553,Z5718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1556 96),Z6962,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2484 112),Z7739,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3639⟩,⟨⟨(R u74 (R u73 Z492 73) 74),(R Z6238 u75 75),(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨Z1845,(R Z7119 u89 89),Z1845,Z1845⟩,(R u119 Z2822 119),Z3875⟩,⟨⟨(R u51 Z956 51),Z6440,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z2014,(R Z7362 u75 75),Z2014,Z2014⟩,Z3055,Z5062⟩,⟨⟨(R u96 Z1235 96),(R Z6765 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2261 48),Z7491,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3331,Z5484⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5849,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1607 96),Z7006,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2558 113),Z7788,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3701⟩,⟨⟨(R Z538 u9 9),(R (R Z6298 u13 13) u77 77),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7143,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u113 Z2921 113),Z4767⟩,⟨⟨(R u116 Z1025 116),Z6552,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2047 48),(R (R Z7409 u13 13) u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3131 u53 53) u57 57),Z5172⟩,⟨⟨(R u74 Z1353 74),(R (R Z6791 u13 13) u77 77),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2319 u13 13),(R Z7524 u105 105),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3428,Z5537⟩⟩,⟨⟨⟨Z293,Z5960,Z293,Z293⟩,⟨(R u96 Z1658 96),(R Z7065 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u116 Z2680 116),Z3763⟩,⟨⟨Z742,(R (R (R Z6324 u13 13) u77 77) u105 105),Z742,Z742⟩,⟨Z1941,(R (R (R (R Z7296 u13 13) u75 75) u77 77) u89 89),Z1941,Z1941⟩,Z2990,Z4848⟩,⟨⟨Z1133,(R Z6602 u105 105),Z1133,Z1133⟩,⟨Z2144,(R (R (R Z7441 u13 13) u77 77) u89 89),Z2144,Z2144⟩,Z3193,Z5257⟩,⟨⟨(R u32 Z1424 32),Z6840,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2364 48),(R Z7590 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3495,Z5692⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6068,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u51 Z1771 51),Z7086,(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z2768,Z3848⟩,⟨⟨Z883,(R Z6376 u105 105),Z883,Z883⟩,⟨Z1969,(R (R Z7325 u75 75) u105 105),Z1969,Z1969⟩,(R u51 Z3019 51),Z4929⟩,⟨⟨(R u119 Z1184 119),(R (R Z6716 u13 13) u77 77),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2214,(R (R (R Z7461 u13 13) u77 77) u105 105),Z2214,Z2214⟩,(R u48 (R u32 Z3283 32) 48),Z5304⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z6921 u75 75) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2433 112),(R Z7700 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3560,Z5727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5812,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1573 32),(R Z6982 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2508 113),Z7747,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3651⟩,⟨⟨(R u74 Z501 74),(R Z6256 u75 75),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1851,(R Z7125 u89 89),Z1851,Z1851⟩,(R u119 Z2833 119),Z3884⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6495 u89 89),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2018,(R Z7369 u75 75),Z2018,Z2018⟩,(R Z3078 u52 52),Z5070⟩,⟨⟨Z1255,(R Z6771 u75 75),Z1255,Z1255⟩,⟨(R u112 Z2275 112),Z7498,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3339,Z5494⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5859,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1643 96),Z7015,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2666 116),Z7796,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3708⟩,⟨⟨(R Z591 u10 10),(R (R Z6310 u13 13) u77 77),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7149,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2946,Z4779⟩,⟨⟨Z1036,(R Z6573 u105 105),Z1036,Z1036⟩,⟨(R u112 Z2064 112),(R (R Z7414 u13 13) u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3153,Z5224⟩,⟨⟨Z1374,(R Z6799 u105 105),Z1374,Z1374⟩,⟨(R (R Z2343 u77 77) u105 105),Z7534,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3451,Z5597⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5988 u89 89),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1727,(R (R (R Z7071 u13 13) u77 77) u89 89),Z1727,Z1727⟩,(R u119 (R u113 Z2718 113) 119),Z3816⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R Z6338 u13 13) u77 77),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1951,(R (R (R (R Z7300 u13 13) u75 75) u77 77) u105 105),Z1951,Z1951⟩,Z2995,Z4854⟩,⟨⟨Z1139,Z6624,Z1139,Z1139⟩,⟨(R Z2162 u10 10),(R (R Z7445 u13 13) u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3208,Z5264⟩,⟨⟨(R u96 Z1440 96),Z6848,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2385 112),(R Z7605 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3515,Z5696⟩⟩,⟨⟨⟨Z354,(R (R Z6110 u13 13) u77 77),Z354,Z354⟩,⟨(R u51 Z1785 51),Z7093,(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z2777,Z3859⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6396,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1974,(R Z7331 u75 75),Z1974,Z1974⟩,Z3032,Z4984⟩,⟨⟨(R u119 Z1194 119),(R Z6724 u105 105),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z7467 u13 13) u77 77),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,(R u112 (R u96 Z3309 96) 112),Z5308⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z6933 u13 13) u77 77),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2437 112),(R Z7707 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3589,Z5738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5746,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1532 32),(R (R Z6941 u13 13) u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2475 112),(R (R Z7716 u89 89) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3617⟩,⟨⟨Z380,Z6134,Z380,Z380⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7099,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2784,Z3866⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6415,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1990,(R (R Z7348 u75 75) u89 89),Z1990,Z1990⟩,Z3044,Z5022⟩,⟨⟨(R u32 Z1212 32),Z6734,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2243 48),(R (R Z7480 u13 13) u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3321,Z5414⟩⟩,⟨⟨⟨Z158,Z5838,Z158,Z158⟩,⟨(R u32 Z1582 32),Z6992,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7768,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3666⟩,⟨⟨Z522,(R (R Z6268 u75 75) u105 105),Z522,Z522⟩,⟨(R u116 Z1858 116),Z7132,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u119 (R Z2839 u115 115) 119),Z4740⟩,⟨⟨(R Z1014 u52 52),(R (R Z6508 u89 89) u105 105),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u119 Z2023 119),(R (R (R Z7400 u13 13) u77 77) u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3108,Z5132⟩,⟨⟨Z1307,(R (R (R Z6782 u13 13) u77 77) u89 89),Z1307,Z1307⟩,⟨(R u112 Z2287 112),(R Z7514 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3384,Z5504⟩⟩,⟨⟨⟨Z263,Z5866,Z263,Z263⟩,⟨(R u96 Z1650 96),(R Z7055 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u116 Z2673 116),Z3741⟩,⟨⟨(R (R Z692 u10 10) u13 13),(R (R Z6315 u13 13) u77 77),(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨Z1927,(R Z7157 u105 105),Z1927,Z1927⟩,(R (R Z2967 u50 50) u57 57),Z4804⟩,⟨⟨Z1095,Z6589,Z1095,Z1095⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7421 u13 13) u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3158,Z5233⟩,⟨⟨Z1404,Z6816,Z1404,Z1404⟩,⟨(R u48 Z2349 48),(R Z7549 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3460,Z5657⟩⟩,⟨⟨⟨Z309,(R Z6004 u105 105),Z309,Z309⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z7077 u13 13) u77 77),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2749,Z3828⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6352,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1959,(R Z7307 u75 75),Z1959,Z1959⟩,(R u51 Z3004 51),Z4875⟩,⟨⟨(R Z1145 u85 85),(R Z6648 u105 105),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2189,(R (R Z7452 u13 13) u77 77),Z2189,Z2189⟩,(R u119 Z3252 119),Z5284⟩,⟨⟨(R u96 Z1457 96),(R Z6866 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2405 48),(R Z7689 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3524,Z5706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5796,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1546 96),Z6946,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),(R Z7734 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3633⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z6162,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨Z1831,Z7105,Z1831,Z1831⟩,(R u119 Z2816 119),Z3871⟩,⟨⟨(R u51 Z946 51),(R Z6422 u105 105),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u119 Z2006 119),(R Z7359 u75 75),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R Z3050 u115 115),Z5058⟩,⟨⟨(R u32 Z1221 32),(R Z6741 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2254 48),(R (R Z7487 u13 13) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3326,Z5476⟩⟩,⟨⟨⟨Z165,Z5845,Z165,Z165⟩,⟨(R u96 Z1604 96),Z7001,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2555 113),(R Z7779 u105 105),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩,⟨⟨(R Z533 u9 9),(R Z6288 u75 75),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1871,(R Z7138 u105 105),Z1871,Z1871⟩,(R (R Z2865 u52 52) u55 55),Z4757⟩,⟨⟨(R u116 Z1022 116),Z6536,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2038 48),(R (R (R Z7404 u13 13) u77 77) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3126 u53 53) u57 57),Z5152⟩,⟨⟨(R Z1333 u10 10),(R (R (R Z6786 u13 13) u77 77) u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2307,(R Z7520 u89 89),Z2307,Z2307⟩,Z3399,Z5508⟩⟩,⟨⟨⟨Z287,(R (R Z5895 u13 13) u77 77),Z287,Z287⟩,⟨(R u96 Z1655 96),(R Z7060 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u116 (R Z2677 u115 115) 116),Z3760⟩,⟨⟨(R u74 Z715 74),(R (R (R Z6321 u13 13) u77 77) u105 105),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1934,Z7171,Z1934,Z1934⟩,Z2978,Z4827⟩,⟨⟨(R u21 Z1105 21),Z6595,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2136,(R (R (R Z7436 u13 13) u77 77) u89 89),Z2136,Z2136⟩,Z3184,Z5247⟩,⟨⟨(R Z1411 u75 75),(R (R Z6832 u89 89) u105 105),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2360 48),(R Z7580 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3488,Z5671⟩⟩,⟨⟨⟨(R Z326 u5 5),Z6028,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7082,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R (R Z2756 u50 50) u53 53),Z3832⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6368,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1966,(R (R Z7313 u75 75) u105 105),Z1966,Z1966⟩,Z3009,Z4903⟩,⟨⟨(R u21 Z1151 21),Z6688,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2204,(R (R Z7458 u13 13) u77 77),Z2204,Z2204⟩,Z3264,Z5290⟩,⟨⟨(R u21 Z1484 21),Z6892,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2430 112),(R Z7695 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3555,Z5720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5801,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1557 96),Z6966,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2485 112),Z7740,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3641⟩,⟨⟨(R u74 (R u73 Z495 73) 74),(R Z6240 u75 75),(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨Z1846,(R Z7120 u89 89),Z1846,Z1846⟩,(R u119 Z2823 119),Z3878⟩,⟨⟨(R Z957 u17 17),Z6444,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u119 Z2015 119),(R (R Z7363 u75 75) u105 105),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3056,Z5065⟩,⟨⟨(R u96 Z1238 96),(R Z6766 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2269 112),Z7493,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333,Z5486⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5855,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1632 32),Z7007,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7789,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3703⟩,⟨⟨Z565,(R (R Z6299 u13 13) u77 77),Z565,Z565⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7144,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u113 Z2924 113),Z4770⟩,⟨⟨(R u116 Z1028 116),Z6560,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2050 48),(R (R Z7410 u13 13) u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3132,Z5189⟩,⟨⟨(R Z1355 u89 89),(R (R Z6792 u13 13) u77 77),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2329,Z7529,Z2329,Z2329⟩,Z3433,Z5538⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5970 u13 13) u77 77),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1712,(R Z7066 u75 75),Z1712,Z1712⟩,(R u119 (R u113 Z2708 113) 119),Z3764⟩,⟨⟨Z743,(R (R Z6329 u13 13) u77 77),Z743,Z743⟩,⟨Z1942,(R (R (R Z7297 u13 13) u75 75) u77 77),Z1942,Z1942⟩,Z2991,Z4850⟩,⟨⟨Z1134,(R Z6604 u105 105),Z1134,Z1134⟩,⟨Z2150,(R (R (R Z7442 u13 13) u77 77) u89 89),Z2150,Z2150⟩,Z3205,Z5260⟩,⟨⟨(R u32 Z1426 32),(R Z6841 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2375 112),Z7592,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3496,Z5693⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6084,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u51 Z1773 51),Z7087,(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2774,Z3849⟩,⟨⟨(R Z904 u17 17),Z6384,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1970,(R Z7327 u75 75),Z1970,Z1970⟩,(R Z3022 u57 57),Z4933⟩,⟨⟨Z1191,(R Z6720 u89 89),Z1191,Z1191⟩,⟨Z2223,(R (R Z7463 u13 13) u77 77),Z2223,Z2223⟩,(R u48 (R u32 Z3284 32) 48),Z5305⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R Z6923 u75 75),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2434 112),(R Z7702 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3561,Z5732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5813,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1574 32),(R Z6983 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2515 113),(R Z7749 u105 105),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3653⟩,⟨⟨(R u74 Z504 74),(R Z6260 u75 75),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u116 Z1852 116),(R Z7126 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u119 (R Z2834 u115 115) 119),Z3885⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6496 u89 89),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2019 119),(R (R Z7370 u75 75) u105 105),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u116 Z3080 116),Z5071⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z6772 u75 75) u105 105),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2279 112),Z7499,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3341,Z5495⟩⟩,⟨⟨⟨Z247,Z5860,Z247,Z247⟩,⟨(R u96 Z1644 96),(R Z7019 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2667 116),(R Z7802 u105 105),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3710⟩,⟨⟨(R u74 Z605 74),(R (R Z6311 u13 13) u77 77),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7150,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2958,Z4780⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z6574 u105 105),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u112 Z2067 112),(R (R Z7415 u13 13) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3154,Z5227⟩,⟨⟨Z1375,Z6808,Z1375,Z1375⟩,⟨(R (R Z2344 u77 77) u105 105),Z7536,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3452,Z5624⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5992,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1730,(R (R Z7072 u13 13) u77 77),Z1730,Z1730⟩,(R u119 (R u113 Z2719 113) 119),Z3817⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z6340 u13 13) u77 77),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1954,(R (R (R Z7302 u13 13) u75 75) u77 77),Z1954,Z1954⟩,Z2996,Z4855⟩,⟨⟨Z1140,Z6628,Z1140,Z1140⟩,⟨(R u74 Z2177 74),(R (R (R Z7446 u13 13) u77 77) u105 105),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3210,Z5265⟩,⟨⟨(R u96 Z1444 96),(R Z6849 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2386 112),(R Z7613 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3517,Z5697⟩⟩,⟨⟨⟨Z357,Z6116,Z357,Z357⟩,⟨(R Z1787 u33 33),Z7094,(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2780,Z3860⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6398,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1976,(R (R Z7343 u75 75) u89 89),Z1976,Z1976⟩,Z3035,Z4985⟩,⟨⟨(R Z1195 u85 85),Z6728,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R (R Z7469 u13 13) u77 77) u105 105),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,(R u112 (R u96 Z3310 96) 112),Z5309⟩,⟨⟨(R u32 Z1520 32),(R (R (R Z6935 u13 13) u77 77) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2471 48),(R Z7709 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3613,Z5741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21972 ok21972)
