import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s41662 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3440913) (lf 9076897040647423164430) (lf 286731)) (node (lf 1360121175547961358) (lf 927851479636181059) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 663625) (lf 8855256902879259574312) (lf 663625) (lf 663625)) (node (lf 17114587295) (lf 747686058359308302) (lf 17114587295) (lf 17114587295))) (node (node (lf 9961593105863934074890) (lf 3522881) (lf 7748515306650433257508) (lf 9961593105863934074890)) (node (lf 12148170917) (lf 7379535378184181071888) (lf 12148170917) (lf 12148170917)) (node (lf 114912858300615) (lf 7600959372857044434988) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980418765) (lf 945846092506480676) (lf 16980418765) (lf 16980418765))) (node (node (lf 50029859676187) (lf 3359083) (lf 9076689904751377694788) (lf 50029859676187)) (node (lf 16845873339) (lf 9372026936926361485336) (lf 16845873339) (lf 16845873339)) (node (lf 16443416787) (lf 9150485880549023481910) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040562678857908) (lf 1157540566511796298) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 810742502202318980) (lf 963849490866135056) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548465) (lf 8043555122140730982430) (lf 1548465) (lf 1548465)) (node (lf 67626072629275) (lf 9372062992111659581512) (lf 67626072629275) (lf 67626072629275)) (node (lf 1135045111048782010) (lf 9002902897670079692812) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 1368199) (lf 3359007) (lf 9002758790178584969242) (lf 1368199)) (node (lf 3288719401) (lf 1117010363385823299) (lf 3288719401) (lf 3288719401)) (node (lf 58829979639883) (lf 9150485872852442087464) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810649) (lf 1157559254183215118) (lf 1810649) (lf 1810649))) (node (node (lf 3288473615) (lf 3244363) (lf 9076897052742051069988) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 6198808653873847435288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1712209) (lf 7600896323561772761134) (lf 1712209) (lf 1712209)) (node (lf 17114652847) (lf 909818392851595302) (lf 17114652847) (lf 17114652847))) (node (node (lf 981886983952629915) (lf 3277175) (lf 9002956972751445442630) (lf 981886983952629915)) (node (lf 8389107765) (lf 7379454319987958022172) (lf 8389107765) (lf 8389107765)) (node (lf 119311441748167) (lf 7896107285733515526202) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775308983) (lf 7231763265011608305676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1035923583082487942) (lf 927827290380328988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630403) (lf 9150422816960100646942) (lf 1630403) (lf 1630403)) (node (lf 138003407790235) (lf 9372026969911710318676) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 7305604285601620901902) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 5033385995) (lf 3440941) (lf 7453376403172240179226) (lf 5033385995)) (node (lf 11879653521) (lf 7822104113566684741648) (lf 11879653521) (lf 11879653521)) (node (lf 42336231399437) (lf 8043735271623384268840) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990887) (lf 882794047985975322) (lf 1990887) (lf 1990887))) (node (node (lf 12147990661) (lf 3227987) (lf 7453376409769309945894) (lf 12147990661)) (node (lf 1515577) (lf 7822176175558769311768) (lf 1515577) (lf 1515577)) (node (lf 16174948553) (lf 9371783757939645825076) (lf 16174948553) (lf 16174948553)) (node (lf 16846348531) (lf 1157536166854606898) (lf 16846348531) (lf 16846348531))) (node (node (lf 52231030431771) (lf 3539325) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341791) (lf 6863008536317934354460) (lf 4228341791) (lf 4228341791)) (node (lf 1777753) (lf 9150548933142830039098) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 6125057699778824273932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101166412513444) (lf 1116979577060089886) (lf 101166412513444) (lf 101166412513444)) (node (lf 117111747289221) (lf 9371927861033094037534) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241755165) (lf 9372081032898448162936) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 7231871352502177021966) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112711552966797) (lf 3424565) (lf 7231871364596804927524) (lf 112711552966797)) (node (lf 133053390700723) (lf 7379454313390888255504) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027432133) (lf 9372080988917983051816) (lf 14027432133) (lf 14027432133)) (node (lf 8121098313) (lf 1157516374705487908) (lf 8121098313) (lf 8121098313))) (node (node (lf 14429708423) (lf 3440993) (lf 7453367409167124955186) (lf 14429708423)) (node (lf 16711622837) (lf 7822239225953552613400) (lf 16711622837) (lf 16711622837)) (node (lf 1744981) (lf 9371909858729212428340) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 1107993268392067105) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1319065) (lf 756683904920084496) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 8043699236229295472668) (lf 17114325167) (lf 17114325167)) (node (lf 16711885013) (lf 9298086864632337252424) (lf 16711885013) (lf 16711885013)) (node (lf 69827243499579) (lf 9224119711366920847372) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1450157) (lf 963865983540813870) (lf 1450157) (lf 1450157)) (node (lf 118210990497927) (lf 9150368779262130241576) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376087583) (lf 945844441829752844) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 7748515294555805351950) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 7231862351899992031258) (lf 1597573)) (node (lf 11879702671) (lf 1117002666804314179) (lf 11879702671) (lf 11879702671)) (node (lf 972891882211819716) (lf 7600896320263237877800) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 761945) (lf 1157522970298957838) (lf 761945) (lf 761945))) (node (node (lf 113811198713999) (lf 3227973) (lf 7453376408669798318116) (lf 113811198713999)) (node (lf 16443187381) (lf 7600959357463881646096) (lf 16443187381) (lf 16443187381)) (node (lf 114912858267791) (lf 9371846803936382615596) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554573095116) (lf 1107975676205760545) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 50029859659787) (lf 3408241) (lf 9076707919149887209540) (lf 50029859659787)) (node (lf 12550824091) (lf 6715326497336932417564) (lf 12550824091) (lf 12550824091)) (node (lf 16443416773) (lf 9371900852629469298742) (lf 16443416773) (lf 16443416773)) (node (lf 66528440148023) (lf 1098993768604794962) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1026919682631049348) (lf 981891930814890000) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1515681) (lf 8043591150937750011934) (lf 1515681) (lf 1515681)) (node (lf 121510733439179) (lf 9371900864724097204300) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 9002920912068589207564) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4899151889) (lf 3195173) (lf 7305712378589747757082) (lf 4899151889)) (node (lf 3288702993) (lf 1117012562409111587) (lf 3288702993) (lf 3288702993)) (node (lf 99740291179273090748661770) (lf 7822338313941447966760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1777873) (lf 1125988427059118094) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849072140) (lf 3375437) (lf 7305712385186817523750) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 8043483061248158040088) (lf 12416639143) (lf 12416639143)) (node (lf 5436448841) (lf 7822320302841473335342) (lf 5436448841) (lf 5436448841)) (node (lf 139654084739246) (lf 1157540564095877158) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 51129237069837) (lf 3424633) (lf 9224480031222948347974) (lf 51129237069837)) (node (lf 12685107381) (lf 9150341751067296202780) (lf 12685107381) (lf 12685107381)) (node (lf 14564384967) (lf 9298059835337991585850) (lf 14564384967) (lf 14564384967)) (node (lf 9372063017957968363702) (lf 9002650696090946486284) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2751782949) (lf 783713199668355102) (lf 2751782949) (lf 2751782949)) (node (lf 46734412161093) (lf 7896107270340352737310) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029609626) (lf 9150666042126304673878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114816735) (lf 9076491716680959082510) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 24740957921293) (lf 3359023) (lf 9224263834251578359834) (lf 24740957921293)) (node (lf 32439284441139) (lf 6715317483540607893520) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344237589254090412032012) (lf 8855401018067335692328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007269) (lf 909815645750247450) (lf 2007269) (lf 2007269))) (node (node (lf 98966516727940) (lf 3391829) (lf 9224263840848648126502) (lf 98966516727940)) (node (lf 8120639543) (lf 6715389545532692463640) (lf 8120639543) (lf 8120639543)) (node (lf 50033618231379) (lf 7896107282434980642868) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 1107983375673507890) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579279) (lf 3473791) (lf 10671579279) (lf 10671579279)) (node (lf 8523341879) (lf 7379535384781250838556) (lf 8523341879) (lf 8523341879)) (node (lf 5973401625) (lf 9150566947541339553850) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 7453223273088327909388) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12483674284) (lf 981877083783626787) (lf 12483674284) (lf 12483674284)) (node (lf 8412634141899923931268) (lf 7600833269868454576168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353243) (lf 725157614727577612) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 9002758783581515202574) (lf 3219847) (lf 3219847)))) (node (node (node (lf 918828892453732493) (lf 3473719) (lf 9002758795676143108132) (lf 918828892453732493)) (node (lf 64324987412517) (lf 9150341744470226436112) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832738445) (lf 6863008545114027376684) (lf 14832738445) (lf 14832738445)) (node (lf 197920146980936) (lf 1157522971775352868) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 117658348617862) (lf 3539297) (lf 7453376416366379712562) (lf 117658348617862)) (node (lf 9150418326558640242840) (lf 7600896311467144855576) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 64327135158341) (lf 7379535399074901999670) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 1157562556342026308) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 417827) (lf 783705504496336912) (lf 417827) (lf 417827)) (node (lf 516153) (lf 8855419025868775440412) (lf 516153) (lf 516153)) (node (lf 16711884953) (lf 8043744296414825070664) (lf 16711884953) (lf 16711884953)) (node (lf 13946297033705294348346) (lf 7748434228663000907788) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12684992653) (lf 1116988373153112110) (lf 12684992653) (lf 12684992653)) (node (lf 8486466157489772093634) (lf 7527082322370501181480) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523604047) (lf 1098966829160628236) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 7453376396575170412558) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 11074117765) (lf 3522841) (lf 9002749782979330211866) (lf 11074117765)) (node (lf 1433767) (lf 981896882039767116) (lf 1433767) (lf 1433767)) (node (lf 118761216090308) (lf 9297996775047603634216) (lf 118761216090308) (lf 118761216090308)) (node (lf 1056849) (lf 1157533965415399438) (lf 1056849) (lf 1056849))) (node (node (lf 927828394321764486) (lf 3162439) (lf 9224263839749136498724) (lf 927828394321764486)) (node (lf 9002857885867424759972) (lf 9371846788543219826704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966972619) (lf 9371864818334892130348) (lf 14966972619) (lf 14966972619)) (node (lf 138553767592108) (lf 801732003941990438) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 10404369013426366930954) (lf 3539313) (lf 9224317900536851087428) (lf 10404369013426366930954)) (node (lf 9224227824150620029082) (lf 7600770212876601507868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 65426915254343) (lf 9150566945342316298294) (lf 65426915254343) (lf 65426915254343)) (node (lf 1684412239320891446) (lf 1157562557281550418) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1324083581899038754) (lf 927825091357073432) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 2105505) (lf 7600878300367170224158) (lf 2105505) (lf 2105505)) (node (lf 122610245066955) (lf 9150539936938691559502) (lf 122610245066955) (lf 122610245066955)) (node (lf 14020102025498824769596) (lf 9076743917160580661260) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 145140366901264) (lf 3162407) (lf 9076599809669085937690) (lf 145140366901264)) (node (lf 7583703057) (lf 1117024657037197379) (lf 7583703057) (lf 7583703057)) (node (lf 981897982156300482) (lf 9371864816135868874792) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1712289) (lf 738675009941438490) (lf 1712289) (lf 1712289))) (node (node (lf 936845490254913678) (lf 3539277) (lf 9076599816266155704358) (lf 936845490254913678)) (node (lf 135802505322675) (lf 8043492068447412797464) (lf 135802505322675) (lf 135802505322675)) (node (lf 7583965201) (lf 9371873826633658515502) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 1157560355305472038) (lf 1974385) (lf 1974385))) (node (node (lf 12684861595) (lf 3219847) (lf 9076897073632771997770) (lf 12684861595)) (node (lf 12685058221) (lf 8043555121041219354652) (lf 12685058221) (lf 12685058221)) (node (lf 135804116164807) (lf 8043699252721969889338) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372058511608756486326) (lf 6125012663782550487052) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825541159) (lf 878304192522305566) (lf 3825541159) (lf 3825541159)) (node (lf 1459212463588810818) (lf 7822338308443889827870) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6241869909) (lf 9298239996915272777818) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 7231862345302922264590) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9887797112474236461066) (lf 3506479) (lf 9224281848650087874586) (lf 9887797112474236461066)) (node (lf 1378133375436873762) (lf 8043483056850111528976) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432139) (lf 9150566937645734903848) (lf 14027432139) (lf 14027432139)) (node (lf 16443547813) (lf 1098966830100152346) (lf 16443547813) (lf 16443547813))) (node (node (lf 116560313417860) (lf 3473751) (lf 9224281855247157641254) (lf 116560313417860)) (node (lf 3825541145) (lf 7379481339386699038744) (lf 3825541145) (lf 3825541145)) (node (lf 1522266157846519874) (lf 9371864822732938641460) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727597867093) (lf 891820483057057825) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843104910) (lf 107212852977692) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325111) (lf 8043618171436002656284) (lf 12819325111) (lf 12819325111)) (node (lf 8120901705) (lf 9298239979323086733370) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979499) (lf 9224110704167666089996) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1523886) (lf 918828887084204067) (lf 1523886) (lf 1523886)) (node (lf 47834058006599) (lf 6715398561528040243240) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832803997) (lf 747686058225090572) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 7305712371992677990414) (lf 3285391) (lf 3285391)))) (node (node (node (lf 25839664226315) (lf 3506491) (lf 7305712384087305895972) (lf 25839664226315)) (node (lf 11363716797751741530148) (lf 7379481334988652527632) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232104534087) (lf 8043600165833586163756) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266891) (lf 891802896977936420) (lf 8255266891) (lf 8255266891))) (node (node (lf 1253401) (lf 3260771) (lf 7748542335944778924082) (lf 1253401)) (node (lf 67624059232283) (lf 7527172385566955733016) (lf 67624059232283) (lf 67624059232283)) (node (lf 12544308438262711230532) (lf 8043618185729653817398) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664461525) (lf 1157540566243360838) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773132750418941878306) (lf 837748700024881168) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1056825) (lf 9372026939125384740892) (lf 1056825) (lf 1056825)) (node (lf 67626206978123) (lf 9371909869724328706120) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067229403) (lf 7305793435686459179020) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 11879686285) (lf 981883680853491747) (lf 11879686285) (lf 11879686285)) (node (lf 8486466157489704943750) (lf 8043591156435308150824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967070927) (lf 1107962482805096460) (lf 14967070927) (lf 14967070927)) (node (lf 3178765) (lf 9224263827654508593166) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 13221798021) (lf 3391773) (lf 7231871359099246788634) (lf 13221798021)) (node (lf 12819226791) (lf 963883575726948419) (lf 12819226791) (lf 12819226791)) (node (lf 43435877294091) (lf 7822320299542938452008) (lf 43435877294091) (lf 43435877294091)) (node (lf 1827033) (lf 1157536164438687758) (lf 1827033) (lf 1827033))) (node (node (lf 1187857) (lf 3293511) (lf 9224281854147646013476) (lf 1187857)) (node (lf 34638307680295) (lf 9371873810140984098832) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609439662223) (lf 9371909854331165917228) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114734799) (lf 891803996489564198) (lf 17114734799) (lf 17114734799))) (node (node (lf 120409073885339) (lf 3309941) (lf 7748542346939895201862) (lf 120409073885339)) (node (lf 4094124061) (lf 9150296715071022415900) (lf 4094124061) (lf 4094124061)) (node (lf 65427317907527) (lf 9372026953419035902006) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204444672231) (lf 1157562559697469558) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 96218610196615) (lf 783712101566103580) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 7600896314765679738910) (lf 581699) (lf 581699)) (node (lf 122610245001371) (lf 9150666037728258162766) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980353213) (lf 6051225688587089690638) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1812045835) (lf 3309863) (lf 7748515301152875118618) (lf 1812045835)) (node (lf 16174686383) (lf 5829855753602429288464) (lf 16174686383) (lf 16174686383)) (node (lf 1679437) (lf 9150512894450206359592) (lf 1679437) (lf 1679437)) (node (lf 194620672196642) (lf 801725399423000602) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 14295474329) (lf 3490127) (lf 7748515307749944885286) (lf 14295474329)) (node (lf 12819292327) (lf 6715371531134182948888) (lf 12819292327) (lf 12819292327)) (node (lf 14027448465) (lf 9371765743541136310324) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 1157532868319674418) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414157133615939724) (lf 3391869) (lf 9224471030620763357266) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 8043564128240474112028) (lf 16980091053) (lf 16980091053)) (node (lf 14967038151) (lf 9150512904345811009594) (lf 14967038151) (lf 14967038151)) (node (lf 8121147481) (lf 7748326142271943819276) (lf 8121147481) (lf 8121147481))) (node (node (lf 101716168335525) (lf 963857187447529502) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713432342661) (lf 8043744273325080887326) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820749) (lf 9372081016405773746266) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 9002749776382260445198) (lf 1056881) (lf 1056881)))) (node (node (node (lf 95117487743109) (lf 3277107) (lf 9076897047244492931098) (lf 95117487743109)) (node (lf 102266796671155) (lf 7379409277394614468624) (lf 102266796671155) (lf 102266796671155)) (node (lf 112713566560397) (lf 9298239969427482083368) (lf 112713566560397) (lf 112713566560397)) (node (lf 1892519) (lf 1157562553523453978) (lf 1892519) (lf 1892519))) (node (node (lf 12282175623) (lf 3539291) (lf 9076897053841562697766) (lf 12282175623)) (node (lf 12416639129) (lf 7527082313574408159256) (lf 12416639129) (lf 12416639129)) (node (lf 981902380739748034) (lf 8043735278220454035508) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675407239156768852) (lf 1157536168062566468) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 270361) (lf 702640709056036880) (lf 270361) (lf 270361)) (node (lf 12819292335) (lf 9371783744745506291740) (lf 12819292335) (lf 12819292335)) (node (lf 14564384969) (lf 9150503904843137646664) (lf 14564384969) (lf 14564384969)) (node (lf 68727732002875) (lf 7453232280287582666764) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1351112876781576204) (lf 900815587818102830) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1468220762757849154) (lf 7822203205952626606120) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1826911) (lf 882782501436162060) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 9076599803072016171022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 43433863553039) (lf 3408193) (lf 9076599815166644076580) (lf 43433863553039)) (node (lf 134702591025331) (lf 9150395787665754980368) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322848423588720623686) (lf 7527109346167288709164) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16175112365) (lf 909817295487451172) (lf 16175112365) (lf 16175112365))) (node (node (lf 14564139161) (lf 3211625) (lf 9224471013028577312818) (lf 14564139161)) (node (lf 11584834534455804051482) (lf 8043681219631762702360) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510330785989) (lf 7822320307239519846454) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513076) (lf 1126008769299300422) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99517413531813) (lf 918813493921603600) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 8043537107742221467678) (lf 1564849) (lf 1564849)) (node (lf 67626341195851) (lf 9371927884122838220872) (lf 67626341195851) (lf 67626341195851)) (node (lf 138005018534075) (lf 9076680866765797359628) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 26941189316623) (lf 918836583665786938) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416071) (lf 7379517376979811090472) (lf 5436416071) (lf 5436416071)) (node (lf 17114587351) (lf 1157509776159227918) (lf 17114587351) (lf 17114587351)) (node (lf 3326221) (lf 9224281842053018107918) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548875) (lf 3457297) (lf 9224470993237368012814) (lf 548875)) (node (lf 11142112670088899641358) (lf 954873085252239432) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912455614661) (lf 9150404808059149271080) (lf 114912455614661) (lf 114912455614661)) (node (lf 778333) (lf 747675612126429198) (lf 778333) (lf 778333))) (node (node (lf 9961593105864873598986) (lf 3547567) (lf 9002893903664964468772) (lf 9961593105864873598986)) (node (lf 134702322573477) (lf 7600896307069098344464) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448523) (lf 7822320301741961707564) (lf 14027448523) (lf 14027448523)) (node (lf 16980418733) (lf 945846090358997028) (lf 16980418733) (lf 16980418733))) (node (node (lf 50029725442059) (lf 3391851) (lf 9224263857341322543172) (lf 50029725442059)) (node (lf 12819325107) (lf 6198817663272125448220) (lf 12819325107) (lf 12819325107)) (node (lf 14564368581) (lf 9371846809433940754486) (lf 14564368581) (lf 14564368581)) (node (lf 2023543) (lf 1157559258209747018) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682631073957) (lf 963849490866397200) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1548449) (lf 6862972508620426952734) (lf 1548449) (lf 1548449)) (node (lf 104575551798932480008470554) (lf 8043708269816829296716) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1144052310303523002) (lf 9076689873965052117004) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 1630343) (lf 3408159) (lf 9076545766473557393434) (lf 1630343)) (node (lf 3288719377) (lf 1135024762163740707) (lf 3288719377) (lf 3288719377)) (node (lf 58829174300683) (lf 9298059825442386935848) (lf 58829174300683) (lf 58829174300683)) (node (lf 1810641) (lf 1107974028549603342) (lf 1810641) (lf 1810641))) (node (node (lf 5435957263) (lf 3260747) (lf 9224471005331995918372) (lf 5435957263)) (node (lf 101717107957927) (lf 6715317487938654404632) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436465229) (lf 8043618181331607306286) (lf 5436465229) (lf 5436465229)) (node (lf 15503843503) (lf 1157536166049300518) (lf 15503843503) (lf 15503843503))) (node (node (lf 119859250954395) (lf 3309943) (lf 9076743949046417866822) (lf 119859250954395)) (node (lf 4094009373) (lf 7527028272577902870556) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415315) (lf 8043681238323460374586) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 7305550241306580729868) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1035927981128999046) (lf 981870486713819164) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663171) (lf 9297996769550045495326) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675210) (lf 9150566962934502342742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889002893577273406) (lf 7453178238191565750286) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1155085) (lf 3457325) (lf 7748524308352129875994) (lf 1155085)) (node (lf 16174686377) (lf 8043465042451602014224) (lf 16174686377) (lf 16174686377)) (node (lf 44535388872717) (lf 9150539916047970631720) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892547) (lf 891801247240732698) (lf 1892547) (lf 1892547))) (node (node (lf 14295474309) (lf 3277139) (lf 7748524314949199642662) (lf 14295474309)) (node (lf 3825655861) (lf 7895963151853741735960) (lf 3825655861) (lf 3825655861)) (node (lf 14027399313) (lf 7527172400960118521908) (lf 14027399313) (lf 14027399313)) (node (lf 16577880275) (lf 945853789087875122) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613844549658) (lf 3359103) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341883) (lf 7527091322972686172188) (lf 8523341883) (lf 8523341883)) (node (lf 5973401685) (lf 9298122885732774887482) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554745) (lf 6567779557548658819084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101166882300070) (lf 783718698635870248) (lf 101166882300070) (lf 101166882300070)) (node (lf 125907840311429) (lf 9372026940224896368670) (lf 125907840311429) (lf 125907840311429)) (node (lf 8389369885) (lf 88520082333708) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 7305658328797149446158) (lf 3162371) (lf 3162371)))) (node (node (node (lf 774704907479523460) (lf 3506485) (lf 7305658340891777351716) (lf 774704907479523460)) (node (lf 1482805) (lf 7527028265980833103888) (lf 1482805) (lf 1482805)) (node (lf 14832738501) (lf 7379508371979579588652) (lf 14832738501) (lf 14832738501)) (node (lf 8121098281) (lf 801730896981164065) (lf 8121098281) (lf 8121098281))) (node (node (lf 14429905055) (lf 3473761) (lf 7748515314347014651954) (lf 14429905055)) (node (lf 12416524441) (lf 7896026202248525037592) (lf 12416524441) (lf 12416524441)) (node (lf 48933972369477) (lf 9371927873127721943092) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641320629) (lf 1107993271278157892) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1319057) (lf 756683906732064784) (lf 1319057) (lf 1319057)) (node (lf 17114325151) (lf 9150503880653881835548) (lf 17114325151) (lf 17114325151)) (node (lf 14564368537) (lf 9371873840927309676616) (lf 14564368537) (lf 14564368537)) (node (lf 67627146502203) (lf 7231925394598193938444) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 12684992677) (lf 981880382318559267) (lf 12684992677) (lf 12684992677)) (node (lf 127008023109831) (lf 9297942731852075089960) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376054863) (lf 945832896219463692) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 9002893891570336563214) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 7305649328194964455450) (lf 1597575)) (node (lf 1450159) (lf 1144024269602144328) (lf 1450159) (lf 1450159)) (node (lf 114362699792580) (lf 8043618178033072422952) (lf 114362699792580) (lf 114362699792580)) (node (lf 761937) (lf 882794047180668942) (lf 761937) (lf 761937))) (node (node (lf 113810124955783) (lf 3260741) (lf 7748524313849688014884) (lf 113810124955783)) (node (lf 12685058213) (lf 7822320286348798918672) (lf 12685058213) (lf 12685058213)) (node (lf 122609439695047) (lf 7822338316140471222316) (lf 122609439695047) (lf 122609439695047)) (node (lf 138554573095084) (lf 1157560355171254308) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 50031738740763) (lf 3457393) (lf 9224281871739832057924) (lf 50031738740763)) (node (lf 16845856947) (lf 6862900449926877265948) (lf 16845856947) (lf 16845856947)) (node (lf 9003002018649834406084) (lf 8043744286519220420662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 1157559258746617938) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368103) (lf 1080943082922860560) (lf 1368103) (lf 1368103)) (node (lf 2105529) (lf 6863008537417445982238) (lf 2105529) (lf 2105529)) (node (lf 138003542139091) (lf 9372026965513663807564) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619388) (lf 9076707888363561631756) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4899282961) (lf 3260709) (lf 7453286331179692605466) (lf 4899282961)) (node (lf 7583703085) (lf 1117012562409111619) (lf 7583703085) (lf 7583703085)) (node (lf 99740291233316286277107722) (lf 7896125290236420390952) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2105561) (lf 1157562552718147598) (lf 2105561) (lf 2105561))) (node (node (lf 792721505079378060) (lf 3391821) (lf 7453286337776762372134) (lf 792721505079378060)) (node (lf 16577405111) (lf 6198817661073102192664) (lf 16577405111) (lf 16577405111)) (node (lf 7583965261) (lf 8855337970971087274030) (lf 7583965261) (lf 7583965261)) (node (lf 131956832059566) (lf 1098969579348983846) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 10478164998020239958042) (lf 3449251) (lf 9002956974950468698186) (lf 10478164998020239958042)) (node (lf 12685107373) (lf 6715389547731715719196) (lf 12685107373) (lf 12685107373)) (node (lf 16577667287) (lf 9371846811632964010042) (lf 16577667287) (lf 16577667287)) (node (lf 9372063017957968232630) (lf 9076437672385918910476) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 2751782949) (lf 783713201077731358) (lf 2751782949) (lf 2751782949)) (node (lf 11953868503918762827842) (lf 8043681222930297585694) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9224362949183415074970) (lf 9372026971011221946454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783967) (lf 9224065669270903930894) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 42333143965709) (lf 3408175) (lf 7748542322750639390746) (lf 42333143965709)) (node (lf 11289668611578937106466) (lf 6862891436130552741904) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 12249052440094493458444) (lf 9150548923247225389096) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1876165) (lf 945840589646340122) (lf 1876165) (lf 1876165))) (node (node (lf 116558702772356) (lf 3424597) (lf 7748542329347709157414) (lf 116558702772356)) (node (lf 3825639465) (lf 7379472332187444281368) (lf 3825639465) (lf 3825639465)) (node (lf 12470404365078758056002) (lf 9150485879449511854132) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16309182643) (lf 1157560356110778418) (lf 16309182643) (lf 16309182643))) (node (node (lf 12819095707) (lf 3506559) (lf 12819095707) (lf 12819095707)) (node (lf 4228243487) (lf 7527109337371195686940) (lf 4228243487) (lf 4228243487)) (node (lf 5973385289) (lf 9298140900131284402234) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315055288) (lf 7748371178268217606156) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12483674284) (lf 1080956277062393896) (lf 12483674284) (lf 12483674284)) (node (lf 8412670170696942895236) (lf 7822194198753371848744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832853149) (lf 725164211797442572) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 9076545759876487626766) (lf 3227907) (lf 3227907)))) (node (node (node (lf 918828892453707908) (lf 3522871) (lf 9076545771971115532324) (lf 918828892453707908)) (node (lf 64325255864357) (lf 9297915697060171284496) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 7379517379178834346028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 197920146980904) (lf 882795697723179044) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 117659959279768) (lf 3162467) (lf 7748524321546269409330) (lf 117659959279768)) (node (lf 1531963) (lf 7896044216647034552344) (lf 1531963) (lf 1531963)) (node (lf 64327672045637) (lf 7527109351664846848054) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 909835987185123398) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1351717) (lf 810727101253836816) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 9150566931048665137180) (lf 516145) (lf 516145)) (node (lf 1794139) (lf 8855401035659521736776) (lf 1794139) (lf 1794139)) (node (lf 13946306040904549089338) (lf 9002812825677532119052) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1548461) (lf 1144009971319988270) (lf 1548461) (lf 1548461)) (node (lf 7896134315035445444742) (lf 7600869298665473605672) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6375989279) (lf 1157559254048997388) (lf 6375989279) (lf 6375989279)) (node (lf 3227913) (lf 7748524301755060109326) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 13221601413) (lf 3244315) (lf 9076536759274302636058) (lf 13221601413)) (node (lf 12819226767) (lf 1117004865827602499) (lf 12819226767) (lf 12819226767)) (node (lf 1663051) (lf 9371783751342576058408) (lf 1663051) (lf 1663051)) (node (lf 663585) (lf 909805195020738574) (lf 663585) (lf 663585))) (node (node (lf 927837190414786694) (lf 3211591) (lf 7748542328248197529636) (lf 927837190414786694)) (node (lf 1499191) (lf 7822338300747308433424) (lf 1499191) (lf 1499191)) (node (lf 122609439694991) (lf 8043708252224643252268) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114734823) (lf 1157522971909570598) (lf 17114734823) (lf 17114734823))) (node (node (lf 10404369013426501148682) (lf 3178869) (lf 9076897070334237114436) (lf 10404369013426501148682)) (node (lf 1548349) (lf 7822131141761518780444) (lf 1548349) (lf 1548349)) (node (lf 52232641470535) (lf 9298140897932261146678) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684415537855774774) (lf 1108019656671526945) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1324087979945549858) (lf 981868287690563608) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 9445588753034933305504) (lf 8043600158137004769310) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003676356819) (lf 9298113889528636407886) (lf 138003676356819) (lf 138003676356819)) (node (lf 16980599029) (lf 9224317869750525509644) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 145140367032336) (lf 3211559) (lf 9224173762259030786074) (lf 145140367032336)) (node (lf 11879702701) (lf 1144046259834699888) (lf 11879702701) (lf 11879702701)) (node (lf 113263389532354) (lf 7822347321140702724136) (lf 113263389532354) (lf 113263389532354)) (node (lf 9445732885817342951584) (lf 1157515274522755098) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 936845490254913676) (lf 3359055) (lf 9224173768856100552742) (lf 936845490254913676)) (node (lf 12282388647) (lf 6346436649659320827928) (lf 12282388647) (lf 12282388647)) (node (lf 14027448525) (lf 9150666020136072118318) (lf 14027448525) (lf 14027448525)) (node (lf 1657395039200477232) (lf 1125991177113255974) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14832345243) (lf 3244411) (lf 9224471026222716846154) (lf 14832345243)) (node (lf 12685058205) (lf 9297933718055750565916) (lf 12685058205) (lf 12685058205)) (node (lf 14430134471) (lf 9371864826031473524794) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 7231817308207136849932) (lf 2039929) (lf 2039929))) (node (node (lf 335911) (lf 900806791725080606) (lf 335911) (lf 335911)) (node (lf 1459212463857246274) (lf 8043699237328807100446) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 6241869901) (lf 9372026973210245202010) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 7305649321597894688782) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9887797121270329483274) (lf 3162419) (lf 9002956948562189631514) (lf 9887797121270329483274)) (node (lf 102816619602099) (lf 6198817656675055681552) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912724082829) (lf 9298140890235679752232) (lf 114912724082829) (lf 114912724082829)) (node (lf 15369543845) (lf 1107974029354909722) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671562887) (lf 3539287) (lf 9002956955159259398182) (lf 10671562887)) (node (lf 8120639513) (lf 6715425574329711493144) (lf 8120639513) (lf 8120639513)) (node (lf 120410953392339) (lf 7822347327737772490804) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 891820489163980868) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1318945) (lf 112163272884259) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 8855274910680699322396) (lf 12819325103) (lf 12819325103)) (node (lf 5973286937) (lf 9298276008120105762874) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979483) (lf 6567788564747913576460) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1417261) (lf 927836086473351212) (lf 1417261) (lf 1417261)) (node (lf 12027664488512367419458) (lf 7379481348182792060968) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16980353229) (lf 801729253753634828) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 7453286324582622838798) (lf 3293443) (lf 3293443)))) (node (node (node (lf 43431850270731) (lf 3522875) (lf 7453286336677250744356) (lf 43431850270731)) (node (lf 11363716799950966136868) (lf 8043564121643404345360) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 43435743043599) (lf 9150404810258172526636) (lf 43435743043599) (lf 43435743043599)) (node (lf 199019792785482) (lf 891802894830452772) (lf 199019792785482) (lf 199019792785482))) (node (node (lf 1261056277933719577) (lf 3309923) (lf 9224281861844227407922) (lf 1261056277933719577)) (node (lf 34638576115739) (lf 7600959361861928157208) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311307530437) (lf 9150422830154240180278) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461493) (lf 1157559257941311558) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1315075283132653602) (lf 900799095143424016) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 96718788214909369626001440) (lf 6420223629252828135454) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626206978075) (lf 8855419050058031251528) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067229371) (lf 7453367388276404027404) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 12684992677) (lf 981884780365135907) (lf 12684992677) (lf 12684992677)) (node (lf 1646665) (lf 9150395800859894513704) (lf 1646665) (lf 1646665)) (node (lf 17114587355) (lf 1157560353560641548) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 7748542316153569624078) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1171591) (lf 3440925) (lf 7305658335394219212826) (lf 1171591)) (node (lf 11745419407) (lf 981897974504865827) (lf 11745419407) (lf 11745419407)) (node (lf 58829979623499) (lf 7896107275837910876200) (lf 58829979623499) (lf 58829979623499)) (node (lf 1827025) (lf 945844441963970574) (lf 1827025) (lf 1827025))) (node (node (lf 1140973581) (lf 3342663) (lf 9002956954059747770404) (lf 1140973581)) (node (lf 65424633258023) (lf 9372026932528314974224) (lf 65424633258023) (lf 65424633258023)) (node (lf 13893165199) (lf 9371927868729675431980) (lf 13893165199) (lf 13893165199)) (node (lf 17114734767) (lf 1157533967026012198) (lf 17114734767) (lf 17114734767))) (node (node (lf 120409073901723) (lf 3162487) (lf 9002920943954426413126) (lf 120409073901723)) (node (lf 8389107771) (lf 9297870667660967264284) (lf 8389107771) (lf 8389107771)) (node (lf 12617996333166656897094) (lf 9298276005921082507318) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204444672215) (lf 5682236762817187397644) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100617059360903) (lf 837755297094647836) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 7896044219945569435678) (lf 614467) (lf 614467)) (node (lf 138003407855819) (lf 9372026966613175435342) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 6125012664882062114830) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 5033271307) (lf 3326247) (lf 9002893898167406329882) (lf 5033271307)) (node (lf 11879686313) (lf 6862873421732043227152) (lf 11879686313) (lf 11879686313)) (node (lf 44535388921925) (lf 9298086847040151207976) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892581) (lf 801729254693158938) (lf 1892581) (lf 1892581))) (node (node (lf 12147957893) (lf 3539279) (lf 9002893904764476096550) (lf 12147957893)) (node (lf 16577454263) (lf 7379454317788934766616) (lf 16577454263) (lf 16577454263)) (node (lf 14027432137) (lf 7379535397975390371892) (lf 14027432137) (lf 14027432137)) (node (lf 16846332147) (lf 891810593559330866) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 3416479) (lf 9224480037820018114642) (lf 1302559)) (node (lf 16980091037) (lf 6862999529118679597084) (lf 16980091037) (lf 16980091037)) (node (lf 16577716439) (lf 8043735281518988918842) (lf 16577716439) (lf 16577716439)) (node (lf 8121147449) (lf 9002704739286475030540) (lf 8121147449) (lf 8121147449))) (node (node (lf 828759099802173604) (lf 963857187447791646) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125908377215173) (lf 8855419026968287068190) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369941) (lf 9298276037806919712880) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 9076536752677232869390) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112709673787525) (lf 3309875) (lf 9224470999834437779482) (lf 112709673787525)) (node (lf 1089973376620331187) (lf 7600770206279531741200) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14832738507) (lf 9372026945722454507560) (lf 14832738507) (lf 14832738507)) (node (lf 16577781959) (lf 747687700647411745) (lf 16577781959) (lf 16577781959))) (node (node (lf 14429659271) (lf 3318163) (lf 9224471006431507546150) (lf 14429659271)) (node (lf 16711622839) (lf 7822230218754297856024) (lf 16711622839) (lf 16711622839)) (node (lf 1089988771796639938) (lf 9371900851529957670964) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1675407239156768820) (lf 945863682545041476) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 270353) (lf 702640711203520528) (lf 270353) (lf 270353)) (node (lf 12819292319) (lf 7527172387765978988572) (lf 12819292319) (lf 12819292319)) (node (lf 16711885015) (lf 9371864833728054919240) (lf 16711885015) (lf 16711885015)) (node (lf 68727731871803) (lf 7748380185467472363532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 11068316686594672459788) (lf 918829986596020270) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 118211393167559) (lf 7895990182247599030312) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087639) (lf 891801246301208588) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 9224173755661961019406) (lf 3416479) (lf 3416479)))) (node (node (node (lf 43433863667727) (lf 3440961) (lf 9224173767756588924964) (lf 43433863667727)) (node (lf 103915996995749) (lf 6863008529720864587792) (lf 103915996995749) (lf 103915996995749)) (node (lf 100948774286038799349235726) (lf 8043618180232095678508) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980517069) (lf 909817293339967524) (lf 16980517069) (lf 16980517069))) (node (node (lf 1269787) (lf 3260777) (lf 7453376426261984362564) (lf 1269787)) (node (lf 11585104751533025091610) (lf 9371846792941266337816) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832804051) (lf 7896107283534492270646) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040563618382004) (lf 1157562556476244038) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125906229469349) (lf 927820693310300176) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564833) (lf 9150341752166807830558) (lf 1564833) (lf 1564833)) (node (lf 67626072694859) (lf 9298239987019668127816) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052860663513306) (lf 9224254819355742208012) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 11142112670088899641358) (lf 963872580610506787) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436416071) (lf 7527091329569755938856) (lf 5436416071) (lf 5436416071)) (node (lf 14967038111) (lf 738668406630522894) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 9002956941965119864846) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 141841429446666) (lf 3490065) (lf 6125057707475405668378) (lf 141841429446666)) (node (lf 1360121175480778766) (lf 1080973869248479299) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 119310502125765) (lf 9371765736944066543656) (lf 119310502125765) (lf 119310502125765)) (node (lf 778329) (lf 1157516373229092878) (lf 778329) (lf 778329))) (node (node (lf 96216999387271) (lf 3178821) (lf 9076680879959936892964) (lf 96216999387271)) (node (lf 16443154611) (lf 8043618164838932889616) (lf 16443154611) (lf 16443154611)) (node (lf 114912858300559) (lf 7896107278036934131756) (lf 114912858300559) (lf 114912858300559)) (node (lf 15369609389) (lf 1157540563961659428) (lf 15369609389) (lf 15369609389))) (node (node (lf 50031738724379) (lf 3285391) (lf 7748542345840383574084) (lf 50031738724379)) (node (lf 12819325083) (lf 6346391615862070296604) (lf 12819325083) (lf 12819325083)) (node (lf 16443449557) (lf 8043699250522946633782) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511255) (lf 1157560357721391178) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1026915284316102788) (lf 981863889644052496) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105533) (lf 7379481342685233922078) (lf 2105533) (lf 2105533)) (node (lf 104576584825608357357961242) (lf 8043735291414593568844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 9224263826554996965388) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 9224119719063502241818) (lf 13356032135)) (node (lf 7583703087) (lf 1144031961552699427) (lf 7583703087) (lf 7583703087)) (node (lf 58829979607051) (lf 9371846801737359360040) (lf 58829979607051) (lf 58829979607051)) (node (lf 2105565) (lf 1107963582316724238) (lf 2105565) (lf 2105565))) (node (node (lf 3288473613) (lf 3293515) (lf 9224480012531250675748) (lf 3288473613)) (node (lf 12416639155) (lf 6862891440528599253016) (lf 12416639155) (lf 12416639155)) (node (lf 5436465225) (lf 7527172397661583638574) (lf 5436465225) (lf 5436465225)) (node (lf 17114456239) (lf 945847192018108454) (lf 17114456239) (lf 17114456239))) (node (node (lf 119859250970779) (lf 3342711) (lf 9224317901636362715206) (lf 119859250970779)) (node (lf 8389107757) (lf 7600815248872875294748) (lf 8389107757) (lf 8389107757)) (node (lf 14564384979) (lf 8855337977568157040698) (lf 14564384979) (lf 14564384979)) (node (lf 135805189939383) (lf 7453124193896525578252) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1035927981531652230) (lf 981870486714081308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728707) (lf 9371783745845017919518) (lf 1728707) (lf 1728707)) (node (lf 8191345281055680184474) (lf 9298140915524447191126) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889002893308837950) (lf 7748326143371455447054) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 42332338626571) (lf 3506477) (lf 9002902905366661087258) (lf 42332338626571)) (node (lf 16174686353) (lf 5829873768000938803216) (lf 16174686353) (lf 16174686353)) (node (lf 51132458639373) (lf 9371900844932887904296) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990851) (lf 1157533966220705818) (lf 1990851) (lf 1990851))) (node (node (lf 14295670941) (lf 3293523) (lf 9002902911963730853926) (lf 14295670941)) (node (lf 3825655849) (lf 8043537104443686584344) (lf 3825655849) (lf 3825655849)) (node (lf 16174948497) (lf 7600959377255090946100) (lf 16174948497) (lf 16174948497)) (node (lf 16577880243) (lf 1157540564901183538) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572614550798350) (lf 3383707) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 8043600157037493141532) (lf 4228309039) (lf 4228309039)) (node (lf 5973401673) (lf 9371909862027747311674) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315284696) (lf 7231862344203410636812) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 101166882300068) (lf 900812289283219496) (lf 101166882300068) (lf 101166882300068)) (node (lf 8412670172896167502018) (lf 7379472340983537303592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832853205) (lf 88521021857818) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 7453232281387094294542) (lf 3187075) (lf 3187075)))) (node (node (node (lf 918820095555379332) (lf 3359031) (lf 7453232293481722200100) (lf 918820095555379332)) (node (lf 33538661834789) (lf 7600815242275805528080) (lf 33538661834789) (lf 33538661834789)) (node (lf 121509793800333) (lf 7527082324569524437036) (lf 121509793800333) (lf 121509793800333)) (node (lf 7583899689) (lf 801730904430362660) (lf 7583899689) (lf 7583899689))) (node (node (lf 14429905031) (lf 3490145) (lf 9002893911361545863218) (lf 14429905031)) (node (lf 16711622825) (lf 8043600154838469885976) (lf 16711622825) (lf 16711622825)) (node (lf 64327403610195) (lf 9150666023434607001652) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664576213) (lf 1157560357318737988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 774698303698001936) (lf 303139) (lf 303139)) (node (lf 9371806279240076607646) (lf 8043708243428550230044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711885001) (lf 9150539933640156676168) (lf 16711885001) (lf 16711885001)) (node (lf 13946306041455445885018) (lf 7305712370893166362636) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 11611185293) (lf 981880382318731310) (lf 11611185293) (lf 11611185293)) (node (lf 118211393151111) (lf 9371729708147047514152) (lf 118211393151111) (lf 118211393151111)) (node (lf 8523604055) (lf 1157540562351046668) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 9076680867865308987406) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13020217476) (lf 3473689) (lf 7453223280784909303834) (lf 13020217476)) (node (lf 12819226791) (lf 954875284275494988) (lf 12819226791) (lf 12819226791)) (node (lf 118760746303684) (lf 8855274917277769089064) (lf 118760746303684) (lf 118760746303684)) (node (lf 761889) (lf 1157532865903755278) (lf 761889) (lf 761889))) (node (node (lf 113811198697607) (lf 3293509) (lf 9002902910864219226148) (lf 113811198697607)) (node (lf 16443220149) (lf 7896107262643771342864) (lf 16443220149) (lf 16443220149)) (node (lf 13893198023) (lf 8043699245025388494892) (lf 13893198023) (lf 13893198023)) (node (lf 131956697825452) (lf 1125990077601628196) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 50031738707979) (lf 3482023) (lf 9002956971651933814852) (lf 50031738707979)) (node (lf 138001260109979) (lf 7379409283991684235292) (lf 138001260109979) (lf 138001260109979)) (node (lf 1761367) (lf 9298122883533751631926) (lf 1761367) (lf 1761367)) (node (lf 1684415537923154006) (lf 1108000967859552338) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 30239724216359) (lf 1116971880478695440) (lf 30239724216359) (lf 30239724216359)) (node (lf 1450145) (lf 7379517371482252951582) (lf 1450145) (lf 1450145)) (node (lf 138003542139083) (lf 9372062994310682837068) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 9224281840953506480140) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4899282969) (lf 3309861) (lf 7748434236359582302234) (lf 4899282969)) (node (lf 3288670225) (lf 1135026961187029027) (lf 3288670225) (lf 3288670225)) (node (lf 99740291233317385788735498) (lf 8043699242826365239336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1777825) (lf 738675003700289562) (lf 1777825) (lf 1777825))) (node (node (lf 936836693155233932) (lf 3457357) (lf 7748434242956652068902) (lf 936836693155233932)) (node (lf 105015642841255) (lf 6862900447727854010392) (lf 105015642841255) (lf 105015642841255)) (node (lf 5436448785) (lf 9150485876150976970798) (lf 5436448785) (lf 5436448785)) (node (lf 139654084542638) (lf 1157559255793827878) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 10478164998020239958028) (lf 3506553) (lf 9076743951245441122378) (lf 10478164998020239958028)) (node (lf 12685107357) (lf 6862963500321660567580) (lf 12685107357) (lf 12685107357)) (node (lf 122609976631495) (lf 7822338323837052616762) (lf 122609976631495) (lf 122609976631495)) (node (lf 9150697582724241866934) (lf 9224011624975863758860) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3288670247) (lf 878301993499017246) (lf 3288670247) (lf 3288670247)) (node (lf 11953868503918762827842) (lf 9150485867354883948574) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9224371956382669815962) (lf 9298276023513268551766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783935) (lf 6125057700878335901710) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 42334217707533) (lf 3440943) (lf 9002920919765170602010) (lf 42334217707533)) (node (lf 1378131176279400482) (lf 7379400270195359711248) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 12249052440094493409292) (lf 9371909852132142661672) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1876133) (lf 945844442769276954) (lf 1876133) (lf 1876133))) (node (node (lf 116560313417880) (lf 3359063) (lf 9002920926362240368678) (lf 116560313417880)) (node (lf 3825639449) (lf 7822194189957278826520) (lf 3825639449) (lf 3825639449)) (node (lf 1522263958689046594) (lf 9371846808334429126708) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9224480056519836713138) (lf 1125997774183022642) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12819095695) (lf 3539327) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 7600896313666168111132) (lf 8523341871) (lf 8523341871)) (node (lf 8120901717) (lf 9371927876426256826426) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410180837560) (lf 9002749775282748817420) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1425580) (lf 1116985074618007587) (lf 1425580) (lf 1425580)) (node (lf 8412670172895966150788) (lf 7895981175048344272936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832804045) (lf 738678858970333196) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 9224119712466432475150) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171471) (lf 3359035) (lf 9224119724561060380708) (lf 1171471)) (node (lf 11363464596172608782372) (lf 9371702673355143708688) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1695823) (lf 7527091331768779194412) (lf 1695823) (lf 1695823)) (node (lf 197919609782312) (lf 1157532867380150308) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 117659959230598) (lf 3195235) (lf 9076689894855773044786) (lf 117659959230598)) (node (lf 33539064487963) (lf 8043618169236979400728) (lf 33539064487963) (lf 33539064487963)) (node (lf 102762974726248130400632900) (lf 7822257256844736544822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205941) (lf 1157536168196784198) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29140078370853) (lf 819734301515366416) (lf 29140078370853) (lf 29140078370853)) (node (lf 499769) (lf 9298140883638609985564) (lf 499769) (lf 499769)) (node (lf 51133398278219) (lf 9150548940839411433544) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204713140467) (lf 9076599801972504543244) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1417357) (lf 900818886352986164) (lf 1417357) (lf 1417357)) (node (lf 8486430125394151096454) (lf 7822230227550390878248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523603999) (lf 1107962482066202636) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 9002902898769591320590) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1351813) (lf 3277083) (lf 9224110711864247484442) (lf 1351813)) (node (lf 1564847) (lf 1144026463994478627) (lf 1564847) (lf 1564847)) (node (lf 50033081294923) (lf 7527172394363048755240) (lf 50033081294923) (lf 50033081294923)) (node (lf 106390194915959185433296928) (lf 909815644944941070) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 927837191354318991) (lf 3227975) (lf 9002920925262728740900) (lf 927837191354318991)) (node (lf 31339772796967) (lf 9150503874056812068880) (lf 31339772796967) (lf 31339772796967)) (node (lf 13893197967) (lf 8043735273822407524396) (lf 13893197967) (lf 13893197967)) (node (lf 16175128783) (lf 882796797234806822) (lf 16175128783) (lf 16175128783))) (node (node (lf 102815008792731) (lf 3195253) (lf 9224471022924181962820) (lf 102815008792731)) (node (lf 4094124085) (lf 8043492070646436053020) (lf 4094124085) (lf 4094124085)) (node (lf 65427317907539) (lf 9371927874227233570870) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775538391) (lf 1157560360539963508) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1324087980348203042) (lf 878288799225069596) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1597507) (lf 7379535385880762466334) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 9298140911126400680014) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067245789) (lf 9076897039547911536652) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 145140367032344) (lf 3227943) (lf 7305793443383040573466) (lf 145140367032344)) (node (lf 11879702697) (lf 1144050653250650179) (lf 11879702697) (lf 11879702697)) (node (lf 119860459299010) (lf 7896134297435675148328) (lf 119860459299010) (lf 119860459299010)) (node (lf 876611) (lf 747686059164614682) (lf 876611) (lf 876611))) (node (node (lf 10537345157) (lf 3408207) (lf 7305793449980110340134) (lf 10537345157)) (node (lf 135801968418983) (lf 6420223625954293252120) (lf 135801968418983) (lf 135801968418983)) (node (lf 14027448521) (lf 6863008549512073887796) (lf 14027448521) (lf 14027448521)) (node (lf 1974481) (lf 1157562554328760358) (lf 1974481) (lf 1974481))) (node (node (lf 12684861581) (lf 3277179) (lf 9224480033421971603530) (lf 12684861581)) (node (lf 16980091061) (lf 6862972507520915324956) (lf 16980091061) (lf 16980091061)) (node (lf 16577650899) (lf 8043708259921224646714) (lf 16577650899) (lf 16577650899)) (node (lf 8121147509) (lf 7305604284502109274124) (lf 8121147509) (lf 8121147509))) (node (node (lf 335909) (lf 927828389891694622) (lf 335909) (lf 335909)) (node (lf 117111747322053) (lf 8043708244528061857822) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369947) (lf 9298276025712291807322) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 7453223274187839537166) (lf 1056893) (lf 1056893)))) (node (node (node (lf 81000834017453136398098442) (lf 3195187) (lf 9076743924857162055706) (lf 81000834017453136398098442)) (node (lf 133603213615283) (lf 6715326490739862650896) (lf 133603213615283) (lf 133603213615283)) (node (lf 121509793849541) (lf 9371927866530652176424) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023655) (lf 1157560354500165658) (lf 2023655) (lf 2023655))) (node (node (lf 12282224793) (lf 3391835) (lf 9076743931454231822374) (lf 12282224793)) (node (lf 12416639157) (lf 6862999526919656341528) (lf 12416639157) (lf 12416639157)) (node (lf 133605361361107) (lf 9150512901047276126260) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528305913909) (lf 891820487016497220) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 270367) (lf 119859854393379) (lf 270367) (lf 270367)) (node (lf 12819325087) (lf 9150422815860589019164) (lf 12819325087) (lf 12819325087)) (node (lf 8120901657) (lf 9372062984415078187066) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979451) (lf 7231871351402665394188) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 26941055082509) (lf 981879282806915107) (lf 26941055082509) (lf 26941055082509)) (node (lf 1468216364308684866) (lf 7527055300772736909352) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14832738461) (lf 882782497342234636) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 7748434229762512535566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 25840603766799) (lf 3350935) (lf 7748434241857140441124) (lf 25840603766799)) (node (lf 101716973740197) (lf 7379508356586416799760) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232104534031) (lf 9371765739143089799212) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980517093) (lf 1157533966891794468) (lf 16980517093) (lf 16980517093))) (node (node (lf 1515673) (lf 3342691) (lf 9076743938051301589042) (lf 1515673)) (node (lf 67624193450011) (lf 7822320290746845429784) (lf 67624193450011) (lf 67624193450011)) (node (lf 134704738771155) (lf 9297996782744185028662) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 1107994370789785670) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1315079681179164706) (lf 900799095143686160) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1564861) (lf 6862945487022662680606) (lf 1564861) (lf 1564861)) (node (lf 52232909905995) (lf 9150566955237920948296) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067032763) (lf 7748515293456293724172) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11611185293) (lf 981891933365026870) (lf 11611185293) (lf 11611185293)) (node (lf 4899528773) (lf 9371756729744811786280) (lf 4899528773) (lf 4899528773)) (node (lf 14967070879) (lf 1157562552583929868) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 9002920913168100835342) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 11208351879) (lf 3473693) (lf 7453232287984164061210) (lf 11208351879)) (node (lf 1450033) (lf 1117005965339246659) (lf 1450033) (lf 1450033)) (node (lf 50032947060747) (lf 8043681228427855724584) (lf 50032947060747) (lf 50032947060747)) (node (lf 2105567) (lf 1157540562485264398) (lf 2105567) (lf 2105567))) (node (node (lf 26939175854093) (lf 3162443) (lf 9076743930354720194596) (lf 26939175854093)) (node (lf 65425170161703) (lf 9372062961325334003728) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966972559) (lf 9372026947921477763116) (lf 14966972559) (lf 14966972559)) (node (lf 16174932143) (lf 909818389160312865) (lf 16174932143) (lf 16174932143))) (node (node (lf 102265185861787) (lf 3211639) (lf 9076707920249398837318) (lf 102265185861787)) (node (lf 4094074925) (lf 9371657643955939688476) (lf 4094074925) (lf 4094074925)) (node (lf 12618104422856315822162) (lf 9372062982216054931510) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204444672183) (lf 6051171644292049518604) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 819750800968704134) (lf 878304192388087836) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 680003) (lf 8043618172535514284062) (lf 680003) (lf 680003)) (node (lf 120410684874907) (lf 9298276019115222040654) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 6567734522651896659982) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1812062219) (lf 3375405) (lf 9076680874462378754074) (lf 1812062219)) (node (lf 11879686289) (lf 7379382255796850196496) (lf 11879686289) (lf 11879686289)) (node (lf 44535388921869) (lf 9371873823335123632168) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990885) (lf 801725404724740122) (lf 1990885) (lf 1990885))) (node (node (lf 14295441541) (lf 3162451) (lf 9076680881059448520742) (lf 14295441541)) (node (lf 16577388711) (lf 7527028270378879615000) (lf 16577388711) (lf 16577388711)) (node (lf 16174948557) (lf 7896044232040197341236) (lf 16174948557) (lf 16174948557)) (node (lf 16443662547) (lf 1157533967831318578) (lf 16443662547) (lf 16443662547))) (node (node (lf 34636696870927) (lf 3473789) (lf 9224480056511715786868) (lf 34636696870927)) (node (lf 4228341815) (lf 8043591149838238384156) (lf 4228341815) (lf 4228341815)) (node (lf 16577650887) (lf 9371900854828492554298) (lf 16577650887) (lf 16577650887)) (node (lf 8121131097) (lf 9076491715581447454732) (lf 8121131097) (lf 8121131097))) (node (node (lf 828759099802173604) (lf 981871586225446942) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 125907571875973) (lf 9150566932148176764958) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241820701) (lf 9372063014101892137072) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 9224110705267177717774) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112710479126669) (lf 3326259) (lf 9224480007033692536858) (lf 112710479126669)) (node (lf 133053122248883) (lf 7895918111459421437968) (lf 133053122248883) (lf 133053122248883)) (node (lf 121509793849485) (lf 9298275998224501112872) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781927) (lf 747687708901818404) (lf 16577781927) (lf 16577781927))) (node (node (lf 14429905049) (lf 3375457) (lf 9224480013630762303526) (lf 14429905049)) (node (lf 12416622761) (lf 7896017195049270280216) (lf 12416622761) (lf 12416622761)) (node (lf 1089990970819895490) (lf 8043744285419708792884) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1675405039931916340) (lf 1157540566109143108) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1319071) (lf 711647908310794256) (lf 1319071) (lf 1319071)) (node (lf 17114325175) (lf 8043681221830785957916) (lf 17114325175) (lf 17114325175)) (node (lf 14564384921) (lf 8855365006862502707272) (lf 14564384921) (lf 14564384921)) (node (lf 69827243630683) (lf 9002758782482003574796) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 11879686309) (lf 927837185984806947) (lf 11879686309) (lf 11879686309)) (node (lf 113812943986823) (lf 8043564134837543878696) (lf 113812943986823) (lf 113812943986823)) (node (lf 6376087631) (lf 909815644810723340) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 7305793436785970806798) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9961448981879765196810) (lf 3473729) (lf 7305793448880598712356) (lf 9961448981879765196810)) (node (lf 12685058227) (lf 7379517363785671557136) (lf 12685058227) (lf 12685058227)) (node (lf 12322848423588720623630) (lf 9371783753541599313964) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16980517037) (lf 1157536165915082788) (lf 16980517037) (lf 16980517037))) (node (node (lf 17044376608779) (lf 3309929) (lf 7748524331441874059332) (lf 17044376608779)) (node (lf 12685107379) (lf 7822338305145354944536) (lf 12685107379) (lf 12685107379)) (node (lf 134704470319301) (lf 8043681236124437119030) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150688575524852891828) (lf 945866977925742625) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125905424130181) (lf 927820693310562320) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105535) (lf 6715389548831227346974) (lf 2105535) (lf 2105535)) (node (lf 50033349713947) (lf 9372026963314640552008) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052860663513274) (lf 7453376395475658784780) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1360121175547961382) (lf 981886979388424227) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 598087) (lf 7822239234749645635624) (lf 598087) (lf 598087)) (node (lf 17114587343) (lf 738678859104550926) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 9076743918260092289038) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1106053) (lf 3375385) (lf 6567779565245240213530) (lf 1106053)) (node (lf 11879702695) (lf 1117002666804314147) (lf 11879702695) (lf 11879702695)) (node (lf 972891882211819716) (lf 7379535391378320605224) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 778321) (lf 801729253887852558) (lf 778321) (lf 778321))) (node (node (lf 113809185431687) (lf 3195205) (lf 9224254832549881741348) (lf 113809185431687)) (node (lf 12416622757) (lf 7527172381168909221904) (lf 12416622757) (lf 12416622757)) (node (lf 14027448519) (lf 8043681230626878980140) (lf 14027448519) (lf 14027448519)) (node (lf 16980222125) (lf 1157559255659610148) (lf 16980222125) (lf 16980222125))) (node (node (lf 32437673615371) (lf 3375473) (lf 9002920942854914785348) (lf 32437673615371)) (node (lf 16845889723) (lf 6420178592157042720796) (lf 16845889723) (lf 16845889723)) (node (lf 14832804037) (lf 9371864823832450269238) (lf 14832804037) (lf 14832804037)) (node (lf 69827109511223) (lf 1157562556744679498) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1026919682362613892) (lf 981863889644314640) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1515697) (lf 8043564129339985739806) (lf 1515697) (lf 1515697)) (node (lf 104576584825608357357895706) (lf 9150539935839179931724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084829) (lf 7748542315054057996300) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 2751668241) (lf 3178789) (lf 7231925402294775332890) (lf 2751668241)) (node (lf 3288703017) (lf 1080983764853276707) (lf 3288703017) (lf 3288703017)) (node (lf 99739700883462732043010058) (lf 7600977385056530694184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1810593) (lf 1157560353694859278) (lf 1810593) (lf 1810593))) (node (node (lf 5436219409) (lf 3342667) (lf 7231925408891845099558) (lf 5436219409)) (node (lf 135802102669491) (lf 7379400274593406222360) (lf 135802102669491) (lf 135802102669491)) (node (lf 5436465169) (lf 7600959373956556062766) (lf 5436465169) (lf 5436465169)) (node (lf 139654084739278) (lf 945847189870624806) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1286173) (lf 3408249) (lf 9224471024023693590598) (lf 1286173)) (node (lf 8389107741) (lf 8043537106642709839900) (lf 8389107741) (lf 8389107741)) (node (lf 135804250415303) (lf 9150485882748046737466) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372063017957968363734) (lf 7748272099076415275020) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1384489) (lf 981891931620196380) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 7600959365160463040542) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675162) (lf 9371927891819419615318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816759) (lf 9002704740385986658318) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 42334217674763) (lf 3522861) (lf 9076689881661633511450) (lf 42334217674763)) (node (lf 1466419) (lf 6198808649475800924176) (lf 1466419) (lf 1466419)) (node (lf 12249052440094493458500) (lf 8043744278822639026216) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 133056343867586) (lf 909811792090505242) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 14295670917) (lf 3342675) (lf 9076689888258703278118) (lf 14295670917)) (node (lf 3825655833) (lf 9371702677753190219800) (lf 3825655833) (lf 3825655833)) (node (lf 1728595) (lf 7822320306140008218676) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1107983372787269665) (lf 16846315731) (lf 16846315731))) (node (node (lf 10551960982613844549646) (lf 3408255) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228309023) (lf 9150404801462079504412) (lf 4228309023) (lf 4228309023)) (node (lf 8120901719) (lf 8855419042361449857082) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315284664) (lf 7305649320498383061004) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550791341) (lf 900827139132686376) (lf 12550791341) (lf 12550791341)) (node (lf 7822338331541218279556) (lf 7527046293573482151976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853197) (lf 141303753916449) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 7748380186566983991310) (lf 3195139) (lf 3195139)))) (node (node (node (lf 918828891648401540) (lf 3424567) (lf 7748380198661611896868) (lf 918828891648401540)) (node (lf 64325524299827) (lf 8043537100045640073232) (lf 64325524299827) (lf 64325524299827)) (node (lf 13758931085) (lf 9371756731943835041836) (lf 13758931085) (lf 13758931085)) (node (lf 8120770601) (lf 801730902282879012) (lf 8120770601) (lf 8120770601))) (node (node (lf 100066162573446) (lf 3514795) (lf 9224254840246463135794) (lf 100066162573446)) (node (lf 16711622809) (lf 9371765728147973521432) (lf 16711622809) (lf 16711622809)) (node (lf 64327672045651) (lf 9372026952319524274228) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 1126007669787672644) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 319523) (lf 783705503086960656) (lf 319523) (lf 319523)) (node (lf 516157) (lf 8043735265026314502172) (lf 516157) (lf 516157)) (node (lf 14564270233) (lf 9371900862525073948744) (lf 14564270233) (lf 14564270233)) (node (lf 13946306041455445884986) (lf 7453286323483111211020) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1417381) (lf 1080959575597277230) (lf 1417381) (lf 1417381)) (node (lf 127007486173319) (lf 7379508369780556333096) (lf 127007486173319) (lf 127007486173319)) (node (lf 6376054815) (lf 1098955282677243916) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 9224254820455253835790) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1155205) (lf 3490073) (lf 7748371185964799000602) (lf 1155205)) (node (lf 11745419407) (lf 981896874993221667) (lf 11745419407) (lf 11745419407)) (node (lf 118761216090310) (lf 9150422822457658785832) (lf 118761216090310) (lf 118761216090310)) (node (lf 1056857) (lf 891801246435426318) (lf 1056857) (lf 1056857))) (node (node (lf 783713206245908614) (lf 3342661) (lf 9076689887159191650340) (lf 783713206245908614)) (node (lf 16443154597) (lf 9150485859658302554128) (lf 16443154597) (lf 16443154597)) (node (lf 113813078204559) (lf 9150503889449974857772) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554572898476) (lf 1157562554194542628) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 10404368998033204142090) (lf 3506545) (lf 9076743947946906239044) (lf 10404368998033204142090)) (node (lf 16845856923) (lf 7526983236581629083676) (lf 16845856923) (lf 16845856923)) (node (lf 48934106587207) (lf 9371909859828724056118) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684415537923153974) (lf 1157560358258262098) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10846928735012546469922) (lf 756688304778575896) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105521) (lf 7527091324072197799966) (lf 2105521) (lf 2105521)) (node (lf 121510733373595) (lf 9372081008709192351820) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227422780) (lf 9002956940865608237068) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 145138219417616) (lf 3326245) (lf 9002812833374113513498) (lf 145138219417616)) (node (lf 7583703081) (lf 1144034160575987747) (lf 7583703081) (lf 7583703081)) (node (lf 120410416455883) (lf 9150503887250951602216) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105553) (lf 738678859909857306) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252850316) (lf 3490125) (lf 9002812839971183280166) (lf 7674638256168252850316)) (node (lf 12819292339) (lf 7379409281792660979736) (lf 12819292339) (lf 12819292339)) (node (lf 5436416017) (lf 8043708253324154880046) (lf 5436416017) (lf 5436416017)) (node (lf 139653413453998) (lf 1107976778603741222) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 10537361549) (lf 3187075) (lf 9224317903835385970762) (lf 10537361549)) (node (lf 16980091067) (lf 7379472334386467536924) (lf 16980091067) (lf 16980091067)) (node (lf 14967038163) (lf 7896125300132025040954) (lf 14967038163) (lf 14967038163)) (node (lf 9372063017957162926262) (lf 6051225687487578062860) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3288670247) (lf 837756396606275614) (lf 3288670247) (lf 3288670247)) (node (lf 1459208065542299714) (lf 7600977379558972555294) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1810525) (lf 9150666044325327929434) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 6567779558648170446862) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 42334217805837) (lf 3457327) (lf 9076707896060143026202) (lf 42334217805837)) (node (lf 1378133375302656034) (lf 7600761199080276983824) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 114912724082885) (lf 8855419032465845207080) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547845) (lf 1157540563290570778) (lf 16443547845) (lf 16443547845))) (node (node (lf 116560313385092) (lf 3424599) (lf 9076707902657212792870) (lf 116560313385092)) (node (lf 8120639541) (lf 7895981166252251250712) (lf 8120639541) (lf 8120639541)) (node (lf 1522266157712302146) (lf 7896125296833490157620) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2007157) (lf 1157562555134066738) (lf 2007157) (lf 2007157))) (node (node (lf 14966579343) (lf 107212047671312) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 7822257242551085383708) (lf 8523341855) (lf 8523341855)) (node (lf 5973385241) (lf 9150666026733141884986) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 9076536751577721241612) (lf 2056315) (lf 2056315))) (node (node (lf 1523884) (lf 1116985074618228776) (lf 1523884) (lf 1523884)) (node (lf 1630279) (lf 9150359772062875484200) (lf 1630279) (lf 1630279)) (node (lf 16980353237) (lf 1157515273583230988) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 7231925395697705566222) (lf 3260675) (lf 3260675)))) (node (node (node (lf 17043571204107) (lf 3391803) (lf 7231925407792333471780) (lf 17043571204107)) (node (lf 11363716799950966136882) (lf 7379472327789397770256) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 44535523139599) (lf 7822239236948668891180) (lf 44535523139599) (lf 44535523139599)) (node (lf 197920146653224) (lf 891802890870751265) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 117659959279750) (lf 3228003) (lf 9224263847445717893170) (lf 117659959279750)) (node (lf 67624059232307) (lf 9371783742546483036184) (lf 67624059232307) (lf 67624059232307)) (node (lf 12544200349672429731908) (lf 7896044233139708969014) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641074869) (lf 945864784204152902) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773132750418941878306) (lf 837748699420712976) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 466993) (lf 9371927859933582409756) (lf 466993) (lf 466993)) (node (lf 67626206978131) (lf 9298122893429356281928) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204713140411) (lf 9224173754562449391628) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 11879686309) (lf 963869282075574307) (lf 11879686309) (lf 11879686309)) (node (lf 8486466154191170060422) (lf 7896017203845363302440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14967070935) (lf 1107974028415385612) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 9076689875064563744782) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1613957) (lf 3375389) (lf 6567788572444494970906) (lf 1613957)) (node (lf 1433743) (lf 1144026463994478659) (lf 1433743) (lf 1433743)) (node (lf 58829174317131) (lf 7600959370658021179432) (lf 58829174317131) (lf 58829174317131)) (node (lf 1827037) (lf 909805198712061966) (lf 1827037) (lf 1827037))) (node (node (lf 927837191354310790) (lf 3260743) (lf 9076707901557701165092) (lf 927837191354310790)) (node (lf 65424767508519) (lf 8043708236831480463376) (lf 65424767508519) (lf 65424767508519)) (node (lf 14966972615) (lf 9371900847131911159852) (lf 14966972615) (lf 14966972615)) (node (lf 16175128751) (lf 1157532867514368038) (lf 16175128751) (lf 16175128751))) (node (node (lf 120407194837147) (lf 3277173) (lf 9224480030123436720196) (lf 120407194837147)) (node (lf 4094124077) (lf 8855148809891132719132) (lf 4094124077) (lf 4094124077)) (node (lf 65426781003847) (lf 9150666024534118629430) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775538359) (lf 1157562559563251828) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100617059377319) (lf 774704900767768604) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 7527109338470707314718) (lf 565315) (lf 565315)) (node (lf 138003676356811) (lf 9371927887421373104206) (lf 138003676356811) (lf 138003676356811)) (node (lf 16980549853) (lf 9224479999337111142412) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1006739467) (lf 3260711) (lf 7453367395972985421850) (lf 1006739467)) (node (lf 11879702673) (lf 5756068777307456864272) (lf 11879702673) (lf 11879702673)) (node (lf 119860593516738) (lf 8855364989270316662824) (lf 119860593516738) (lf 119860593516738)) (node (lf 876579) (lf 1157516374034399258) (lf 876579) (lf 876579))) (node (node (lf 12147990681) (lf 3457359) (lf 7453367402570055188518) (lf 12147990681)) (node (lf 16577388723) (lf 6641584554839210524696) (lf 16577388723) (lf 16577388723)) (node (lf 16174948559) (lf 7379517383576880857140) (lf 16174948559) (lf 16174948559)) (node (lf 1974449) (lf 882803394304573490) (lf 1974449) (lf 1974449))) (node (node (lf 14832345229) (lf 3375485) (lf 9076897078030818508882) (lf 14832345229)) (node (lf 12684992669) (lf 7379481341585722294300) (lf 12684992669) (lf 12684992669)) (node (lf 135804653068487) (lf 8855364999165921312826) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393817) (lf 7453178237092054122508) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 97318121824421) (lf 927828389891956766) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907840344261) (lf 8043735266125826129950) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869853) (lf 9372063002007264231514) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 7748371179367729233934) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9887797121271134789642) (lf 3227955) (lf 9224317877447106904090) (lf 9887797121271134789642)) (node (lf 133603213631667) (lf 6862900443329807499280) (lf 133603213631667) (lf 133603213631667)) (node (lf 13758980293) (lf 9150666016837537234984) (lf 13758980293) (lf 13758980293)) (node (lf 1892551) (lf 1125988427864424474) (lf 1892551) (lf 1892551))) (node (node (lf 14429708441) (lf 3440987) (lf 9224317884044176670758) (lf 14429708441)) (node (lf 12416639145) (lf 7379508360984463310872) (lf 12416639145) (lf 12416639145)) (node (lf 133605361377491) (lf 9298086853637220974644) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 1157533969039278148) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 270365) (lf 684626310546522128) (lf 270365) (lf 270365)) (node (lf 17114325179) (lf 9297996768450533867548) (lf 17114325179) (lf 17114325179)) (node (lf 14564384981) (lf 9372080998813587701818) (lf 14564384981) (lf 14564384981)) (node (lf 68727732002907) (lf 7305658327697637818380) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1351112876781576228) (lf 819750794189783086) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1468220762355195970) (lf 7600842277067709333544) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16980353181) (lf 882794047046451212) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 9002812826777043746830) (lf 3326211) (lf 3326211)))) (node (node (node (lf 43432789811215) (lf 3375425) (lf 9002812838871671652388) (lf 43432789811215)) (node (lf 12416622771) (lf 8043591143241168617488) (lf 12416622771) (lf 12416622771)) (node (lf 52232104501263) (lf 7379535393577343860780) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175112397) (lf 909817289648668705) (lf 16175112397) (lf 16175112397))) (node (node (lf 1777817) (lf 3178857) (lf 9224317890641246437426) (lf 1777817)) (node (lf 67623924949019) (lf 7896107267041817853976) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368595) (lf 9371783759039157452854) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040563618513108) (lf 1157560357452955718) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1315079681447600162) (lf 918813493921341456) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1564857) (lf 7379454321087469649950) (lf 1564857) (lf 1564857)) (node (lf 67626341195859) (lf 9298140907827865796680) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578660539) (lf 9002893890470824935436) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1433647) (lf 1116992771199623222) (lf 1433647) (lf 1433647)) (node (lf 4899528773) (lf 6863008542915004121128) (lf 4899528773) (lf 4899528773)) (node (lf 14967038159) (lf 725164211931660302) (lf 14967038159) (lf 14967038159)) (node (lf 3293453) (lf 9076707889463073259534) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 13355835527) (lf 3490077) (lf 7748380193164053757978) (lf 13355835527)) (node (lf 3288719405) (lf 981902372551442467) (lf 3288719405) (lf 3288719405)) (node (lf 58829040082955) (lf 8855337967672552390696) (lf 58829040082955) (lf 58829040082955)) (node (lf 1826977) (lf 1098966829294845966) (lf 1826977) (lf 1826977))) (node (node (lf 44531361898509) (lf 3195211) (lf 9224317882944665042980) (lf 44531361898509)) (node (lf 11437260579666835947558) (lf 5829873772398985314328) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8191291231262545068174) (lf 7379508373079091216430) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114652879) (lf 909818394999078950) (lf 17114652879) (lf 17114652879))) (node (node (lf 119857371906203) (lf 3252619) (lf 9224281872839343685702) (lf 119857371906203)) (node (lf 4094074909) (lf 6862945485923151052828) (lf 4094074909) (lf 4094074909)) (node (lf 12618104422856315822150) (lf 9372080996614564446262) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775440055) (lf 6124958620587021942796) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1035927981531660455) (lf 918820090991108124) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1614019) (lf 8855274911780210950174) (lf 1614019) (lf 1614019)) (node (lf 138003407855771) (lf 9372062995410194464846) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889002893577470046) (lf 7231817309306648477710) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 5033287691) (lf 3391789) (lf 9224254827052323602458) (lf 5033287691)) (node (lf 16174686381) (lf 7600743184681767469072) (lf 16174686381) (lf 16174686381)) (node (lf 51132458688581) (lf 7896161319033439420456) (lf 51132458688581) (lf 51132458688581)) (node (lf 1876163) (lf 1157522971104264218) (lf 1876163) (lf 1876163))) (node (node (lf 14295670937) (lf 3195219) (lf 9224254833649393369126) (lf 14295670937)) (node (lf 9076653869361651925158) (lf 7600815246673852039192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027432081) (lf 8043618184630142189620) (lf 14027432081) (lf 14027432081)) (node (lf 16443662515) (lf 909824992068845618) (lf 16443662515) (lf 16443662515))) (node (node (lf 52228882915343) (lf 3506557) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 9150395794262824747036) (lf 4228341807) (lf 4228341807)) (node (lf 9076798002144061571270) (lf 8043744288718243676218) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131065) (lf 9224065668171392303116) (lf 8121131065) (lf 8121131065))) (node (node (lf 96768366002340) (lf 1080950779504255006) (lf 96768366002340) (lf 96768366002340)) (node (lf 125908377247941) (lf 9298140884738121613342) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389369933) (lf 9372081028500401651824) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 6567788565847425204238) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552868493) (lf 3391797) (lf 6567788577942053109796) (lf 112711552868493)) (node (lf 133053390684339) (lf 8043492064049366286352) (lf 133053390684339) (lf 133053390684339)) (node (lf 13758980237) (lf 9372062974519473537064) (lf 13758980237) (lf 13758980237)) (node (lf 15503777959) (lf 747687706754334756) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282224775) (lf 3408225) (lf 7305793456577180106802) (lf 12282224775)) (node (lf 12416622745) (lf 9371756720948718764056) (lf 12416622745) (lf 12416622745)) (node (lf 1089990970954113218) (lf 9150548929844295155764) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1675407238955171892) (lf 1157559257807093828) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1319069) (lf 711647910458277904) (lf 1319069) (lf 1319069)) (node (lf 12819226783) (lf 7822338307344378200092) (lf 12819226783) (lf 12819226783)) (node (lf 14564368585) (lf 9150512912042392404040) (lf 14564368585) (lf 14564368585)) (node (lf 69827243630651) (lf 9076545758776975998988) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 11879686285) (lf 927837185984978990) (lf 11879686285) (lf 11879686285)) (node (lf 127008023060679) (lf 8855220874082240544808) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523604059) (lf 945832893064945676) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 7453367389375915655182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9961593097067841052682) (lf 3506497) (lf 7453367401470543560740) (lf 9961593097067841052682)) (node (lf 134702859460787) (lf 8043600150440423374864) (lf 134702859460787) (lf 134702859460787)) (node (lf 12322848423588720590862) (lf 7527172396562072010796) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174915757) (lf 945846087204503585) (lf 16174915757) (lf 16174915757))) (node (node (lf 32437673631771) (lf 3342697) (lf 9002902928456405270596) (lf 32437673631771)) (node (lf 12685107355) (lf 9371873814539030609944) (lf 12685107355) (lf 12685107355)) (node (lf 14295916741) (lf 8855337975369133785142) (lf 14295916741) (lf 14295916741)) (node (lf 9298262528114529304756) (lf 945866981079924810) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229502117) (lf 954842291477438480) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548473) (lf 6862963501421172195358) (lf 1548473) (lf 1548473)) (node (lf 67626072694811) (lf 9298276015816687157320) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663316666) (lf 7748524300655548481548) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1360113478899384334) (lf 981891933633462330) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 598085) (lf 7896026211044618059816) (lf 598085) (lf 598085)) (node (lf 14966972575) (lf 738668412871671822) (lf 14966972575) (lf 14966972575)) (node (lf 3326223) (lf 9224317870850037137422) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p41662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239430a48af91ce22ba923c2c30e160dcc8fe924590ee490e4a28942a48310bc2d2523fa13e15f484c485f862a0b0c124837310be09b291ec1c3004a103a139c27324770dcc42fc85f127621e291cc35106a648660129218a46f044c4608813923e204a91ace6d1cd60e4a919c20d03a148c640e87df115a1132917c6c904c148b66e78dcd072548ae1a881d0a4533a347478392903704b4139881b10c324ac43052278d82191a912c6bb0c8d488e1988290a4430cc411d8392a43f0ed4208521d8bea169290dc025001947de1cf91f6a433197c0d252178502032290ac6c90c8d484e0f381cca3a347444195211a3962302907c1e7039d483632b8646a3f70c9c8fd520b8caa191a41ac8350ffb247c3fe5209874610da903c28104b948163d386550e6121b64a2886ca4070c2c0e85201882a11221f4c3a107d147fe3d985e90f4947f63d987a4a3f71ed42e18373025a21e48fcc93b103147de27f84dca3eb22ac484c93b121124ce48f8932a3e707b403151f183ca018a8f7c6c50c8d47b64a288cc9167251445951eba34a06428f4c8ed0c71479e32a872ca3cb15fc8e751e383161ef43dd838f071605ac0d581bd184a1d4461151e18c5e0e441c7805f015d477e3de87bb23be1d643af87631b7130363e087bf181e301c3308c0ca32b1b0c8ca51df8f7a1eec6abd1df1a9a1d5e3ab8d56a3bf1d743a88d4a849b1ef43dd91c50499476e3e683d4a3b3236c44c47cb8f9600128ebd17f106135662208d589b531f043df8da88fab00143e9c7d50fa51f663ec883aa33f20ec8c9c3d90f931f6444d424d82ce1f043df87bd0f76189430e824d0d8219543bd877d232a1a9c39387290ad60bac2d2846d0a1a0a4c246919304a2467442a8ef10f920e6444983d8a3273b1475e87d1873a4752126c18b0f821ef43dd86250c3a0e441c5837d057e093431d863d0d4e1aa43bd877d03ee0bac10b81510fa2215c8eb91930b491fee49887fa8fa30df43dd87c1049a18ec354821703160e2c15f8ecb0c3a0df41c881510f7a1eec31e877d05d61dec2b587c10c761aa40fb86a702ce464c787919f0fa220dc8e6c1b30321464e317861d0b36127c8c8c5332317008c077424d8f821ef43dd824d23b538fe0b39193032909363e087bd0f7609348e6485782ce0a6c8c591848f9b226446d8838849b11b471f818b06fa0e2c15f81670ad61f341d1859b092a1234217824d0732215c72a8e27007a45f68ef88a18f8e001242bc39902ce1f043de87bb0536215c3e4885504a20bac3be86410d5207dc0ca88390faa22641ec83d50a2e0fcc1fa8edd002e0f2242bc39902ce4762126cef11dee0a6c42b81670f7a1eec175877d0d76074477981f7049a06543e8883690af0a6c0b3918510aa1f2441991b48f9b15ac2368e3f03160df41c582bf0f821ef43dd86250c3a16941d286c70efa0bac3238657228e464477b8e451dda01048c288570f9a22848be5191a3c2395414d91dd02ce464444951e18ad61f043de91e11e0a01041fe83d511261f2444f917ca3c3059c8c2829b10aa1f248ecc8331126064c1ea8d178f821efc33286671a2d475e236856b0b3612347628ebd239f0e748eb4da98cca199c6d44e3f9c7e1f043de87bb239e3b141d286c70ef61df42b5859b1d820104323865723b246a435651d99d7a3b041cd846d23b2227c8efc7c9112647761fe83d4a3b30e6c3e087bd22fb45f421351cf9d9647748e784c70c4a18742b591d90b4947763e087bd0f76476e35386ad0c8246a43be51d9873a11b42468ebd23af145c8eac3d909a2474e44991d1926222fa8e7c7c10f7a1eec8e6c77f0ef619048d486a8a397247c45051c987661f1644287c50f871f0c00251c783ca06228c2c167230920be3ec882ea38b1b248e1c30b0ef947063e087bd234146fe1d1801308b20f328dec39d099d46ee8b088bc9a371f043de8d1aa2af00148ab8176a373006c8dbc0c7001946d60d98192a3670a6c28b919ca3630e7436986d1049e466c26751af91b62312478c8f10c7146b631c84cf11e323c48d5c905118546a60e3868aa34f00540c44d1b83ce1a2a42cc39907fa0f5a126c39d0f7e1ef442c88c3049a346c26751a58c7220cc49888eca347005c00651a188ae1a228cfc39d0f7e1ef442c88c3049e133c13184e10df63c548bc84e91d16194c772519d873a1344128919b918a236c42d51998356064a8b8c63922e209428cbc013001946563df87bb0a6a1c9a68dc6d50dae346a8c9c83323231f2442a8250a31f0054068518d802a00328c5c1952313452c42a5187849a21543e488330325461614d8250a30723c431c518190a645fe4978826a2fb10e4344517ba2f245c431c517984d2093a3f8c92f0fe145de00b84ff01a145d63e087bd0d1145ce3df87bd0a021bda8b8c8f122df241442c5151a2a210b2452c8db114945b60d58e6ca2d745442155169803e00328a8d1511141459e21683d922cb454c44f5163913a45864978884a2bf1efc3dd85310e4d45761cd8638a2b702f40065159803600328abc827125e1f0a8aac8ed22a724c444951518f9a453e4778638a29b14cc26f514b926220ca8a4c7c10f760844354514787320e6c7764ce58f821efc333866519c945160b38194a2871974394424b82d2092a8a0c1690499132e1ce84caa27f0e3c1c581970379) (q (ReplayFast.packedGroup 6 0x208c3de8dbf0b86055c3d880bb06d20b2460280d51786179c30a80a3028d02ee49387bb0f82206c67387bf1b7a035c6d5854714661ec443580bb0e821c24602887981b2003206bc7bb0f82206c67388790f7a36fc1938157014e1efc6de87b10c5e0e441c780d701ba2f0c60282c9068e0dcc0598a9b045a08a462d92c51939036e06d800c9037206c3dd87bf0f8236f41318127014e28cc3178391071e0e2c0598a9b00962854494923d03860714010918c925318bc3158411002e0ed4068481b8f761efc3e08dbd059e1ef46df86d3064e170c1c7838b103605ac0e281b518b521ee00781e50309203e3df87bd09fa1af437b480b9256202a3f0c87b06e5029e3dd87c1001e029c78a47dd9d5a06a474344af8f821eec32b86a881a724a41b940a78f761f040538b010f7a36fc06985c30b7e2dc450a805d153600a40138d7d1b12316a224c159125a1f8440780f2818b36840628ce681a71eec3df87c11b7a029c58082d30aaa056402187bd1b7e1ec4317862b0c3a0e4400d802301e6202440587db0fba206445588e125922dc4097926b1786034c30a85e10bd636cc6cd849f085e104c50a8449074e102495d8d7c81a71eec3e0862f071e0e440588a9b0c56187425384af095a366c6be8a15093e116420440a780861ef43dd87c11b7e1efc6de87b10c5e0e441c7915501a6036406d801b01722f0c6028dab01622dc40aa82c9068e151c2f38a9b0b860c9c8fd80a72499455600787c10f763c56519800c90d71ef43dd87c11b7e1efc6de86d10da6368405f8ce68fc71f8c4354865928a219205cc7bd0f761f046df87bf1b7a02e48aa8da10da21eec3df87c11b7a036406d8c050e5636ac3848f14a52f239c4074edd87ea3b9428b8edc953b19343454a0b953a4a5c31587bb0c5e102495d87bf1b02282c3e087bd071e0e2c91e81c50386005432686890d164a6496281f5152233343698deb01364b2c7104a9d8f7e1eec317862b07220e3c1c5839f002e192c20783c908ce02cc9548d81153a00ac62f92a303854aa63258017073e18bc315840f0792115c30e838f07164b3424f92a90f821eec32c821b0d514b36317838f0c56103c3e087bb07161a9c32c92a8a597007400652c9864e04b294ec6d325394a5e317862b0c924a5c1cf80170a12103c1e552978f7e1eec317862b08124aec94b8d80a5770ffc95d52978c920e3c1c592970c5618bc204923ca58f1f043de86490d154aa60e1923d8f821eec91e8661255148f63e087bb247a35f2962c38f0716494a961c80b12562382960c00f0019200e27080ca8fbf1f7c4014821928a208295fc62f0c56103a95ec39f25714aee1fe8ed6a573192c953491d9262247295bc2f722e14ad60b281691cd14ace3df87bb25651f3e3e78004a56714f4393518782ce461a6c7c39f1b1d4ac605d800ca553199c62d52958ca2061a91ec663184945563df87bd017202dc37d4d8f8a124aa26c6c3b31a3a05d26c5c20f034124268aa8638907f242441f481b82ae206a6c4c62f0c560e3c1c5923c942f194414791a691d723ac31c4a15a55e4acc13187bd0f821a3c0e987bb142a285c3df8d8d1b1e362c317862b0c4a4ac43688d89256a45d431d863d0c96142c39a86611ab6101c8af8ee5252a3a2a95ac7bd0f82079c34752b1a5661ef43e0868f0f76285450b87bf1b1a362c958817f0d114ace3de87c10d1e1eec50a8a170f7e36346c78d8b19a24abc36981e725631ef43e0868f03a63a1c8ba864b1dbe198433183af1a3a05ca957c7c10f7a192434452ad903224ec404490b8fbe242a380c7c10f7a1a2a37dc7010c7a1bea955c38f0716070a954c64f254f005c1e652a580460032951c02100194a868b08890a53f15fc2c08f00a53b0c843c8529b927624e294cc62f07220e3c02f80b2a52b0eac447882f02ed45ce35e91729a3b20b468cc8db111930163dd87c11a321efc68e8663180a0e3c1c59295252f346c0e252958f761f0468c87bf1a3a1984681862f0c56192c20848118fc62042949c639110a4a4649788eaa51f207c3f0893f0f214a361c2837d049a0c4293cc6c724f14a2e364830d04c14a261cd803f08514a1e26888c3800a230c48287cea50b195435352838f821ef43dd86a70c821df2940c65707e149fe0a4811ea4fb00cc41887e7925e1f9a93dd1a5032949e63de87bb0ef6167c12647c990761f241eb52778a660fc293ac02307e117f63dd85fd0c6549ce11d927182f206ea599d27106360c5c5995271965a0c945ab526f8f6e151c2ed8614925324a443d43f187420fc2936c4bb24bd4936926812ca4d70df430e8150a4d30cdc0e748c98c2a232427851fd8c2a47f492188dca4cf057c19683510725499692c85a4a4c7194c0c3525f876a1022397c39f096a17c492f872f0c6610bc2af83cca4c30ed42e6846aa4bf17142e383cca4bb10bc24f525b90f20dca397c4b50e5e18ca92cc4d909b61b1c2d452578c960f2a5d3cba700f201dc5c24ba7974e01d46535255873e0f2a922d24506e5494e0bc81c48e5f101424f43dd87420f74006472b8e56190439752518d8a097a927c7e311d124a63ee8928a49b185440c893b11bd2f46602834d17a113be2d884eea49724ec41f44ef8bb613ba42fc33d10bd49260af85d500c204e2277c5430992185427788c991be24ec46448e58fc2) (ReplayFast.packedGroup 6 0xc248a38e111df63a6c7768e4502ce19c4020858122a13846312861d0b524aac70891931c6e3a8c33880410b02459a8c9c16707b2224c49888ed1966464c92fc75d0c71464e65981670c721ef43a881b318a5387633886389c233ad472c8f0702ce369602087c6901f1954708880f1c3a389c28b91931c0928ce3de87bb1b4a34fa407ccff24be38140b38e110c8218ec3df87bd0722203c184926b25520a4c12981b307fa1be40c98a33107621d447f866ea553190432184db04ba317e05f80ea901f389c70287bf101e497494781b307fa317c93dc7051841497e7138e111c0a14348c9c39902ce1efc94781b307fa1f2492e8cb30e0e3082407c1670c82074413081f70526203c0ca51719d7a3bc41ce8efb256e3912478cef1073a3bec722857f11e136be0b491709ae711b49044c4f8f821efc6b98daf0cce313a5efc7c10f7e2f7a70cd19310b91f4e00287d3107138263318d269a03006c6804df98c7200143e988f29a1b0a6c17b8e3e99ff0df46868385042e07441888643072218bc1c7801b0292003467f808e9a1b19547158e091c220e6470281670f7a18ac30e838b06fa0afc713829b180a37e470c853f1c3a145c68687550ea245c270cce110732059c3e087bb0c5e187492f849f1c321ab433881f724f5497e0b38e110c861904317862b253e1674286843509ba203c0c981a724be3002407c83b10ea249441c88db1132389c1cc83d70e220fd44078a329bf338ac704838506fa0c446fc81d105ee48f60fb8e3e98931f046244d4f856603ba692ccb30f821efc62c8755181a353c3338d2498b31f043df87bd18b131266248da91ad532ce3df87bb011648f462f86651b0132ae49888bf09a12f8e331866519592f763de87bb17ca2f8c3a98bdc97bf32cc5ef866719554a7e32186411a2f167426f4d01829203ba3e3c39907b2001444989310f8d2c063ac875f160123c647884d099ff003c0594c018f821efc6008d1719fe198c680480f901e3832600c7c10f7e3004601866117f14a3e32b92bea4bb196495551a5a34a064a61bcc371872198460b520da36e137262fc7bf0f7648f462f4da78036052404b4c4b8cc2312a6d2cda50eaa369a900c8f50c7147ee32186410a1a145c26f8f009b770034060811c9af714341ec4c599b7631643338d7a99eb1ef46028cf10ea633d28f5c7610eb62c028aec6430c76004c1e448ef91de45728afc16723d529ce8aa8a5f00f629ca8aac07700f22e1a378cba715111b9637286f10c8d453611e80ae9e2b17e429f440d898a0914058440b881618a42064dc1896649726dfc4bb0b8e18ca6dec2250d651bd637a85cf0f3536ce3de82e10dd21d226d5c08500193686193878e9b13192c1e44d7d8c960f3268dc5590bee12d43194ce7875212a42264c9d8036023a630c6872571316e2a480f2825b056c02585c10259304e0ab8323009204b25e1c6bd074a140426e4b7185a615545b7c615258603ca5acc6c10ef91f263e48192963b083c0e84a158cb62852580c7bd0f761efc6e0808b0cc6318454dc3cb071e0e2c0e24a339c421cd47134a158d86457a505c45900c924e6487880591ce2012496c231096202a2494c5b3240123362e1928f259121ae29980e8901f193c4074823927e207e473881e90371ae432348198f821ef431d868a9013193c32347e58c92191a053c0a716de2d640858b1c814f029c5d281011a991f6e1d08649241903161d0848f086d02ee1d086bd229902e63de87bb0efd02d604587bf0f7635543318c12814f041407f8bc081170314053808b016a37aa045c7bb0f82022c5b880b914664a943e087bb0f7a282c6df40b98f7e1ef406080c30df502d605c87bb0f8218bc1c78391014e02cc54d80c50c4a0e140458b71027228cc315809b1c4202d458080291afa02ec003801708d610242478437022e024205dc7bb0f8228cc8ac40b58f761f040458b71146602d205cc7bb0f8218bc1c78391014e02cc54d808b16e228cc05d8c5b004e2c0405ac0b50172003205dc0a70f761f0495780c51bd61ef46df80bb1afa1f6c50540c58f761f040458b710f7a36fc3df8dbd0da21b4c06247db8f761f04317838f0722029c0598a9b01162dc4519802901362c0471080b522d102ee3dd87c10c5e0e3c1c880a701662a6c05192af0f7a36fc51987bf1b7a18ac9628ce70da637ac04d8e211416007c00680170821028e3e087bd0d1d022e3de87bb0f8236fc19385c302ae1efc6de87b10c56189405187db103224e440487910f1e1b3c3688da110d604ac580855505a603cc40387e5119a02ec64e86851036470428584c7011610bc2698d9b1b56178c28d83cf1415022e40487bd0f761f046df832701461f6c49c85c30f621e3c3df8dbd253a339c3c886d11b42055c40c812b1036031c51980fb001a0e446d9843702022f0c045926a903703ec3a780a70f821eec31786250c3a11ac2d484ff253e36ca05dc7bd0f761f046df85c302ae028c3ed88192592029c3178391071e012405d4809942a028c3ed88190f7a1eec3e08dbf0b86055c053862f07220e3c964804b01750f2e3268d1a8593194c1e540d7864e170c06ac1570259028e3dd87c102ae1efc6de880901462c042aa82d301e5028e05387bb0f8218bc1c8838f014602ee0598a9a81471eec3df87c11b7a035c6d5854711be))) (q (ReplayFast.packedGroup 6 0x1374407806d23c21efc65683f509fe3a5a62bc3f90c821ef43dd859b0ef5312e1fc86430c820e141be84df253e166c1884c3b8e060df41c582bf07f249e4946859d257e32cc3e087bf0f7a30040c6829b0e0e317462b92070ea63b3a5bdc7c10f761ab423681d1039a0fe4407806d0c86190431d87bf0f7a18745bd8e9b18960a4c12986f91d5a1cd461d8d6987320f643888897124324144904c4b87f2203c036861d08da074c32186410c7630ec320825d04c63a6c1cc83d9112224bc41383cb1cc205de0b28176926b241449a4b7b8722203c03681d1061249ac1fc87c10f761ab40e686430c8218ec30e8b7b1877143461bc4df181337048ba40bd801a02f40744be18e1630025bdc80f02ce18bc036861d0f821eec356849f0c86190431d87bf0f7a2f849478b7b0526094c07286f9001a01648cb8db1257632b439a8ef303661f2202cc3910c5e0e3c02c80ae96f732cc407806d0f7e0e44317838f180206343838b7b00ea02c45344be1a51e31225efc5a10499297614d8c0087f3195c32c83f8928701e403d8a5c87f319541fc47b18f7e2f823d2c7c10f7e30da1fccc4b06fa0e2c15f86410f7a1eec3d891c316e60fe40e8877d0d462f7495f92ab19663004692870b0bca0d246e38ef71d961e9414a8943128a21dc5ef83d117c60bbc3aa8373045e308a5f1c7bf1c1230325efcd250f7e1ef461d87551812198c69c4bdd9df635a478c43f9a3862dcc62583f9061e4a325b9cdb71d610fe68e183f918960df41c582bf0c761f043de87b1070a0c4407d92bf255632cc600870b0bca0d246e38f190f4a252c4738825028646a43df8bdf17ba2f8c08d8b72a38718ac30e853f257e470a627c1ed039d0fe6625837d07160afc407806d0f821eec317861d070a07dc35681d108da127c9488311250647ec9558cb318020fe43858eb087f317941a680fb0f6230040c6870b1b8e3bdc78787a51e32250c4a5894511ce2374412814307f215bc08d83fd16ed15be3df8c4e87f31efc3de87530ade308c62e83f924dd4a4662586410f7a1eec3bd830f0ad64a3474d8da91d614a0e315861d0a7e47ec8e14d718c5e18ac8e08406989719546254be197be2f8c5f0866117a5312e6258d6d1e323ac40b38ef707321efc3de928f255632cc94181f71ae20a4c8a2883b10ea23d49488d250c722c043a88c0d0cc6354a948cd6d1e323c3c3df86250c3a0c242d38e5503664a426b8cd6d1e323c3c32087bf0c4a18746b882611d160c240d585a71caa4a462bf8c4fa40e313a941cd6d1e323c3c407806d0c861f043df87bb072218bc312861d039a07443568309093e169c9358e55086a15fc8f08c4f240e198c3328caca40f31443308c1ca3874aac6245193861209826dbce9b0a2e3aa2624c7bf1892464a6d4d1cf1d51312e1e58c4a9ae319049034d6d8c821ef43dd91c2989718ec3e087bd18961a2a6b5c7bf0f7633ec6b68d7098970e3c1c58c4b037a1a8c315861d0a7e1efc3de81c725064a3c6b58da91b6e3a6c77d8e75196606ac3828c0d24f71d5462e4db7871e0e2c0de87bf07a2145c7888ea91d0a34940d58661187136a61c7838b037a31226b5c38f071606f43df8d6b1b6e145c74d8da91ce936de1c7838b037a1efc7548e851b5332cc0d5927a9ad71f043df8db71ad50306060800c9ad3145c7884c4b839a074490183092522094c32087bd0c761efc37c838b0722203c036926b0c3a18942d3862b0a7e190c3e087bb0c5e0e3c0de86ad251e127c21a91e123824aec6b44c498f7e31246d48c4a9ad31efc6568cb30e6a1c146b48f16995b2eb46568075151d4a46315861d0a7e203c03687c10f7618bc356849f23f60e3c1c581bd232e300495d87bf1ada32ca8fdc62f0c56465c2034d6d8e0e1c2c6b6480f8cb2203a8edc16904a1467e1cc83d4a32f18ec8e05193989236de6b68663183536c61cc83971dad36960bb86392522209a6d1c1651b19203e32b880e99eb3a4c0b482eb0c86190431d87bf0f7a093c13186f91d5a45e48c68e6081171efc3dd808b1b6e198c62a4c0599ea47ac3de8c0519ea1d546894cff8f821ef40458db10eaa351a407c6410f7a1eec407877d061e0934702865519fd35868e08e9699ff1eec32087bd0efa0c2c187824d1c6e3ac41be838b057e3a4c0b48e9b0f821eec95592bf042e1ab46598c0108da12543858da51d4530ee61d86651ac12f763df8bdc901f33fc6d1880e9cb31ef48d44e11960218e26d1c6551b452f765ee8be317bd35be1cc919f228935a63de87bb1ae235a43a98d6e9a870e648ed914494671ef43dd8a3323d635143a98d429b47085c70881d1061218740e6862b0a7e1f043dd86ad257e11b424a91471b463bec74d8ef11c8a3bb40b3857f008219c48a84da3a556187431285a71cb2368c8fd801b1e1e3c142bd8eb10c864aa40f291971d163b740d58c1c9b474aac3df91931d5238dc624857f1b46198c62351fb8f7e47ec28b8e4f196616043828c4f1aea199462852a99d623c146f98f0f02ce19c42bd803b22a1459e75491e51c6d396678c8f111cb23c1c2be91ce9c23459c70891b9838e2062708c6430c82384426d91b904bd4a668a58886a2cf190c3208e1109be0744184801b0c7645d4312861d0b5210bc0e6864308664a640494e118a1a1f043dd8217251e1ab40e8846d092a) (q (ReplayFast.packedGroup 6 0xa4c2868d6e8777028c31787bb00b21f04353861d0d52085c24f846d22921ef41c5837d057e0eec74d8eb10ade18f43d886c71d52473c2b591a90efd1ec671b8e930f7e1ef43dd838506fa0c4475a82f723ca3aa435e8ead0e6a35546798d530e161d4c6a084d71a9115be74d83a300b21ef43dd86470ade1dec2b5859b1b5115be71b8e931d361efc3dd862f0c560e141be83111d6a192c17b84071d2e0fd46748d2b0e0e349a1ddc0a300b21eec3e086a903ee09341c88ef71df63af46868e44872301643dd87c10d4e11b41cc91dd02ce01643dd87c10d5207dc44c88db107247320bdc8750ffd028e02c862f0f761f04353861d0d52085c24f83a30ade1b2c32388d103ee4524315881907223a6c75a83990c96101c74b83f50146074c0e3825f04c605ec0bf8d2517c6398458081651b490e4631787bb00b21f04353861d0d52085c24f83a3229207dc2b786cb0c8e206421a88d1072249ac23687bd02ce223426983bb118a36c43d88263050202fc07592bb0d1e0a4c6a181d31df639d48f18da48f6301643dd87c10d52085c31786a70c3a127c1d1914903ee15bc365864710321ec412f48c58ade13fc446c0590f761f04354821702ce18bc353861d093e0e8c8a481f70ade1b2c323881911a211b431584db0a1a22342038db1118a098c0bd8b7b1df61ec40e781d302fe39d40d58da5160230323d8c7c10f7a1ec25bdc1f70f821ef46b782930f620982462c0590f761f0435487bd0f62097a446c0170c5e18ac20783c690331b2c317861d093e0e8c23684391b82137c26e850d09c20efc6d888191d363a5c1ec83f5112245841d548199b62138428681671032097414981951ade20e476b88db111a0eca40cc1671b6213841318281257620641e98e751dae06ac6c6481982ce224444c892f11b6221441c83ab22da06423d8c1c70d1d05ee1c7838b02f606f21ddc62f0c560eec203456f80b21efc3dd856f0d8a0adc394456f80b245243dd87c10d4e11b4354821711a218bc30e849f074618942d384350f623c3c78c8e550afe3ac4317862b071e0e2c0e1840f036615ba3d8c62b0c3a14fc5bd87b110323a6a3d8c2930c3a18942d3880f03ee01641c7838b02ce065441c883b11b621d444c88c511ea1ec45ee8c370c8e070c5f04c37901e095c611d1df0c712f863df87bd086e18e465987510eba1c146da4b7b8c5e18ac1c7838b0386103c547cb7b196523463de87bb238920668b38eb4901f0e641ce8ef08f630f647788efb1c8a1e962bf84d0886f18bc31583b7080d016692e805887f31efc3de8d7f0ea635d202cc65900b1039628680ee80b30fe44078643070a0df43d886a30cae016474d80e51d264a3c3d284731d46315c61d8eb5062238dc5478d2481cb203c03687b100b2195c74d86a307f2190c3df87bd072235b49478eb519661e942398ea3086630ec93591b9039e34948f084370cca198407244379a4a32cc3df87bd11a1016640787b10cae195435183f90c8649e402c8ef71e3210dc76592bf0f4a206423981c71e0a349461d8e55151f0bdc606866517c510de1fc9279101e01b43d8865500b23c6432b8ef702ce1a8c0fb86430c821efc3de8391251e32cc3d284731e0a10cc61d926b1032074c0e391e104c2097c692829304c606544198931105210dc468ca8f17c6198c3aa8c22886f19946564059901e01b41be87b10caa0e2c02c82bf07f249e432b86a30c861efc3de8391070a4a3c65987a518021c1c14d8ecf1d7a11cc760843318760c4493581cf1a4a4784547866501cb49ec607405987f2059c3d886570d4607dc321864100b20c2461d826104be0a4c0ca92bf10761e9443a88f5086e312407180e51b7510de659914707f249e40b3880f0e0a10dc77d8e1d1dd910de3df87bd08e60f447838d270eaa35fa02cc3f9101e059c03687b10cae1a8c0fb86430c8218ec3df87bd072249ac94787a511a214345f081cf04c2097c14980e5032a003441c805911b6226461b8437232e134c6d892bb0dee2a3c1eb87351de530de32183f924f21904312861d0b5248325f0d1b90f612eb639a871091a3203c03687b10d460fe493c928f19661e942f4839124d6131c32186410f7e189430e8c4909be1c142d48413086646e40e791e1151e0f44252854508f2146c45b890d11a12a3e5d68077151d1e963e087a517c2199c3318d5c97c31f043df8d990cca357a5bdcbe118911ec632b87b0904f1434149872a8f631ec45bd88270caa3ac2413cb7b03a2209c1fc928d101e49e40b3806d0f821eec317861d07160df432a86ad1dee3c6415f846d093e0e64625859d0a1a0f6495f889319663004498818d11da497c2b74827904e0a4c0b38b7b0f821eec32a86ad1dee11b461b83990a1a0f6444c88db107246d2413cb7b0c8209741318167039a074c3e087bb0caa1ab477b846d073230dc28683d9257e2244600892f031a209c656c17107963a2a61bc3f9101e01b432186410c76187461b4c3b8b3a10da5bdcb7b0f634a3c3d84b7b8cae07441fc880f00da1f043dd862f0c3a0e141be86ad08da127c5bd8c3b1d360e6462b8311195a35ec94f4cad8c8618bc407806d0c3a1f043dd87030d5a127c1fc81d1070a0df462b83110b3a10d474d838b057e0734449893110aa312c95f8cb318021c1c65680e119e932b61fc86430c82) (ReplayFast.packedGroup 6 0x58c057413982be04e2219c3a308650f1e1cf83c6879b0e7c1e644db874a136a26cc3a509b10f161cf83c487df0e841f743eb87420faa1f6c3a107d913761d284dc88630e8c2184435874610d23a6c7bf0e991d2e3df874a8e931efc3a447478f7e1d1a3a2c7bf0e8905460ae81508f5f1eec3d7479b8f7a1e6a206c163081912be257805491eb0cdc92448f18cb24522440c3730c2a493c440487790ee0dca476c37311062202462c1490121226632b849b003e0fc2449c16723311ffe1cc85170ffd22360fb81d090670e6441948858d7a191a424c945109120ee8a988289067059c3e4425182d20a4c128482785d6074c0e7481986120742407c16923391ffe2bd91d489bf0e9426f47b18042353a3d2c20f003a0692395c3a30c8d1c06107801d0c8e095c0d2456f861e0742267c1b3184110de3328c0c87ab0a4c12e43ab849a05c618787bd0f762d62051c3a50c8d01560b880a300a9065604d8080814701648ca40558c5e1eec02c87c10d4e18743548217093e028c0b883ab229201540ca8eb487571ef43dd85a10d821dea0cac05922923a6c3dd87c10d523aa41d58e93014605c440786a708da1efc21b83d50c7a1ca4393850d01c60f640ca812487ab18bc3dd80590f821a9c30e86a9042e127c8a4846d02e2203c1d58e931d3610dc0b484cf1262224c1ea83f51ac110de0b480590f7e1eec17581c70e0218f439487270526143470c825082ff454c42a4055814601640b883ab101e18bc3dd87c10d4e18743548217093e07dc3df816702fe015477d8ebd086e06cc0c8883b106621d449888f5099e18f4394863905262c0471f44cf901e23b439544378f7601643e086a902e207dc3df87bd05d6071c71f82930e5218f434543ab82e2028c1c8c30900c31b1415b826080ab18bc3dd80590f821a9c30e86a9042e127c051817f02ce203c0b883a303ee11b42b7863d0d721b141c889310fe6215445f83ab1c563c447678f17086e073c02a856b1b82133c27084e9254e3ba202ac1d3074610d40918439024e01846fa80370136015221bc38f07160e141be82eb038e093c8bc8263234e48a21d5c7bb00b21f04353846d0d5207dc0b8880f042e0e4449888ed0ade18f40b383ab086d1cae31c80590f761f0435482170d4e187460491de886f1f043de861d0d1218e46e091de875701640b887bb0f821a9c23686a903ee15bc31e8e5887231efc3dd889310660f64413914482e301643dd87c10d52085c8a481711d36028c31786a70c3a127c1d1846d0f7a0e447498169086e167421a84390e560eac75a86c70ef51cae1d1839907b20f5428683f509be3a5c31e91c087570e644488893125e24c444288ed07561c040e38c2287570e6431e864b09ba3a5c27083f5075510de75881691d360e643de87bb0c56187429f8ea916e60f64449893110aa22fc26884cd0ad610dc12782eb23d61dfc75a443789c21efc3de82630df63ab439a86d71b590e4602c87bb0f821aa410b914902e2028c31786a70c3a127c1d1846d11a20c2475a83910d96167413084df01c604921c8ce9b073218ac30e853f1d522dcc1ec8a33032b224c2b58caa82e318bc3dd80590f821a9c30e86a9042e127c051817f22920df41c58171057e059c0fb83911dee3bec75e829b032a20ec4198875126223d442a84370b3a30141758e3e886f059c4078e1123090eee1cc91dc82ff1ef43dd830f17be1dfa0b8c62f0f7601643e086a70c3a1aa410b849f01460c240e788d102ce07dc23691490f7e1ef40b8863d0d7e1b2c407817f1dee3bec779873507760a4c0ca883b10ea23d449286390e1e2c043a88d5287773bdc315861d0a7e0e3c1c582591ae249c4547417f80b21eec3e086a708da1aa40fb862f0c3a085c24f80a30612073c0b886cb0c7a05fc1498d6f1a86470476e417f8c56187402c87bb0f821a9c23686a903ee18bc10b849f0146234418481cf02e21b2c29f863d1ae20eec0bf8ee91e322f741fa8d6a82ff1eec02c87c10d4e1aa410b862f0c3a127c0518309039e11b40fb81710c7a1b2c6b883bb101e059c0bf8edd07aa224c44c893111b623b441c8191034e34947088be2877718bc30e91c1093d05fe315861d00b21eec3e086a708da1aa40fb862f042e127c0518309039e05c4365853f0c7a1eec02c87c10d4e1874354821701460c246048a3282e3074c0b383a300b2191c130825f0526098c0bf83bb1cea06ac0ca91d702e10eee1308293074635bc6a1850d1a2e192c76e40a3814618bc3dd80590f821a9c30e86a9042e127c8a487bf0f7a0eec8ca872b1d263aa40b484370d821ca4393877b0efa0a4c286856b05d6467221bc059232a3a4c0b48ea91c6e0e8c3df87bd0c5e18ac312861d070a0df41888eb50b4e0bdc2bf843519fe35246a586612362348c7568407086e0ed435c86f68e57028c02c83bb232a1efc3dd86250c3a059c126928d0b4e1cac77d91df11e2209c8b8472b80b21eec3e086a9042e059c05183bb0c5e1a9c30e849f03ee11b43df856f0c7a1ae43d2850d0e560a4c0ca8d43106624c4414928d039e074c0b383f523820f2c7368eb91dbe45b413481708f4b1eec02c87c10d4e11b435481f7077646540b3880f07b2224c44c893111b622fc41c8191049a0e3c1c5838506fa06ac1e592291d0a1e94719456f80b21efc3dd87290e4e)))) (q (q (ReplayFast.packedGroup 6 0x192c26e93131dbd35e602a83a11af134a68f587bd0f7634a26bcc6490e9e4c2c25780590f7a1eec312861d258e191c0e386bd0b4635dc8f58d289aef1ef43dd8d231af21d546bb4e8787963a1a694cd2b0ea634a298bc16525ed4c568b083b0a62713841d6531188720eba985d30b00a94c3e6dd83d89cab3954904530d8a66137a985c0590f821eec24686a6a61347648cf49178d76245a8d4c4af0f821ef43dd868f0d12071c31e877c817312bc3e087bd0f761dec05c863d23514c1e2868d40a60b216c8ed476b926a1daa981c03d0fa94c061ff83b0a5ff346497ec3ff075d4bee0f681cca5f3142c06652f7a5260ec297ac64d0c8d4a6e94d887ea5e7481c33752f18af61342977c3b922b14bb675a8f1905363b3a6d0c0371b414bae01b8d60a5d3466c8de52e790524b968a58192a5c707b423552e1a3d24b7e479866ea5bb18bc3158410a5b7452c92c52d988be10ca96bc3f5075e4b56950919ea5a70e8400652d185b61d2a967c1390666033a966c32d02714b2e2e285a8a59300641e452c586be0542706ce0b1c1a18ca961c50d09b54afe363859f09b94aee39a866aa57300540c252b7846e02ca959c7330e214aae8d784d082ff05fc8a052a990720642953d29b24b54a7e14988eea53b0a4c0d152918536064a947c50d251b138426d52838b3e465293dc5ff02a149de1d2800ca4e70cc41198392a4e3195c1f64de59bca37841c94e4f9c9e39341c9526f87fa19ba936c7350cdd49ae14d9140a4c31cd436d525f84c6061a92ec6b10cd949661498192a4af145c1eb5245a48a1e8a927d1cb0855493616e81c2a4930a0c12e52479af62dc2914c56b23792f8e25f8be2a4431434266520d899a481e1f9850d07dd47ee15f80e6a3e314341ec51e3804a007c7e351e189fe136a8efc4871de147764178172a3ab0b6c3a451cd875e471668e8172a38707dc8a251c18a1a0f5a8dcc6c709b946d60d9819289f713ec26e51b38b16164c31951b180260f228ccd17f1db9465e27e84daa32b1b1c26f51818f8a0eba8bcc47323b20f62477c263228110a621491cb11dd45c61f983c4a2cf13845ee5165a42246f28b1d1d907ad45368b791daa2931e743895147879a3bee27091bc8ff30ebc02987f9111d3bde8b183ae9de70b4c4404ef188060fb2776c017078d3b760d481729daf13848d584cc9d9712cc1e44ebd904a0dca75cc92112613ac68b2842c9d530a6c8a24e9b853a0a5c4404e75802e0f22484c90907ad39b613481769cb310e427083cc9cab15ac2684e4584d24502719c3f309c24952715c1a922bd387638886670325345e68b87a29c330a4c0d381a29c23098c704c7350db932b665686389b8f45941ec4dc187920f341f984e11b7b0f5c6ddd1d3099936661cf8d99059136de42d91409b63052464e4cab8ca632aa6d6c4bf016136a62b480ce85170a2c0c44da58eda191a3d4c7a90d4d119623283cc9b43026c0294d9987e60f5a6c6c2630df936261fb83d69afb06d40b94d7b8a1a11b41f84d75a35e20b26b8c4cd233645023cac6bb0f2a1e026b6c1f71ad71ac43554d6181361f2c3fa80529abf09a46aed1411aab46040bb4809873e1aec4044d4f92161aca6a0c4e90999345e472894a9a1b194c1e64cf5825e01aa679c6b10d4d339e329801907990c36364830d04bd32b68d784cc995700640c44c6187e610e41e44c5ba2a60f5a62bc4cd23760eca625c6d7049d31261d092a4986f11b42164b718afa13424a2c47307b124ee359890b11bd24c638984d10f3a15ac3c1492f8692491a495c1572499247e1cf9256922f01643f2491382b22dc2466c157119924361d29258920b059c8d949038f7236f2480c39f18c123e60ac8c5a91cf16e467348db8f6a368245cc7b72539220e16e922087670e5c1d9412b82ae04aa3d0c7b30f411e8e3d987a28f3f1ecc3cf43ad872e0eb21d8c39707610ebe1cb83ae8e831edc3a0478b8f6a1e2a0b9c16502e50f4e1cc83d287af0e641eb416f82ca05ba0bac16502e902a60ad80a881e70564079478d8f6a1e323c8c7b50f211e263da87888f1f1ed43c74429873610a2215c39b0855109e1cd8426885b0e6c21646b38f721aca439c88310e5211e441884690eb239c45c482591ce2092002c8750009217643a885c8ff321d43fc47ef90ea1fba3fbc8db0fed1fb646d87ec916f243445b48ad921a22b2427c90d109d210e4868842919f24ac46748cb9256232a433c92b10cd238649d88e091ab24ec46a48ab927622aa437c93b10dd19ce4a2867291ef241448b4815920a20523fac91f0fe923ce49888f88fd324c43f448e9925e244a471c92f11ed19ce480867291c3240c339463991e618e230ac8e90c29237e471861491bb238430a487f91be185243ec8dd0c290dce43f83728faf21f41b940058fae0012611c7c100b21eec35344cd873a1332268c39d09a1050e0aa8142828b05540a24c0982d245e2127c169049d064e0b38192831f059c0c7419182ce06421ecc39907b1051e0aa8146980b17c46e046f58f7a1bd25f1c1632299282e0098a0a859300641644be1873e36225efc39f1af924b60ad892c97bb0e7c9534b7b804649da5b9c05925652d662af926c96030b749394a8f89764982519c01123e102ce0b180b2815b058c05640ab82c602aa058c16301610f261cf83c8815f) (q (ReplayFast.packedGroup 6 0x3c033486d8ff602023e0c2b301cd1efe2be91bc8f7b010421647bb89d20ec2317c025034518ae8c18625a2de450230ec9cd25c112be007863f254910de8e283b0879707dc0e643ab801e04bc068438f861204921c5d17f02ed0e162ce843486fb1d4c5d2424d88b210ca0b8c50109b502e601283ee81171b1c32340598a1a134202ac7c10f7a12bc985808b07e60df402a8f0700b21a2c0e38a9b196628546928755086d0166045930b06fa192c1ff8ed880ab01541d0837d261601643de87bb0c5e18948d480b90efa191c187864b049a11ac751800f243502e6985837d017205c478288d11d820f2c73e808b0f7e0e2c1c286bb1e060a4439a8269153633945f9437d80aa308c24d80590c3a192c3e087bd0d16074c607846708720f2c1c7838b11e206f4236808b07e60df40b283ab1c0a00fc21486711aee35bc468880922fe3a4c7368eac8757022c1f98c2308da0f2c478838f071606f460784390c3a119c257864b06fa1f043de868b038e074c50a8cb30356332c606867106360d0c6bb824d01f60bec436886f126e251c3c786030f450df61c5837d1cc2373c0b3803b085219c474788d107560afc7348a5d1d1518761e5838f0716022c1c2837d1802281c607843911e20154611849b095e07dc317862b0c4a1874608803f1c1a38847028d6510622dca607c08b07960e3c1c588f1037a28541f98cb3095e1f043df87bd0d1e46a40e38d771a4a1d543328661181d30460b288f1184611b421486711ade35e46b28e9718223ba26bcca071d5a304478b4d6f91e2308c23684af03ee20c444e84270ad602e45b98eb49acb022c1e5838f071623c40de8a1522fe45841d986d71ac306d40ba4ccb82ca0e6c8ee920098b30e84629c01722b1304693c8c1098030ffc91a4b738356064250ac3f30f7e1ef462c86650cc23172503d30b0f821ef431786250c924b1c97186888fbb222c2bd80b5a35646f2045d30b095e01643e087bf0f7a1eec3178625016a01541e58a1502e202e43ee8c4f140e2dcc23586890c7a1c9c394850d227e022c7838f111dd237d42748441075e46ec2664b73940e1f74627930b016a05c405c805507420f2c02c87c10f7a192c345864703a61b1495a8a9b01163c1c7678e8f1bea0e6c134803b22ad281e3ee8c4f261602d40b880b900aa0e841e580590c5e18941c7838b140e11ac32586470d723c5c0e2808a940f12bc02c87c10f7e1ef43dd8689255e18f478b8729227e022a3eec0b500aa12bc3e087bd038e1a2c31e8b7282e3015450a86250c3a168c0b885a487f311b46b740b5895e1ef43dd83f91af202d21f2d2e9049d02d63e087bd07f20f942638c110c961a2c0e9838b07960e144688291256a46a4233843900aa02d425787bf071e0df44788217037a0afc01192d3140e0f046008cb318a61c1c6bf8c211996359436b87dc98a70e6c6f98e27007635821fcc3f918a63c5c9638d7783a612bc0fb83cb11e23a3c75a8d59835605cc8eb819098a70fe478c84af03ee1cd41e588f11d1e3ad40d5866f0322300e3ec88fe87cb0fe46bb8f1107ca314c78b43e587f235dc78c87351e220e9405a930b00b21f043dd86250c3a015460186cb0c8e192c96e8d59189e003c184800d0b52137c1f286a69ab33ba43df862f0c4a37d42358d5898070f2c7478f190e6a1efc1c7838b06fa23c475a92ed037a0afc0d58c029aef1efc1c7838b070a35dc7878d811e161cd41e588d11d0a0a447628269038a06d45f94d81895e1ef43dd8d798d764b1c0e3877c9aef02d43dd87bd0d8e1dec2cf9279074a1eec3de877b0ad601648d486470872192c6bb88f11c6d35de02c87c10f76010435388f108da3a5c77b84269aa70e6c8b54d2990ba3022629c64922e502d698580b51db20fe47838f0500b2314c78083a50d8e4bd473e86470c923c0c6948d19075e10e48d44d518526098c12e4d298e6a349e47e8cff836a19ba629c4c718234c2c31786250c3a46a405c846b0b4a245e1878c4e816b0fe49858f071e0a1f043df87bd0f760e2c1c2839f0c961a2448b8f030e6a30443be86c91d8201541e582911cfa09a466583b9016930463e087bd0c961a2c0e384ae8ea3069c92f408b8ea2022a1fcc3f90c5e18ac02a80b50822281e32583b922e902d61ee8c22811702d48f5808a8ea31f043df87bd0ea247ac3a98d511aa6198c60847518f7a33fc3a8866318a61d5460547518f7e1ef46da87551a910fe66948d79261612bc3e087bf0f7a1eec1fc8ed91e0a0e5c39a8a071afe36043aa87511a4e18e40e38d1926221a3a1fccd291af21efc1cd867107f23b941e58735140e47a4479866f11e245b474b43f98ce20e6c6bc86cf0e9e4c2c25787c10f7e1ef43dd86250c3a0e2c1c283cb1aee1cd45038d7f1b0218e43aa83f91a32349c2d481c706121a3c148843919961b5c1d64d7787960e6c3e087bd1d16059431c8d19075e10e4220868f03da37ca694c0550c9612bc3e087bd1aee1a2c0e38d289aef192c1d0874f261612bc02c87c10f7a189430e86470d16071c6bb85a309aa135c92a800707dd35e69858d791e060e6c3388e8702ca48048a788eb105e472c8b0931326323b7c32591750872119c215803b1bd54c663e087bd075e10e40da868f03a605ca989d30b1e0612bc3e087bd0ad634a42bd81c71e161a3c34584390c7a) (ReplayFast.packedGroup 6 0xe4a8ddc4cd23760ec237ac3350de94db668c88fca6d748ec1385369891e10ca780c65f004a3c041f8855908214d9e00e86591b154d9611983929203240437d5363892a10ca9b0c55b0e8927763f380328573008415c81a4936b130c05849a9825e04724bdc41107dd25ce1b1860102a1259e27080ce92c312e405949578136255c4b9802d12c125764b389b5135225724b3c9dd12ce01ec4bd49dd80ea26a44ee535f827203329aec20d072521ee0f2887aa4271a74909535b83ce1934346535983ce06129abc2db07254d5636092f4a677194440d487b839a073c6fa887aa64708dc04480aea5731d543b08a2ca4f349e40f3932324f2013c326933b26824ae29a9c5f30eee1eba9a8c36106ae0742964c5650ac20b22915c3592455343621980190ca6343421a92c90abe17c42e284b50c654d3e219920907da0fc491ac5ef24694d3616b8182a69711041d7533d83ce1934348532d8bf64b124d4c07900ee26a243dc01103ca21ec996933d03114d262bd91bca67f001c0e781cd030a062499c8329267d4d1e34593458d3a073299ec32926794d0e32b86aaa683073c0e6933f86a64cf611a8392a67749e400a933983120b740c2532d83ca004443d82dd03114c8e93c81e3265a4c8c1454f01804a3c0299bc09b00654cd62b2874ca667007432c821b03494cc698f8032a65f00540c0532d8c9a49e2995c5cd0c654ca629e80eca64f00941f8532583c6073a991c01524f14c8619681cea63f1fbc447531d8422069298dc8670fc14c661fb83aea6270b940e25311897202c293cd27902d205940b3821120bd49e60b2816902ce417c010816502d2059c82f92790cb20692985c2e301cd4bb639a8f030cdd4ba62f885f709bd4b861fa83b0a4f305a40b2816720be013c01082b90552084493c52dd8b364652969c1d106560732963c207047e073295ac1eb039d4abe17f813182620472956c6590d5d49e632c8e65034149ce262824524cf4bec057525fa41200942198f01246b15646df521ba422134290bc6bd0fc91c5e16d92d10e9a1c5c3f251eb83d6477618081cea3ab003c6f548d183da23428e2c455080a18ca8d4c65f004a46a28d9c1cd06a246c616b8e36a353068416b81d106a2399673281d0a34b07ac1c95199842219647748355039a00840d281a1055238da8bac1e9039d45b62368099012539960e68e3784760cac1c949d183c20e4a4bbc2d7072525be0ee81cc833300740cc496587b6127a3e0c15d02c21f02027c15d02c205940b3804f12ca399472e8f11000e1f024b5c15d02be0c2408e4965809e057c0b080150195253e0b1815d0331013e027839f129e254c8c6816902ce0084748494f809e005c1cf89650019013e1c4816302be0e0c1c6837b02ca013c4a7922d12b3003c8f9494f82c6057c0b489531466374a027c04f129e079c4ac4953802a057c0b0921692a344fc1d9494f8086058c0af86310c4e0e8c4a7895108d6012c4a94959a2da013c0b28e6b03a6138471b89d11cca187c0b1815d02be189c0b0816502d225dc4ae895912ae11042228e79086a46dc4b5831f059a09b44319297103e23e4095898101f603fc269896f22e70c2c2d3516d82ca39ac0b38e5d0c5a058c318801d004a37f4738840907ee026c4b94e3782ca39ac0b38e5d000210e41d988890fea014c4e8801d013637f24e8c16502ce39740b1815d013637f40ccc20f011d013e021816502ce013c0cc8e5d133f08440e649978cb638da4b2c16502ce008472e41998c4e18c423583a302d2059c00a864d03120a040cc8e90809f058c0af804f13a225940258996809f058c4cf804f009225da4cfc16302be267c02689588333005432691b7039a06640c2513fa37646f278cd199106139960b481651cc93c5e00b80ca9e23057c0b080ca9e1f1b2c26d4f0b8d161a3419a8f078ba61e6a782c3f50cda467c781d1d911f93c0632f83ec9dd308440e84ee58aae3b7e2fb86329db319543d387269d9f001c8a987e922960f5c01a81930a1a03c414980ec8fe7014c01987e90fe53b16364825e9d8319c42c0842c9d6b0e6c8a84709a296454c1eb870903253ab6364825c9d4702cc11b81cc9d2f0b6c3a64e938e424752747c55b0e953a2e29a86c309b53a1e172874c9d0b492c0ec4e7d88ae10ca597cb2f0096013c5374b2f965e01345264e6d848a02ca601c1b30cde300c0c94e698ab2159c0764e61801e032271bc0230a7a0fc20a2d2ad01e5027e41288e5013e0512713c5690e9938862cd84349c331b049054e0588ce46c26fac1cd06a6073a6f9c5c70b9a13726f5c06b00ca08f4058405580aa49ca6e7c055236536fe02a8dbe9a37015468d472f80aa1cba441c055110536d602a92668c670154319439380aa0e4a6c0c51707a535fe0f081cc9af301540e681a1034a078416b83929aef1c2c2684d738ad635ca6bac4391adf11b42194d6585d607424e6c9cd177d2d5e0808b569a9700dc3ea4d259a32246268ed1af123133966ba91bc99970ec4606cd1d02e92e0660683b296ff490c3d14b6196c22ecc07f8d30960b2c145c0810516fd32ce26985a498470c3c0e74c11903e04aa607c8f3123a19bc70c8710981b05949494c0182ce46925d2c1b303212a6e00a818694bb24cc3b44a159a320ec2503c53d057d27366a580ff16d923c635f864691a3))) (q (ReplayFast.packedGroup 6 0x35ce443888b22a646ac8cf8d7323791e562e387949d8f0bf40e7497ba77625ea484c39907ea2422744cec704d23a229e6c1172797172c09c53c985c21bbc3a653c7847a02ca9e2c03d00094f0e22b8434a783085c0e853bfa50248d493853bd82ce00129ddc3ef096a0fc29dcc6b90fc94ede3608782955f2abc1e95237a6fe15fc91b53b5886a12cc90453b388a20e129d8c6bb0f261e029d7c8f310514eb632984ff17b94eae453842c92ef0c2400a828104b2097c31e8819039e061c119835903c625da9d4c309039d4e9e30087aea74b13a47044c3b874630ea9d1c21304120e4a232c01308c94e8612f82d504c14e7e30c861b08220faa6d5c1ed25f60e7c23380131b56019a9ccc1772363209c12751ad8c9a4cfa8cec351031246c494a4ee5880a49526f7c4b30d8e37cc36391951dca13726ebc3af082e467a5c6c4f70a4a1362164c39f05912e061cb8b80901f39f42f8843489971aec3c986490efa1a843234095873a46b2046c08d0c4e187c04a84c70b4a168c0af815d061e0472046c09502c605740af81610ad6375c217808d233a13845c684cb006e203c9cc939712d6381c0648263023a0bac1f240b5816a225a407cdd70ad602540af8163085e2e340039399101d132e270846d099605740b0850d0a2e03ac6f78293057a0adc6e88dd3237a22fc463914b229b2174706480f82ba057c0b0939712d604748a682eb101d46768ce9399811a375c236809502ba05842b5939b000e4e628cecdd7085e058c0af8b8d23394e760ae8161000e03a2265c3d923a6132a9cdc3a322b14e669c987d0a33b375c046846d012a15ac0ae8161233a0a4c07593318a1a1f428ced39702be057408e82eb12d645340b08001233a14340748b21800e032a046c095011a2c849cc939712d64534998802502ba057c0b0856b023a0bac9cd80cd09c246f4463885d271a476a9cdd39702be057408e82eb12d645340b08263049e216c8d7939309a14e660b1815d03312c866eb842f164102360468dd7085e4da4590939712d6281a046cdd7085e2c8474c8dd702c605740af93311bb600e4721896b1d7604741758c9d02ba05840fb808d271a38fa503c38902ba0dec0b0802301ce281c0745397a72e00dc01e8dcaa72f372401c8df69baf37746eb52858f4e4a126ebc43308ae375a706d14523b635960fb8d649baf10cc21c809502ba057c0b0856b25b2383401b803d1bae372c4b5914d07fe4e5c1d74e0d886610e4316861f0c62189c6e48e0d007237dc4b5914d25fa05740af8161272f223c445885d235646f427080cd023a098c175824ea72b189c318861f0c5a3834021841107fe01ba9c9c50d01d14e4607380eb004614fa407c0e701d20a4c286880ea71f0a44066538b82ba058401082bd01cd4cc66ed80371c1d4c5614980eaa29b374c01b8e069bbb058c0ae8b84812b377404a8ddd229a00e401b9330a29b4c546ee8dc9007a45328f9d1f31ddd02560b1815d042e125404a538982c6057400f848f01214cc670d859d1bed4c560c78ddca3e71674721514d87120e0c1c6837b1bca16746e54ddd954e058c0ae815f229a385401b803d1bba39245198e79023a25ac1758ebf001e058c0af816100c6074c6aa8263019135566aa824ea29b2a9c01f803b1b9225660b1815f12b12e360078064970b006c0484b2182c62342586c3f700dd2a9e0b1815d0036085c047486b82ba05844354a818caa29f63618646902f057c0b191f2828704ac0a18821102d01be007806e949b03cc40587e0831f058c22f88d080e31afc12e406f82c605740378a59031e2c345c68aa7004e2ddc0cb8b85000e023c6e48071002e375c1c48383071a0dec00a922d072e013c0af8161150101be55380171bae29340c7938b14fa009c1bd838d07120e0c00a922d072e013c0af816100de2a063ea8005105a223c9c44a7d949a2c3400a8aa70012001c0b18a7d15022c8453a91b7151616f42a7914d04a6374a8a6c37b071a0e241c1922d0496215442987e922fe00cc0bb82d106462cde0a280d49643005c6eb801502be058413180cd09c22c8499883b096430dec1c68389070606d49164aafa62a2242553c16102be2a9c0ae8aaf27162c345908dd3166e15ac00380e90a1a203c6f085331bb60f5c8a68896a71705740af82eb01fe04746e54b21831e001c3e04b0d800e05740b0938c80df01bc6e48007129d063e00b8dd7000e0e240b1815d07060e341bd81611ba22c3400a922d035229845bb8b212716063c9c6c29301cd4e2e0af8161107220c468c917f27130ec40ba84e1270f098c0664b21800e058c0ae8b20966f05840ae8aaf02be047c57c81011b952c860fb8075011e3722586c389071a4e1a526c38902c6057c1c68161149a2a9c0138b21161a2cdc0cb9387802a06ea59bc16102ba001c0734b0d82be05745868163149a001c0478b3700ea37229c2c45f0d1e1dd421a538385b2068a991c4b926454e0616e82d503454db61ff873507624db433751c78022471a145c1e3051532ce2e285ef19654dfe2bf84d0a6fb11cc3e347f988821fe29bdc3f5233d4de616b8235032e070a9bbc397073643ea9bac6cb26ea09849b9c35502a214bc9b953758d960d6c071815126e717d426f53718afe46f28aec45922b94dbe2af855707dd07ce39887290a4e1d320f7c1f303de) (q (ReplayFast.packedGroup 6 0x1e9c3c14737886a1cdc0a1475b8f021e0c32c87598d0236923abc65d0c8d1cde90481d10e6e073a0dec143037a48240e881cf086a1cde34385798d4a1dfa2bac38907060e341bd84e109d246e472742fb8d121db435341bd82ba057c0908e4905f6073c0ae815f024238d41cd804f0712058c1c681d303ce38bc0de81ab02e645fc475841b164e012c53342fb82860bec2b8c7a7276d0bee0ae815f0242050c9d88e5107120e0c1c6837b02c2394c17d86c90f021e0c3c2879d04c20a4c76282630ae2393c9308915123a1c4c286851701d2008c721457182861e0c3ce815d02be04849d88e51232a137428684e10e263824474891a85f70e24316814327621d240ae815f0242394c17d8e491c6a39443a7837b1c760afc14d85790e6e15c439a8b468ae30dec3a7838902ba0e0c1c680490b6e15c42f085dd0aea26b45c88b7d171e393c34f8685011515c671d83890c5a1d2472985711ca11cde0b1815d02be1cda2bcc3890c5a050c9d8874902ba057c0908e531ca21d3c0b18383071a0dec3c1877f0d8e393c2b685750af21cde53d8a5510e229222bccdc502ba054c0af81610ae22a8c5a38b4316122d042aa8687013e0c5c59545719b8a01242b881e71abe38ba2b8c04902ba054c6398b7d0e6e31a217dc15d02be048471a81430712058c1bd82fb0f061dfc9db86c91ca638ec15f829b14fe34145a28687009231c217dc1430f3a1e9c17d87810f0a15c42bc8293245d15e62b8815d02be04847298143276239440b08ec504c615e4074850d0e26246c47492608af3392430f81630c62006c0118df7093e390c04d8473152d15c61c4862d02864ec43a4815d02be04847298e351ca20dec71d82bf05361cd468842fb82ba057c0908e531c6a050c3a7876d0d924f8471d829b1a2633c45c98b45064e170c1a082fb11b621cc4a0414382ba057c09081630c62189c72b8c4f1b963ba471a814307460e7c77989a7131211ac0258a10828705740af812102864f046fb41438c3e0dec53b87af02ba057c0908c4f1b96395c318806d0eae39240a1888d0ae2195c721849f08e6324a2b8ce490ae215e40368dc50c5a187c1c4816302a618c40b086570e96390c24f84730eb21d846508d3915d22a0c34b8555127634da3acc16302a605846588a9915fe367c34b85551276366a0a1c15d02be048472b87571c9219c41cd8a7706f60e241c1838d0eb215ec727888d1b2a394c0c58e570c3e0dec3d783890706189c35e86cb0f3638ec15f829b228a20dc8b781430ec21d6c68f475982ba057c0908e570eae39243388c4f1b9600dc53b861f06f61ebc027875903ee1abc66cc46d1d691d660ae815f02421d649078e2e8eb305740af81211cae1d5c7248671073638aa3abc15d02be048453b8e570c3e0dec3d7920903a2073c21a81f703ce1a1c2468e2f1c864fe43ab8d570eb21d7c6dc47578ec61d743ab4a7782ba057c0908e570c5a0e241c18627071a0dec0e881f70422195471a8a771de64ee47288cd91c9248240e7848d086a4f0c35281e71c861a147208e2f0c8e1b0c9fc8e4f0a161d8c3ae84e91a79336632a8ef307120e0c1c6837b073619c42bd8d950d86393a53bc15d02be04840e882111c6a085c6fb8c4f272e19540fb8dcb1cae0e0c3138cd91c9219c46c1839b07424ee43cd8d950c7a1b1453b81e70d161a744cb4a779c7639441cd804f0712058c0ae815f070638bc14882690f962e2453b8b3d239601dc02592889b2b4bd47158e2e9b0705740af81211cae195466c8e490ce2074410b8df7189e4e5c0278e43073211cc8a84cd98746073c21a93c303ce1a140ae815f02423904717862d07120e0c313838d06f64ee43238e510d861b14727850b1c760a44274826919b1324e0b1815f152e365c69a8b650eaa01240258d9519261a1c6c153f9873238aa657c16302ba2ed454b8075195d4fde32a93b8a7eb1b0c29884dea7e7125490453f184621aca779c38907060e341bd83a3074a4fc249dc231096224ea67bc5551de5050e7298247071205740af837b1c6a0afc14d8b8b19ee092c5a085e1069e0c7c2db8142a437117c21a4c118d7e0a1412f48718b6e0d0418c88709783486c215487185f63044438409f8682027a39bc34106321cdc04fc09f10e20bea1bec37d0eb61d545e0437d86fa2e729f8ce4f0af6392238ac7150c8d4fb60ae83db0cc22e52526c23114990506118855505a60c9c9f6814114994fbe94b80f2a7db170c2588912a7d705745ce815f069e0d1c05393e319e14fa6316815d05a20b345bc8b890dde3a1a3c6c62d071205744a689410f421c0c3a486cf0dce1e329f3c62d07121c6c3a553e58c5a0e243a553e38c5a0e2438e874aa7c3187c1c4837b0f5e0afc36487808f1b1e345df53df8dd21b9c06653dd8dde2d9a9edc8dd119e14729ecc15d02be042c082875b16352db60b1815d14ae08c45cf4b5582ba057c5d0810116a92d5e0ae815f16ad2dae0b1815d14ae12c42538b9f0d322e62552c15d02be0584552810115590bd60b1815302be05845a88b6d16d629445548b6905e20bd43da82d3046212c447689110d652ef65b580ff17794f5e07f85c3177d2ac60ae815f02c22ac407f8aa8a7ab0b1c75ecebd028d4f4e0ae815f0ec21d544e64ba382ba057c3a98b5796ae2e8a9e8c02103454f3e9de889b233d) (ReplayFast.packedGroup 6 0x18b41c4814127721d3417a434782be04b45a8831b0f6a05140ae8b1506820584554809f0c5a0e240a9878f126e24fc4a0924311da0b1c16982cd168a050c59e93e3014e17b43d088e50e06153c9ee8748828b057c0968b5102ba2c541a081611552058c52889a7013e18b40a986110c1612b425884a716c224545b2867f0cf61d6c59981410f1e250447682c705a62d140a186950e2d050604f815d02be1d5434c80a6825b027c0a08ab101fe04b41a3814502ba0cfc5c3833d1726058c1b78a5e86e312c49f8436f804e4de45bc434782c6057404f814101fe297c0af87b90f6a24545df867b0cfa2ecc034804b1b8504b60b1815d013e050407f8a5f044608c45c389150d36058c0ae809f028203fc52f8231122a057c1148b050cfe2ecc33e93d70eb60c641be88db127e207c096414582ba027c0a080ff06322ac40a9815f0706189c0a286050c1215242a7855517722edc0a193e727d2029c476878d0e9e4f4c373879a828b057404f814101fe2ac40af8145058e0b4c1668b9302862e249f180a7063e1d6c9eb93d311b624dc92183470bca2ee439093e4868f1e8438193e4863f18b41c186271b661ba49db879a828b058c0ae809f028203fc52f8319156218b40a9815f0c621f5c476925b121625048fc80291756051418f8347110217042de8b61243e2eda1a3c09f028203fc0ae816314be0c6430186b3122a0d1c3ad878f06fa1a6434d915517690d1e0b1815d013e050407f8a5f02be19f46098b04863f054c0a0831924b605143eb890b0fbe058c0ae809f01fe297c0af80a90092012c5828b610cfe4fc448a414582c6057404f814101fe297c18c815f095a12c45b089150cfe2c140248e848283027c1c4816302ba054c0af837b02c227fc5ce8aed150a0c7c1b7837102861edc2aa81410c924ec43c480a7069e17b45268d47028a34d434e869519464ee4323822300ea1afc3eb93d5109e0484101818b057d05160a9809f02ba2e740b18a8502c22bb41b881430f6e15541b7831f02be050432489ff27621e24053834f149a351c2f68145094e01dc1a3822918f619f43ad85c311ca24fc3c843478fae22043ef8129015105060b08aed06e2050c2aa87b706de0c7c0b18a8502ba2e740a981411a8e29341a58347194604840139379181505060ae8b9d013e057c0a0834f0696029c34d8ca282830dc40a187b706de051418f8163150a054c0af860f11da05044a08c7b009237a4034867b0eb6170c3c8460f82c22bb41b881430aaa1edc0a2831f02c62a140ae8b9d013e054c0af8229044631ec651878b0cfe1a6c3ad8d31014e170c3c884ad0bda4a6a1b8c62d07121d3432489ff10e50dbe0a2831f02c62a140b08aed02ba2e7404f815302be0dc416382d3059a04840a18cbf27c6029c2f6836f0dd21bbc3ad8d3b0b86153c3c888cd127e012402588e518f62d84258867f1a8d0dbe0b08aed05a6050c16381210c5a3a5a0a2c16115da18b43678145058e0b4c0908e97028505160b18a8506de31ec114831f02c22bb404f8153028a183c30485551826050c40f93eb06e505160b18a8502c22bb404f862d02ba057c31880291a4605142e085bd16c2487c69d414582c62a140b08aed06de31ec0a28c1286df1b3c18f8163150a0584576862d07121e2c3ad85c302820dbc1188d470e9a19fc0a18d310aaa012c59b41418f161d6c0b18a8502ba2e740a08d470cfe34c4256804b133a1f7c054807500ee328c34e8d34933b058c542878b0eb605046a3867f1a620c7c40e812c82831ed40b18a8502c22bb40ae8b9d013e18b41c4815302821d340a1478b863e058c542867d0d0e351c698804b0b821e2c40e80d48f17058c54284b10462353a18fc323063e31ec65f8163150a05845768389071a009c9298c0a8f13187c1bd88710f5d1c6604f878b27621b3c0ae815f02c2267438c80a727be05740af8b0b069e1784316838916ae2e8c2da8a0d0f1128460138b1e8f174ec4367809f0c5a0e240ae815f020a042c4ca8719014e1d842ef834313122c6c18d878b141b24dc92189cd8f421c0c3a549ad804e2c0a4c4c16102be4f7a48ac15d02be2da407f8bba90e74f94438c6b924151c6630f837b0f5e1c649dc4143813e050c6a4475b813e05740af89cc8e6f46240c941bd83ce072a0a1c15d02be2ef2090c09f02ba057c6788b8b02022d0204fc15d02be048404f8c4f1b95027e0ae815f0242050c1c483830c62189c1c6837b008606f439b809f08d60e7c325875b0d921b1c3608e3b1c9e21c44398915002e495248ac62d0c3e05740af816109c20f0426688c72722032442e929e90e718c4313846b07722a3c788487182ba0584286856d804203a204fc15d02be048439b8e49037a050c9d88e5107120e0c1c6837b02c221cc43886410c7a1b1c3608e4f1ca6027c73a91670ada4e4c1f984cd117e15d639a8c0e8adb001c0128e430a2e370204fc3890c5a050c9d8815d02be048439b8e4910e621c4360874906f60e0c1c686c71c9e39443a78dc502c6054c31381611c82142c22085751a5a36145498b5f17622bf46c383190bc215b42aa809e90e739443168627073e0e94720850b088215d4506487182861e040ae815f02421cdc72481bd27623944316838902c621c472987490cb2191c32586830e6a39042208c8f152a01245b148718286))))) (q (q (q (ReplayFast.packedGroup 6 0x42c54f82d30aaa058c52287b702a61d842ef8343025a2c6c2da831b0f1e24fc4a088e511da12b42588229161e2c5c33f8b04825b04241a180a10bbe1d84083809f020a05740b0815f02162a7c1698163148a1edc0a9812d0b662c3c33d8687162e2c141188317248904b604f80a10212041408581210686177c3b0810702ba05840af8a9f0aaa1edc0a98d168243057c0b1815d148a12b42588b0f0cf62c5a084c0a1013e058c0ae8aa50212040452b80290142027c084810102ba057c0908649276226c43c480a70bbe040c2db8107154a05744d7816314ae013c01387d50259042609093b1013e0284552804f02c605740af8a4b13362c2c08480291692050c2d985b10ae62d2c8c08347169d050e050809f02ba057c585804f02c6292c552810913361f5401480270bc2041c096c8fd0aaa1edc0a9893b0cd904860af80a1013e04840808aa5025a16cc2d88b4f02be2d2c0b1815f149618b43188029243e2d22096c16302be028404f81210202292c0968b530bc2041c55285550f6e050a096c16302be028404f81210202292c2f08107154a0b4c2aa87b702ba054c0fa82f5163e04b446f88e5115a24fc1a08b2d04520c7c5a5867b02f22d5c59987531102029c1a5869b16690d060fa815f07120e3433e8b571172494c59d431f82c6057c525862d0c6201342268029074e10445a4417983ea057c33f867b16661e3c5ab412d8142027c090810102be058c5258107154a0b4c3db815d095a129c5a58b4d0cfe2cb434c8229014e0d3c096817885eb027c050810102be058c5258027154907d60af85b50b662d5c33d8b4a82f3058c0af8a4b02a6182c2568b4b0cfe19ec5998b5711da25043c7412182ba058c52b809f02be04845b6822904462c145c1867f172e12b434d8178824302840ae815f161616dc0b18a57020e027c55282d30f6e054c09080a7025a05e425684b1094e2e5c5cf8b990cfe19ec34e8b0516ae2e0c191878f069a4a9a0bcc09f014205740af80a70bbe2c2c2db8107154a05163db8912825b0e0c313874f0f362e8a090c0a102ba057c58585b7020e027c55285550f6e04b40ae816314ae18b40a9863102862e7c34c8b6b0d362e6443e8b83116601e423f8029079e04820a1c1531275050632e92f4825b057404f80a1154a041c2ee85db17322e6c34c8b9f02ba058c52b862d0c624fb40148121881e2e52083c0a1013e18b40ae8107020204145d0812d1d0e028404f8107020205740828ba1136216dc0af86cf0c924ec43c48989014e2d5c2ef8ba3064e1e4449b924302420dac3d141218d9e041c04f80a1020a04040ae8ba113122d5c19385b70f2224dc921815f0c924ec44d88789014e2e8c2ef862d071204841b489cc82431b3c083809f01420414080815d174226245ab83270b6e1e444a0815f0c924ec44d88789014e1ecc0a988ed02820d24090414182ba26c431683890e961c7c38b412d8142027c083810102ba04140b08aad02c6295c0138b74820f028404f8107025a2a940b1815f1422292a096c0a1013e058c0ae815f02c2042c52289ad153d041e04f80a1020e18b438c8e86820f05740af8b5502162c62050c12d020e057c0b18a51045a2c9c1118b3904522cc41c4838d014a02840e281c303ea086c6e4410782ba057c0968b1502c22aa40b18a5116a205040bc807500ee2ce45b286a5028a0db418a8b3d063e050c2aa80f302be04b40bc815d162a058c5288075167201dc5b286a516a2027c0538107027e0d045bf8806828b041c0af812d02ba2c540b18a5102f201d459c809f027e05045a8834102c22aa44d3838902a60e340138b27028a050c3db82d310ee490c17a87a3014e1db435092f50389041e0af812d02ba2c5404f814116a2041c4d289a7009e0e0c313836e82f305040af812d16a2027c0ae8b15020e26944d3804f0706189c0bc836f8e9e1e6c3248789014e1d7c6fc417982be04b45a8809f02ba2c5408381611552058c52889a5009e009c59387d5105a0dbc18b8315166205cc59e8b0102f22c746fe436f82c2057c0968aa90282058c5288027164e00a45ae814502860b4c3db8b5102ba2c541a089a70c5a0e240a98631071a0dcc43b882524860bd41b7876d081e070c0e2865f25e90dbe0af812d16a2057458a8341013e029c2f6814685eb057c0968b5102ba2c541a089a7013e0e0c313879b0c921e2405385ed0f4505160b0815f0c5a4f7c743414182be04b45a8809f02ba2c54083875b05ea16fc2dd8b6116ce05040a2877f02c2057c554816314a22694027802916ba46041a3c3b51dcd05160af815d025a2c540b18a51028a2d941a380750d4a2ce21a3c12d02be1d6c17a815d0c062d4418d87b5162a0d040b08aa902a64f545a293e302860b4c75e414582be04b43ad82f50b762d9c0ae809f0b7e2d843018b5106361ed40a28b1506820584554816314a2054c03b93d5168a4f8c0a182d30fae1f7c45b80a90052010c5ae8a8f16b2104c1e7847a82831d6c0ae815f025a2c540b18a5116a2269c04f861f06f61d3c3aa87870282029c5b287af00ee19549dc8b851c3d0bd60af812d16a21d6c18d87b5028a057458a834102c22aa40b18a51013e054c1a38755014e05045b280770bd64f5467b8b4527c6050a0a0c74f0c3e0dec0ae815f013e1d6c0968b510eaa029c3d78655134e) (q (ReplayFast.packedGroup 6 0x3ee454f8fb70a624a3429881671bfa0e5c49492fb042a2bfc9808fbd1a322c0e338863895ff1a644d393570c292a7e2748a9f02ce0e5c8de8095117a458454283b295fb3f0c5518fc695db13847f48aa31fe52ba62be804122d5107620e91bc9563222c8d5888f000a46f4020857b1f552ab6184825e955314f4552c02307dd2a8e29884da953f18f42b5857b0afa3ef47cc87a7152b0c3c3c146df831e1b7c7e48ff51f7229de0d583f514ee07dc97d4a77872e457c0c88839126f476468c8dd68dbf063c36f47d382ea1b5433746df8fa61b7c31e892925f607dc53b8a9509c2284449b8e8b15333f540d58b7304d2475c0ba4a9587ea2dcc549d299076129de1cb8fb51f6e0fd45478a7726012a3e0b388871a32454c8a5863907ae4514338850d05261a647de46df9f5a3f1c0b28e010c7a24a449d8fbf04d21b7c53bc4e11d151b7e1fa8a5707621e9c36f888a926f097449b92508dbf18f431d916f11ee1b7c36e87850e661df439482eb0526092a52fc78724011f4e1cb8a5f14ee3f247fa8fb902ce313c97d830f03ee2dcc3e98fa694ef297c1cb84e91506313c97d82eb06160c3c0fb83e514ee05947e98f9d16e61f4e02087d287cb3f147df8f9b04d215f41f24a858836107c4614a839f5a3ed462792fb05d60c2c18781f707ea3ebc7cc8e3f0afa0a4c8de8699117e143462d4a5f872e297c7e48ff51f72400c0b3867124021f6453fd2fb14f707dc5b94a5f89d229440b292fb03ee295c0908a5f14f619c453b8fd294f73f6c53bc2690655297e1cb8e2a94af0e5c7e28fcd0ce229561fa92f694a313a47d68fb51f7a059c526c57b0ce20252525c3f51995292696c846d26f529166b29144942305840af80cc941b143414987330e59063e4d7818f00d127fe0e789cd9bea0c42034c92900d126c621c83b2935f313c96c92fb03da1a749c2432b87ee06a4665406988be313c97d921b03da0cac034835302320c424d6c3f71ae60ec24d3c1e923b9117622e8632934b169c04f499da46a4822195c38106560cb4034c433262201a24cac48d25b126264639370928302545c0892f8ad625020c7c18f125d250621c843492733ffc714893a925f24a431e8939125218f40e881cf04b608540f4892e927b0c2c627493b889a24e612e893786060bf4497c2a7072524a60ef891584160732461c8c3237918764e7861c8c5705a43154913873a32b246dc397230123363d9892e917305a494347f980761fe20f9c65b03e521ce01f937c90d705948bd43678c9a0d9a082c33d02090c7e114831e901f05a49e247df80264e523e4c65123391e8692f86068f23100c8e2478f872e1f2a3c6c1650fa91e2e1cc87c88f130e5c6d142318d7a465a0a1c23102851e1e1cc93bc8eff115c407475fa78e3a8a3add1a924311d66103896e8ea7128c494410b8dd2042a3a4c01d1b151c8632780170a1249520e0c6cb09bd06fe0e08387037d1c7e0f391ac8e33003c67a46ef82ba4662372c0411d811a6636092048c2b1b0476c461184224ab2307c5c311b5182e2b093c88c13008c43546078cbe4c9a302c363274d02e632f80b88c070e649bb45ed8aca3a1a2f5c2e71c4d16ee1cf92c88b6b156c74945ad898a39b22d5c64b1c0915261ab935289631b2c130444d8d96097a1bec3f506df1c24337436d89d20dae92b85171b750da62b5850d09bd0d9e0f38183068f07349bc825c8683059c1cb83f5032620e48a591d91a3247a48cf8417075906de0d181a5037206dc9ae42f5897202ba0fac3a10cbe191a0bcc2fd2745054e2dc844a828712c4054893927e104b62d686170b55048636282b704b9042e19a82e10f3618843a641098b921e6a083c32f0ee61e6a082c31505861f5a053c63b089e0f24050c4b50865027e0ae815f013e02840848105021604b40538143020e180c30385dd1622048458d831b0f1e24f4485815f02c60574522869927e22c5a090c15d02be027c09680a70142042408581050286041c2ee8b110d3e2654090876d0c8e1a0c0e741218706189c090414382ba057c082810b132a0e0c313874f27b204863cd86490f11041e0ae815f013e04b4053810701420424082816102162a7c2aa8163148a1edc0a9814306ce0cfc583817902422c6c3c7893f11ca12c434d8b168243041c3db809f01420424082810b02ba05840af8a9f0aaa050c1b3812d014e0cfc58381790242211c1b58163148a054c17a8b0f063e07d4582431f809a076217ac687039d05e60ae815f132a0e0c31385b50b6616c458d8b0f16261a843ac86e50f35050e0ae815f013e041c0508109020a05840858a9f0aaa058c52287b7028624440bc8b05062e08a4090860b0b6a16cc58d8b0f0cf61acc58b4121928205740a9815f0c2a1e3c0908b1a82f3057c0b1815d148a054c0bc8615095a12c4587867f162d05e60ae815f05e9050e083809f01420424082815d02c2057c0858a9f05a6058c52287b702a605e4582814305eb16d42d98b1b0d0e2c3a0a1c09f02be057405081090216054c08387b7020a058c5228161153e0b4c0bc8b050aaa050c58d81f58cfa24ec58b4179862e08a44764143820e027c0508109020a05740b0815f02162a7c169855502c629143db815306361e3c476893f046208a44728b17160a12b433f8b0e825b041c04f80a1021204140ae816102be) (ReplayFast.packedGroup 6 0x4afc5c18f9a97133f147e68a778ce22422034c63d09c21374131859b14ee01a45bacfc3068306ac0ba8341105101a631e84e109b6143426e859b14ee098c96c846d00d20f644488b17a2fe2a3e0d5817480d34b64236845f04c638041fa800f07a622448bf817703a601ac6fa806912520ccc5414a779bfa07b46278b7500d110ee06d826308763ecc7e18a5783560ffc665443b81b6098c58b843b14ee0cac0b28a5707ea313c1d882eb0616223c6948fbe88770e5c7d68fb91f6a10ec1fa92fb03ee2a3c9804b75925237d41948a8384ee0e4a05ac0db04c60e5c05a8a7b16ea0594541846d25b229dc2748fc71fe606ac1fa8175105220b48bf91531a32375c4754a7794ee3f22541cb8909d22a0c7e34b899f922a0e0d583f502ea294641d919e949345046ae885503a6452c8e181cc816b036c1318397016a29247d98fc31fd63fa40b281ab0f1205d4416917f235e23ac20d91bc949302d41318a4914a20cac7e34a5184c60cac0b28fc914ae0f960f68c4f18460bac18583e494933ee47db893914a22a0c7dd40b584c6486c2b580b514923f1c1958fea9493098c5248fc3035633940ba4a4987ee2d4205ad21b0ad63edc7d980b514912e1e8cd84cc88d30d6402a4137801e11a409b806a970701041cb8b331bf22df644d888f1bad2de644d83d696eb3fb42748fea88bb0d441c9445388a611725b6c63d0c762db25b5c77516d52db6290936f09b52dae197879a96d306d49b64b5586062d525b3d209276a3b7a154c02105524c2c0d14b658f4e1dea5b1c63d0c761a9c33a877a96c3223c1d847ab8c7e18f431d86190f561cc438b872696bf05840af80c896bb08dc058462582ea18944154b5784224b4a5aac2fd16aa081c1c94b5585fa07340ef839296a708443ad4b4784d22d1a06dcb4101b52d4689f83b0969f0bac6274b4da2fe458447481750762199c36e492f925e46f25a5c57d08552d1e5a38174969305dc4138c08968f069c94e9140968b0ad412e4b43891a48249df84329683003c31f92a2967b0acc12e4b3b842206822dfc63d0b7d2a7e1cb81651666480253dcfb909d23eda508c165240220bc0d48edd153e457a257c51712250d0697d914b14f5063e2e285cd0869036e0c78341095e036a2dfc53309b5063e0c785bf068212bc5084b398ac21d12599c04100092cae1348cca94233f0c7f68a111fdd036e270863f0c7a3fb427480db1fd52c9e29284f709b528460d4936c8f1715ac21a43418b7e063c1a0878b14212c6600780ce8f172c9c270863d16562c647fd92c302ca18f40d583f50f160a4c14d825d1fad2c665938b2b09c22ccc58c8b378fde23fa59ac48308a610ca599c00f07ee06a4598c0cf165b03c401a4b2b89c218fc31e80db1ff92c9e2749001164e29de53b8ff4964f145c96c921b08da15ac3e84b1fa3b246bc58dc3d908da3952508c4e10c7e18f47e484e91f8e036e00780db09b50d065088b17068206ac1fa83b1110e23cc1be4a5582ca0e5c52a4b1983560fd493643418c7a40047fb81ab06560d04134829304ba3f6258bd2d908da2c561fa8b11a5aa0ec2587c30b08992c0e0e681f703212bf61d892a107ad2bb60d48ab19dba064454fc1d3079528467e58fc907ea1cd41d8888711e633fa4a0c165128116fe0c7863d1f5a3eec7dc85bf1f6628442748fb7153314cc9464a119f6626547da8a110ce23ef462792fb05d60c2c0fb88571f5d28460b383970c7224ee68c93008b7f3eb47dd863d07ea1cd421d84e91f6e4a3428683d7087f224447181b30cdd10ee7dd873507ea3eb46fd8dff0b7e3ed449c8fb712760eb421d843f142219c420b8fbd233e313c44b82eb061645bc8c28fae94230fd40b3839723d2242447985190a220df433488df035e353a49dc63d0c76221c8a988f307ae467c334850d08da1ac43538c4f0a92137a49cc3f506d916fe1fa8413149222448b088e311d20eb433786690db206bc25586b30b7e47d422540db81b6033a36fc59b1c4237bc904418f8c7a063c36f8a9f15622a645768afd072e24a462792fb05d607dc10a893b035624e449484e1072e18f45088aff22be19c426d8ffe927314c449c8ffa95fb138457e4a9995622a645814b0b8b8a18ca54cc165072e24a462792fb03da0bac0fb8215162224ec54c8e1f1ff614c458c4a9983ee24a41cb81ab161e24e631e85311532457c1858671127124ee31e8feb1fda383c49d81ab16163f42588cfe91fe614c4587cb1725322dca581cab1072e3f147e18fc70a624c0468c8e0102ca24a497d821515fe2c0c7e64b059a320eca558cc4f25f607b40fb8215156213a42578fec95630bac4948165072e2c145878b111562387c58a8b19962e2bfc68c8b0320052ac6175892902ca0e5c31e8b15162e223c445885d23562ac460491bd1c0e15ec57f8fda95632ab41858ab0962f24a431d83b3076210e41f983ef07d2001c24380b100cd2c5628684cd117e2c4e8a58b72962324a40b28fed1c1e2c442868aff149a3fc2588c2eb02ca133448988c70ce221747f88c0906163f42587c9291c022c3c57f8fcd0af644fc9804b0f8a1a1334583c8bd22c24c02582c9290c7a38547fa8fc503562c1457f8ff9160e3f4c585c26902ea2c268bf885318112c1e5568fa326e247440c84b058a1a06448e884cc953f18f47d68fb51f66))) (q (ReplayFast.packedGroup 6 0x2a2973c65b27714b560788966a593259c26652c387460032959c3a122d1461e0c4918703094ab62489208a54f082c1c952a38d7619240fa529f8f261dea94ec21725f63d5a94dd1b525324c02949c64924494a262469270a50f0ffc0da9336a4c319443ab525f8356400292dc64920d1494e2469280929f00444a74749803a1d22927c1d305d607223adc0250eb5316e2748c5a941b13a413486dd099a28348a0492f918e223c4974da3803e368a923c025231947c614d91f0a4871e4c348523da3b231a2914c5ad0125487e07880eaa41b0fd41b5520589d236f2086c10d09a147d61fa8ab1181f476468c8c0e9a6f145c14d8d37176147c669b889a883b0e5c31c841d1bf147760f38c22a3af0fd40d58832970f145c5c391848ecf1ecc3da8766a3a7145c26651d187ea285455851cd808215f445c48219042051a682c3971a0946768ce8c4f24361724083519d83da4672751d16f126a093c75187688eaf1ae43ab51c5808236ea8e1c7d915d92e6632c8b98952b2a542b751b982ce059480251b3807e00dc7b351ad83d60bfc0e747bd8afa231c45392470f7946a60e98db39b66073a8cec45f0d211dd60f68c4f2436117c3ba869099630e5c6584857989e4bec17581f710ad466e6278f4aa30f098c0d39186948b29148c2519983da117c34651978f261bfa3b9c7730d2146260f38a1699b318e48d78b710afa010466c499f83ce267a8c0d0930ce2427a8bdc041007a3fca8b5c3970fa92d2e2be91651695459e01e8f289e7f3cdc3388f3e9c0b196c7024c0b84c6302c37e4d9789d2365a8aad1ed0a3d33662868cd907e14546274809496a315fc5a849a586f6189c1c183111349453622d858f086944fe2be90d0a0034b9c0b940d381a61d027ebca9924063e3e0e981f71ab136363998d8c90f7380443d8f1e9de700ec7984ee7807e00ec78f499da712123c4ce93689dbf079450b4ed98b0210aa760d38100a9253e43d81e516e91d6e4a7820f0eb53af637f86f705c23a3a751c7851d453ac695986fc9d47098c37f4e9383a6308a743c53d11313a1631e863b0a7a1cb2736c1610c4e0e0c0af83890c5a142c9c74e558d021dea6d6d2fb1b5a313a728c3ef0bda1cb2715c3ff11b5389e3248f8e9c3f19247e44e1589321224319441d9a3246bc20e83b287cb0f941d94e0d82ca36ea702c5371bff125c1f848239046183a6f7c5a1086937a632490cc952b1a942d08a94969f2d3c6044c5b9b2a316a6e4c0391e49371615183929b8720e40c94dc182ce05948314dbb872e37e25ddc3972391086e24d821b26ce2eec0494db99a32316a6d9c1cd1b5b0bac91e4da5a35e248a6d1c48f27124d3a6cfc8c7111e365a6cdcd19235e365e90683b099cb0e5c01e8ce49b2b34648d7892f925e0eca6c5c82723b52d2e0208b4a9b0f01042398bb7275536162398eb11289360e18381d09ae7192c326907e9adf22b446f4d578c9242ea6a7cfc90c9e3f026a4c42109a1351e10b92fa9a7746f4210919e991f0e646474d398c9a401a67bc64d19ed34d63268d349a6f1f648a64d358c964022698c03d1e7134b6324864d213534a623691f09a47192c7ba4d1f8fea015a689c0371f3134463258f629a0b00e40024cf78c963d1267ac83910b63832672c1692392001421c88c7245210d265fc4e925c132c601c87d4995b1fec03f4ca390b6093a650c59b2411316e1348c5a949309a45244c938b424822647d293263131ee0d48c73a5ce05d25cbc439172d31a621c8d6f233d316e416885b2731304e1fa889b111e303e8cf8d752631302e399866e977f0e649814bbd8c7612549e0821724121ddc3574ab1835620b441c8ab0977709045d04bb980f645125dbc39927892ed63d386a89767098c0ba4bb19136231c58d4bab853620ca3a4c94f0c76083c3d2874923662c725d1c82f10ba4e625d0c1a1034a0b5c0e24b9f8366417a5cec64b21011f4e0da87d296a313a45a84b9b87fe06d48e64b9985264c725cbc46d25ad2e3e8e984d096ab074c52b4a7b887229ea54cc30b039d230e2be8041118529ee1f983c694af085c0e647c58f8a4c024cad209086615ac21c895087cb493c444414383d23b1a06dc1df039d01a606d806907ca050a3efc4e1199516fe2f892ca87cb009431d93810c7e0f943ef800c87cb313c1948b550521050e034863d02862a6406d80690286098c5cc8a5702ca098c1cb8e011f920f945a68fc510a623ac3388fcd189e0bac185824f1f7d0f9696c921b0b1216fc24584f7172d050e06d826307ca29ec5c781ab02ea20a43f488f307fe050a1f2c0db00d226541318b9907ca098c52b43e582ca0e5c7e48fc71f8a2d34475867107ca3f325cccfad03660ffc98088870fd223cc0a1c033028619b25cbc4530c6612042194b958c7a0c0c130835903a12e4e17e8331039d2e4690484330bde171c2d34b8f9f9213a47e34b4180c636b40354069968201a25c5c2910666032a5c4c2e10e992e0e1ff81b519952dd60af816300c529de0938110887710cc2f885a686830ad40cf40b586620ca40e7406981b6098c05a843b00d22dd47d94069970601a453b826306812c4e5478b13105129de31e84e109b614341318a7707ea0f5c44b916f189e0c2c175824f1f5d29de7da816714ee3ef25c1c0690c7a138426d850d1f5a3f140b283f51712) (q (ReplayFast.packedGroup 6 0xb0c4309279060608b402781650726077409e410593e602a44f882c3020a21a442780b6827b04f44ea40b7813a01b40b38217040a278a054c09d068a085c4f1409da4f2027413e80a904f608b2054c09d24f20a0413e82290152013c93c83030726027405b81c704ea19348d3429f830618f412e427d815202dc1ac804f24f20274117826d854a0e4a117c2fd264908b617e82588453096493c42238bae04e204ec0b702ca059c04e82111f5907f6320825c83d305940b483210da64daa09ec31d04d9027609e809c83af09f41c9414784ee49e209ec211016d02760a380b7015249e4027813d137a075c4f9809d072607a4184932d258a25cc50f85ff145e286c1a4870b067e47fc3f1894c83d327cc93c816502ce098412c86c50d920b84835860514521c1c517409da4f20bf40eb81cf24f20bf44fe837f13e605940b38e5f1cb6051c04e80b7009e015442f89f083af051c0549279009e07a41c982fd24d2075c0e741e9854a49e20ebc1e9024602dc0549279258a0adc30d86ef015e261209ec147016e02a493c804f02ca059c09d838f237204f40eb82a507260bf44fe80ff13460ccc19b833b1d8a097c516906d0c7a1d54517869b0d15075e93c813b071e46e40b281671cbe396c0a3809d016e02a402789f303ae0bf418581c70726275416081c910ca21dc18e8325064627c451689a304f2175c3cd41d793e605940b38e5f1cb649e4027816913fa096491780ff20da268c178833307260b0498d829e828f02dc93c816502ce0dd4181835f06b208341b089fd071e26f48dc8a2f01fe268c9178617257241b204ec0b702ca059c0eb8985045227540fe8147041a3eb404e81ed1e81051e0eb8985045a272405b822913aa071c0fe8147015249e4027816502ce220c1c981e904b2065c7d6809d1e81051e93c82dd028d07f60eb89850452079c4ea41d781521034513822b045e27544e481d703ca02aa0ebc0b7038e49e402781d7032e0834441825883af02dc0e380a924f206ec580814785ae096205bc9e3016e08941118a2705f2261205bc9e303fa02a493c804f02ce051c4c28319137a01d40fd884d10ce02dc17e8303072607244f982d705b22724013899283930b04082c16902ce0a7a05bc9e302ce07f40a38985063226f403a81fb109621bc4249279071e056c054804f02d227f40eb89a3020a185c51687b5063621dc16080b70725041619b81c8816f05a44f181fd063226f40b38147130a01d40fd884b10de27f40eb89a3109e212493c838f02b60dd415689f313fa185c51687b50636041443b89f1058e02dc4c946178bae313c09c42ad93c607f40a38985063226f403a927902ca059c15681bd1f590c664f181fd028e261418c81d0867f49e40b4816705820a9430b431983fa02a493c804f02d2059c18482fd06060e4c0a882c1054a17fc4f98a1b053e01e4434884f03f507f693c834d067e0d2c51789fd137a0c244b9414793c6059c0a381fc85f302a49634245a40649e20a3c849120e02a40a3926683af03fc18c82f8828f128426286b3144d02a693c821d0702082c0548985048a08f49ea8147137a4f644b985ff0d59051e93c93d513c6059c1a581fd25f627540b2884b2496051c4d1832303ad051e4ea81650272175c516832503ad02a610589e30702087493c8167028e272411d824313aa4f5451380a9137a01d41a581fb10a220144968043009201344d18a0f104b175409c447f859621da0a3c1a70416278c10e927902ca059c1bc847f1f5a07744ea93d5015226f4701814688ff082c4f1927900ea26f440c80a886f30084159819c828f051c0138875132502a610589e306f249e49ba897302a228bc2ec85ff0bf611fc50d8a1f0152268a0a3c15b02ce01d41a581fb004e21444248993104a21dc0a382c50bce27cc06e8a1e90eb0c7419189f1016e268a30bc29f13e511fe30b8381125204e2054c4a7043a05940b38079069a07f4428884f100a21d44a480a908fe47fc024851713aa07747db53dda4e6419a9ecc379046e08f40a893d5861207229e9c0b112521d7a377c61902ce180437785fb145e287c9e993d4a7af1b1490553d59f96026c7af53d38e061c143858a2925a227ca91bc245015d371693c830b06120bac0b2800102ce371409d937512e61bbc83386af237241b491b86550cae41ac939c5171b8137160b281671b8a00849394dc582ca059c6e292739f5a49cc4ae52c7898a499a6e2d27906060bf402792c71b8a4c423e4c7c904bd4f3e35e84db000e193c9c253c98d7a13729dfc35904720e4a6f5c5650e891ea632b84970f51021e03284b9010e37aa9dec68d0d120ce42e7879aa76f19049d5c43509ba137c2e693a78aae2d9a9ccc5c50aae17bc3195385a70a49529cac03b088210aa9c9c2d505b61be29c7d23508aa346c9045385879a48d426e532ba4aa0f242ab932aa6fb0fd46eb4c0d981a0eba9bcc45907914dde0e993a8a6cf13a44974a95952a324a99dc65b26754d7614792949b2b13a46ca5357892a26529a9c12f16814d3e0f38db280d3010c03448cd8bca23326c2c03f1b09086e32b821aa64f0e643ea4b3387362cca45cc39d11714c761cc93cea33b18f48ce52278746489a145c0150515022e1d2808aa623196498e530b8d862d12554c65b15511f0601087c0a6070e8c8b452f7900a) (ReplayFast.packedGroup 6 0x49e40b385d30b9e10d408281b683bb49e40278976839349e4000856b071e0c2402782591032073c1af8054827b49e402781c903ba078c1c98303027a0d641408228827b04f493c41c9a4f208bc93c804f153a073411c83930606073a0dbc1b721ae407c2c090ca836f06dc2bf857b203906de89f9024820b1b2c26e40e38d964eaa04ec18f274d000693c809d020a0c2418581b70002038c0ff933d000249e4082830305fa013c106839303ba0c2c04e810926820722106c001036e49e4082830b05fa0c2404e8275041a172408485a70ca2079c9a68146841b49e4000809d020a0c2418581b701c64cf40ffc5c7085e16a2071c001036e49e4082830b06060bf4184809d009e07fc106839304ea051c16b80e324f2041418182fd009e08341c9809d06120c2c0db81ff000209d40a382d9039a07949e580c9002a0002106c27d24f2041400081dd013a0c2c17e820c84fb25bc000421d8b8e16a2106c235047207240848a9c83930a0c3288182800349e404e810506120c2c0db820d03fe1b2c181800102a207240b281671f5a0bf40278637043a152414f820b07260a9412e827d05ba0b7c01180eb1b8214342928d8520ca10cc91a84531e8202ac4ab429f9b8a1ab210ec22d24f1083693c8105061206dc00081c902ca059c185906d23720274236821d041a12348358dc1053e143429a87d120cd0a7e0e4816502ce49e404e8105036e0c248dc830b20da00041818151043a08348358121056e195436282fd009e1cc407586a505be27440e64271856e1cc2116ce8b0a6a0adc62f8120843b49e4965812d0b523c3c3118533093d0836236804f02ca059c24684831b82479483385890c6649e4365816502ce149426d84e109e62c548304001842e0002102c6550d5507fe116812c800307fc0e481b724f204141858309013a006c04b846d24f2059400081670c6e126c24a8dc1259604b483286cb09b610b42868dc683ff059c0b29279020a072418491b906060bf4175804f000218dc09d81130036205445181ff054a0e4c0bc81cd047a024c2368495085a41920ffc10524f20c2c184809d036e085c0ff8147025a169c24a820483ff49e4082830305fa013c0e681e1150507f693c8303009e0b740bc8e64839306dc93c810506060c2402781c902a20acc10780b70f4a19040e688831679072693c810506060bf402781c903f7081c1c982a300420aa413e81fc83d309dc0a341c9a4f2041418182fd009e0acc01080e706f20b8c0f441b783f6041493c830305fa013c0e692a7036e49e40e482a5028d07ee93c81b70392051c082809d0be217cc18182fd009e071c356823f04d90726082809d0be217cc93c830305fa07240e39279009e1ab411f8a82839349e413b810524f20c0c17e804f122a0e4a0dbc1c903ce07240fd9279020a09d40db825d0392013c93c810506160c2404e812d074618f499f918c83f7041493c81c9036e0c0c17e804f072607749a08281053d06de93c830305fa013c12981b705ae07a671b9340836f193454d40a9a4f20c0c17e804f0eb20e4c151927906060bf40278759072609d40fe927906060bf402781b7000e02a431e8255267e061c0e381b91cc902a6027927905fa0c0c12e82750151072693c809d0bea17bc3d8816702ca419c93c810506160c2404e812d013a17bc2fa85f10c3649e4082830305fa013c0b28167026237040e4825301de03ac00d82df27a63eb41c9820b12b9072693c816702ca0414185906d061246e472f8e5b013a17bc2fa85f30c360c0c17e82eb009e18dc090906b0a2e479426889b9144a27bc45f88c1069e24744998769039203bc14982a50e220e4c167821d03d107260b2816700363eb49e98077130104c60118b42820b027493c804f02ca059c0e881c9041a0b1c105821503f60e4c13882b720d604142f885ef0542113412f9067039e190419c927524e60bc2082c09d03a207fc0e4820d02ce05941639279042a082c02781fb072609c415b906b026204148338b93089904168dc874f24f2131c09680b5020a11b424691e51b810bc62f985ef144628943aa89fa858f07440e4816502ce083493c804f20da48bc762835905aa0b1602a8a98841b49e40b4c1d1041a05a2156d27904ea0a8c11441c9a4f20ab412c8359039e07740e442ad850249e2150cb9324f109f6152827b85be039a138cb9304b104162268ec5020a08b62d382058b8e10ca0ffc1d106be013c10581cf234a07ee93c81d7854a09dc12c41c9a4f2013c992839304ea0a9412c4169809e0acc010820704c20964320938103ad04162268ec5025902a63ac8392813b02a404e895500364632071c1c7265d02a604e821724f202a415b89e324f202a40e4825313e20c0c17e8105013a01b4027816502ce41ac0e68169072608f464e80e30382287c44c93dc82d305940b4816705820b6c16b8a29139208840ff884d10c21cd413841c9a78202720cec31508fd041693c82b3015302a408241478d960972054c1470152027493c804f17264e8a09ec30303a102a6054809d027a0b7493c804f03a20c0c732413d93e6278c1a2806d24f205a40b389c904420b140fd884d10ce0a8405b827724f20a14381816502ce1d1c8348735145102de00e819c815349e414089f3015204f442680b6827b27cc0548867039227cc114816913e2)))) (q (q (ReplayFast.packedGroup 6 0x14d477a49d58c3e05740af8627013e04742d249a382ba05844d149d1804a05740b0853d01d127260b18161182a2bc40138a86937b0ff41ff8ed29373454c42c49a3856e039a4c9c3fd130b1cd46014981975a25be490869a87f307dc1fc495d82ba057c08f4957a33e001444d49558742195c90a494982c605745398cae922b11cc8cf491381d2134c06549098c3e05740af8627023e047418785a2920f0e641cd8eea847316ec4164001800208e2475c0011a950866000821891b700048be44af800212ba20ec0010839230e0008d049163000465848a18002297a444c0011b75220e0008cd890eb0004526487380024712437c0011c5521a6000915090cf00046c3486580024f12428c001191d213e0009156909b00045df484b80022eda412c0012391201600093268f8b00043e247e380022ba23eac00111851f3e0008b328f97000448447c980022a123e3c0011bf11f0e0008872812b000404a47b580023ad23d8c00112251e960008d5288530004214478f80021e3a380c00111411bc600087c28ddf00043e546b380021f3a34fc00124011a6e00091828c73000447546378002453a30bc0010c7117fe00091e88b7700043ea400580020012255c0010f8d023e0e981e70956023c046842f03da0e5c21c85ff0b7620b46be45ff80020e240b1815d07060e341bd922d25d62e146fe45bb800245aa2c3c3f708a512ae1d386310c4e4b8a047c1ed011d0f9e1318b5e84ab1b045b2408f813e071c0f381d30d0a1a1c047801b011e48242368397087209541f384ab0a064b5c707450380024baa255d2d71bb5095604f815d02be047c1d183a70c8e12ac1d3838306f60954188408fa4120e8c0ae815f023e027c1d3843902c60e0c1bd808f258612ac18882550e56140c90585868a070dec1c1809f02ba057c08f8311074646dc14281050a05161e31683890e960e9c3188411013e0954236815f0c4e058406686f909c2142c0e0850d07c60ffc03783ad110e22248a987f507a636847074503874e0dec1c183110c5a05740af862702c2142c066825301cd0956316815f0c4e058435f82550d964be2255c09f061612ac35d86c71cd912ae904872b0d3e1dea23fc015051e2d7a234c02d14810de60b1815d06f1117632d91ee88a7000446d43e580022eea1c7c02525110de65d3837914e201ec52c437982c60574378436781ee1414065435d8a06141c319435b80464ca21a7d3011a4a38221a0c6c504b90cfe17283378476070a199c5bb0bda2e240ee43258d7e4922190c5611b510c6e1fe866f1e060f5a18cc3f515f90be622083e485e319741a042c78e963a3c162c56109b50b0e0d1823503490ae62ae856309b50ab62ad8b8884831b145a240b3848202ca154c35b01d90a9e19a879a8547006c07642a18ede1eba14fc2c3049209ba141c4b308d6174c345427d882a16cc43f88d50b0d09d6326818484db194c0c2405d80ba2092087c57d021d096e2629236848b0c140e842399a96370a117c6bf05061f220b2c399035605941fa92d71e0a467c588889122a616e48bf8175063a4c74023822f083e47a2117c4ab0456112c458884703b108a616a845c84330e743ea420f8d6e3c2a103c2d5153211a490141fd8f264ec43be85f30b8a16920fdc91d2296454c28b829b1c3a495a0f1c2a704ee09720e4c2190571067e3f68d19006a4b541d84169857a4f4209ec0c9019e174409c40e38a2e2eaa05bc6bf04bd02a610a92a6809f013c054857d0afe442a054d1110b024412027d03f207215ec81b400182d202a4000856b24f20c2c3648783009e02dc071825b06ba073c9b281d081c702a412280b7015200042b5927906161b243c1804f06c20b1205bc0a924f20c2c36493a08153000493c804f02ca02a409e80e3016e059c0e4814709620c0c0f1819f24f207240b28001015204f405b816709620c0c17e814701c6013c1038a8283c7196407141c9a4f20acc071416782ce4054807857b2019059e91f85810afe424a05bc0e30cb202dc93c80e302ce00042b59209027a072493d87b083930e8c58e87490e0105a693c82fd256902de93c80e302ce02dc320816904ae072401081a4839300042b592090bee04f493c80e302ce02dc320816904ae1e940a882fd009e07ea0b4d27902d2038a0b3c303246502de0279279000215ac21a8167241217dc071813d041e07f417082d505be09840f181c9016e450c0a8939083fb038c93c81fd009e0e4c1038e6506f1083e59e927883fb0bf405a825e83c7157493c80010ad648242fb80e3027a09741308303016e05440dc40b7841e07f405b41c98f5e1974108819f833e220c0e641b98042039a0b3c6cb0371038e09e80a9000215ac93c804f02ca059c8dc906d0b0215fc83280e320cd06e60828df3274d04f6000856b24f2013c1c7813d037207241ad81e300aa4ea20f1c81924f106e693c8277027b49e418480010ad6048c1c7804f04b20d6c40c81cf04660cdc13640a9a4f2013c4bb813d24f209d40f380a905ae4cba054c1e7027a02a40dc927904ea00042b58167028e06dc90481cd0d3a2a720eec01924c502a605482ac837349e409e827506fe07743cd81e70c9a078c0dc818283bb49e409e86bf04ea0d9a09ed279009e04f40ee920f05fa0c0c1c9875903c61e6c106c6bf05060d9a0f1c0010ad6) (q (ReplayFast.packedGroup 6 0x3ac07384d3164105f6088848d018e18247618111241202342b5802302ba0584074850d07cd05168a287cd07ad044606381111ba6051475d88171ba6004c0be8eb6828b031c75f8aa71c0e00fc0ae81610c12008c76180e9121214345138e3a8223031c0888aa71c0d0446088856b018e3afc01d861f02c605740af863102c201b40a28e3b023a242418786091d9a3aec24f867108e615b421680eb01d2227c149802122a6452c748819301361a948cf41458222031c75f861f0c4e03ec2d2856b018e182475d8473028a22541dd4145818e182475d84730076472c213844113fa3ada088c0c71d7e00ec0b1815d02c2027c4ae82eb1c76281c748802103720af40cc80e905263b24703850d14521824761857d16e222fc460891d1026472c0888113025204fc108894908da109c21e804b0e2205145214a2982ba031c5038e9102c60664703895d1c763afc30f863114523aea503c0c712ba38ec75f861f0c62062c5038ebb154e381c514c49f08e6026c0b1815d02be293c52d8101152d289e2be83e6944b094c5af4a23a2961c0250fc89712422eb250dc95313fa37f48eb8e0a93e3254c4fe8dfd0656382a4f7ce230a2e383a4f1c1a902dd0f9e1ce83e6939301d403c8bae937b254c7404907a3561a6a352c02d147d0fe600d816302ba32741fc80908c23454c2ff456d8a1a031c3048d851d7505f63168631079e05f21f3c9f109a105f62048b0c818f05f4063860902ba05841f3802103720af407486a5052614342b68e4300da131c30f863106f625748f9859f093e1ebc308456d9dea00f42b6806d0c3e18c417582f7013e3be42cd8907093e203c3088925229115b68ed885b0b760e5c2b646a582c605740cc8e0e8adb27f476943e7818e18240be8e990d4a26f4063860902fa3a64352856d07cd26f642a8913a29646d2352c17d018e05740b082930536278c075437982c60574530807716ed05f61c48a1b018e18241bc8021137a05f40468399048e05741bd81610d4a14340758293057e3a2c27085bb000a20e444783b112250f9e1f39140922746d474a46a59436031c30489bd02fa0234203c39913dd0de6063837902fa05740af816112250de6063837902f90f4e0b1815f165e2d6c543804918fd0de60ae8161000e039c9ce84d3052602341cc815f019a098c0cbc5bb1b6d05f61c1809f048e0dec4ae80c70622465429a850d0d8e0bac50d8609074a0e344de8197241210d423683d3112e45bc0be8379039a1a8c3528e550c8d0de60478ee3230a3a520bec6c7074a008432c82112586191c0d0817d1741065e0638609143626f4318862d080e0e0c04f824706f6257418891950a6a287c36384dd09c214341d2861f02ba058424f8a23004206e40cb83791372221a0cbc16302be18c43138197038e00340378043165e11ac4e44a23818e0dec1c18247013e257418886c7232a14d450f86090c3e18c424f8a1b137a1374270850d07ae224444d91610fb20de40fb83b11dc63aa474a4a1f848e0e240b1815d06f6058400d819923f50de64de86310c5a101c1bc83b11c15286e06389fd82be058427f8f1693e713fc745472388ae2f822b6c0c7048e0e240ae837b02c2001c9ce80e70a6a0afa1e0c3c109b9031e12383890706031c2b6938b13fa005c5af872313e60a4241ac081106a0642507ce1b1d4a0f3c316861f0712058c0ae815f0c620e341fe840f038606cc5308b77013601dc6f08c171416127a4f9c389071a070c9ac49d18352269611c81748e4b13a4525472387120e0c5af89fd0ca60a4223fc9f3181111262aa811f85a611243a040c7818e0f3c123862d0c3e05740b0811f08fe1924005887088ff11fc35c815d02c2039c07487250c921cac48446f3a5ca1c022b6c247018e0f3c316861f02ba058408f447f848e031c1e7862d0c3e05740b0847f023f047c9c8447f848e269423f800b0c92386223fc64902ba058412389a501ce03a4392922702ba058412389a501ce03a439186bb0c3e189c2d2929e871f18b430f838902ba0dec0b0853f057e03aa08fc62d0c3e0e240ae837b02c214fc2b682be818f286c4e882470c5a05743188161018e008c50380e701d20a4c286811f09c2142426688c710ba476c17589d508220e3a08fc65f074211fc123815d02be18c41c681610196033400b82632282216c8d784d10ad6047c4d292250d761bcc7808ba10d4a1dea063ca1b08fe18b430f815d02be058473880c701960334003939d04c6039c29f8293057a18940d48e98818f286c23f8e7113a213842848ed3018e2d7c9ce850d137a46ea063c4e1073a058c0af8263018e283c010801b1d32383c0d4878902ea10e4416806511d6376a50dc9d1048e0e240ae815f07060dec0b089fd073e005c0658b5f09c2098c1488653141e008450d850d01d60a4c15f914110b646bc8de856b1c32047c4d24a1b899a231c42e824f05d6027c2b5808d1171283e0ae816101ce03a4149850d1ae127ee8de89f1800a231a4e8c15d02c23bbc4f889d1052606e24e8c9f113a227ec50782470c3e0dec95187af134a24242468610941f091c4fec62d0c4e142c0af81610196005473649fb93e22744786802302ba057c0b0801716be03a406582630a1a14248a08f0910aa24745d649f38b76216a4d2c61f134927c61238a0693df00145bc49e38c12) (ReplayFast.packedGroup 6 0x1bc047810280df031c3e0896b011a38d40b1815f022239740478ea5073a01bc74a80171e222d7c27082630faa05d474f882d14164e6c9cb821880df023406387c1011e3a94037896b1c6a05740b083f71d320e8401180e9258214346e8803911860f9c463817c811f01bc06387c10c1227f474c83f71d290236063896b011a027c04781a912a638ba04fc06f018e25ac304809e811f023403780c712d6023c04fc3fd1c85023e063896b1c9a01bc1f9815d02c2008c07480e70a1a0a4c0c98839235e023c2b5809f0616395c2bd92891c91023e063896b09a23932046c06f02ba058404686090046039c149810301fe05bc04780291556263c07e86f282df058c0af8161148e00a455040ff818e1f041c4838d0385023e0468609020605740b080c70046039c14987c10712058c1c680ff011e294a07fc0c712d6187c0b1862701fa040407f8193107216ec4b89173130d040e03780c712d6187c0b1815d02be189c0b0802b005a28dc51c810101fe290c8b98a3a811f254c0dd408d811a01bc08883fd1ce1023603780c70f820e240af838d02c205ac0d481bb011e02340b780291542040c562416f811a058c0af8a470206299a047c06f03520e3406387c1071205ac0dd816302de00a44b1808e82df05844c7808f8b76031c316861f02ba058441688390326064414981f7039a074c0b782630242051c9c8406f92b20e3406387c10712254c0dd808f12d6058c037806d272e06646ed8e991ce2026c0d4896304590666063896b00de01b49cb89530f820e240ae8383071a0dec0b086090046039c14981991bca37446e6839d03521bca116c0330fce1bc20ccc06f013605740b080c70046039c14980e90a1a1824116896b00da4e5c4a987c106f2095c752839d0d660f9c8d5817d8ad606640be42578352095a1bcc16102ba031c01180e90a1a182474083e70ad615fc04f830b1d19095e93e8192845b01bc0638953011e1f044b5815d02c238d47218dcb1c5e008c04d81a901ce00cc14987ed1b8501be04780c712d608b4721806f1bed08b606387c1011e18b430f816302ba0584116801b193a268c07480e703ee0a4c0378ddb1d3214fc4fe91451da622c441c406f80360e84037422d818e254c04787c112d605740b08e0f272e38046fe8609004606a470d80e704320a4c6e141998616027a037c00d02ba0584063802301ce03a430483a102c618c43138ddd193a0f6c1f1806f2712275412b81c707a6191c1e1846a8223254c063408f871e04440ae8161011e0a4c075850d07ae212c44d411182ba0584047829301ce006c00381110c5a187c9c880c70f8238041bc8f10811f031c3e0808f03322a9c7004199871e00f40cc850d080d066604780c70f82066475289fd1d2a0444757939d1e1e2d7c270850104c60d3c755408f8332031c0ae8161045a14349ce80e90036023c70d8f0f06f313840638b5f04c627c2047c16102ba031c116850d01d2006c0cc87c1011e27f4507408f845a14341df889b233e11cc0b0815d01d64e741e7862d0c621024047425389c23c3a047c46d018e1f041c4838d12a62d7c0dd825306f2073c0d48e791cd6023c21943bf82c2057406380eb273a1f641df422d83320f3c063862d0c620f5c419889b03521f648a283f9045a10b420489fd137910b60b1815d151a01d45d4422d845a031c50d8e1a87f308b408883cf018e18b430f853f14360f5c44d884b071d0efe8a281f7144a07421c7c0c7033225ac726815d02c20e3c28680eb01d23c3c149801b09c237dc1df883923b234648cf846d08e639242198439075a39f472043bf818e1f044b591b51c690e3e1c780c712d61f0471a83bb87ae226c3ec91b4871f031c4b587c11c6a08b46fb83d7112245fc3f381991c9a05740b08293028e039c1318007071e372c04d81b3006508b60ae816100364e341fc419982220f3c06387c112d618b430f816302ba057c0b084c70a7e4e4407482930036066471a8df71ca6145c92b8833113606a43ec8e2f228a28cc4a19397263906660b0815d018e18b41e7861f0222131c29f80e900364e4414983990f82066428b89ef1d5e00f44898700833305840ae80c70c5a0f3c30f8111098e14fc074801b27220a4c3e083d7112e226c8d589210fb20664364830b240624c40fb91451d5d04460ae80c7045a044444d89a3003625ac1c48383071a0dec1dd8e4f1096386a1ddc15d018e08b40b082b701d6143436282610616044444b91ab02fa22448bf91531136268c00d80070242098c1cc896b03320e3c9cb8700871f031c4b5816302be28cc5ba8e2f03a6278a0ccd37f109638a20bec0c70f8225ac71a8ea526fe3aca088c0c702ba0adc0b091c101d5031e063817d1d7604441dd9209086a11b421c819925ae3ada0ccc37b07060eec4ae809f0622044421a819902fa0e8c0af8161002e4b0c0658021077e38641c743bb818e0664761817d1d760e640af81610ad602341dd8eb7002e032c27089fa877702342b580c703323b0c0be8ebb0732057c0b083f7000a231c44784d10a1a0ec49ce88028333031c0be8ebb073204441c1837b085a02342ce859b03321c041888293229607440fb9145077510b6063817d1d7627f475b83f702220e0c1bd809f12ba4824188846d25ba1b1c28684dd09c22aba1ddc2111d2106660ae815f02c2))) (q (ReplayFast.packedGroup 6 0x378631e84da821f055c0aa810e92ef19c44bb4a25892e28926eec63b1741376e338847312ed374e1f9922115493746011918c811312e40444dcf850a04826e6c26300e1372e14280709ad313a443a417f8a2e35a41ec930f0daa05fa6e3c5ef0b5137161d09246944f0fd45134dc386421d126e0c3f524ad36fe20680b1097e1a326ddcda71a5234026dbc03f100936a62fa92c4995b00dc04d8cad0e0136863648cd881cb04ec07249e384ee278a6c3c0071b0b196c2988d7989be354e26d8d4b87e24eec2f885c526de12aa1b9c227063a0dca692c32d0232088a68dc5bd00920c8c4954229865208a268bc87d23da146a689c5f1096612aa489c5f7122534361a88189030e0b5c3194d058a72122c1f54bb58caa2ed266cc30b13fb097c4fe826099634bec8cc869d25b132be2fb8ba0991f001c3e0c4ff23ee18f421a9255076a1f0426c48798d7e0e7c00b80cf10f20972044c08916b9303639a92df0bfd27f616a89fd03a10dd616a82bf06ea0a42602c6710b021e92157c2af06060962557caaf032118be32f862e978300549ae4bbf83ce04440e781cd03124ce411a861e97770a6c8da4bb78cae2d1493a8405176714e42554baf85c6070a5d5c4bb081d29461fe8a511af92ea622b9362974f308c7c7856e9743005c1e4925509660d725bcc0cf05aa2de25cfc39f23192e4e0118aa501d22e2e07b8410971306cc8da866f05261ccc5ad4b85905a05d25bccb8b019d2dde0d5829b18e52dd61ff8b5e96cf1cd45b2c3ff036a05d49d7866e96bf0a6c4c24b5b8c7a18ec29a872c8fbf0ffc0da87de824b143494683b081c303840924b53a57e167c18780c302452d1601183ec96870c3c9e04b33804614f415e80ed0bd61cb2597c3ff036a3032590d08b04d2448250ad1b5180620e436a8a14810f001c0434547836a0ff40ba882922a61fa447983d7006a00cc336866f0a8e0b4c485c0f306e22036485880c95d318f42ce8ae909bd2c769478bac887b18f429a843d1d152c3627b84aa955b14cc5564b0b91d218e2246c48d09bd2c0696780ca95ff19c43e54ae98c7a167404e84dc958b01346be4aaf80f200ca043c12f010d2ab631e84df00461232553cb1926bd2a862f88007180a0f1c1e684b50c7a127c26d85890b352a6e0e0809d02092a6612f93a100a92a5e364928b040e2ab211bc23713690a9e08482a70676034218ac7b3062a1d849224a8d846e02ba3d7c3610f5d2a1627c8bdd0c7a13ea541c40f078929ce2ac84aa864b0cbc1c9406f80de0c92412c03b1049297e183839294b70c441a992fa82e31af40b84a598bd2129447248c98a960ea44644a53807e1ed2527c5df1a2d29362048499273d292e00d92c08a9b17d40a842cf8a9a0b3a521c5cd097612aa1edc4bf07b50a861ab82a084e705b413945ed8bda1d2c35c89438c921bfa30fc32906a60e4a1acc57b0f4909b610881d10cb24c441a8861e83430064012865f034218bc0ee826d06b2250a4b3c00702ea0ec41318966948339f432593c30ada1c8a2d0c4f3095515e6649856f0b420c3c2bc4a3f886615b421a462788b2189a308c3990c22495a51dc00709e6159c15c863d24a9227e27e889e947300e46894a3783a24b4c188476b8ed61a6a519c745081e14dc1f84a2f8292039a516c1b5173d0a7e18a829e94530ff41ff90de8e8330fc2dc8c2a859f1b541678740944f18448cf48a1873617fc8a988a10832467a512c4870955286e2648edb09dd0aa615481509047128c20a847c84fb1774251827c8257208c0954a0f8ac20332505c01709fe2522503d193155a0c2440c827713fb073c1ac805493f7197c30393bb0be212aa4f8c5f10b8a13cc3c884ab0ada3b2a4f7c01b029203a24f1c30903a201549d449d58bea17ec0e049bd8bee0f2425989128b7f136c2df84de93471af427e8948931f0dfc16e813c92ef15ec3da496b88e64c3a4aec3f5075925264a484da8f9b1f341ec49598012191a4a9c26104ba48e41948392845f06cc9b6406f80de08ba4a4c06f2709250e0378ec0815301bc054491380de4caa1aec06f06b9242603793be813b01bc04e48c180de2d9a44fc06f279d205e03793b6840f01bc103480380de4e62114c06f045104c603781308f8301bc9c747a180de2d4a3c8c06f1c291b7e03786de8eaf01bc57f472f80de2d0a0bcc06f02f11c7e037897683df01bc0f7471180de1c7a379c06f27451bae0378e648d4b01bc9a0463380de38da318c06f0f4118b603787908c4f01bc686461f80de35e202ac06f00a918260378dce8bfb01bc6df459b80de346a2b6c06f0e5d12c603785fc895701bc319439380de0e4a246c06f0c760fc42f893bb09b62db4585443d8c76008415e81a30e5a0b9437585610e9910b6227843287f301bc22b8bdf000e2d0a1f1c6710af62f021edc05f278d0f4e1cb83b30787458431c43bf873e193c3ab438f873e05721c6cefb078d0e262bd842a87070e7c8d1437d872e10e4412437b8a1a12aa1bcc6cb0a020a1437f42758cf2191a116c649248506ee4178bb2833346f48cf84e122e105f634e868c82df0a14587416383560df20b0c4e1261d057e417869e82bb192c323411183ce09d2081c219156103fe134862481fb0e6c063c03b0b75027e341877c811f1b241858260811b0c2c258406f818e1f044b5808d1c6a) (q (ReplayFast.packedGroup 6 0x220218ac1b320c10b1e1cc839720f9076e2d6804325b2180c163822703b50b1e0ac82cb190632246408c7f0a9e1ecc25185e90b722dba0edc2cb063a05b40ed8845108622bc1638d671ac6356c25185b90896106471142c782b21ecc3eb834d19523294653854f0b72128c2f488e484072b445658afb15e62bc4110834d063a05b43d982c7147a16b4206804300da076c41e88490366080a163c4a304420b2c0ad8079009a4bdc1b942738596009c5488a7114de1ecc1a6831d04e509ae3d9924483ab195437087710c26217c2ef8a0f0eda190431d86b10d2a19ec33e86930d2e195c32c83c503060d2431086190ab611a40ea8c29188a2b045ec8bed18662f2c61f84a90f660d342f2821f059a0f4418e88ed119a13bc4a688bb17fa16c43d1847905b61d3c20982c70b450756370877108d2283c3b6873303aa2fa45ea8abd178e30c461582cd043e0c743d9834d0fc2202c47c41d5895216e413581d5189a2f345ed8bef186a1ecc1a685e9062907562dc84a9068607541e88bc9187a2f5c5f5831d043e0b3427741d5875241f488090b51daa19ac47f882f0fb207521a1c5e30bca30f20eac5b909520d0c0b98175063a075474d91b484d716e41d484a9156e2afc5598ac7156a2b0c2f4821f063a1ecc1a683d111ba220483e88cb04d613c2234c159157e2b0455e8ac307520f4476843498dc21dc4507876d0e961d1496882c10d9e1e5c25588c9095211a41a4815502b218345558ab915822b1c2fd83a918da2b0a234c7b3188a0ea426643498952176450784690bb20d246228bd917da2f2c18e821f0e822202507c54b0aa62b023a0c5b90b622ff42f788cd0e8123262ec834918522fa45ea8abd184e2f1c5fd8c310a960564252821f063a23343d98881185617bc2d8485f8aca195c20746138486196430945df8bbe19ec60a45df8caa1b8455d87711832153c0ac876d0b721a5433e86930d2e177a3b8c6e716711db617086e90e8d1b862b482e70e95184e17281c28bbf2f1460b8c2517a62f9c55d85e909461ecc1a68315843e0b3418a44ef8f660d342f2888086930d245e844cd87fa3b521a4c349068a2f92234c5b911910d0e2dc854b11be22b4473433da0c20fd48314315863a2202015c02b08d22a2a015c02b004e2bd2016c02d067a1b0418a433d805a042c18a86b90bd60cf41bf833b141e1d3219ec5eb02161e6c2e785d701990c5633a8646805b19d401687470dc2191a016c6750f0a1ccc1bf82c105ce0b8417282db0cf619f432381830dc237ac3a286210a82156c2b0879b020e0f143a7876d0d8e1b243b88ac9005a0c541a18cc117ea33346688ce31972336c6708317067a089c25485b30752176c2648edb11010d0e27783431a06341c68a8d09099a343a277cc3118aa31146128c4d099b12a41d48a1a8687089c0b683431a7a34ac6a68d451a6613241d4908086870924733885e862b05645738adf158e2bbc0b682491cc500b65668315005a0d0c266870b1d123c4a266c15915722b84572816d099239fa1a1c31d0bca1ecc2668227119a06746788ceb19da12a41d484ee833b1ecc1a18b7f033913363d984cd0f46252c4a688ed043e177c2d8c5b10b6616e462045b1985a16c461445df8f66239452c84a9184e1a745ea44cd86860d245fb402d8bca1ecc26687a31296177c0168bf117d216cc25488e48bbf0564306861315a62b6456d83a918d900b611385e5099a1e8c4a687b311da0c5c0168ad4899b0d0c1a48cb4862b1ecc2668227062a33746678add197a177c2d984a902b20d0c18b8880899b1ecc5ff8c2b0e822b0c6238349095205645274315863a089c0b684cd19de342c57183430bbe056418a44cd8f660d242668d3f1a5e2bac2ef85b30952056444044cd849241bc83b907509d2133468e86d8959b1ecc5668cfb19922bdc6908c1b02b2089c0b6885e959b1ecc2f28acd196e32ec5f38ad706920c5c113815924892b365668c0717f230646378c1c959b0c74113816d15f22b3467c8acf15e92be667e8af9159f05644664acd8bca132484e8e7f0e1633a41a1831495932b2463a8c67193632646488c7d1912325c12484c90752438a564cac918d6320c6318c8518ee31bc6434ac995922b3c0168bcc95931ecc2f28c6509522b3425487b3075216e46368ac918e205642774c6d8bca1ecc1a4870b1dc247f2632cc8b191a31b463c8c6518df1324385824921e92b366378acd192a0d2438581590b6647f2727c79b0dc21f92726c03b0f493926231846109551226244801f08060faa721c44f0955390635d8649232d38ee2b0860b25a20972162c3a50c2a4fdc90582c50d31380e1ce86389b0f1aec94f49f1932e14f432d86c31b0e3a2c556930d13e2380a3e0c0170f8138de27e93c88e2f0e6430b442d890210b219fc28f142e2f0419f86fc891b18f424645b589a60272162c63f0c7a18ec2da82c50e2d38d616181a52702187a717c12f1cc138ae2698e2982320332711c4170f8d387629684f909552c2e5858e089c371af43278a0a9c2b18ec32086fc98971e148d5916f0d821e9c12a877d0ad60bac62591bc8ddb18f431d872d0dda0972707c63d1c170fd4092c1251b11381e24284329c07008c9b7897a9c0317142554dfd8d96282a6fcc6c714150f0632784fd0d7a0f141e092549bef105c2ff4de5a4aa) (ReplayFast.packedGroup 6 0x494c7a44ab387fe0e5c5888617000a11b421189951e912aae1ff863d0c7606cc5af8f4f155620e447e81930cde0a4c3998e850e5a2d6c7a3850d240a3d2a555c3ff0c7a476468c93010f7613847a58e0f09b614c47a34a998c763d1c7a68d97155a3d2a548c35b0bd63a12546c16514a12a2e0da87e711c600cc01a890b0cd92a2628691ba950f0fcc5544a818a1a05c253ac89b1c1d29c6324864b1eed29be21c846d082e10cc3248f888fc30a143f046eb86124f02178c5170e2e46bc9bf42dd856a0b749eb800b26210b76108863d056a0bc41a0826105ba0c0c37547ff88e61ffa52ec5171761296631d8217039a19e43554a4f858a1e9c942852316c61ad43044a4d8992109a11cc2391db9291600793529193008415988c889e318f45ca84f0875b476468c8c690759232631e863b119209721a9c65707d10c961a98324812f006c04b45538aa603ca02fc05f17c5285616f80548a93178c1e885451a2d0816102854885af0b5c16e8146815b12fc05643d58c7a098c1ea8a149363192437f869109c226c2521cb0911c9021e04392c0947b0ffc99b4a1b8606078c1c949538c760ad44a9496f8e6a25bc3874953804a0b0c31e895327020972507c0250cbe0fb465783ee93f7142406749efa76a10d422d84aa93db0a6c67a49e5831e157c249c493095525ae14d8a4492cf101429083ee92cb1244255495785c64e0a1e5d14b07962dca4a6c2690536357239bc29b0e6d252e8b78b4e922735843c6882c921320bc8e14883873a220a483c29b14911cde39b8e448c0315ec30048f98b1212aa472c2691ac1237632b83a125251be637c86ff0ac24b4246dc73525e62eb2466c241056a232671a826091770ff40d988f306dd22de202891e915f12cc48985f712c918362f8876d0c1a171c217890c908b1db41da8b59003e21123ebc5c526de1f5a455c25f1a1a0d02440c03b088221ba43ec3f512ba4a3c1eb42a78b920a9a43cc65d1665217e274896a908b186c52648438732255a0fec1fd001120f61cc88da8dd31ba40a34823808230121acc67106b1202e1cd91cc8f8b0e5c3e2475792521d5a37ac6f51955043e020810e8fc7010476c42718d8a09c23f0c50910f109b65ab826c8faf00944fd47d5874621c210dc01d04351f062ce87c083b7003c0ed47c9804634123d9c64d177d1e8e38892c28f2b192c8d0478187464f5a3bec65723bd1de6009937883ff17c40ff4273893609ca3b8c5c71a251db62af8a428e9717245b541c98cb207223a0c39b0f911c761cd87e28e370e6c3ea46f78e22003237ac0190ca62f7c37a86908dd3006c787937518bd1b9e93e81908987130c0564693838a06fc16b92188cf7195c55246138bee17e43574601920e134225ec5f70bf21a9a18cc4e906310d8e3c986f886c303dc07443558c124652198d15510f900a660b8a6500522afa08dc5f506aa046c0a8422983c20e4a004ce4100121aec32487930dee0b84031c33103c20e4c183877d03a20d8402a40098d7619243c986f7045a1a2c25e8613074600241d0839f074a19ec11486930c020d8c3c0879508d612ac2d2856913de045c03186b71b7d0d8e114822d0c260e8c1d2869306c619243c9868b0d761bdc72082e106521adc1c946938f261aec3be8d870b8e17d408d85a484531aec32487930dee08b434584bd0c260e841d2867b001639043c986bb01de03a42b486930efa1adc11446938e3a4b4233dc55b0c8a361c38d8f148c8b171c2f784aa8c274a4c32487930d161a5c0e6460d8b8e17c492046038cb614c41f445fba2c61c5a2f4c5950955177e0a386cb1e1e182c8f345b1811a168e1038b0e89e30c2440c8a99039d11761d0845c89df008c9dd427f872e255a13cc27904fe0e4a05bc285016e05c42808bc3019a2c6471585cb259913ae4f28987097e2a32266c4570c961c8c2af83cc88d3192c22b8e7d0efe0dca225cd19235e365a1edc6c309bd0dce5ee8e75096a0d721a6c39707ea214491e8616869319344a7434389c2463a19ac30f0ae10c5e05481d11afe297a173c3fd26121c5a148c217039a0f6c0494273803e49c2113c30904b1080e1498dcc83b704bc03141d58fce45fc8b0803501e2259a0c2d3f30ef24f020acc3990f8d042e1d28a8080db193c4d1402d8b7212a41d48446804f00b40138009064205641978027073e0024016867d074a002c03681850216033c17386e1024214ec06889cd022a03bc6da89091afd042e3c98027073e0e940854185804e0e7c00484ab0bae0e94036802d01a1056633e81ce821701b401680090bd6033a036c6e70b9e142a016c0270c8a002431f833505c2042c374876d0e9a156c33e802d030a0a440ac80090c7e061403641598e3a1dbc130406d852219143218270805b090c1c9802b85761a62013c02d0c7619543b687710c26217c0ea867b0cfa19641e28183004e06d41ff8314804f184c31d86550eda19f40c1885f0ee219ec1e286590cae1a5c349869503aa1b843c2802b198e2b5c64f89ed199a318c6628cc30a9e05641688221069a1ecc25185e90b7221fc44088df11ca22ac18b88b712961e8c0138a750b5a1034021806d0896208c20b8a5d0c6d00ae10181db04e6089c0154273804e29ba015c31d02da0c540ac82cb0056009c139854f152229c45448a8709d61ecc1a684a30bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee63dc8f5e87ab0f646918e271f221cd41ea88c91eb52a26471917f07fe06d43e9936c87ab0ffc1ea8b6494df0e5c31c869f22fe1f640ba819304c60a4c0a3483b8ce21a7a3dccf791f2a0ffc1ea8b82887b0adc54843d9955a09fe13f843d07b112066b0883b10b110f613f80830c92120453783990f7210f413f80830c7a2a247b48de31bbe3e4415a825d04c635848bf882f0aea18e2544c3f50c7a18ec2748cbf110e23cc4648f6d02d20af40d3866f0e662a243964a6f8f7210f413f80830c7a3d947c18f7f0c92192c15a8f811ee20974274826317051ee613f80830f7223247b247b9887a1ee45388d2312af1cd447dc51706351ee621e827f010619241fa848106da23247b4443d84fe020c324843d090323247b5443d890210f413f87b91f06020c7b683f5024a37c46f683970c2e15d43a48f2b10ca13c479e47b9890209fc041873511923d941fa8d27024b18f48ec8d1902491d362868252890309fc1ecc8c907b10c6e0da831a887b10f413f43d98106344213fc27f0902020c7a9864b0c923d741ec8f5b1eae3d541fa874d1ebe1cd467f863d11fa23ec68c8921163a0ec23a6c0831ea61cbe324863d03c62c9c3a682b716b50f667aa8f5707ea13a40b581bf081606d49b68bf9056e3d7a13fc481010606ac13f8f650c92192c7c08f7107b23dfc0c984e90c7a20e441891af169a098c12f84f106163cd49b88f8487b33d941ec88928d0b0bf4318cd7f07250f660d5863d106220dc8bf88e3124205cc0ba81d304c6097c1ec8f8303c6073476380a887b319247c0863d0c761cd45d692bb0e1e1434358879d1e1e137c27b874b0d4e1dc4347427f8902224c41c91d91a3209fc707827f0902224c41888e3107247640d5808314e2192c7b1885907b23de439a926e87b3143478784f70c7a1b3c31d81e30e9a0adc396427f890218c4691889322960e642ff8839235e4764325827f07b21344236856b084248247b9427f890218c40418f631a46145c13f82b71ef118c6449883111c645fc41c8d190fb20e640d5864907ea05d41d8866d0cde1ee436a8de70aea1a7a258c1f71afd120614984811eae18f40418f5304ba0984194830b1ec2192c7aa83f501063d4c2788f3104c612c47ac8c0f105a05dc0e981cd04ee02a2258c0410ce23832240c293010618f40d584b1072e12043188829110e05d40b9931904c6059421c825d08da10cc6fb8f6689030e5c31e8f6504c20974278830b04c63cd47c2817522fe18e43388f7d09023c8c01e89a48c63452c0c881f711e6454c31d83f5233e19b42368d6a89630a4c13f4481892a296213fc1ab010618f43258f631ee209741cc8263134a05d4414914b032207dc27881cd1e661a14020803d1ee64d8c79041b99b4a2eb2041ca99010629c4134864b03723d5411ac1ab02ea20a4415914b22de30246b281908373020c5388a9911ca20ac8b78c0905d63ba20d2c39b007e16ea041c649046a020c54c827f09023d740dc8f81034a1d242588f2883730fd431d82350c922a6413f84811eba0a4c0d281a3034e0b0c31f863d25ea0714160895701da143442c88910fce238c01a866f0aaa2a2a0d2ca99046a09fc324848100423d72041c2350c922a6413f84811eba00841cb87010ff6001444785bb153208d413f864909023d74149863f0c7618f497a82c3034a068c0fb8617038a4bf44ab874914de3ca4041813b037115d6447889b07ea467c1eb93191bae0ec42f184a302a616e42a18d6e89030a4c14d8f9515223e041fa83971562476468c85bb181e467c98c84191f1109fe11a864904fe3d7454c91a924bd09fe11a8649090209fc7c04527807e11cc421427f87ea1d2479482110a4e3e24239803f04fd149e0e88c0f05d64c12240c2350c9200943a48f29090212c601f872f1f11120654c83970f1a20b442d8d8b1af908d654c81b515322aac1ff826902ea20b468c882911e6189414986490c7a18ec66587bb09c22acc11a850d09b63dfc31780251ca249b47c842358c9209a43128175105a34643dd8ccb09c22acc1d78397046a2ab43a48f230b7600fc01e8f7d15d23cd211ac64904d218940ba8829156645fc41682930c7e18ec31e92f51efe18bc90c8025046a15d47c88e510a6e149c98987290c72009421c863b038a1e349c08957083e03347c384350c62172c24084b095670a4c5598f7f1eb60a6c5488f9095672ab47458f5705363e0a555ca9904d20fd455587bb076213845598ab705262ad4134863d03563d6c26d850d1b12224444b917f22de2d2255bc2690c7a391431288550356454c55b8f5a95672a641348ab3036a1892559ca9907ea2aac1d884e10f7609a41498ab3156b05d4414915311e619bc3998735156a18f431d872d09b63e4255bc4db156b14346c44ab38c76069c9e84aab9b722a6667b86490c7e18ec31e92f51e9a0ffc5558f411566476468c91af26021eec2708f4b09b6143442c8f47004a2a62559c63f0c7618f497a86491e9a2aac7a083ff072e2acc5568f470c2e2ad428684db09be13842e293011622223c236800508463d24219859108a22c3255ac3ff10b2101c448916125fa107c7a48ae91e5e00f43a48f1c95670ffc1cb86490c7e18ec31e92f51e9a3d2c3dd84e9111e222c8b091ab1a8246f42868ab31e8e1bc401286390c7e18ec31e92f5084a) (q (ReplayFast.packedGroup 6 0x44622c5c63b0aaf1904505454b885a16dc21845378d9627f416bc2d705fa0c0c31986a489f7194c30f44f98c9e1af475e85c91c6d134e327861e88cb13e423244a1872e0ca400983f888f711ec5188a090cca273a23dc47b138a19844e5447b8cce198c5024479880649541e2800709663bc2227d369133a113a223ca7701a10f8600792b287bf115472143d988b6114432288c0805b00b409880b3816600b41cb853306510cce363858b09f502ce01685570166118c2308bb28167192c5ee864b005a155c00b83c90806387428480b3005a192c00b83c90806200c1ef84a107b20e6c1ca839d22560ccc1f0871526c10f861cd8043072e0e645158a1d142617742518753115222cc23c4333805a192c00b83c907360e741ec84030e6a44b429b835c816700b432580170792100c40183df09420f64059833306ba00b41cd8397073a0e642ec85370bf21cec2968f8722561cd45158a1d142616cc25184d3088e27a445492b71166263404d847a816700b432580170792100c1ef83e107e612841ec855707360e741cc863506ba14dc39d852d14663e1c849912b036a1cd43378a130c3a23fc059882f158a2632269c1f70d5d128632585f706e50fe61cd839d1f0e026c7f943d987f210b440193c2827f17bc2fb8430805b0e6c1cc839d005a4464050c39708d243f2016c39b072e0e643b280a11da23b543e4862309424ecc22890351c0e3f7421984351c4212d425b84b909ae134c88188d11ee20f643eb880d26e6026c4bc895f12fe25d44ad85c1027e152c6b7802c901b27e44b8804b13351f5e1cb839905d60bdc4fe90de8f931d942ab85b70f92116c46047c98eca155c2db84348f731a2434a86468143155c22b80a10b6e10c42fb85b5950a12aa050c4570c9616d405083c48ee30e641cd839709fe43ea3b2c39707320e6c87d864b0aae14bc27f8e4917b9155e2ac85570eca005c48f47658a520e5c1ce83990a4a43f239dd12d0a5a4472397d3690b8e0312227c023091e1f24227873907d51c161cd863911c618dc4998617235e20ec41781b90af64bc46b081b504c619bc39987050df61e143b241b983721b8e00c87b283733d741cf872f1ec2020c39d86e31eb61b243238657152e0c2c7ab8f3104c2145c5b8829303711cee7a98f411eba09a4041872f1ec21cd447281b5105220ac47988f70cde19ac36e83f307fa1ac427083c51eae1ea423084630cf61ce629484aa8e5f020c1cd8f5d0ce218e44718617235e20ec4178f410e5e3d4c3718f5b0af646f400b84e124aa0fcc3e9472f87363d7441d882f11ca3d02371c0831bf91b4e0f38caa8d07192c6fc46818d8e12ac304852f09bd18fe98685330c8249d230fc6c314150d5e32f84db06ae137a307c59d102d0c560da8314841f083c92645d785020d022e1cba51ada16121f4c6190bde10441f445b78b2223e22d7c45b08a212aa1e1c39707860eba2c2c1b30cd915de7a684e91e890b8617086e30d8a1d1a0abc1570b6e21fc46a81010bc21612273c56301d913962728cd319aa1b4466b44e589ce13946c844e78daa1b5c6ce44e58da6364a095c5c3025512c69b193f3092a171c6d38097029e169a21fcaad0a662dec045872b0b7d100628b894487b304e419d81eb0d1d0ca61ce839b2209084e85f857b2171082631e92e880ab082410980550c3e073a06bc03d1e3d0306020803f1e35020e0608cf701ae18fc31d863d25ea0ac47a584e9160e030467b80d70c7e18ec31e92f505623d2c27480831e8613c479793711b423d42156c2ad0e510ac6060863f0c7618f497a82b106523d021abc0250fad0ca6060808311923d0a158c083018218fc31d863d25ea3d0c158872f1e9d0ac60608cf70c7e18ec31e92f5155a3d1c1fa80d70e6a0ac427084db0a1a10fc6c442b18182035c1178cf683e7287c6c440d78182192431f863d0c764bd47a640c1810609fc32480c101ae29c47b5864912a63d740d5839707b207cc14982b10326400441c81d30b7613c476381cd1e760e4c104916683e719244a98f5d035618f4130825d03e60ca41318357072605d4414914b09622dca1ecc63d03c5035e13f86490182020c21e80d6861b20bc3ec830c87ab221c447914b105e0c3631e81ab112606ee6a8817481af192c7b180d7036a192c7b19301110e452c324863d10f22a4492c8f5281af18f427084e915463da2060c64b0c9209fc04180c11eda035c5568f6881af3dac7b184e916d103060da80c081ab34648d78dd30761030632480830c7a03045388f9507fe23247ae80d50e761ce406b829304ba098c0ba8b2f10521fa48a588f3006600d45b9866d095a03cc406890281af0ffc8da900118e620e418e87ed04de00d49f788628183192c3dc8f790e6a0f541ec864904fe05ac31d88c9037e3d542d780d507e62a949b085290181035631e8c030cde0a4c47f81bb04b9030632584e709ca09fc0118dd91baa192431e863b07da308420080d51652030413186d704be317419685d70f360c3411140c18c7e03045f940d581aa207440f91f9115a24fc43f88e7185e1a043b88c5d18a215dc30740d581ae035462e83230d062f3a2d7c0230e6a2a2c9b085291886142c2d786230b9a17442e78411185e2ca462e8c2101ae12a491847b987aa192c32484e911924db43dc4a8b87de25ec6f5936f1885) (ReplayFast.packedGroup 6 0xe7488c82312236339c787908921d206d447282691052189447982930cde1ccc39a911d0d86479a02dc05b005a021403a83bd03ee0f749a1407583ee016c32b800300e9021600180850792001c32b83ee810b18ec552407580ea1aaa040c4f3080a0f141e3800716d90176216854b0b6e122c2da405b80b6195c02e80810a5a37fa040c65700ba000c01683f1155a0dca03dc02d25010176001800709fe2f7a02dc1f70262016c03d8007081a073411f81f7072a017437b869280f7195c00180b30c960fc403ac49706e501761cd839d03ee06844b192fb07f1016e01688988007016c2338002803b194c4a74003873601741ce8075005a0e6488c805b003a02b41fc807b034e000c35882430cfe02041f980b9010a06fa040c66d00ff2cdc019407b80ba0e6c1ce839900ea446403d805a80070074056802d00ea01741fc898300b6037c1da897f0a860ee41db83f313160e6c1ce8f871fe63bfc77e8399223210e41cb8003034e00cc3f987eb0fda08ac3fa87fd11fa014433785bd064604a4303846d0ada01fc04089870bc20d2c080858311b2235c47688cb0e7e13b2094c1a700ea01741cd839d07e600741fc80330fda20e400184391f0e1fcc0e98b032195037e00e80ad00ea01741fc898b07360e7401683992232016c05c89750c3a19944b181bf05ca194c00c82c90386182c11d818880f706844b1407580ea01ec02d802d02aa024604884bb076a10142f484d880eb00b402d864500ba0e6c1cc807b00b6171c06f90e9005a118403a40df805a037c1cc805d0736016c09484db0d86447414d90c104b700841c1412989fe016a06fc05b005a037c36191e081bf01741cd8399223a01ec2cf805b025218140a7807b073601741cc805b0462446c2ca8395077217f42b2800d0e6a037c2fc4129873601741cc805b00f608c488d8595029e0fcc2fe856701d22614169407b80b6017403d802d0252096c1db86451bf2171c2d48619081d0b4e01090c084b700b40aac05b029f005c27f8de4825300b402d805d072a188c30d864509fe4992049c64509fe171c2f8926480f7016c299802300f62dec1f58641076a136a03dc5330cf60ed430684d880b70e5c02e839b00b612cc1ce9105005a0244235839921f6008c1ca92c080b701ec02d839b072e0174016839921f6008c0748b8b07d501ee016805d072e0e6c1ce9105073243ec0118b7b0c7e0fac32085f50eda136a02dc39b072e0174016839921f612ec1a9401d805a016c1cd839700ba0e6400e90fb003e01ec259839501224b04235401d80b612cc016807b00ba0e6c1cc8899093a024c11884db223618f45d0805d07360e6403d8f0f21d20fcc1dc801d24ed024e2e685a0810b4934655407b873601741ce807b073244641cb832900b600b400f83ef0932377203dc05d07360e7402d839922320e5c194840508c61e4202dc05b00ba0e6c1ce839706520e6488c801f00f60e54977407b80ba0e6c1ce8399223200b41f5401d87360e6400e84db21821b0c5af911c80b7021403d802d00ba02441ca805b097e024c27f890c8127006c46240918b8e173426c405b803612ac279890d1b4e052402d8090810b006c1ca814f0122016c04b407b805a0e6c1cb805d073243ec00f805f07e2190426d855f108901e631d8dfc80ef192c6fe407583823c3c2ca85a080bb00b431a86a5010a0704787805d0252024c25f84f70b6d017e00f83ea80bb1a94016808503821644787876d0d9604a422b8635072e0e6402e8fdd0c0638ec0e882d7039a19fc23d405d80ee021401686350d4a30ec9ba81c10b223c3c3b686cb073a0e6403c8a19136e28042f38155069601d42a2897d097e017c2db89d30572158410f8991143a1edc169851b11a623b4189832300ba268203cc077010a00b431a86a518764dd40e085911e1e1db403c807b097e26cc2db8561138219844df92d904b501de042802d0c6a1a9461d937503821644787876d0252115c4ef89ab13b2152403b8969097e16dc2b089e90cc210344f34549872e0e642b94085825218d401686a5194230ec22b8397073202142a481d125a60734188805f26a20d4433189df13c227ac4d589d712d21c2c03b8fe5132e3f72331c02d0c6a115c09480850a920e5c3528c3b19420744969831106a2073402f83990cc625f44db807523163f72331c457025202142a48397039a017c1cc80790ae704c47ee407980f601e44af4549810a04a431a81d10813046c90440938036024a042c1290c6a025c09486350d4a328461d814d146d016e25f92b7010a016c0064129842e04a20cdc6cb13f904a622b8635005a1a946508397073204c48818c3b206a07dc275812909762d642048f0f2412159c86f8da905ee152498a8e3f12da03a40cd90b48a9318d422b839702620e647ee809b25b23dc2094c6350d4a04a42c89208825318d43528c3b258a04a4275c4bf16b904a631a92d9005a18d422b839702620e647ee86630d4a32848818c3b206a3b5476881f7073a3dc404d897512fa12942a48573025213ac4ad93cb11ea4c82352c397073a115c1cc813121f9198e4c18a1900ee26ea322c4ff09b118d62488131085e00b41cb839d0732115c87e85af09ee1362319c003013606cc41a461d931625d4330898c8bf328d4510870b13ed06860da81b32126068486545dd8ee2))) (q (ReplayFast.packedGroup 6 0x53a051c653014511e6825901d0a66403423d848b2055086e298852d0a42193c27e84f908f212aa07fc21b1b8a03fa10dd04b203a072410d865b209e05c4826849716ea40aa24bd04d1e1e138411744938502100a10dc171209a086c0118aa507e6124c8278e8b1a964fd2249cb5f205502ee35e80231aa602ea10dcf0f038213842e283ff2602221c27b914b11e628942e141c98a66412a07fd04b201a11ec81581c90cbe196c80e8533209e06ac14d817101fe41320e4c47b2056412c8068533092600949dd83a70436072404481511725124e80e8533091706ac1d28171209a09a40ba8829155a2a9447983f30cde191c39a86c3209d12169809299174911ee32b84312095028e36580a288631b2c216c533004635e2206c3a5231910162e485a88807051c686844c87f313fc81b43f189fa41321f4c3f50f9636f4902867109c24044004901484fb1b3c1f48671202a1b0432a87a707e20fd4274827d1c32481428683970c2a06842b28a0287e3402469a839f1c310fa600183e90bfe23cc8a5915307fa467c23684731f32195499985c320090fa600185ff22960a4c15e91b520090f6e0018517130109f632490110e9e38c471683f509d209f41ed88871116454c8d58d3a87b7192480884e926010ef620986492022405433883bd201e059c43443bd800619c451386171a3217fc8a9863d10fa10641dbc0030ce21f1a13ec0030c2e346434d91ab09d21ec48de895d144e143c13e43b58a624fd40b883b5026240321dac63d09b6104c1cb87ab25950e7623685c28737248475843998a1a08c21cbc6550f4e18542b081a0872b0c2c03043739af60f9a1abc19307ea2a4a1a9c409039d0d2e29984d883733d640dc8f5e867719c42bd8e4c8653045406543138006457a109c213216d034e3db826904ca034a108c7cd032504a62fb8739093d01ee001931680971b0c26e809d07b500b665985c5243a03ba001c39b072e012c1cc800321f6195c016405b8d621a32016c39b072e000c025802d216e0e6c1cb804b0732000c3d090fa805b0ca41cb839b0006012c01690e12352016a016c39b072e012c1cc800321f6008c1cd839700960e6400190fb00f600b41f883ef27763c3c0e081290625016e1cd839700960e6400190fb00f60cec85b805b005a040202dc39700060e6c02590e1005a0e5c001839b0096016c83f839921f60cec85b802500f605c48838b991abd016e1cd83970006012c19d90b70eb20e6487d807b00b62ab43ad894f1fbe02ac7b9809b042225a219dc39b072e012c1cc800321f6008c19d907f072a463219dc05b06523c648a2432987360e5c0258399000643ec03d853305260e6c1cb804b0732000c87d807b0652442414d90e123221b2c787808d0382464c4ea92ca867317cc965432980f60e6c1cb804b0732000c4f890fa862717c4700422383ce1bd2001c02d00f6000c04041a18e4e3a5c3984089892e4a0203dc07b08da0e6c1ce804b04463fcc1cb832900b602240d090cb037e18cc329894f1f0d0686025839b073a0e643d0911881130e6c025839d073244641cb83290342012c1cd839d00f6088c02d89c3011208444b190cb09420c4c1fc407b80960e6c1ce839922320e5c194800300f6001c19c840317c10ce6025839b073a0e6488c800300f6009486581b30cae016c19c81cd0d56270c33e933d037d0ce602d839b00960e741cc9119044601ec003802521962e9441c87ed0366082c058831307f200cc1f9802d06a50c4e025805b00060e6c1ce806703a607946ac909280f70e6c025839d073201ec88c4223872e012c194839b073a0e6462c911881430cec111404b809604c41cc839d01410bd634e868e809704c402542c7855203a20cdc4310273120c4b240ad896e39f2025c003086610d42c482d30672000c21a8589070a10cc02d8397073202b43a5933d058e066c347868903a607ac0f081ed038e3dc409c89db1332012c6ac8969216a1d2417a419b800610cc9a28003015a0e141cb8399086a162402d81eb03da071c7b8813913b6266402585ad12d102b60018385072e0e6481a80ad220610d42c4843303a2073c627819b264607ac7b8813906250ce601681708627203417b90de85af193c27e82310b360f12169c01705a501ae009806a85a7020427f859b078d042632587952786042434642c9890a124a13ac68d0d12042619c810882ab14cc040c01709fe37841e6405d81020172080c6cb06ad016e02d810103ee0e6c1cb839921f6195c1ce9105072a0554121caad0c8d05561cb839b073a44140aa839921f643840e681d30f4242dc36186bd2212441c4a681e720fd08fe556808a8457186c1f44155872e0e6c40c839d220a0e6487d86570d9610fa080c05b020104a62af85591e1d04061ce839702620e6487e800303ee0e5408081290d9610cc0e6853700ea157c2b0847b0d2a09d2094c397073a04c41cc90fd015a000c1c281f7020200b49b1843503a24b4c03a811b0622158c1a880ea820300b41ce839702620e6400190fd070a02b49b181f71e1e10d403a81d125a6046c188835101ee03aa02dc46900b5037e26086aa8167004c52040ad80063882042c589150901d62198435090616da02dc05b000601d4776839b07320e7427f911880eb00b402d83f300ea0e6c1cc839d0bb901d61cd83990006) (q (ReplayFast.packedGroup 6 0x413452188e505d620a48a5888d032103fe051801701fe193c3908509079a12ec1ee840f0c42159c2338b0087bb0f744cb41dda01a03fc090826301461f840e185472081070e21e845c81ff413c07f806f0386413480e81b308f2410401181dc88f3145c1fe92ed10b107765cf80a28387028c00c8653203a11e4815829b230e2eec41b916f24d6098c0ee823b03860b8c245c01913f511e63f080a2880b01540e842cf82f20c0c34240ffa01a40740d4904f0146005c07f902b252220e441b87ed22de49ac1318269209a142439083f3166103fe0518017201a01bc827839f0fc2413439a88fb254a4102051d037203a01bc07f80a3209a13a494d8293059e410412bc3a11ba1028e07f80a3206e407435c82572082101494d8293059d10163288404859f06cc1ff806f260236f458888870a1a1fa48a58035155e03c41518fa284af0e8499d40ff80de03fc0519037203a40340d48257209a13a4134872519962a1c8204257a06e403480e81a901fe028c38181bf07fe11e4312929b236a497c601825704ca20e41678d19124e0ebc925831e88f340dc1ff86b9035201bc38184c71c8e0a4c14c829508f24104205848b09c2100c2648c1d001204b2245c3ff03520cac9808485237610dc443850f043e23cc069866e88f3196c29e802306b625ec2b4872c8777000c60040ff814640dc80e806f205603fc82684e907761036149929a87770eec2eb900c87770adc0d4806f09d21b141a08263151e1c94416882b208246bc47b865b0dba1ccc983872c81ff028c6e7902a814740dc80e904f0146403407f83bb20551016270833e87770a6c9a740ffa06e01bc07f904d040713a411740ff8146083480640a38352028c05fc29b23524002051c1a900de028c82684e926d9028e81586bf01461f6c82040a380de145c07f4079800606a42ff8639229645fc0c98203151d01be03780790cba412c36180bf074a4bd203cc06f017e412c27d901d206e412c0378e8b09c2028c82083f70d860e941d88887229623cc5c4920a80df01e405f80a300de412c1d284ff275a19140a78405175501e603c80212096103405f4079a06e413c1dd806f2096407414d80792536413427086bd09b51016310861924c90eee05f904b205619341dd4079814641041fe807913090eee00a8492817f412c05f86c300de136c27083bb201a01bc825817109fe413481b83f184d22e0a1ddc0bf201a01bc0519041209640ac78784e105ba40742ef8293035613fc1ab9036817f02fc01083bb070640da1ddc3f1209e40341dd904d07f309a45b343f1817e01bc825902b1e1e0fe482783bb209a412c037902b1e1e138436580a320820fd41d8888b11ee38241318b3c817f413c80680bf20390eee825806f02e102fe051904100de412c03c80bf20563c3c270929b07fa40dc4c283f0817f01bc82581711492413203cc06f20960a4c14d902b0dd23c3c0a380bf01d901be825853500f214340519041209e01bc8268bad124607ce8ec885880df07cc037850d01464104825900d07761014826848104c609a4985902a880b412c1dd840509a640da202c0a32082412c1dd86c3201a143408044038c920c6a1ddd00d0a1a028c820904f09160eec201431b8636363424043bb8a1a403482780a32082412c18d8735209a1af40804141802e2de203cc07900de1434051904120960e941dd904d10b20ff444888e3080a413c3618140880b0a4c93681a7004219640d143bb80f201bc82583a524c201e40f9c06f20960e94297802103e640dc00c800c83e71434051904110b222448b0865120964c0427081c880f30a4c03c902b0a1a028c820900d077607cc201d0371c36412a0f9d00d052601e4815850d014641040f983bba09a09a42404223a4da4ebc0ba41f3a0961af428680a3020241020e4c6bd1d7a1374004840482030fd418d848115fa1ccc13184e10c921bf203cd04b028e0a04806904b028e098c28680a309024102037c50d2096407403c806f2056040481b81c9201a194c0f9904d08f2028c820904b175a248c8ec84ff1b3107ce08090370a1a407403c806f2056072480686530146410411189a32095072605190410356224c419883707e645bc3908e4520990406037902b00f2028c820901d0a1a412c1fa8d8923ae20cc44b900d034e45bc11181c9209a07cc08041c991de4a52037c079203a14340e4900d2096028c820822300de413c36582810c9a22aa0e4c50d203a01e40e4406fa0961b2c051904103924034111806f209a07cc5d690371236194c4748949080613847084223803240dc1ff83ba8393028c82081ab07fa20ca03cd01d20960a4c0e4902b028e0a0405190410a1a4074149904b039240ac0a38223206e01e4825848d209e0a4c80e81c92056051c28680a32082088c81b83a50c9647ba246c50d0526412c80e81c92056028c820900d1b96122e826847b8e6a0c6a111c2631b1222448bf8a8f050240320fac1a7002a04420e4c29b020314d482740ffa3ae02e61498dca8147412c07f9037014600940e480b90c0e0404118848d07e640ac826847b201a197c012896703ea1b1c5128463044511ee47281b5105223cc93684798c3e413a0aec3a50d960572051c0ff206e412c2c5904b01fe40dc80e8533074a08c482684790ca6028c815847b14fa413a23dcb5f07e6) (ReplayFast.packedGroup 6 0x2ddc8eb82690a1a05c482d42c3874a051c36582630fca088c82d42b3800617fc159816901a90ace001869f105e051c1318a8e84bf2dec2998023090e0fbc734841080c7009480a867100c6401c14d80031b5a3cbc01d87c680c7000c80a8671074a051c36582630c8e0ef4324900b2022018c4c0874d1615090e239937a847f000c484883a82c7000c50840dfa066241c82d40d591e6058c81440bb800621aa031c29b0862401a016c5330175002e005802d207a402480c81ab00c60b7481d402d80160a4c01680d52026408c0d5806320b213a41ab9047048608fc81840d5805a002c01280df00c60acc81084e904be405c06a920d2035097e27486c90616097c62782631e624e942208b0512310ace06f806305260acc12181ab032620e441891d922fe370412d42b38526090c01182b2857b3e9c24d8a58856706ac92f819303a620c441b88e31242236c6d9902e84870a4c364830b04be04161318c7a81bf401416183a12526080c808402d80160a4c01690132046415436381ab0116064c41c91d91a32383c2169046805b002c012834100c6037c80f90210e6a168c016901681bf002c012834100c6041406f82b30486414a159caad0565037e00580250682018c082800b0c7a037a082c08b20a60414121c2430579018e35d87930c921be49c9810500c637d415f43418526401480786c70b62401c21f900b1b5a3cbc195c4410076161a16ec737020a409a103c4e90481041636480df8616081c12f408d89c215ac082400b804a037c00590472026408c81e808d05ba4152046c08d20621b1c1d283f52526191c82c8319824a09a44168a8e85bb090427084e900124162120c41d0e820f9421289508017037c00590052032406c1fa8241203e0db425f9020848340641d2808d202e4a4c0f9c3f9204100b61348b64801700940f982c3011e002c81a90270356090439b903a8017002c28b82dd005a0c6481742dd801213848e8400b898e40a40d58737208a1aec949800903fa0bac00542c3a012402c28b83e8805b0a6c8eb400b8006138400584c7004a40a414d8daf23b6216c0168d1913ea106c1d94241898e1aec00481fd09c20bac5c341f383e6402481c83a503564a4c81d808d0e6e409a0f9c1f30482023c15982bda086414c81681ab07ea0ad613482228567022c15981ab07ea049441c88fd252249b481742b3a08a241c814425ba08a40a41348a8e84834a4c00483a509c2410c19581ab04c60d5c038829b205907ce80783a5252640440468b75200d0716134829b0c55037e1d081c501be404c811903d011e40c40f9823f8356008c24940df8742037c8029019011e405c06a9293204103562748269274a035448c40df8742037c80481ab011e409c39b92932075037e11f808f03560e8494982410536189413480030742008c9608f3b00023e9c139849b042e39a406f84108483080c817423f8742023c8038b75252640420e2c1c5047e41520f9d29320b107161d081f3038a407a0f9c3a1252607cc120808f0487241c11f902c84830e840e2905283e70e8480781c58d8e090a0d3c44107c9068e0f68773189d05a60d480a385360eea037c1a907750096012899f01450096012825b014501162848008804b40dc03781a3209a13a48068025008a4104051865d07ea05a416e81a7165640aa0d1c02501460af401280a30cba068c00593b88347028c012865d0586068c8069037008a41041fa86b900de0714172872d0a1a46ec2708402808b028c32e83a1056a4ee4826402580de40dc806904f008a07cc8268241209a028c012865f00de0d040d38493056507ce8278045052640dc1ee81f3208112fe90684a189c200220f9c06f0a2e07cc6e088972356248426887130ad61e743ae8d8720a1090649c9040808b40dc022900c8203039c99680ec808b04040d3806f0482410428b83f71b8246ec448840709c21f9c8bf9161006600d40ba83af008a03c41318b191e6d0906051802526210406051806f0c5e410408089392099040603780a30c5e410428b83f51b8204040da88910c8207540d141f384820e7c0f980190ded12361fe8610877f0a3c50b85091201090681b8003091a090482080a30cba0fdc3e5869f0a1a1fbc0b48021057a03b40d38b2c85670acc815424184ae07ce00181f32056403434f882f0482239482641f381460b740f94241814607cc1df824089330e7c9dc41f3800601bc827900d03e6413431c88e30e6a0904325849911f6410224cc0a3036a19bc1f98a0e83e7000c037904f0932410428b81f30c2d1266001900d0482193c05181b50d3e20bc0ba82630c72238c50780170a120fcc1e6866f08ce1ccc37d80a101a1090680690370482123215ac2b5034e12fa120c0a300de12640d384a1209a12fc820872504c609a4120902a897f028c32e806f004a124c81586c51199128624b90410c921ae424c81a707ea1276001869f0c7201ec41788e309c2302c0ba4499814619740b442b580de028c32e80250c5e112c15a882d10b62d1c815449787424b9a1a0c0a30cb20d02249c4e904d2366c5c2448da09e01bc21e83dd208110f638b91d91b810f763d080a280b710e402d4341804a2cea107c6d3022203fe0f3820e8147028c37180fe83bb000c0d4869f077620bc1498d6104c60d0207fd00d03ba40ac80e81a901fe)))) (q (q (ReplayFast.packedGroup 6 0x86e3608a4e82bf0fd418c414f8006057c12d412987aa29d2040c6c10a6a0b12005c003004a002c040814f203e04a4812812d036e20ec417821b002e408c8108735200a06fc0da82591ac1086e80290230ce2193c04a84e1002e1c841e683f30872119c726870482530204811814f203e002c094901b200a20244ab90208253020400590231012408480281b50e6a192c1c786c9202e09a44728829105623cc47b802324da1b741f984e104e619ec3be83c5168a118c094414f81024014005821b0732406c13790210c9e053a1ccc063204209be0018025204a20ec41788e5043a405a0b4c5fb0f4a14342b58644829f00948128671029e0fcc1cc85fa81bf36ac798408180160e7c012826f0102417433880170006185c0d291591f51031e2708094810309bc005808101be05a406384c70d9a0e3a1aec0032066412414d851703f606ac10888bf1a9217fa051c6710145031e01280c70ce2193c1cf80170a122f7421c806f06b20a6c01f91591f39031e819829b018e01ba0e2c3f30e4105a613780df098e04b4040800b004a1f840b48003035206fc0e2905b08f2412212ccc5104c6370a0b4c081001609bc06f87e1037e000c0d484c7025a00940b481c58ce220ec2bd806f105e0a4c12c817482d3005c0d4839f20b61cd4011816922d24b047d5841b1e7e130c6f5809b14d105a60018017035206ec606863d07e60fb44de83ee81bf000c040826f001600940b4835d038a0094049800301be0f04338829b0bfe22ec81443c181be19c4037409382aa0e7c299809316f50d760018081001609bc0b48025043a415c8298671035630341f9835d07fa410a1aec017154a2d144de82e18c7a06ea10ec21d0d96005c27f91f71e1e149429785a90c4637cc20783c6843b1b2c0aa84ff23ee37cc787852d0b5105a6005826f0102009410e82e120ae40b4338816885c3386c005421d8c9e0e7c47841c5a0ae414c81686710389053e27e83c104620f142f7821c810309bc0058025202a19c404084c7025a053c803815d853606cc1dd414f8fc240442bd8735002e0e7c3258647037e06cc628874505c20c82040c00304de4054012867100160e7c807815d200e0a6c1ae90110e6a26042ff896f0a1a23cc3ce8081029e024c1f98cf30cd10d76807839f0c9e22121a0c46708ca07b462781070d2109be005802504de0d04001880920b206ac325838f0d920f6c818826913490d06012800b04de100c404838f08621b241ae81ab06821cd439b88fb205110c6005841d873e005c952441b8046192c5f083ef115e2d121aec64b06b9100e137800b08060e3c36386c920a6241c81644039012002a1f4c00313a10f6e01d8f3d06bb119c0d141bb80061a7c41781a9037601ba1a0c003205e3cec0d4803b14464a42137c00b004a404c10d900f04de402c28b838f0d761b248089007053607ec0bf83db05bb22fc6a4426f873e192c949838f20221b24803829b002e06cc8da8b5f10620fcc4718e75123e4aec230835d0d621ea210dc6c7071d018e10d82308017000c012800b00c640f481f9009203219c4137869b23560b74001867110761f645dd902703561a6c8d583a100460fa41f98c0d052e40ea16ec403206909be0018063207a4064005903f004a19c4804903904de40d445d85fe84df40fc0128671086205a4813406380160094031826f20ba408c338834105b90fe61758ea286834174001857b0ce2185c45293951e7a003c0d292b31f5109be001800b00c6131c012826f204a06dc33883dd20360e8430b88a5272a3cc400792b31f3600fc4349021052e405c00188b9000a14344538c3724e909be00183410016018c263812d004a0fe4137904903560fd428b836d01c620cc82d80b920650f76001867107b9100e28b92f087f30d040058063098e04b401283f9000609be338883b0fb2380c201917f151209ba201c6710af6380c8bf840287d30fa41f74403800606a40378079151e06fc149825984c60964175876b0e0e1c2c6289361188d0fe6101905b03560a74819829b0776031e001802505362eec6d68839018e3cfa14ec3a1052f1afc3f2426f800606a40378a8f1dba4a448af8297053a0c74137821f1c7a38e491d43e98a1a4bc21a0c0030016018c2638025200a40540b386710682402c1eec5170c010d0600190150ce20e8412590110c2e22949ca8f2f0fca1afc42b9006849719c4434406380160094031905d2026408c82a867104960b7682382b587ea0ace45088508497009482e8671204606ac12580030d3e20bc54782690a6605c482c424b94de40c2031c003001600940319025203e19c41d285ff22a6092c80d83f510a224542208f9b14963cc2125c003200a19c434d88f7107621741598293056a1af43659021202e1cd4134896f0db61d5412542b5800618e41d286470c922a2481042b3905e40141599017085a1af447290208567051c12fc2631ac1018e005802500c6097c807823f20ad097e005802504be0a4c01282b5056619c4449904910720b0e1fa8936856b0acc33881ab086240cc21f85330d7a2a9482d83f305690ace149806e84bf4054001883b0fb20a4c8da40638006002c0128063201e415c0d58671107618e441787d9151e097c948902c84bf098c0388a8920a5018e031802504be0acc338904907ea06ac16190330536) (q (ReplayFast.packedGroup 6 0x127482245318c82100c52a91d90a5f1384031452387ea06ac537866f126e23f224cc44110f911763208cd888a7282c80c444d8c8206ea202c2cf080a11321bcc379178605c43cb8dc687f3140400443f194164022173c47305cd0f1e1fe8526877b209c26e43b58a2e0f9a1cac27d09a10ce69558716858b45e438b42ad8e6a33fa14fc005113612dc8b083f51bae09ca13ed1ab086109b62208e4c8017002c010c02104d909662618402844b0fb442d41c99086105c22940df807e09ca045c64909b614bc0e4406389b6143442c400b804a018c045821b0016089401f803b01be3e6a112d025018f15ec33883590872005c0638bde8017086c031800b13e6407a10dc02500c6022c8128671200a002c80c82250af6086c80c86710d72125c80d83f5045719240da849c844b406401290250ce2407c12c90210456089480d422b8456407a12cc3a52771086e43490208117002c360838f0116018c005821b204240642749005072a0fc480b421ba032125c80d83f500121e4c27083b1111646ac12a91bc824b366c201408b80c6002c360901f071e018c802800b004a406404583a52772408436085b1202e09a4092901b07ea149c7cd87a7058a086c10b852304b22ed2112c3f507de106c52a88f322fe1f4a092c5310fbe136a082c39f0c9e21c2031c06300160094092827d053e041411281630ce240cc824867120b609a4156882907fa0fa48a9830d8846467a082c41d02090ab6472905a853f041414f800a8553452c8a987a70326064414981f70d3234a4357427d820a0e7c005864f1035092e47983ee844b402c13e901081a7119c95e4063820a002c3818025024a018c125900f1c96410c81681ab053e415c33883ef08360c4c1dd87e911e645fc1a2829503560ff46b080350b0a19bc2aa822501a50a7e360838e84c30984472424b820a092c0054261905e10fa125c6c3071d018e0928105001600941308063205a1264829826907d200fc7438fa480c70414005829f00c614c436193f509b613cc12592ca853f041400586c300c614c41cb84da84c3403c1da861e849717cc0d041d980360e0a0a7c3ed1945049600581050d8a0e3a082c00b004a0414092826103b2053c804903f204e40ec3388e0322fe23920a7c02504960a7c15486711c0610fc0a791610f0e0ab42a442a9835640cc82d904909d209a42b18788853f0f1c18641d9824a041400580250d720764804903f0ce206ac70183ef0862238c8a591ab25e21434154903511260a4c396873324dd076600586b9024a0414130802506720ef4338857b1c0610c48bf91ab03562a3c0b992f10a1a0c740d58671080622949ca83ef22961ae43678b730776087c14981d90e6221043ce8861053e13ea1ccc3f9189d0aa6011853d1d0e0e649dd8e0501ee0aa45c943c78ce20fbc8a58997155212d45c5835b0526224a1dec6b9004a06ac24b904907ea192424e890916f90ce62638025202a059c32490070ce20254218840309c22294751939505d6313c7974261820a0494263800b004a0ce4804804f207e19c421891ab07de452c362889325e20a4c28687310f3a13ec17582608673002c3628125020a009419c830d0ce215ec030827105d61e7427d424b898e009480a81670496404219ccdcf00150c36103905a85c300fc6ed415fa3561192092c105001600940929009207240fc361867103560eec1498e8b0a6a137c19c8730828724a40a18b95072504a68b0841a824b04140058025024a403c82b867102520ad4821412987424b9c0949053205a106c1348b1682530e8417091ee824b04140058025074a1b0c9dc864704560ef4094815f0ce204920afd05b2066057c8244125829e100c1ff8124825300940948671078d04a6824830d02510f1e36181ba877b0ef4805422b8a621b0c9fa85bf0456136a1e2c3ed107108ae11592ca84b700144474105820a096c1e3802503563f5c81383c5207609a429b8175007620ac4a58f32878b0f1c012800909c2242455888c7087e0fb421291bc873314f4011897a857b14f415b86ed08b9096e0058105078e1b0401282bd078a36840d5825b07ea0e64220856309d23cec29392fb042e3e9a2b1c3f50ac6105c588425ba052096c822882d105646bc8b788f71419158e52a814e878b002427083c4857b1b041d086472772081c15e454b8a7a2aa4548861505564cd215ec1ab057a00fc25f92db1521000e001883a8a93000c5134239800608e229bc003134914b600189128a43000c656451b80063032281c003104913ee001876a832f000c0cb447f800611fa000c003000113e600188ea89db000c43244dd8006213a269c003101d130e001878c897f000c38044b780061bc2243c0030ddd119600186b2887f000c34f443180061a6a20dc0030c71106600186368807000c30b43ef800617fa1f6c0030b750016001800487b7000c28143d5800636ba12ac56b04a90f1e80483c1078b090401243c189c213a4004901084df1ccc36c41058006002c012826f2072403c082904307ea2424558889b111e16ec8cf82ad88324c62138c121056e0ab4138439987ea4c6496b888708da23cc92e9284863313841d84105874206ac36093b90c8e414c082902d04d218941498a90820b023c1858293020a4942139c0030f8d09be040800a84b319d425b86090ef5) (ReplayFast.packedGroup 6 0x3d48f583930de635fa227cf450aee26b20c2cf4f0bce4212059c4c700560aa408f80b3089e3d1c01c82190a7502ce01582a9023e06140598f4720fa230c497936709c214d6004908c830b047c0c29369087215b484285351e9d15b69b48439023e15b497f89ec8adb15b47a241859e8e15b484740b38cb6368a015c60d01660aa408f861d00261164126843508da15ac8e787d10a1a06140158fba830b00f426981848c3b02cc306811f0bfa1e1c30bc8c711360662306c9af023e17f405982a90f0e08640868cf517620a4c2868699210a18261fa86018b0e35d442140b385521804059811f0bfa180c30384f90a7714c467a82930262423c34c850d0a7614ac45c83df0f1518064d7811f0c0204c483e4601823e17f4301811f0c01181e0988fb28c0312dc3f386008c0704c47a3460182623ecc2ffc1b3147917f601c803d1e390aa64d7811f1b420aa47a185e708d241ba2f3c0390bcd17e68d791d90a2e2c6a2f9c3f7181d0aa6154811f1b4241c49b4844f087241bc981800f0a6a3d0a154c11f0bf2047c6d08faf0be600f408f818b0f0e12fc52e90790caa28b415445f99b4241d22f9c11f1b4204c483845e787ee16f62c38d752639147628e88cf1001047e4d7811e888f179c21a438d89c2132422341859086231c1f9838c823f0614229811f08d21b7c8fa8f74823f06142de84530be60e8c08681ab156224243f688ff1762456428783fd006a3b3c414866f11ca047a2f9cda108d247d47b1410d8a62297428b829b13da21748ed91af021906663258457278639f42b5846d033117be09d80ea8bd319541c745e78ad611b48e741978536065a2dec4690b79177e8ec91af0b890ef61f6885b04d20ef460445bd8b7a0c642298f208bbb13e455845d787da20b22e3c09b07fa00ca2e2d1d31c66495a2ded1f5030916d60d4937b07ee2aba2d1c6550551166e3c384bf11fe0dba22ec26308b906160988184817f06a405f456987464ee2227c0c50b2e1cbc2479369003e113c31683ea805700ac3ab427f8026116451f8778830b26bc0c2845304fd06160c28569135e0e8c9498da10b3600e42da85a28b370e8c0c285691b424a4c4d792270b8a166c1d385bc8b8b114c7c045c3961205da2dec3e9000a09a49b390de8b7700149b3459b843211a42cd45b59f02316c7b245958cfe1ab22b4c5950ad2114c2d1c4691ee11686270815f82be46f22cac5950ad206146d0830d00723d9462d8f810012316c7c0850509c2063c16489948b2b15a40c285950205166e86f89ed2201165601c803d1e45162e0d582190a6e20e4131819308bb0a4c75640a7814e18ec8ae801308b9029e31d915d237e093405389e4840b08143564583807a14c222ec459147d06160c2865708b915ce0e9868c8adb00e42984563a5fa3464558445d8dbe11746d090ea88bb1b7c0c28563164215a422e8f7e8ac71b7c0c285630c8218ec1d184330f261ee22b4c63b0ee9158e21c845f1efe14d422b90fc8a6b00e4437453187da27b2291c03d07c912061e2819288bb00e41f4438b8716106a229c03906190d7613483e8830b04c436f83a306323fac5de81850c8d0c6601e830c81ab0094005808b01460d7433880d5201e123418c435d81aa190482b8655202a0f3c82e835d0a2e0b0e0d583fd0902354441940d581aa0d8c33881ab05ba0fbc8a58641252206ec16143638cae41221abc6550cb2408a18cc65520250b7632a8657208d07ce32b903481ab195c80540a38146022c00580d503e6155416e86550cb2408c28b86410c7606d447d847909021ccc810826306c50b7632c901e83e70094005808b014603540f982dd02c50c361f68ab085bb0ff44848ab111360c341f642118a2e07ec14d82dd042107ce005808b014603540d586410586158c32a90470e6e4114948883722de07cc8c242c38cae40a206ad00f200e195432c865720264014805851703f60a6c42a918505d6035444b885883e70bac0fe416182c2002206ac64123563ae2051c45d0015022e0058655004a002c0f9808b01aa0b0c320863b0ac6028c82385310b05035633886592049028e2b1808b0586002c320863b08a6106c320863b0a620ffc0da8a890a69022e16181f30016190431d80250116158c50580a320ba411c81e86710569028e0d580d5207e028c81340d58356190406a829b00de19c482483f506ae4a3c419408b8016190431d8a0b0ac60b0c0d581f300161904012844d0ce24174824903f07ea148c3848735110e416c18c808a8ac7195c00542c3801615b4161900b03e64054809802507e319c445d83ee8587002c320863b07e2002c32f900503e6405480980250ce2190420d916107fe06cc980851b09c2022c80841f38016190431d8569058607cc229c65908a507ce32a8659204616c480b83f903e50b0e0058655001615a42d882c30356190431d85630ae6160e505903c8ae718ec14d8193106e45bc8a082691bf20fe481d42c3801600942b485b10cae03542b981ab00de064c2c188390586411a2c1c1ab16ee4a44134883923b234649be83f9208915ce14d904707f241640b2c2690a8d03560d59031205203541fa8829110e0fbc1d78173082e05922b4c5690b1640222b4c6550b62401c2b4856d8cb240122b4d01307f22dd480845638c8218ec50590268aab196432b901a8a6b))) (q (ReplayFast.packedGroup 6 0x178622083da8b3f00543d941578bc2055a148c03705210de63248378872f1b041cb42718d8a09c21a0c63d0681042622b810888ab0bf450d432785c6263a095c32702550af63618d84814f004c05341c3857a070a042c4550109030601d80c08a0719c43f141e38d8a078a031c16b00c50b9617285ec867f194419f40938882140a048c533154a0244049452f877a42ea216c6cb085914663658a0682ab00fc1db40918a6602440aa44898d561ebc35343eb808215f43da43338c961a120d7c5e5035e09aa081c063066642740818da120ea195c46e909b053606cc5dd8831106e238c490802311b50cce08183a11c3223742a5410380c6040c840908b00560ccc9e08fb708e64b5c220919a86670c3c0518041053d040e0318da120ea422c0318e7f0e9e040c84e829b06663edc239803f053611940cb8843034a1f0c8b78921107214648c29291035e199c1e2c19d0e1d0cce01593c1061e028c8da80410789040e1d3839f00c62e7470c406380c6040c1d286af0056028c031869302060ccc00d86c7074a0c341c1852f0cc90cce08183330d8e2c9c340861b00c6006c1d28693005619d498685330f22167c932848907d6028c27083f3061a242401c8b610cc519d60318103074a292c349802b1efa2e9c36441038d2606ac08180630056062c00d867522322e9c0518383061a441401c83f51f0e06fc205869a8ceb018c081802b0d26006c1f08f87070619d488246c988a6028a359c7e7096d1abe2cf80c3257d1a9622093188d4307dc242469f8afa1a5604a8e590f49040e03181d902061a4e01586928937007c1f08217093648a49a1410380c600ac0c586950356040c87d8ba7061a028c01c8f73149606fc20583fd138d040e015869500c60f840818f728d2b018c34a83e10d2a06ac031818b037e102c1ff869b938e292a34ac02b0cea0ffc5588d1926021eec27080091f1119d60158ab1174e19d2349c30d174e010405146898ade028a342c71d1cb21c6a19cc5170671168e18a85a28ceb22c4051410380562e9c08180a28cd30c3c05140c3a2b2030c93f441f8846107c96b437d87da4aa2116c009045a13841be43a98752109a2e1c2690b85199601c866394963dca081c039020519860028d9e8cbf00dc7be465d807e00dc7b94653884a108c8e7463f89c2090231cc917014518de239803f0482001429387c3114e0ea4526459b8d421e0a28ec1d30471132e18784cb0add03861d2859f25062d4c18780e10019018e0158063174e028a0fec1d31ab1068e23392fb03da068c1c7808f8d2e1a32031c02b03fa0c64047851d008218dc36380051136018c25f81a907fa166c2d18fe48a3b06a41d284c707fa18e47ef863f0072161400989091562003444d88ff0fda227c42c919f0cde19b40198ff50bc61cf439a851d125918fe31c8fdf07fa06a42cd89f31fed18e6363852f9212474444d852e8c6f0104363859387ee0014203888f0a1a4a34970408f863207f4015808f0d8e0e9407d8023261a14cc2c984db22b60b1a047cfe90c6e023c7e8463780820fa41348636811f06a4047463787f23fb230ec64b1415023e587861d011d18d6239883c80c713fc031442d8cae10b2317c7d910ba25aa306c6c10bd115d60548d830725117621c914683fb03ec015860d0aea45ec18c845d1faa119425f916f03fa18d47fe41fda30a0a6c72282eb03fa3fea2c5c8a50e2d1176015857522f611722bac60d005618bc2ba858b008218d425f458b8082119440a810f043220e44168787118e15f41da8e250356162c4498b730a6e05cc7ec82950532087c132824916e221dc0898513104115d608180390b0a242421f8e171c264bec0f685751fbe16ac2338013046f08dc03341df85260aac15d8db303be0e4a317c62f0c1918d60d585a28c5f2134558426f84de1852316c57d10cd1836015860d22f60c3222ec3ed10721172306c62f0c5a03ec0158c4f25f624f417581f70c1a18ce020830c8c1b3fa47e98a43174a3fd441b916f0c1918be317862c88bb06ac22e462f807a086441c8a7e8c5b00ac2c2830c8c570fcc33d445d8326117429b46258d82196c1c741fd8d7607f230fc1f7249d1876149826318e5185e943931f25f918361d086bb03fa4a4c175865b230a3fda2c2c041007a3722015c6df0055158e1fe81b30dcd00ae4d7802a8523026c1fe81b3023f277425b402b823e00ac148846921010a46015811f030a403c7a580390522047c01585631f6e3d2c0c2900f00724da421c886e8ac700ac08f8f4b030a403c01c83c1896e1f9c2ff42918c12422a08fc1850dbe047c015829108d240e2148c291023e00ac8fa90430ac64da2148c9af030a047c01586df1e7217747d2402b935e0614234802b0522161480483c1135916160c2802b052204c48054579853605fa2b1c4390ac50a4614880b3803602ca148c185052115b64ee889085230a442bc802b0ada0a448fa8f328adb0614148802b0ada15e648486168adb0c3401b91f51f3d14ee68f84868553115c6f74291830a00ac0988f350bba3e820c2cdef18461a1c2bc410d806e0012015c9af005502ce24a829126c500ae263802b03b202cc26382a9021a047c0c2853b1e8a0fd4607883911fa2e942c281f70d622ed229dc4c70056006c15480390f0e0fb45d88cf50a1a0a4c07780ed029a) (q (ReplayFast.packedGroup 6 0x4c23385ab03da08dc97d42d780761ed2129c03704a505c6317892481bb3eb401b8f40816f372c0b880dd016d0ade1fb827987de454c1eb928f0d4d04ce04e84de81870e942ce80c324fe2e3426c8133118101c613c807081cb0a4c0724253813621b425f421589fe4af20a1c457010a0b5a030c061211241c4831846920fa0f8c8458143211e1b143c081e313fa2e5417e85e88287080c10a908c80c301848399065056e41fc0a18da121260fd484c8253212e1b14503802502420a145a8909484a70fd46e08517112e48148d5909526fe1afc28f4143a0fe1b2c503802507ea0b6c08581e3080a050c12942db8d96281c0b7909520fe0fd484b8735164e1d1483281bf099d0ade0309073056e424c1d3839f20ca35cc9eb90970fc2051484a42b7874e0c4a0a2c1b308f10426279835480c3018482f83e320ce042419e814520d208566e58c1106a20bf415285e8828b41846d0906d09d24c045a88887200a454c1c88dc120d504261f190670c964f0c73e87810ad611b48e7906a80c30e8c030814520ea0424837821520ee4fdc3249079196237047a188910fce458498c843926c617fc7d7421587ea13a490283ad0a2e20e447e90790caa4c049508378828b0e8c084906f042a192490b8cb10c1e05147a14215821241bc83b82151e86089e2498c4e842b0fd460788fd042a41e40858ae90bce34e210ac3f5145a49b20a2c5e7200d0426325845719624d8c7a182911f5d018601583a307c6042484f80610d7e1f848438dcb050a0a4c1fa93f70c92429428b8dc11b7a225c270839a81db231c2e240618056427c8518469210e0fd4902850d0a2e42940308121056e1b1432a872d0e62182c2f580ed01d6001c00d832912e504261f181090fc205143248cb107464fdc35f82270afe372c1428c1124560bf42f482db0dfa13849b882150166231c2f3884b1e39089e32483a327ee1afc5039009202627f41fa8dcb050a145c18182fd0df236f42f4879709c20b6455341458c9232c435f8a070bca403a084c3e30212089c31e8b9513fa0bf424985e903c60512113c781196205160a285e50afe08541fa85e70aee0dac7a742159e8a421401c83b4828b1b4c37b83f5028a13a4902851720261a8440c4145a142404428b881903ee08540a289e30526089a37bc63120111b4e8078631861220648d681d7015117967a585e7210104261f1802b0c96042473e85e50d3a206215cc6cb057213dc13b8aa68bd302a431840758b5e01d22f2c45727861dfc2d386210c46063c54144cf8816133a28fca0701a9138e32a837987fa0de2249d2d908be4bec90d81ed08a31d2c17a43e98d8a17a21efc4ff002e0e0c6478085154216441268433160228ec1ef43e38d962a6c1cecb270b6e114403a42d785ae39f21bcc39d233d0c4e6b98dfc82df05bc1bc42538bfa094a164c2c90b5e10ca169c45905a6093214cc60f15d21caa14ac3fd080d094e25b840722c2143412983b084fb09f49a4421f80460e0c10f42498afa220c31d8694843f008c1f18063038a0e841e78493017e087c9608f9700760fa210fc24109c606a4338857b1c0601bc201843106261f9c8bf8299052a46bc49a8a8f1dba4bc41328249043e13ec3b385e50a3e234c40888ed01e6056c01743e984720fa400283ed096e0c7444788ff105a1b4a249c3e300c61bdc88b8671074209cc01d84928def0f8c0c583150936018c94888390fb206940018fe68ddf00fc1b9c3730f69124e9608f7887c71e8437b8023038a195c24d83a1036a124c3778e1f1f924b049128ee71e3e0f8c7e646f78f420e8432b849b1f8200fc296800504d2000c85d9293217d1bd602082188ddf00fc261852d000a12dc41688fd04ca223c369c7e70d2706d41ff8d7d25fa00cc336831f107e0dc20e2c02d038a1a4c209810303664604189827303ee00ec97d8f4a8d2707143694661877a434a0e2c661093600b403186f50cc200b40d4849b0dde018c0c583a1007e09cc338802325821a4c1ae809b2272071408f46ef80c600b437786f5847e3ffa377c063005a0e8401f82730ce2444430b802325823e4a330c02d07421bbc01f803b23c61984378d2c11eb5198601683a10eb64b0433046ef8f4200b413983bd0ce2435c46e90d28c2f110430b44dd90b646c426e46ed8aaa002a36ec6f303a11b6e220835887c719c42bd8441057a481c1f146d98c9a496a369c02d0f42419a330c03f00763c9a176c43123560f546bb84fa836313a433041af89a6249414d822501221cd49488bad05e60bb438781b1035d1a4e7ad86931f2514ce2208950844308840ce44efa12e42545ba9072885b425c5dd9072805b00b42998898811b11041e9808d1c990d2e0d98312857b110477b9394822f1104411409185ee089202ec4f913d900b62cf802d00ba0244016405d88ae0172044c59d153500b621687a10a66008c0448117005a0b1a08bc6570a6619ec2778b8a805b008c32b82bd005a14cc277867b171625ec07480ed26de0dd41a581170199089611291848d932e8c21f41d5836a0ffc0ea46af8b3a2f0a2abcfc500c63ed219bc62f000506260c3833703110246556855701211a9e09483b08d3700ec78e46759276100a0f8c1f11369199e3178fae8ccb06d41ff849c8cc719c413046518cb60e849aa45ed88824bf2107c019041d) (ReplayFast.packedGroup 6 0x46042a4429989f23d2210dc21b00d7192c035421b84360084832827985223d2210dc64b043601ae0098467189e07b41e6806b0d221744196879a8437086c239803f12ee008483682911ea1086e010804b035e086c3818e831cfe424c8c08473007e10a416284030f6a16cc2ed91d9122a12a42a293da843709e410d839d0532192c27b909705360c4c2fe44f788e619c42bc90a4873b100c1f791d9073a41940fd9096873b11cc01f8401073909e6849918105cd086e85182e1212906be1e78021035e008402582790b0613dc29185350caa425484c907309d21b1450384ed0435160e010804b04f213dc291853508e600fc4bb907b21461b142748a070e36405229ad08705c241fa291c3cf20ea1b1450381af201e00f4849918102ce11cc3da44f7879e0e7c32593d720ea0184170907a89df424c8c0878a87bf0b848524279879e012c010827920da419c83587ff00c109e601083cf035e012c13c907520e641ec3ff907884f300841e7804b00c211cc01f8279213a0e764bb90a484f30b9c8c084010a2e225c8d58b71010318c406a404b81021a0c0254081805a020419b804a8103012c4f98081005a4244844802120c6012c847802d00ee09e2040c0810ef2012a19bc7c107bd02461fe8b5e8103012c3258df90042012c325810b01020244832909709fe034c158c05d1e910246025864b0216020401082e7053219c4852829b007e11cc325801709fe282c10a891f0c8210e4230846307e624546a1889503ee472c213856b0c8a184c5394081809600843258df90c961dfc04086711bfa41ea040c03f08e60b143da850d0ad607043b8404b805a008404880810562423c361839d00950ac60169063056200b419b858320150cde2ce921b00ba180a158c02d035f104c0304081835e020415841af805a024415890890042418c83e908f066e41c401680e120160a6c01f8e6f1b5a3d1c22088b10a4620e427081af0a690cde2d882b1812200b4844907d212219c401f888884f30cdc838409181221b7c0488081004213dc13c9061210a0a6c6d684ee84f313dc01080910d8e09e407082b1011513de04884f70b6241ba27bc091004200b403086a1056300f414f4279a0ca1e4484b409181220e9401093f704f20ac483090870ce241fc11384ef85223d121a8c4f716010ac61d280910d864fdc158836b044e0d442c942b18042024413c83a50d86482c14c82b10f1a020a158d2fb03ee1db43ec8ba4853341b4338906484f3008404886c30caa09e40b7c3ef22a6452c479837881231e240b78299056241bc84290870ce241fc382809085630a643c482b1214a19c484b870507ea3d3c01b85bc86d3110496b42b18f120da414d82b10d7a05bc14c877b09de1c143ca8c3b172e0e121b4c16f05320084016836885631e240b78299004200b41d2836905361dec3c887050f2e191c02e82b08f2f1c14307879586a214c23c8c29b1b5a3d243c6c10d0ed91dee239867107ea24546a1889103ee458497d83bba6963d421b4d07b0ce20182048c0912012167461d93b3229a12445c684aa85330a64842878902de41bc14d8021062a0eea14cc2990d7a00843c4878b06d2425c8ce840309f23d3a1b4c02d02ba018214cc78902de0adc8379085210e0da483f870501220a6480440919e8a00dc048416f8f12008401682470ef601843658a07082619c484390a507ea2454448816f11c6428c0d9926c8ef7091c010802d0ef601823c4c02120da41843c4905f0f1a19c483287910042089c06e86088f231af4099859d200a134c3b6478d804241843c6834d20c909e6830802d067a09e23c6d0610f1711cc2a447898d961e0c33883688f07091c3bfc02d00c11de63e087788ef71b2c1b44779805a0f7a3bac1c322591dce01c8f9e8ee341ec33882e68337005c0cd476d911e226c705476ba41a425a2fec5fd2125066e266819a8ecb00f401b8f328eb7001407647598dea100a0cdc45717be13840cd40ed913603b212dc25b25c118fe31f800886d311cc01f82c506d21ed2039c1b507fa00cc039919e8eab04349b34753806e0ef23a6c45704290ab61fe82ac8e93212c9b3473f89fe034a39ec1d305d6355239dc4731096229c38d857d09c2109c53d85268e7311cc3724731874a485a397cfa500723c9a396c03b07791c9e11b90fa8cbf0fb40d2865e82671af409993c88e4b00f424388130afe13b41c683e689bb0fb426e47158ace103a359c0370d65039617b857f26fe03948ed470b8af619c437740e581ca044a08fc037023d1c166588649044d066e8de85070ad6066a380ca25176d047e04d811e8df70e0c0038a408df300f40d846f7806e00f479a46d3806e34c2359c6b3250d1a8607086df01451a6e1d292c0825304a497e4695a20a071487145d78bae35f2305c4410b0d17f684b90950a2e2eb22f5c5171261179e2338d8e8bcb15ec34a45c59d4610c228fd12f038a43da249c49320e913ce8378f43110241ca04cc099023d07be32681ef0d1913b6276898889bf00ec1b944cf8c82281a25cc531211d124e0e29092880b0a6c7dd407186ee01c21f1c3df04390ed60a68310875b12e43af439b807e1a6a1b5c59d00950d564258a5c80e30e1c152807086a317f451c8f2e84530a4c15582bb045236ca194d1f108010c4e00b85df12450b6e35f8a06846f))))) (q (q (q (ReplayFast.packedGroup 6 0x55483640ed80d63d0206fc64b01d90206123806080bb02e406f8021010201740159089007e00ac8448005118e0024270871b237a402c2b5819c80bb424408790710226422402e907d0e0a3d1c01b83c080bb363c0828459211e01747a341138ce215ec01f8e6f1ce6121c00283e712ee472c463847508de10ac9a485b90a860574198410fa122091c35f8a0720160184338857f1b960a4c60882eb007e069424383eb1072204c08740df8102237404080df0262195c1d0829720e6044c24b909682270a6c6d682b081bf0204089803f0742037c33893f720f614c485241138cae0a72087cbb90225027e2bd800506e6231c453800708ba10aa040c0b9021e020404f8da120e1027e05c80810056043c844803f211a027c83e84e907ca1d04139409f81720204015810f211206944918839007e4234737874f073e027c805871b1016183484782250536065c28a9291228a1b540fc83c4813f0c3c611809f097105862d58467025e01940f88718821f1074040802b021e41fc84a8da120e6195c0b080a300461be20b0c3a100560c3c611812d013e3d2402e9096821f0204015841d1b4200fc1d0874f025a069400284651072216c49188c7111e20540b080a30e362dc408785770a1a059c0b8862b269505c6841906f210a49ac112829b0a2a4a4436a82cb04ce0bcc0d6826b0e1d059e0158699052633d42794161807e0c3c61181d3013e058412085e10aed027e36087a7013e38620b0d06f0a624212096c00f189103762a58e188103020406e81552146421c2748241210d03b6231850717b9037620e8081017200fc0639090810304b406e80ed212a41cc83f84e9213213b4040412d846e03b47a480dd20e6012c14c8839013600840df8ba5036607dc40c8d7f02ce04b40558a6681db0374098802100c1037606e80b901da422484a865720fe13a4011844b1b3e33d43178293212e14f4554835b27762e2a076c0b902624234113907d0eaa3d1a06ec2470172012c23490890cae06cc035838f1e921b34543811e8173012c01081950172419c1489067079e037403080dd20ea427c33886bf140e403c2c5873881bb03b484084ef0d9e34b43ea909d053633d46d981ed01b903b61cf864f01da424c6db883910b621c44b5909c81db193c3ea909d053633d48ec872107e6467c236824d01bb13e47a540b981ba11cc07680b9032a00840b8816120d505c601080b9032a03b406e87a702e20f3c0048d8709c215ac8de88bf22a60cf448a417188e61aec404810520d606bc8e740ed8172008483682e101bb008405c819501da41ac8328a5d0e0a008406e800481db419436786d90fa902e60ca804b01da02e40b881a082c3145c0b041fb861630420d0c473008a06848e78637210906be209856b0afa028c187859b0add0686209856b0afa028c0cec30f276105c6025819501da02e4239841304de4cc430a87430d320aec8f585e8817305c405c847308260f7c3ff91cf20f60b6c0b340b982e2041423982e120f6421c2a480b90ef505c60b8832907bd05c631b8105082614d2076c19501da00ac0d0802b033a425c14d86bb03f6215445f918505d605c42f5419d805609e43d386550d7624a44d385750e860aac39440ed804203b41e78061033a426484b8517053618bc463892509a21c4c3ae876107a906763828d37058a3d3a076c19501da067483f83cf00420fd49fb81bf081606cc4e3419d8caa15a40ca418d85fe45d2076c021079e01840ca81050c9e063484b829b0c5e33d40768013053106360ca864f04fe34dc7a780370e420fcc2038805031a33d20cac04b004206bc1e8821b035e00840ca819d0c6e41820ced06520c241a40c28749200906561388429035e06741148517032a217c49e907684e3086c0ce81af045209c41ce4429835e086c0ce822904e241bc842893d032909c63d3865504e211cc83b906f09d22c521cbc0f5020108a610d819d08e608a431b90830af24212114c19d08e606bc015826f0fa2143434c91eb045109be2b5857d0cd215c20cec1af043600ac0ce81a19b4241ca0cec02b212a41fc2748e770e9e068484b851705362e1c8e9930f1ae222fc23b914b123a4a448a2871303f206720d0c02b212a41fc274826f0f4e195436087030056425483f84e90e9e0fd44709205128e1434289879f0c2a0e5c0d085651acd09be21887b111ee312c286826e843706bc10d804b00420f4683382918056040c849421b8042086c0d7829100424194306906b0627145c3e14291830a4014306835520d5086e0d781a30042086c148831307a2065601f8473035e00ac28b8401112a225c3fe91ab16e2028c54b856f1e8607dc0ca43d1835e0e766d09078862718340d74291879e018210dc1af0436068e32581a2843706bc18984730c1a0a4410d4313805609e210dcf4d0af23d3a0d7c3130436012c0d782271e9600dc3049080835f086c1138313043600840d7906120d203742dd41af84360c4c0d7844f058b00dc27c800519ea2ec40c6c50d052612dc3f384870ffa026c16283d1031a00ca189c46904350636018818d01e217bc03e42c5852600dc25b87e70136094c290818d0276487c017421b8096008410d82c52126419484a831325f607dc84a909320fe13a42424313a0fe3d2401b8005111e32fa162c473058a18dc29a42c5a102) (q (ReplayFast.packedGroup 6 0x10479c424183660ff428d40ad88ae133439183cd081e02b49de406d803201b211dcf6f0ce23d9a114c62106a107962398a528303471c0f2863d068e06020c3c015050e0c9c0c342258de60e4c0a682208183161406080248443025c1d68c9c843f13a4276418d8af606320eed1b307d906b62208082833f1d943b98f20833b06cc0b4c3ff033d052e00a87a2828300dc2c3400183b2000206fc14b135102161fe82248003000403186e300950006371800080d302141694001802e0e7c8ac800100d237f4278802d07c501a600b839f22b2000470d84ff005a005c19b861d02d2037c10a8461123e103c30c8b8d01ee1564034814101d6032c8d693cc80031b8c0004165802e1e8a000c469000101fe369872e80e7125c087400180e600040d687211b1e12ec284801703ba0f3c207856706ce033c144828d015207340ce88f480e700040d6801700e644ac03f90f104d2151c32580df03be446203fc00100e606b400b839f22b23fcc0b29119035644ac1cf83fd0c9601ac9eb8f87225a026c03f82ac82cb0e7c00b91591fe606ac895818b0386008c09687750efa3e1c39a81bf0ebe026c53487450ac222da039c1ad000205940ee8017073e45640d58ab123b21fb40358221061a087c0398ff484433f4c2e38f6683bb0e7c00b9159074e10747f48ab10e4e197a0b2c1ad02ca000400b839f03fa00948ac801700d616142bf81ab07da121c00283e70a6e20b441c8813118e098c0b98b7326e2187c1c64165835a0004899841d0442000488f83e9028a44d2000c00102ca1c846c784bb0a120f3c00b840f0c42159c2f38b01033b46b406782890bd202a41224165835a08fc0ce8001035a44e40ee816521ed07760d6819d03fa18cc82b419d835a00040b183fd12122ac444d919f08460862000c1ad073e06743278871083a08fc3f090ef225206ac14d85e71f0a00040ec8ff0833b06b411481dd033a4484892866321d5067611f819c83bb06b411481a9002e107489091250ce206ec0fe81dd0c7a410c891882318c2146a11ac64b01be077a114c229035a01ac11f823504762ac211ad0ef224e08d47c2423b89360694186803b1e5908d601d835c845306b4325801703fa08a43388685046908a63198228846b1134005422986c6002a112c09b0ada2452110d0f32266087e134823483fb206418481f703fa073a10dc03b098507e6125866c83e31e047f7405d8a12285c3908bc11b1e0a3c1df868700b9077e01186570efa1c049b78ee4835b0e7c0d0c01722b2012a085ca171782042c11d8bae833b00b428f4197805a1a520cac37f0571063601d82f882ff00b424941718042155a0b4c6bd0681059e362845482bb00841ba410f82d6087a085c28f091502e6010906680d324342d2405d8aca0b92025c04b00d201747db86c70c3a012c02e8fb700d203847cc802d1f6600847d6802b0aae010414f8fb080d30084025805d1f6e00b41d28fad00d2485c9fb8fbb01723ed43cb80608173012c7de806900ba3edc0168fb30ce202e47d880c795021f2a05cc04b00d2017470d8fb680d3012c0348fb5044e3c74010805d1f6e1e0c7d78fb91f5a1d347d880b916ea3eea05cc04b00ba3edc0168fb30d860dac7cc88c30ed901a60258fbd0ce202e47d780c70042012c7d6805d1f6e00b47d98fb107de100c8a58d1907ea4d2c78e92fb00d207dc08584052289031e0258fbd00ba3edc0168fb300d6085427f8017073610e448f83f30ce205a205cc04b1f7a19c402e8fb70d96281c7cc858100821e9421c80b9042a3ec205cc04b0ce201747db802d1f661b2c2018d1907de454c5038f990b0201043d2843909322bfc78e850d189e07b403481c10e961a4202ec0b90042012c7d6805d0056155c063863f1f61031e02e80450173043c0258fb901723ec40638fb312723eea087c04b1f7202e47d884e900423eb40638fb300ba0fd4902850d081a1a6205cc04b018e3ecc0108fad1f72017401585570e9e37ec1cf864b1c323eec28b801701723ebc14d85df02fe20e442d892308e2064c8a2914123b6088438940c780963ee40638fb109d200847d6805d005609042ab40c780ba08dc312864b00963eec0108fad0056155c1cd89550a623eba05ccda100bb012c7de805d0172012c0108fad079e031c7da83a301023ebc69b93f71f75031e02580c71f6200847d6857b0ce221cc1ee8403087e3e647dd88a510ba0b6c9ca8faf1e3a02540078929031a04bc27080d104c60a2412783930152077c175814b0f5a0d92063c02100963eb4390810507e63eec28b9257112e226c8d5937f1f320b6c33340b980963ecc05c804b083a3ef4338857b00963ec420188a5272a04b478e405d80963ee402e8fb5018e043c7d8811389d226b2087c04b00ba11a47da40c78096017405cc6071f6901760258fbd0ce215ec02e80b900d60e6a05cc04b018e3ef202ec04b1f6221a47dc404b809602e402e908b0042419c087802b1b42124a087c04b00ba02e4845810f0262424a087c04b00ba00fc1db909e80bb0174010810f022602e446e90628227043c010805d20d2044c83281851b42401482f846920c213a4672411380ba008483480b920c600fc0ae906109d20f94220811282bb008402e80b902ab10748314113825a3d02087c02100ba02e4831810f02624192087c02100ba) (ReplayFast.packedGroup 6 0x5142b790c90ce215ec17641178122195c32c8087216a016c3218141218200fc08b8555028a132c864867106b20be422090631dbe3d5a08bc6590cae430401f86cf011e0b9427087c4811f195c32c863b022e208c7ab843925f607b404741418cae1964086d0b50e0a46247ab86b320c5021e048805b0caa19640c681f1010e42f40898fc114ba1c140868f54810f196432a86410226021c7e58f9b140e2a547df8fcd241a138428b86410c7617e410187cb10b6248c3ae87630e1a363412740878caa19640fa856b010e10cc21c8705040605047af42038a2e2e3c6e040878ad6190c236842f239e0d5c04382e3107907d621a8b97241107c60c681f10122016c32a86590c8218ec08981f51f960fd401e860083eb145c1aa83f517622bf446184e110f60c6c02541f1831a024432a8659217a044c1aa8fc0833b19c4439418d8122016c32a865903e206348678517241a138432c86410c7606720c6c0910caa19640c681f100b6190c320863b03ea145c1ab820310ea132c86e420389c2002486e833f0ce2199483541f583e207d431d894f0cb2190c57f863914961f0c7e641f58caa19640fa832b1ebe0f747b041f58cb2190c0fa84cb1e6107d622084a118ad07c632a86590c8642f485b851703e23d5401d829483e3145c960801b0f863f020c6c6550cb2024402d818d217a42dc28b8b71137222fa0c6c6410c7606348678517241a13840cec33f063641920c6c57d031a0fd4439867121ba145c26888bf117a454c8b08d81082e0eba0c6c00909c22c1c3df41458c82155450390a88123024432c8657218642e41fa81131f8e180401b87051eb5044e10b93c106e612c2048c659028a42e202dc65900b6024485c8113028b432c32c865721860fd42938fc714ae07b41958f5a8227196402d80912172434c32c865521aa195c861863b016617cc7e388fd0c120ab401b80b9129e3d6a048c05b0122044c32a8659217a42ec28b847b08f207d483041138caa1964321863b022606340a2894f127241ac65f888f149620bc7e58d7d11ca212c0e990b127520d5a0c6c113031a24e465f8887111e1fa441786550cb24a1c6be8b551f95063632186590caa044c1fb87bb110e223c8a98dc120d600548ac810d1f95051649c8f5e8227195432c90d90a2e0fd46e08891112e45848d583af0872044c86683dd26962dc486d8f5d122e4082089c6550cb2436422384328123196402d8657216a196432b90c509d21954863809116d2418a048c6590cae431432a90c70c7600549b68751069d016e32b86550c82167c02d809120fa440487f81ab0e6e437c50381f30376167c83e8063220619c487d870508a63dc2048c05b0caa195c048859f0c82044c88990830a2e018c88a8145117e0fbc9bf86712076441c5038d3721c90516089805b0caa22ec88941138caa195c02d80910b3e044c0a290848227016c32a86570122038e0d583fd156224248ec87ed11fe0f5c01a80330cda151c28782cd1215024687e910f221a0ff42cf908103560e2202dc59f0cae1954048805b224244dc84d83f500c606ac89c91f5225619c420d83ef11c60dba02dc3ff0122195c02d80e322361c147c086570b3e42340598ab11fda1fb494340e38b3e423403191270ce215ec0018403057a20bc7c08a8f001e098c0ce405b8b3e195c32a86590c82016c071804b2142428c28b8dc10056225c84a91ab042e2dc434440e387ea018c0d5913d01c6145c16190f880b7167c31d811307ba016c0d580611a6e425202dcdc11122238c8b0917f07ea167c071806102e60ebc33681d300b5044e2cf90a123ea08fc8984091812213a408981ab031a0fd465f8437110e074c1e5418d8356195c32a8207031a07c439b8c5b223907c627486570caa190431d8203223a43b450382dd09da0acc0f8418d80c613a41179128822713a42cf86570caa044c117908e8227167c02584e90cae195432183f5240a145c5258f4f0226063438d90a51686404a089c4e90b3e044c1ba40918b3e195c32a8659056a0e34111909d01220182111c64123ea06ac1fa912d0496088c149829b04c60974878438d8b3e195c32a908b224606ac1ff8389a4da242447f42b58b3e040c15a908b224644940d5867107fe146a15ac59f02060e248ec83f51a32375c15a4389882623f4201867123020ab489d418d8ce206321bac76b21110dce9b1849527e6085c52b87770b290d9e438810e86cb10ec21a43519f8a1d4c7ac4347859614ba1a0c6b90c9e1caa19bc02d038a432a198c2691c364332194c4e109d20b92069c01701a6179401d8f5685f315ec43488750d920be4270826307563d5a193c00921990c2e1d0812d22b23d6416d8fc485f3110419d8b8105e71384172d0c500124322171c0371ebd017e02c805e85b700dc26142d39eb63f1c01b880485973d5401b8fc085933d5c01b8fc2858b11a430490a681af035c7cd80371e61035e01c80d685773cd427c8fa0857324a40b38c4e856713a49ab42b18902354429b429d8b3e062c0df840b138d0a66000906e85230b242c489ee851b19c41c44287a7ee445a13fc3f7053e107c159427982920882138c6711fb5060e171818284d7164495642678f0e12fc44d88ff2296138a0f7c3930d6e07ba126ca9d0ede1ab2125d12d132644aa122c03b0489083e326820e848b))) (q (ReplayFast.packedGroup 6 0xfc2be884b0e36149c45383a88117073c0e881eb0151002e0458003001504360029367182604c47e1810d218907ce22881ce83e3316c7c041b9827210ca058cb351252117c05888d0836742cc33890aa82f305e416781eb0db905e60e68179039d06be2cf802a83570c0452f41a383ce295a0d0d1eb062d066e39d8fca83271984856405b84d2016a0c6d0a70b8642ea0a2c4e109d20c9a084c6c70212136a08bc0ad01c700043a7811680df01bc07186710002045e2cf80630096126c52b807903da22047a340e380de02b6000859f0826018c02582170ade0354020818b0a620a7c25f85a3210901be03780ad0ce2167c071832b0207012c6a38f50815b02b42cf867121222ac41f681a500763fc46a38f8480df19c4037803f007600047f38d471ef501be33885310b3e000484391170caa01bc2cf8001210e1cc41ae911481c7107c18640ad815a043c016870300dd02b62cf80918936012a037c00300de058c2cf81c50ce202b4103810f0742018c24d80912772400a056c67100c6126c056406f80de058a069c2ef04ca093a056c00101223f9a053c0012221024601f830c80df01bc3388063000602441d386710356104c03183ff053a029c7ff819308e62a32053c671040e09fc89493b9224d024600091171fce01e401f826680df000c52b81d3035605cc41691af1052454c6ac81f724be0a4c20980630b3e0fb40208425001634046dd850d09a2104c0e281928007000c000804e80b74f0439e8a56809f01bc02780030c860682027c0030c76190432c804f00b6029c0568469012102b632a865908d2433a053c6590caa000c053841300b6068c05f81b9007618d400186590caa190c0568c531f9502fe0018045014d02b6027805b00de029c05685170c8206bc1ca40ad809e016c28b806f014e190432981af07cd016e05380030346000c027806f014e196432b8f5700b6430432c8657002e190c05691591f8502b632b865920c606d401d86410c76047c1f99255035e1682053c04f0006195c32c863b015a432405390c110ea138433880d2814f196432b8003009e02b4053845726c60b2400288c7033502b600180bf08ae195c31d80171b1e02b205fc003002e013c32a86590c8602fc0718517091a194c14a40e3a1ba0b848ac8fca817f01bc02786550cb2190431d9065219e024628b847b10b2433444b8ed70635021e2488599241101be3718002809f000c0ec804f0cb2016c865865721860f1c7e340619b4242b202dc4690005013e00080038cae1954043859f00c2000c87e9081221e018c888804f07e24412027c0610006021c2cf908102263f8438285dd1ee9000e0308655010e167c00190850cae038c880400380c2021c2cf86570c82000c03c804f140e016c03181ab21ce0a6c69b806f0422442a03cc59f20fa018c881404f80060184043859f009e016e03c8117210d013e28b800300c2021c0818063207e145c027910b00820f9a001c061010e016c32b80bf0006024428b8145004a4dfc45d88be828b024428b80870cae016c03080bf000601e4081cb1f1561024632b805b010e018405f800300f243ec0f9811306323f7203cc0610b3e024483f40038ce2000c3ec8145035601e49488102828b19c4209859f20fa0bc406a40798ce201e2081d02705e2437a05fc061010e195c3208a07017e040c33880030c5e123486f40bf8e0a19045038061010e167c089804b017e3f3c2ee8f628207167c83f80bf21c1018603080870caa195c01a805b031a040c0318163032624240a24193a24a19c488c414591fe223c0d583f50d4a0ec4337912d09c21c244148144831b195432b805b010e00d4030810323ea2ac408984f91fd5040e0318103224a3dfc48480030e0a4462081c1ab0c8218ec1fa849d23ea0fd40d591d11212138444d888f11fe375c3378145225a1c2441440618caa00d4043859f213a012c32b908b1176221c97e843926c6424c081918107dd00d60c680610b3e195401a804b0226085c84b832b25f63d3a01ac087031a018402d86cf03560fd44848ab111fe1fb433784490069063603080870b3e195c32a908f031a44740898ab11fde1c1427c8f82831b167c8478063047e44a2030c0870b3e195c030818d00c600ac0259089042e36842b7907101460104298418d8cae021c2cf806100b606340c9804b212242249e0857b000619c417587d907de13ec0d983ff236a23cc383866e832702fc32b81f1032608fc8774193835619045038dcb052601bc0c9867110721bd41b141f18cae190487481ab140e372c012829324be0ac40e9803d14ae3fa20c6c05b010e0184089859f0096195c05f81ab15621fb40c682931b963f4451e87051ec90636484888f0caa190431d8c7b24be098c0e981cf039a1a8c219920908720ecc2708e150dfe1b8458c8d2501990186043805b0a2e0fd46e08dbd112213848bf88e300c2051654781ab04c619bc3998e1480c3370444b91ab1122458444d83f50a2e021c2cf86570cb2012c0898a57042e05140f6862f00c20f741dd41458b3e15bc051862f16e201820a0c2fd060617a208bc59f009619049e081af1b420bac482906e8123167c047c1130095021e048805b0d9e195c32a8659010e42d486381171f86295c10b93c102260bac86081410afa023c0f682e51eae138429941418aaa) (q (ReplayFast.packedGroup 6 0x1aa2055c1c70866482433f8204814b02cc01781cd039e082c08080f501ee0c94043845b07b204e420480ee810f073417a843280e700bc05981a106ee021c0a880a50c9a1c440f3807304964d3407340a587461b7c0019293005e06bc4d780210166035c098804b014a4f0c05584dd068e09a430490c4815700bc0d789af004202cc06b81311b420b1485440a5804202cc0d7802f135e035c6d08005118e0e8c36f80032526012c0c981a106ee021c0a891eb0ad616349e591bd09a202f4270850d01f203ac155815d0199021e2cb92ac80e70b7c0c14053800604c407780e70aba14fc25e867f027d00be039802f0232065c0558053010e02940e98173105207f43f481ed026203c47e885ff1ec903c609881d302e620a48a5882d03da0e8c94880f109f23fbc1b593f71fd6316c7f640f182620e8c7c1836b27ee07c47bf40a5810e01cc0e9811900a6497c14980ab02e620b40f68197005e03c409880a509f23dc2043c02f229a021c05e807303a6046402980ab02e620a48a588f322a604542ce8b8c822b000c1bc40f1805e02ac029807303a604640b98829229606440fb81d105d6497c14981fd105645bc0cb83a3014a3f3c9488fe527ee30247f14053805e01cc0e980210232065c0f680ab02e620b409887f7022a17cc095843908ae03c47e08f55006e014a095c07303a604640558173105a00bc010819703da04c408a843308da294208acfc305b63d5a078c0d30be63f0c04d8f5681a73f0404d8f54817b16bc0dc40ab836a0462052ce7d08ae4f0c52084830b1e001c09c8e691dda200c2734033847e08f46d8402f817a01cc0e991ad03da078408c81fd00c606a476e8ab1200220a48ec87ed0526452c0c881f703a208fc1828393005e08ec037829b1e4a3e2c00080f506b63dcc2da8f7c805f01cc0f091ad017a04640d481d31dba20a48a5819103ee07441828393058207b411f882b22de40040fe8033000200ba019c34500c6056c052809b02fa080403788491ff2385c0698876805f01cc0f081ed017a04640d481d31dba20a48a5819103ee08fc05581d120020a4c55887ed00c607f42cf802101f600bc01980f1037e053c011865706b6039c08d8605022a299c3548a6d148e19f43ae812b14d5053e514806f07fe0ff487d41198b3e046205ec59f017a04660cb804a817b008403981d303da065c08c8021029e065c111807303da3d6401b80bc832f01cc0f68171842e09e20a7c59f004201cc0e9814f03da15bc10b8f5902e200dc2eb414f8042053c03940dd8742237406e810e829f074c0f6856f042e046677385d6817b074c2eb40738b3e308c9d4825d070e01cc03ec1cd042e012c0fb8021037e28b403e83a7017a04640588131081628a45e2814f15623efc04d8f52829f34642f983af009a3d9208cc1b316262ac40c887ed1a3220c48bf88e31dba0c7434940bd874e02f40d98ab10fda0ffc01940bd816204c4055840b1452298203ec1cd042e01f455891d9017a053c098811921bd053e0be80f3046e0772079d0e70ce2438205ec1cd042e07dc1fe86e7017a03cc11b814f02fb09c47e9414f813624547b340f39f9e245487040bd839a085c05881191f9e026c7b1407d836604648534073839a097410b83870b3e008403980b1026202ac08c807d037e102c0be80bd1eaa3f0485a809b07fa298205ec59f0042073412e821700e602c4098811900fa0e1c0be840b037e02ac05e8fc3029e3d5a05ec59f004207340e7825d042e01cc058813102320e1c16080f502fa102c0df80ab010e012c2f983f7105a298455d8bc502ea0c7413180bd183e0dc44878911252e211c079831f0a8216bc60a417d8b3e06d4025414f81360ffc53041198c96115c0be8e7c80fb07340fb859f1846073c12e8217009606a40c8883722de20c4471917f156234643f68b1304ca09a413180730162453401091ad000203d40df807d0f3602f434580830d2613e47f140bd8746085c35a869d24120d4c08c80c9019a001c40180bc80fb021c8a681cf05d6073461191ad0d5e000c03e86b50d3a12ac90485051c5101f632483a30d16393c12882e880e7167c12e838705824ea40e681cf05d601cc3388217009607dc0a78ab10fda346407a8a450002167c02581a9032220c4471917f162609943498fdf1ee6197404d807d0ac6065c87d414f8b3e09741c382c1039a01cc33882170042053c5228f58829f073461181cf05d6097410b859f0042088c1c382c100e619c402581f7006e026c07a807d066e432c860813b877a053c86683310d7a164c85b407d800a12fc232814f118e1fec8b7826300fa476c09d829301ce03ac003850d259101ce0e68217009607dc61180210332099c11190d1007e29147b083bd04a6436c2398073045d099e611806f156206a43398ff90fda201c5228f8d013600bc2a980328333073410b81cf05d607dc61191ad016204c41338b13156206a41348191106e452c8b7819904f61abc61d838515d23c1c9a3427b814e17cc8924199897e46140cc8f85006e3fc20ccd1af23b20e8c2f98199050e4452133cfcd1ec2432401b84690c1242fa12ec1cd235a02a2127d0d70ce2432a125c2d504f508fe6d389611b6108be86486712181088e7e286711f9907261fb81c8842301f409d92ae840711b41bd85be8283050404541f588e6) (ReplayFast.packedGroup 6 0xa82030c0310b3e01fc02081a903ee0df2018c0530042001c0178061010e01cc018867120da02740e9808a813b014433890bf013711045cd408b805e00840298061000e01cc018867120da014485f808714ae185c7e64031805e00840298061000e01cc018906480e719340c380152312044407f8188806300840288007216e0184029802f0062126c52b93c1042e43040f581e1044208940a68311014a059c0388277028e433c8668939049d00c60b58061000e00848688051216e022c02980870072088c03981b309a600c416d8465118e08bc42d88150046039419b407380420184003822300a242dc0458053010e00e40398031218101ce86883a1005a195c14b824f043e4332030c05300420144003802f00c201cc7a080a3012200e483190650c164182039c05300a2001c017864d030e079c14580a9037a0c1c0d581ef0d6e0a0c12640318042014c00383f70b0e210c20b8f591d3a3a840188fc480c3001c017816b0146008402880531b4247ac0d080f500e6010403090a7077a355c85d86bb07f202fc144895902790186003802f02d6028c039804103923684003802f02d6028c010809b215200b4011849b0cae23740308fbf0df242ba04dc073000e00bc0b580a30042014c06e8f5700821d3c0d383bd05e501ce6d08007005e05ac051874f004201440298f591d3a3a8485b88e1215600e445a805d2182126c46e8351219901761fb85870062210c20384430bc611f2029c02100a2001c017834903da04b462782eb00ba00940399065216e430404d893d2156295c7e2803d00a604ec865409b80ba001c010812d00e6430402890b707ee313c0f68df5001e00bc4948a57168204d452d85e9057202940388277219e051c866836d049d01ce1a4807325f607dc0f68137189e37d4007802100a200bc4948a5700962d04589813504c6296c2f480a500e203d40a380cf0a1606fc19082e880e707b404d405d83da0d24039805d0137018c52b804a80bb01cc02e867125f607dc1a4800f0086040c0d48ab11626098c0b4407380ba19c462781ed1bea04b40078021000e00bc0399025045e24a452b8b411f9a04d40fa8a5b0bd2093c05281e880e7017462782eb025a07b41a48021000e00bc051893d14ae012c0398fbf215207d412190ad1122075434d4073808211fc002822d1f92226c12190c480bb04b40f6802100a200bc02e90b52032010452b86351f810176338834900a201bc02e807f21ce421c02081411562029413b8219028e029a02ec93d00c641ba029c14504b50146003805308c6118402e809d000201440398021219501ce017800700a2009400b800100ba01cc02984670c960e7c0108f59218200e43ad8e19219d01460108017073e4564029846308c20174000802f073e192c70c8051002e01cc23380d70136406c38d84e116021c5448f409b8eb6066c8114051802e0004029846308c2017404e874f00e6119c21c864b073e00bc12280ab0042430c75391591c3212dc2438fc721aa1fc48e5809b08e61f0c293852100a2109c28883fb02ad02ae000805308c6118402e809d08ce00847ad409d8d021494084405d8002017203fc007005e002a02ec02100ba01fa045c007005e0094338902480bb0174107407f800e014c2338021010e0e7c21c802f0016005c8ac8223013600e425b83db0fe2074c028807f024e45dc068824f036e1682043cf590ce23d8203fc263005e0084029846714ae012c06b852c80e7014c23084630c96077c38083b90a5219ea029c64b17ba01cc00084e10042085400b8007073e00bc12781b722b2014c0af4073802e1a0c001864b071e2f842af807317c208d42074073898212d417d4053800e00bc11b80c08063026c1fb84bf000a161c08f88430fd2223c221844508ee00c41d8854f05a22dba003c053014a48ac14980b30162052c0258073005e008400382d9011617a4175838103d601f48ed885510b6214c8a5917f15da035c1f64007805e02cc029922b000e01fc0398087092248245c8854d01d1021e0178073004202cc029922b014a001c03f809d029604c41d185af017a27bc163818f0b92172c29f8087019a4fdc1559222813b188430c85a7058e027429582bf06fe0b54553407f84d601d40a8852506c1001e234800700fe09ac03a407f80a6029414980b30162052c0258131005e01fc558830d24be067c0e985f31b661bdc7e8400780a603640038469016602c40a5804b00e600bc310822906ca2c0421c84e100fe2ac41868d190766067a052c2a50281014e0598053000e2904058814b009604c401780a515620c340cf85f305761bdc4588f22814b02cc02980b10296012c017802101ae12dc8bf807f04d601d429286e9036a001c059814b009601cc017817302ea074c13181cf139a0cb407b80c880ff02cc058814b005e008406b84b722fe012c03f81d31af901fe05980b1029600bc039802101ae12dc0038a410096073c175917f000e07546b090191f8242fc85c82630e49014e059802f00a607441cb808a80a702940e980b30296012c098802f00420e8c17581c70156120c07584350ad6046c07380ef0a1a157440192b10b6e103c0298eed02424fdc05980b101e22ac411c91af09a201fa078c0b30162035c0c6810d032503ae2488073005e19fc0ff85af171a03dc00180e712e6)))) (q (q (ReplayFast.packedGroup 6 0x432c053807b09d202ac8664047800e0fdc7508e9d00a601ec21f84030a920f0c270882f23b216e425183d70a1a178c2a18f0f11be42ac45680bd219a09a40bb8153008e01f205ec007018d029e053906480a741948c490cd00a6432c053c00707ee029a05dc007087d014e02980070d9e0fdc83280150bf61a9c1e1850d09c210e426c82a72679007600e80772195007600383e9219e005c20184c70176007418590648177001c865848d218101fe0038674803b007403f820d219901fe00390b700fe432c01686cb056e430203fc00700fe42da00ec01d0033006401740aba312430400380ab216e0fdc30890cf000e1ae41fb822b20c902ae0038721020a0fcc30890ce81531ac42b98d7c803302a400c90ca8153001c37190b7005a430402486750f96214435e84e10a1a10e426c920f0e964cf200ccf59006e00d405490b7073e00648ac40a9800e0ffc053c6a709d2079c50b90cc8143269c4948574810f001c7064085800e1e2a040c007024901f6003888880e7001c0fc4061800e0f0a02bc00707dd013600384ae806b021c7e08081000e00d47e6800909c2021c33a8fc0806b00d47df80871f8201cc7e2804d0742021404080571c3e0282026c0731f8a021c7e0807d000e3f0c0268fc700e63f142bd80351f7e021c7e083391f96029c27084e900c2387c35c80070af60e6421840a7800e01347e3807304fa3f1201ac0871f8201cc7e2804d1f8e00d40308da11ad23f32052c12d1dcd00d60438fc100e63f140fd80351f9901ce37d80731f81028e06b802e813b05cc8bf808b800e106a043c0070116021c0268fc7002e0e7c32584691f8a1a147cd8e1902c23f3477385e48117027404540a186ce012a045cfbf0116021432d83a700c2353c085804b01420d047e240a1873e0d9a04ec1c301171074043cfcb1f86001c026848d1f8d02163678081083a3f02040c00700c201347e3807f89d219d203ecf1f009a3f1c77386da80af001c03e8061009a3f1c2bd807f1e3e3b9c2209395113a228c3f891ab051e285c0e98057024e0d0c8de407f80fa3b7c030407d809a35a47e34035874e01347e38dcf1f960f747e183a1006a0a5a039c007080601b47e180730cb601347e38d950ad2018203cc007080501ce7e58131000e01347e3843d1f8501c6003894080df001c0b1406d800e0d32035c59f00950196003826c80c3167c00380211f92058c0254051800e0e2a026c007009a00b47e18051009605941a68fc080a3018403280511f91019602687310c1e1c1406b4061800e01340288fc9028638347e0405d800e0562028c007005a3f0c02e8fcb0836238c156404d80ca01347e0806100a201aa032c0071f8a3b9c139404d800e3f140168fc3080601347738804809b001c036863d005a3f0c0288061080647640268f9b07ee36241e186a70a1a003c097843909c213648ea8065098a09d2036c007005a0adc7e14061800e00b47e180c70d7a1b3c0168fc31f82353c27e806d0462012c286831a809b001c0308fbf0d9603ec0168fc300a208740264061800e3f140288fcd05ee16040308fc90d7a1404398863b0b89018600382f70b02106405d89330096208c3b484390f0a4cf202ec007005a3f0c3618e8b09fe0132029c0070d8e0ada028c021000e00b40188fc30d8e1a0c026c2b71f81012600382b68063167c031804a805f001c13940298dc641b2013d0b509363f02012c49b2539001e0138031004a014c5588007005e03041f6402780620094031859f00a600840178a572782085c0e981eb03c2088492f8225029a0a4c07a83111b960a8c0b38277037e4d841744025805e001c01380250b3e014c7a480391cee014483f8e7b0096008424d8217211208840a680290e9e238445a805c8053012c52b81eb2782126c0408310804f00c42cf805300a219c403780270096006c24d8a572782085c0e981eb03c208940148da1014a059c13b8071210e42448528147214624e484f4029809641c48378f4307ee11043fc916d25ad009e018859f00fe010428e80310b3e018c03f806f0ce2014c0038a57004e11b40248061093e17dc2f8804d038200a2026c67100a2001c026823a80c311b43388051000e188c35a84b30d1a1a3c32480830f363b1c026c0f306d243ba024c0310b3e018c03f867100a600b4014cab10082346410c8f930bda029a013c03100c60144013840b0046195c4cb92810a5214e420884c10911009e018859f004206fc52b81a900c619c40298051004e18ec0418b45005219dc35581f7032220e468c85ed00f202147f340298c762d140d480630ce201440148417182a0ffc03c84731fcd00a60d48c27182e06b41fe8078804f00c42cf8021037e295c0d4805300a200bc03086910d1a02842d686b5004e00a42ec8049184e2f245328b251872305c02684ad064617043db8551125501262ec81a900c619c420b842114c630546178bc7164630b425387b70aa201242fa8d1b1e5a3dec4e484848053018434686b500a616b4018859f004206fc0d48063000e00bc03984ab0b5203dc0148417084230b2039c06100a600bc34880a100621e642e781cd03ee02a458980f5270d0186018806300de167c0298051000e018423585d50b9a174c34586b7039a07dc5898263019a03d40a0807c80c3186c35a868b00c2072c35586ad0caa) (q (ReplayFast.packedGroup 6 0x4b4864406980d201b485f4069815601a486b40ab898e038c22c8dab00ce363c05540e381c642fc313906c81c704b403690c881c318840ca40d58b3e035206dc59f085903160b5800e8157011c86490d7036a11e404580a721ba45fc859825f024101ee1fb807b02063d8203dc07b25f6085c01a803f107901ee239807a80cf019c02a902480cf005c01a803d036a175c0e980ab1ec216ac23383f300cd02ae0da802d21ae047c1f9864b02620f24055801880d7220400c807d006e02cc01a405f891e03149b4856b0872018404f83f32356017a007c06b25660054031806b01b60064959800f11023d0206dc06b26d210e41ff806080c704c4013c657003200b485c8023004e429c031825720c1009e0168027003242e42be8213152e4062013c019005a42e401183cf01e2009a067c04100b902662cf908a80cf026403340ab887202a2052c1a500f1025602080ee812701547aa4083806a0c4c85e8473007e104c4bb80dd04de42fa03fd0b5214e01fc6d08179217e033c0f190bc80ff00d401e80e520c1013e02780f30031013e83084c7009e044c01a803d077a0d5402385692179018e087865b082605ac01683cf004e03c41378212809b00b40e290ac802700c400c8055203615f40098083216900c60188edf20c500c602a804d2035004e39f90c3006211a40098018809b1c1400c80e7216a004e009864b01ed00460089063009a039202dc04721520d248318063007e016c7e14063877a42a2026c0410063015480d402b817200b4831401f89d2031a004c03100562a5c01683cf0042045400f90ad214e01fc27084e9001242ba015c021009a04942cf802b00c6038c844404d8062008408a8a97009a429c0498019065601547a94093952e04548538c93172e37ba026c021006206140264031968600c2026c05523ba0132041c0ab008d013600f804d01c23d6c00c8b43006a3b9c239831301ba09bc7af404d8032020c026872d008d0136049800909c21e4c00f811507f242e4026809504aa42f2049c00909c2046a041c01900760454040c07d20c1007e08a81290742008402a801f0d82194432d93b90c8e011c041818500320cdc103872d20c1007e094813100aa04a40108a97074204ac94980470032043c097801f0b3e05fa00fc4e90126007c040409389d2029404980db036104be01081150b3e4182095c65702530084092c1250b3e418a092c12501c2430a092c115216a1d3c0928019065201c2092c115216a245c6118b431eae074c2f08034823711040504115822a022c8bf8e931af9045600081150dc600840aa41158002045208ccc530069045601082a9021b043400c4111878e00d2086c3c703b200d205fc0bf013d042e00c80f5807600ba06fd0b90032015438f8f5b01724ddc04d40db80463d5a02ac0db03da38bc0ed871925f613ac02a801b05aa28ba06dc0df01ea036c17f89290725036e07a80df22ea036c1c940df860a037a084c00108d20062082c0411de5040e2208060800f001c0b74101800e079207fc007048103ee003834a81f3001c34f40f7800e1a12079c0070eb103c600386ee81df001c12440eb800e0b5a074c0070d4d0236003808c81cf001c54f40e5800e096206ec0070f69036600381ba819f001c17840cd800e380a064c0070e2d031e00383d28183001c3b340bf800e3a8a05ec007169502ae00388688153001c38e40a1800e2e0204ac0070129027e003843080ef001c20c4065800e10aa02cc0070ed1011e003805921a600b4862809f006a011c173801880b3001c0238019013e00d401f84c7000601640028065218a01dc81091dd21b615ec38886ee80ef001c02380190e221ef2032c007008e006404f8035007e001444d847305c2100431687b521b64364810856b0669016602c80651eba131c00180a921b601dc857809f006a245c269902080b301947ae84c7000602a486d80a106ee41a402380191136231c055826f00b21d5a032d069098e000c05490db008e006404f8035007e001444d80ab0d8209bc1c78065217502ae04f803500ee42bc023801921b2043c20090c48153001c0238019013e00d42bd80a9218a008c37740a9808e006404f82e10069027e0038d471eba011c00c803b093605648624077800e01dc8108a9721b602a4862802d21a6133c2788047003202ac01a803f013e011c00c80a9218a00b4869807720422a5c86d857b061242ec0328c4f1eb902ae00380a9218a00b4869807720422a5c86d8047003215ec267801f0156137c7ae40ab81520f8486240a980ee408454b90db008e006405490d307ba0e4486c40a980ee1464810407780ee42ec0238019033a368486d407b9a8e00d203bc077000e434c0238019002e0cca039c57b22ca0a32008c01105020602023c469217604c403690c4803b001c2a440198032432c01690c1003a011c85b86cb2156167c832833100f5007600c90cb003a006405590ca803b187485b4019800e01cc85b843f080620bc00e90cd0bce00647ac906505b635f45aa8034803b001c00e90ab0152098483240a980e602f200ec073003a42da039c07f09d24334039918920c901ce00383ff036a01fc2748129087e01cc21c882f1bd202a205ec6e3216d00662f38018815700b402390c0814f09a403dc0070d91014e1348050808f001c1fb83cf008e) (ReplayFast.packedGroup 6 0x85c52b8da1001e18ec33c82030d55003e002859f00220e9405b93d7001e420c07f9084801f1b2c02440098b3e0024006804e801300340028001001e00142cf800920fe015c024914b0d86036a004c0050b3e062c004878280230004002400980120012007c02d001e00142cf806f2111003e00680050e0a00042cf802d20fa3d1c2cf804b005a01e406188b120150036037800480131b2c06c40058042167c0088009001e003400c8013006a1f0c01a8473007e00144bb80dd111e00a4264804525c2020a009c0130292085c97d8220802700240068019005e01040828edf0015002600480118022167c05c800d003201e405d87cf203e086c01b40098012004c00a800d003203cc8024015803e003a004c01500260024371804302e2012a00ac00d0032002401d80130b3e0202004c013008e005404986e3001203b200ac00d003200f46118d690051004e0b5800d0032004c079800a80270024023816b001e003400c80290af6004c08080f3006a002c00a80eb00360e0c049401588da085c6d3401389d21f74970400f8026008c009800f001a005401286ed002e009c0738018802f003400c8015004a1bb400e8013002e0252007c0130706003a012c025001200a2012c00d0032004c00e849b006a0044001870a803b00741c18023002500760068019002a004c02680110742009c011801d203e01040128da10052140c8e5878e804b0044006801908821bc200ec00d0022037a00ac0130dc60312009c0150022430c0068019002642d400e844100623d5a00ec00d0032007480d80110152430a00ec013216a01547ab800d0032110400a86cf0022430c04591610766138419d82e48027004486180151b1e10e428486cf001a006400982e506763d5a00ac0112186003400c8047002a3d5c01d820700ce007421c8025001200a42bd85a12579009600890c32036003400c8047002a3d5c10380670c9600ec00b80f8803b003400c801121860074054901a803b003400c80112186011c00a8f57040e019c012801709c200ec0158c23061e15bc00e811d019603441af8a148057003400c8011218600547ab803b06b200a2012c00d003200547ab803b0022430c01280730051009600890c3001a006405e901b002a3d5c01d8c23061e0074091856b237a4844032401d83a6049c29d40158022430c00680128023003400c802d003a009470d80151eae004402d4025801a006401280a500690096016801d216a0074263800d0032295c0e981a30056026c012401d803a007e028800d078e006200ec01f003a41840298047001a006405390a70d96281c067901880a7007c00e86cf1aae007c00e800d0032014c8308315013a074c52b811080a7007400f800d0032253c07a8f54803f0034086401d801a006400f80352782295c17581d307ee01dc05d801d009201840748933105e105436386bd088200f40bb8029008e1b5c02c4051834600d201ec1ed03ce3d0200fc00d010a006200ac10b001b00340108015003e04c4861401f801a008400a80c9022602c416940158042005401e86af003e02dc80b401f80420054382801f1ea600e4016805d2151007e00a80b70079005601086df00521d3400f80150d7a04cc35786490ad6164480c82f700ea13d405f401f8dbe091c03c8d1900a2074c00f81cf0d7a1abc4ff832f016a26c2028c05f004201440298263008e04cc324859100ea1af427a86fd0ab6136a02fc14b009f02cc025403d804200541358075007a02240708140807b00b401e401f80421d340a586df0052011c00a81d300be10e4063806108b6073c00f808b11c600b4027872b020e0cf434580630d6205b436a866a80bf017c21a406383a6013c39586c30d96027c49a81cf05d603040e680791a32089c36f8a5704d601d410586210c5215040578107268e1a449048c3b087215ac26a84d713fe0ebc050805906fe02d419686d10e8e139453c8b3f19be178c2528d1a809f073c0e688170e961a5c345401f8c7a013c593801e80bf10cc0f981cc809f16441049208803f2ba401082270522028a00ac021008e1d340a59061002a029c853401580421d341138f5500ce022480c803900b9003601083a30296013c00a801f001a0c24066807900c6017c26180d703aa4b02031c00d1b4200a400a809f126a007c18482eb0296013c03884e109d2011c031857f00b21e1435f82851285018e036901a801b00540068062803f0054006801f00c704c401ec06d2151007e00a89fd0d7e011c274814b00e2013a00ac14b009e003400f8069002a4ea418488190176074c0fb823302f620bc0bb86eb04c600d402a81d7055e034c16582110725007e0068469214d0056031807f20310036006803d087210cc909935a801b00f400a81650019005601e801f2312011a006c03d02d6003c85a8015074600341a4807900360b2c4024015802a00f6027803d08d2131c0898131005e0154165806d0591013e263808e807b013c2638113006a04c4036901b007a021a027c4690262406402790b480d3104c084406780c642d201bc0551eb500a6034802900d20e7c01b801900ce43241e3811880cf019c7b080370215019e0348dab00cd01a685f8037003201a401b8019025a01ec864406991023d8201bc0691ec201ac01a8037005d01ae0348f61175201ac85f406980d2))) (q (ReplayFast.packedGroup 3 0x342cf804b0dd641c2009c59f001a402c01c807c8023003404c400b801a00142cf800b2122045c0d79088801700142cf804b048e1d3c00581f701f5003e2cf800d20f9002e0e681d125a600cc1da8220801300340048005001e004c056859f00964f0410b92d3001600442368da7076a025a008c079114a0014009859f0096003c00480ad0022295c10b8413074a000484386e5149600cc06a4013802200142cf800b05310046002800f00921904003400f8b3e012c1d28a4b005a167c7a3807901fa0022005c59f0096085c97d80050b3e00b400580091e8e0234000907c801700242cf84130d96281c00580410096) (q (ReplayFast.packedGroup 1 0xc0034001800a000400480110016003c00680790b3e422402a86f52015003e1d1800b1496167c006804a8017003c005859f001a3d1a005c00b0026) (ReplayFast.packedGroup 0 0xc000859f001a0242001c0050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41662 : (runProg 6 (evenMask 217) (s41662,get4 s41662 0) p41662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h50 h51 h52 h57 h68 h69 h74 h75 h85 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s41662 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3394,Z7170,(R u1 Z13 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4559,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5359,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u112 Z2437 112),Z6118,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3619,Z7524,(R Z323 u3 3)⟩,⟨(R u74 Z1341 74),Z4849,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2004,Z5465,Z2004,Z2004⟩,⟨(R u118 Z2777 118),Z6374,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z622,Z3801,Z7739,Z622⟩,⟨(R u85 Z1501 85),Z5053,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u74 Z2172 74),Z5669,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2998,Z6604,Z2998,Z2998⟩⟩,⟨⟨(R Z930 u81 81),Z4025,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1649 96),Z5217,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2315,Z5787,Z2315,Z2315⟩,⟨(R Z3156 u117 117),Z7006,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3460,Z7420,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1206 32),Z4683,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1885,Z5379,Z1885,Z1885⟩,⟨(R u112 Z2477 112),Z6160,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u4 Z359 4),Z3665,Z7564,(R u4 Z359 4)⟩,⟨Z1382,Z4905,Z1382,Z1382⟩,⟨Z2030,Z5534,Z2030,Z2030⟩,⟨(R u119 Z2831 119),Z6419,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z668 u69 69),Z3855,Z7779,(R Z668 u69 69)⟩,⟨(R u32 Z1532 32),Z5078,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2217,Z5711,Z2217,Z2217⟩,⟨Z3035,Z6891,Z3035,Z3035⟩⟩,⟨⟨(R Z985 u81 81),Z4159,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5265,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2341,Z5849,Z2341,Z2341⟩,⟨Z3234,Z7073,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3530,Z7453,(R u1 Z212 1)⟩,⟨(R u96 Z1244 96),Z4744,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1931,Z5398,Z1931,Z1931⟩,⟨(R u113 Z2512 113),Z6310,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u74 Z502 74),Z3701,Z7597,(R u74 Z502 74)⟩,⟨Z1413,Z4945,Z1413,Z1413⟩,⟨(R u112 Z2073 112),Z5607,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2930 113),Z6504,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z740,Z3879,Z740,Z740⟩,⟨(R u32 Z1575 32),Z5127,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2242,Z5740,Z2242,Z2242⟩,⟨Z3075,Z6946,Z3075,Z3075⟩⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z4243,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨Z1756,Z5306,Z1756,Z1756⟩,⟨(R u48 Z2363 48),Z5872,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7097,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z293,Z3566,Z7491,Z293⟩,⟨(R (R Z1306 u73 73) u81 81),Z4789,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u118 Z1962 118),Z5417,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u52 Z2645 52),Z6352,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨(R u75 Z556 75),Z3760,Z7689,(R u75 Z556 75)⟩,⟨(R u96 Z1452 96),Z4995,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2136,Z5642,Z2136,Z2136⟩,⟨Z2973,Z6561,Z2973,Z2973⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3985,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1607 96),Z5160,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2280 112),Z5766,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3121,Z6970,Z3121,Z3121⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z4399,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1800,Z5337,Z1800,Z1800⟩,⟨(R u48 Z2405 48),Z6074,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z7130,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,Z7401,(R u65 Z23 65)⟩,⟨(R u85 Z1177 85),Z4579,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1866 u68 68),Z5365,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u48 Z2461 48),Z6128,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z336,Z3635,Z7531,Z336⟩,⟨(R u74 Z1349 74),Z4860,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2010,Z5472,Z2010,Z2010⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6393,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z633,Z3827,Z7746,Z633⟩,⟨(R u85 Z1509 85),Z5061,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u74 Z2182 74),Z5692,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3009,Z6642,Z3009,Z3009⟩⟩,⟨⟨(R Z934 u81 81),Z4032,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1653 96),Z5242,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2326,Z5801,Z2326,Z2326⟩,⟨(R Z3179 u54 54),Z7013,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3489,Z7435,(R u4 Z159 4)⟩,⟨(R u32 Z1215 32),Z4697,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1894,Z5383,Z1894,Z1894⟩,⟨(R u112 Z2481 112),Z6166,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z377,Z3671,Z7579,Z377⟩,⟨(R u75 Z1394 75),Z4916,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2041 48),Z5544,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6424,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z680,Z3860,Z7796,Z680⟩,⟨(R u96 Z1546 96),Z5085,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2224 75),Z5715,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3047,Z6898,Z3047,Z3047⟩⟩,⟨⟨(R u4 Z992 4),Z4197,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1723,Z5271,Z1723,Z1723⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨(R u119 Z3251 119),Z7080,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z261,Z3536,Z7460,Z261⟩,⟨Z1255,Z4756,Z1255,Z1255⟩,⟨Z1946,Z5404,Z1946,Z1946⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6318,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3708,Z7604,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z4954,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2084,Z5611,Z2084,Z2084⟩,⟨(R u113 Z2937 113),Z6526,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 Z761 75),Z3884,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1579 32),Z5138,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2249 48),Z5744,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,Z6951,Z3101,Z3101⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4293,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1761,Z5319,Z1761,Z1761⟩,⟨(R u112 Z2377 112),Z6030,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z7104,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3577,Z7498,(R Z297 u69 69)⟩,⟨Z1316,Z4796,Z1316,Z1316⟩,⟨(R u118 Z1970 118),Z5443,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z6360,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3764,Z7697,(R u75 (R Z560 u73 73) 75)⟩,⟨Z1463,Z5004,Z1463,Z1463⟩,⟨Z2144,Z5653,Z2144,Z2144⟩,⟨Z2985,Z6568,Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3995,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1628 32),Z5183,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2287 112),Z5774,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3130 u57 57),Z6985,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u85 Z1129 85),Z4411,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1812,Z5343,Z1812,Z1812⟩,⟨(R u48 Z2409 48),Z6090,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,Z7137,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3439,Z7408,(R u65 Z67 65)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4604,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R (R Z1870 u68 68) u116 116),Z5371,(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u48 Z2468 48),Z6136,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z348 u69 69),Z3642,Z7538,(R Z348 u69 69)⟩,⟨Z1355,Z4867,Z1355,Z1355⟩,⟨(R u119 Z2017 119),Z5480,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6406,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z643 u9 9),Z3832,Z7753,(R Z643 u9 9)⟩,⟨Z1515,Z5065,Z1515,Z1515⟩,⟨Z2197,Z5699,Z2197,Z2197⟩,⟨(R (R Z3023 u51 51) u57 57),Z6652,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4091,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1657 96),Z5250,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2332,Z5820,Z2332,Z2332⟩,⟨(R Z3184 u54 54),Z7020,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3498,Z7442,(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R u32 Z1221 32),Z4711,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1919 u69 69),Z5389,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u112 Z2485 112),Z6295,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z404 u68 68),Z3679,Z7586,(R Z404 u68 68)⟩,⟨Z1399,Z4932,Z1399,Z1399⟩,⟨(R u48 Z2050 48),Z5565,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,Z6444,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z703 74),Z3868,Z7815,(R u74 Z703 74)⟩,⟨(R u96 Z1556 96),Z5097,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2229,Z5720,Z2229,Z2229⟩,⟨Z3051,Z6933,Z3051,Z3051⟩⟩,⟨⟨(R u52 Z998 52),Z4212,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5278,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2349 48),Z5864,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7085,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3542,Z7467,(R Z269 u2 2)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4763,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u118 Z1953 118),Z5409,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2557 113),Z6338,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3721,Z7611,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z4969,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5624,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2958,Z6533,Z2958,Z2958⟩⟩,⟨⟨Z774,Z3902,Z774,Z774⟩,⟨(R u96 Z1599 96),Z5143,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2259 48),Z5748,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3107,Z6958,Z3107,Z3107⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4333,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1770,Z5328,Z1770,Z1770⟩,⟨(R u112 Z2387 112),Z6050,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,Z7119,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z303,Z3595,Z7513,Z303⟩,⟨(R Z1331 u10 10),Z4816,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z1988,Z5449,Z1988,Z1988⟩,⟨(R u49 Z2698 49),Z6366,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z565,Z3771,Z7705,Z565⟩,⟨Z1476,Z5012,Z1476,Z1476⟩,⟨(R Z2162 u10 10),Z5658,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2989,Z6576,Z2989,Z2989⟩⟩,⟨⟨(R Z905 u50 50),Z4007,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1638 32),Z5189,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2303,Z5778,Z2303,Z2303⟩,⟨Z3137,Z6992,Z3137,Z3137⟩⟩,⟨⟨(R u118 Z1137 118),Z4449,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1817,Z5347,Z1817,Z1817⟩,⟨(R u112 Z2429 112),Z6095,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3372,Z7144,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3452,Z7413,(R u65 Z71 65)⟩,⟨(R u119 Z1192 119),Z4627,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1875,Z5375,Z1875,Z1875⟩,⟨(R u112 Z2473 112),Z6140,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z353,Z3649,Z7545,Z353⟩,⟨Z1371,Z4882,Z1371,Z1371⟩,⟨Z2021,Z5498,Z2021,Z2021⟩,⟨(R u119 Z2821 119),Z6414,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z654,Z3848,Z7769,Z654⟩,⟨(R u32 Z1522 32),Z5070,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2206,Z5704,Z2206,Z2206⟩,⟨Z3030,Z6712,Z3030,Z3030⟩⟩,⟨⟨Z968,Z4135,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5260,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2336,Z5832,Z2336,Z2336⟩,⟨(R u118 Z3204 118),Z7068,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3505,Z7446,(R u1 Z199 1)⟩,⟨(R u96 Z1236 96),Z4734,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1924,Z5394,Z1924,Z1924⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6305,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z498 74),Z3686,Z7590,(R u74 Z498 74)⟩,⟨(R u75 Z1403 75),Z4940,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2065 112),Z5597,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2921 113),Z6496,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z721,Z3874,Z7831,Z721⟩,⟨(R u96 Z1560 96),Z5110,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u75 Z2233 75),Z5729,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u52 Z3060 52),Z6939,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨Z1017,Z4229,Z1017,Z1017⟩,⟨Z1751,Z5298,Z1751,Z1751⟩,⟨(R u48 Z2359 48),Z5868,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7092,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z285,Z3559,Z7486,Z285⟩,⟨(R (R Z1301 u73 73) u81 81),Z4774,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1957,Z5413,Z1957,Z1957⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6348,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R u75 Z546 75),Z3741,Z7630,(R u75 Z546 75)⟩,⟨(R u96 Z1445 96),Z4982,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2131 u73 73),Z5633,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6540,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3977,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1603 96),Z5147,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2273 112),Z5758,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3114,Z6963,Z3114,Z3114⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4383,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5333,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2401,Z6063,Z2401,Z2401⟩,⟨Z3328,Z7126,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z310,Z3615,Z7520,Z310⟩,⟨Z1337,Z4835,Z1337,Z1337⟩,⟨(R Z1998 u55 55),Z5455,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u118 Z2773 118),Z6370,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u75 Z601 75),Z3794,Z7731,(R u75 Z601 75)⟩,⟨(R Z1487 u21 21),Z5016,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2167,Z5665,Z2167,Z2167⟩,⟨Z2994,Z6598,Z2994,Z2994⟩⟩,⟨⟨Z920,Z4015,Z920,Z920⟩,⟨(R u96 Z1645 96),Z5203,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2309,Z5782,Z2309,Z2309⟩,⟨Z3150,Z6999,Z3150,Z3150⟩⟩,⟨⟨Z1154,Z4519,Z1154,Z1154⟩,⟨(R u52 Z1824 52),Z5353,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u112 Z2433 112),Z6112,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3380,Z7151,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3395,Z7171,(R u1 Z14 1)⟩,⟨(R Z1173 u55 55),Z4564,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1845,Z5360,Z1845,Z1845⟩,⟨(R u48 Z2456 48),Z6119,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z326 u3 3),Z3620,Z7528,(R Z326 u3 3)⟩,⟨Z1342,Z4851,Z1342,Z1342⟩,⟨(R u119 Z2006 119),Z5466,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u118 Z2778 118),Z6375,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z627,Z3803,Z7740,Z627⟩,⟨(R u85 Z1503 85),Z5057,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u74 Z2177 74),Z5671,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2999,Z6620,Z2999,Z2999⟩⟩,⟨⟨(R Z931 u81 81),Z4027,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1650 96),Z5224,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2317,Z5791,Z2317,Z2317⟩,⟨(R Z3157 u117 117),Z7007,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3462,Z7421,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1209 32),Z4685,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1887,Z5380,Z1887,Z1887⟩,⟨(R u112 Z2478 112),Z6162,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u4 Z360 4),Z3666,Z7565,(R u4 Z360 4)⟩,⟨Z1388,Z4909,Z1388,Z1388⟩,⟨(R u48 Z2032 48),Z5537,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2832 119),Z6420,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3856,Z7780,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5079,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2218,Z5712,Z2218,Z2218⟩,⟨Z3044,Z6892,Z3044,Z3044⟩⟩,⟨⟨(R Z986 u81 81),Z4169,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5266,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨(R Z3235 u55 55),Z7074,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z247,Z3531,Z7454,Z247⟩,⟨(R u96 Z1245 96),Z4746,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1937,Z5400,Z1937,Z1937⟩,⟨(R u113 Z2513 113),Z6314,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u74 Z503 74),Z3703,Z7598,(R u74 Z503 74)⟩,⟨(R u32 Z1414 32),Z4946,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2074 112),Z5608,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2933 113),Z6506,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z747 u11 11),Z3880,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1576 32),Z5129,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2243 48),Z5741,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3082,Z6948,Z3082,Z3082⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z4259,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1757,Z5309,Z1757,Z1757⟩,⟨(R u48 Z2364 48),Z5879,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7098,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3569,Z7492,(R Z294 u69 69)⟩,⟨Z1307,Z4790,Z1307,Z1307⟩,⟨(R u118 Z1967 118),Z5433,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u52 Z2646 52),Z6357,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨(R u75 Z557 75),Z3761,Z7690,(R u75 Z557 75)⟩,⟨(R u96 Z1456 96),Z4996,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2138,Z5646,Z2138,Z2138⟩,⟨Z2976,Z6562,Z2976,Z2976⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3987,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1608 96),Z5162,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2281 112),Z5767,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3125,Z6982,Z3125,Z3125⟩⟩,⟨⟨(R u85 Z1126 85),Z4401,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1808,Z5338,Z1808,Z1808⟩,⟨(R u48 Z2406 48),Z6075,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z7134,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,Z7402,(R u65 Z27 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4588,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R Z1867 u68 68) u116 116),Z5368,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u48 Z2462 48),Z6130,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z344,Z3637,Z7532,Z344⟩,⟨(R u74 Z1350 74),Z4861,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2014,Z5474,Z2014,Z2014⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6396,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z634,Z3829,Z7747,Z634⟩,⟨(R u85 Z1510 85),Z5062,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2183,Z5693,Z2183,Z2183⟩,⟨Z3018,Z6644,Z3018,Z3018⟩⟩,⟨⟨Z936,Z4035,Z936,Z936⟩,⟨(R u96 Z1654 96),Z5247,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2327,Z5813,Z2327,Z2327⟩,⟨(R Z3180 u54 54),Z7014,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3493,Z7436,(R u4 Z160 4)⟩,⟨(R u32 Z1216 32),Z4699,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1896,Z5384,Z1896,Z1896⟩,⟨(R u112 Z2482 112),Z6168,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z400 u68 68),Z3672,Z7580,(R Z400 u68 68)⟩,⟨(R u75 Z1396 75),Z4921,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2044 48),Z5547,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6438,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z694 u10 10),Z3861,Z7800,(R Z694 u10 10)⟩,⟨(R u96 Z1547 96),Z5090,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2225 75),Z5716,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3048,Z6899,Z3048,Z3048⟩⟩,⟨⟨(R u52 Z993 52),Z4199,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R Z1733 u50 50),Z5272,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2346,Z5859,Z2346,Z2346⟩,⟨(R u119 Z3254 119),Z7081,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z262,Z3538,Z7461,Z262⟩,⟨(R Z1275 u9 9),Z4757,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z1948 u54 54),Z5405,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6321,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3710,Z7605,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z4956,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2105 u9 9),Z5614,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u113 Z2939 113),Z6528,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 Z762 75),Z3885,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1580 32),Z5139,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2253 48),Z5745,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3103 u116 116),Z6952,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4299,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1762,Z5320,Z1762,Z1762⟩,⟨(R u112 Z2378 112),Z6042,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z7105,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3579,Z7499,(R Z298 u69 69)⟩,⟨Z1322,Z4797,Z1322,Z1322⟩,⟨Z1972,Z5444,Z1972,Z1972⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z6362,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3765,Z7698,(R u75 (R Z561 u73 73) 75)⟩,⟨Z1466,Z5006,Z1466,Z1466⟩,⟨Z2153,Z5654,Z2153,Z2153⟩,⟨Z2986,Z6570,Z2986,Z2986⟩⟩,⟨⟨Z883,Z3997,Z883,Z883⟩,⟨(R u32 Z1629 32),Z5184,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2295,Z5775,Z2295,Z2295⟩,⟨(R Z3131 u57 57),Z6989,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z4419,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1813,Z5344,Z1813,Z1813⟩,⟨(R u48 Z2410 48),Z6092,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3353,Z7138,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3445,Z7409,(R u65 Z68 65)⟩,⟨(R u85 Z1188 85),Z4611,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1871,Z5372,Z1871,Z1871⟩,⟨(R u48 Z2469 48),Z6137,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z349 u69 69),Z3644,Z7539,(R Z349 u69 69)⟩,⟨Z1360,Z4869,Z1360,Z1360⟩,⟨Z2018,Z5483,Z2018,Z2018⟩,⟨(R u119 Z2818 119),Z6408,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R Z644 u9 9),Z3842,Z7766,(R Z644 u9 9)⟩,⟨Z1519,Z5066,Z1519,Z1519⟩,⟨Z2200,Z5700,Z2200,Z2200⟩,⟨(R (R Z3025 u51 51) u57 57),Z6701,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4101,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1658 96),Z5253,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2333,Z5821,Z2333,Z2333⟩,⟨(R u118 Z3189 118),Z7021,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3500,Z7443,(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u96 Z1229 96),Z4720,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5390,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u112 Z2487 112),Z6296,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z405 u68 68),Z3680,Z7587,(R Z405 u68 68)⟩,⟨(R u75 Z1400 75),Z4937,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u112 Z2058 112),Z5581,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6446,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u74 Z704 74),Z3869,Z7816,(R u74 Z704 74)⟩,⟨(R u96 Z1557 96),Z5100,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u75 Z2230 75),Z5724,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3052,Z6936,Z3052,Z3052⟩⟩,⟨⟨(R u52 (R u4 Z999 4) 52),Z4215,(R u52 (R u4 Z999 4) 52),(R u52 (R u4 Z999 4) 52)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5280,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2350 48),Z5865,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7086,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3553,Z7471,(R Z270 u2 2)⟩,⟨Z1281,Z4768,Z1281,Z1281⟩,⟨Z1954,Z5410,Z1954,Z1954⟩,⟨(R u113 Z2558 113),Z6342,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u75 Z543 75),Z3724,Z7615,(R u75 Z543 75)⟩,⟨(R u32 Z1432 32),Z4979,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2110,Z5625,Z2110,Z2110⟩,⟨Z2959,Z6534,Z2959,Z2959⟩⟩,⟨⟨Z777,Z3938,Z777,Z777⟩,⟨(R u96 Z1600 96),Z5144,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2260 48),Z5750,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3108,Z6960,Z3108,Z3108⟩⟩,⟨⟨Z1095,Z4339,Z1095,Z1095⟩,⟨(R Z1787 u3 3),Z5330,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2388 112),Z6058,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,Z7120,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z304,Z3596,Z7514,Z304⟩,⟨(R Z1333 u10 10),Z4821,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z1990,Z5451,Z1990,Z1990⟩,⟨(R (R (R Z2705 u21 21) u54 54) u55 55),Z6367,(R (R (R Z2705 u21 21) u54 54) u55 55),(R (R (R Z2705 u21 21) u54 54) u55 55)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3773,Z7711,(R (R Z588 u10 10) u11 11)⟩,⟨Z1478,Z5013,Z1478,Z1478⟩,⟨Z2164,Z5660,Z2164,Z2164⟩,⟨Z2990,Z6592,Z2990,Z2990⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4009,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1642 32),Z5194,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2305,Z5779,Z2305,Z2305⟩,⟨Z3138,Z6993,Z3138,Z3138⟩⟩,⟨⟨(R u118 Z1139 118),Z4493,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1818,Z5349,Z1818,Z1818⟩,⟨(R u112 Z2430 112),Z6096,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3373,Z7145,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3454,Z7414,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u119 Z1193 119),Z4629,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1879,Z5376,Z1879,Z1879⟩,⟨(R u112 Z2474 112),Z6142,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u4 Z354 4),Z3651,Z7549,(R u4 Z354 4)⟩,⟨Z1375,Z4900,Z1375,Z1375⟩,⟨(R u119 Z2022 119),Z5502,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2822 119),Z6416,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z660,Z3850,Z7773,Z660⟩,⟨(R u32 Z1523 32),Z5071,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2211 u11 11),Z5705,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3031,Z6886,Z3031,Z3031⟩⟩,⟨⟨Z979,Z4147,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5262,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2338,Z5834,Z2338,Z2338⟩,⟨Z3207,Z7069,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3506,Z7450,(R u1 Z201 1)⟩,⟨(R u96 Z1238 96),Z4740,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1925,Z5395,Z1925,Z1925⟩,⟨(R u113 Z2506 113),Z6306,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3688,Z7594,(R u74 Z499 74)⟩,⟨(R u75 Z1405 75),Z4942,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2067 112),Z5598,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2924 113),Z6498,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,Z3875,Z7832,Z724⟩,⟨(R u96 Z1561 96),Z5116,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2234 75),Z5733,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u52 Z3061 52),Z6943,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R Z1036 u68 68),Z4231,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1752,Z5303,Z1752,Z1752⟩,⟨(R u48 Z2360 48),Z5869,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7093,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z286,Z3560,Z7487,Z286⟩,⟨(R Z1302 u81 81),Z4776,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u118 Z1958 118),Z5414,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2615 113),Z6349,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u75 Z547 75),Z3756,Z7631,(R u75 Z547 75)⟩,⟨(R u96 Z1446 96),Z4984,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2133 u73 73),Z5637,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6543,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3979,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1604 96),Z5148,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2274 112),Z5760,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3115,Z6964,Z3115,Z3115⟩⟩,⟨⟨(R Z1121 u54 54),Z4387,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1796,Z5334,Z1796,Z1796⟩,⟨(R u48 Z2402 48),Z6066,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z7127,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z320,Z3616,Z7521,Z320⟩,⟨Z1338,Z4838,Z1338,Z1338⟩,⟨Z1999,Z5459,Z1999,Z1999⟩,⟨(R u118 Z2774 118),Z6371,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z618,Z3797,Z7733,Z618⟩,⟨(R Z1490 u21 21),Z5020,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u74 Z2169 74),Z5666,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2995,Z6600,Z2995,Z2995⟩⟩,⟨⟨Z924,Z4017,Z924,Z924⟩,⟨(R u96 Z1646 96),Z5205,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2312,Z5784,Z2312,Z2312⟩,⟨(R Z3152 u117 117),Z7000,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z1169 u21 21),Z4529,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u4 Z1825 4),Z5354,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u112 Z2434 112),Z6113,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,Z7155,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3397,Z7398,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R Z1174 u21 21) u55 55),Z4575,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1846,Z5362,Z1846,Z1846⟩,⟨(R u48 Z2457 48),Z6120,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z332,Z3632,Z7529,Z332⟩,⟨(R u74 Z1343 74),Z4854,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2007,Z5467,Z2007,Z2007⟩,⟨(R u118 Z2779 118),Z6376,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z628,Z3823,Z7741,Z628⟩,⟨(R u85 Z1506 85),Z5058,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u74 Z2178 74),Z5675,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3005,Z6624,Z3005,Z3005⟩⟩,⟨⟨(R Z932 u81 81),Z4029,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1651 96),Z5225,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2318,Z5797,Z2318,Z2318⟩,⟨Z3158,Z7008,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z7422,(R u65 Z130 65)⟩,⟨(R u32 Z1210 32),Z4689,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1891,Z5381,Z1891,Z1891⟩,⟨(R u112 Z2479 112),Z6163,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u4 Z365 4),Z3668,Z7566,(R u4 Z365 4)⟩,⟨(R u75 Z1389 75),Z4910,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2035 48),Z5542,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2833 119),Z6422,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3857,Z7781,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5080,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2219 75),Z5713,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3045,Z6893,Z3045,Z3045⟩⟩,⟨⟨(R Z988 u81 81),Z4171,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5267,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2343,Z5855,Z2343,Z2343⟩,⟨(R Z3236 u55 55),Z7075,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z251,Z3533,Z7458,Z251⟩,⟨(R u96 Z1247 96),Z4751,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1942,Z5402,Z1942,Z1942⟩,⟨(R u113 Z2518 113),Z6316,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3704,Z7602,(R u74 Z504 74)⟩,⟨(R u32 Z1418 32),Z4947,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2076 112),Z5609,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2934 113),Z6508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z748,Z3881,Z748,Z748⟩,⟨(R u32 Z1577 32),Z5133,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2247 48),Z5742,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3099 u116 116),Z6949,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z4275,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z1759,Z5317,Z1759,Z1759⟩,⟨(R u112 Z2375 112),Z5895,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z7099,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3572,Z7493,(R Z295 u69 69)⟩,⟨Z1312,Z4791,Z1312,Z1312⟩,⟨Z1968,Z5434,Z1968,Z1968⟩,⟨(R u52 Z2647 52),Z6358,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨(R u75 Z558 75),Z3762,Z7694,(R u75 Z558 75)⟩,⟨(R u96 Z1457 96),Z4997,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2139,Z5647,Z2139,Z2139⟩,⟨Z2978,Z6564,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3989,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1624,Z5167,Z1624,Z1624⟩,⟨(R u112 Z2285 112),Z5771,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3126 u57 57),Z6983,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u85 Z1127 85),Z4403,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1809,Z5339,Z1809,Z1809⟩,⟨(R u48 Z2407 48),Z6076,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,Z7135,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3436,Z7403,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u85 Z1185 85),Z4596,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5369,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u48 Z2464 48),Z6132,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z345,Z3639,Z7536,Z345⟩,⟨(R u74 Z1352 74),Z4862,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u119 Z2015 119),Z5476,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6398,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z638,Z3830,Z7751,Z638⟩,⟨Z1511,Z5063,Z1511,Z1511⟩,⟨Z2189,Z5696,Z2189,Z2189⟩,⟨(R (R Z3020 u51 51) u57 57),Z6646,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z941,Z4039,Z941,Z941⟩,⟨(R u96 Z1655 96),Z5248,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2329,Z5815,Z2329,Z2329⟩,⟨Z3181,Z7015,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3495,Z7437,(R u4 Z161 4)⟩,⟨(R u32 Z1218 32),Z4701,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1897,Z5385,Z1897,Z1897⟩,⟨(R u112 Z2483 112),Z6293,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z401 u68 68),Z3675,Z7581,(R Z401 u68 68)⟩,⟨Z1397,Z4926,Z1397,Z1397⟩,⟨(R u48 Z2045 48),Z5548,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6440,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z697 u10 10),Z3863,Z7801,(R Z697 u10 10)⟩,⟨(R u96 Z1548 96),Z5091,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2226,Z5718,Z2226,Z2226⟩,⟨Z3049,Z6900,Z3049,Z3049⟩⟩,⟨⟨(R u4 Z995 4),Z4208,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R Z1734 u2 2),Z5274,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨(R u119 Z3255 119),Z7082,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z263,Z3539,Z7465,Z263⟩,⟨(R (R Z1278 u9 9) u57 57),Z4758,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z1950 u54 54),Z5407,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6322,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3716,Z7609,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z4959,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5616,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2942,Z6530,Z2942,Z2942⟩⟩,⟨⟨(R u75 Z767 75),Z3886,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1581 32),Z5140,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2254 48),Z5746,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3104 u116 116),Z6956,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4301,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1763,Z5321,Z1763,Z1763⟩,⟨(R u112 Z2385 112),Z6046,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,Z7106,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z300,Z3589,Z7500,Z300⟩,⟨(R Z1328 u10 10),Z4798,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z1977,Z5445,Z1977,Z1977⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z6364,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3767,Z7703,(R u75 (R Z562 u73 73) 75)⟩,⟨Z1472,Z5007,Z1472,Z1472⟩,⟨Z2157,Z5656,Z2157,Z2157⟩,⟨Z2987,Z6572,Z2987,Z2987⟩⟩,⟨⟨Z894,Z4003,Z894,Z894⟩,⟨(R u32 Z1632 32),Z5185,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2300,Z5776,Z2300,Z2300⟩,⟨Z3132,Z6990,Z3132,Z3132⟩⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z4431,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1814,Z5345,Z1814,Z1814⟩,⟨(R u48 Z2411 48),Z6093,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3357,Z7142,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3446,Z7410,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4617,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1873,Z5373,Z1873,Z1873⟩,⟨(R u48 Z2471 48),Z6138,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3645,Z7543,(R Z350 u69 69)⟩,⟨Z1362,Z4873,Z1362,Z1362⟩,⟨(R u119 Z2019 119),Z5489,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2819 119),Z6410,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z647,Z3843,Z7767,Z647⟩,⟨(R u32 Z1520 32),Z5068,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2201,Z5701,Z2201,Z2201⟩,⟨Z3028,Z6704,Z3028,Z3028⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4124,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1659,Z5258,Z1659,Z1659⟩,⟨Z2334,Z5830,Z2334,Z2334⟩,⟨Z3190,Z7034,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3501,Z7444,(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u96 Z1232 96),Z4727,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5391,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u49 Z2500 49),Z6298,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u74 Z496 74),Z3682,Z7588,(R u74 Z496 74)⟩,⟨Z1401,Z4938,Z1401,Z1401⟩,⟨(R u112 Z2061 112),Z5587,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6448,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u74 Z714 74),Z3870,Z7817,(R u74 Z714 74)⟩,⟨(R u96 Z1558 96),Z5104,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u75 Z2231 75),Z5727,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u52 Z3054 52),Z6937,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u52 (R u4 Z1005 4) 52),Z4221,(R u52 (R u4 Z1005 4) 52),(R u52 (R u4 Z1005 4) 52)⟩,⟨Z1749,Z5287,Z1749,Z1749⟩,⟨(R u48 Z2351 48),Z5866,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7087,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z271,Z3555,Z7472,Z271⟩,⟨Z1287,Z4772,Z1287,Z1287⟩,⟨Z1955,Z5411,Z1955,Z1955⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6344,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R u75 Z544 75),Z3735,Z7616,(R u75 Z544 75)⟩,⟨(R u96 Z1440 96),Z4980,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2115,Z5629,Z2115,Z2115⟩,⟨Z2962,Z6535,Z2962,Z2962⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3954,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1601 96),Z5145,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2261 48),Z5751,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3109,Z6961,Z3109,Z3109⟩⟩,⟨⟨Z1107,Z4349,Z1107,Z1107⟩,⟨(R (R Z1788 u3 3) u51 51),Z5331,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2389 112),Z6061,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z7121,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z308,Z3613,Z7515,Z308⟩,⟨Z1335,Z4828,Z1335,Z1335⟩,⟨Z1992,Z5453,Z1992,Z1992⟩,⟨(R u118 Z2771 118),Z6368,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3774,Z7716,(R u75 (R u74 Z594 74) 75)⟩,⟨Z1482,Z5014,Z1482,Z1482⟩,⟨Z2165,Z5661,Z2165,Z2165⟩,⟨Z2991,Z6594,Z2991,Z2991⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4011,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1643 96),Z5197,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2306,Z5780,Z2306,Z2306⟩,⟨Z3141,Z6994,Z3141,Z3141⟩⟩,⟨⟨(R u118 Z1140 118),Z4496,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u52 Z1821 52),Z5351,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u112 Z2431 112),Z6100,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3375,Z7149,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3455,Z7415,(R u65 Z126 65)⟩,⟨Z1201,Z4639,Z1201,Z1201⟩,⟨Z1880,Z5377,Z1880,Z1880⟩,⟨(R u112 Z2475 112),Z6144,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z356,Z3661,Z7550,Z356⟩,⟨Z1378,Z4902,Z1378,Z1378⟩,⟨(R u119 Z2023 119),Z5505,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2823 119),Z6417,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3852,Z7774,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z5072,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2212 u11 11),Z5706,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3032,Z6887,Z3032,Z3032⟩⟩,⟨⟨(R Z983 u81 81),Z4148,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5263,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2339,Z5835,Z2339,Z2339⟩,⟨Z3211,Z7071,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3527,Z7451,(R u1 Z205 1)⟩,⟨(R u96 Z1241 96),Z4741,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1928,Z5396,Z1928,Z1928⟩,⟨(R u113 Z2508 113),Z6307,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u74 Z500 74),Z3697,Z7595,(R u74 Z500 74)⟩,⟨(R u75 Z1406 75),Z4943,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2070 112),Z5602,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2927 113),Z6500,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z738,Z3877,Z7852,Z738⟩,⟨(R u32 Z1573 32),Z5122,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u75 Z2235 75),Z5737,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u52 Z3066 52),Z6944,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R Z1037 u116 116),Z4233,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1754,Z5304,Z1754,Z1754⟩,⟨(R u48 Z2361 48),Z5870,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7094,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z288,Z3561,Z7488,Z288⟩,⟨(R (R Z1304 u73 73) u81 81),Z4778,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1959,Z5415,Z1959,Z1959⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u75 Z548 75),Z3758,Z7632,(R u75 Z548 75)⟩,⟨(R u96 Z1450 96),Z4985,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2134 u73 73),Z5638,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6544,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3981,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1605 96),Z5152,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2275 112),Z5764,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3119,Z6968,Z3119,Z3119⟩⟩,⟨⟨(R u85 Z1122 85),Z4389,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1798,Z5335,Z1798,Z1798⟩,⟨(R u48 Z2403 48),Z6070,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7128,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3617,Z7522,(R Z321 u3 3)⟩,⟨(R u74 Z1339 74),Z4839,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2001 u55 55),Z5463,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u118 Z2775 118),Z6372,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z620,Z3799,Z7734,Z620⟩,⟨(R u85 Z1497 85),Z5022,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2170,Z5667,Z2170,Z2170⟩,⟨Z2996,Z6601,Z2996,Z2996⟩⟩,⟨⟨Z925,Z4019,Z925,Z925⟩,⟨(R u96 Z1647 96),Z5210,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2313,Z5785,Z2313,Z2313⟩,⟨(R Z3153 u117 117),Z7001,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z4533,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z5356,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u112 Z2435 112),Z6114,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,Z7156,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3432,Z7400,(R u65 Z19 65)⟩,⟨(R u85 Z1175 85),Z4577,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1865 u116 116),Z5363,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2458 48),Z6126,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z333,Z3633,Z7530,Z333⟩,⟨(R u74 Z1347 74),Z4859,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u119 Z2009 119),Z5468,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u118 Z2780 118),Z6392,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z632,Z3826,Z7745,Z632⟩,⟨(R u85 Z1507 85),Z5059,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u74 Z2180 74),Z5679,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3006,Z6628,Z3006,Z3006⟩⟩,⟨⟨(R Z933 u81 81),Z4031,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1652 96),Z5230,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2319,Z5799,Z2319,Z2319⟩,⟨Z3164,Z7009,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3488,Z7434,(R u4 Z158 4)⟩,⟨(R u32 Z1212 32),Z4693,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1893,Z5382,Z1893,Z1893⟩,⟨(R u112 Z2480 112),Z6164,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u4 Z372 4),Z3670,Z7578,(R u4 Z372 4)⟩,⟨Z1390,Z4911,Z1390,Z1390⟩,⟨(R u48 Z2039 48),Z5543,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6423,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z671,Z3859,Z7795,Z671⟩,⟨(R u32 Z1535 32),Z5083,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2223,Z5714,Z2223,Z2223⟩,⟨Z3046,Z6894,Z3046,Z3046⟩⟩,⟨⟨Z989,Z4172,Z989,Z989⟩,⟨Z1712,Z5269,Z1712,Z1712⟩,⟨Z2344,Z5856,Z2344,Z2344⟩,⟨(R u119 Z3248 119),Z7079,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z257,Z3534,Z7459,Z257⟩,⟨Z1254,Z4752,Z1254,Z1254⟩,⟨(R Z1945 u54 54),Z5403,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6317,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R u74 Z505 74),Z3706,Z7603,(R u74 Z505 74)⟩,⟨(R u32 Z1419 32),Z4951,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨(R u113 Z2936 113),Z6525,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z749 u11 11),Z3882,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1578 32),Z5135,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2248 48),Z5743,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3100 u116 116),Z6950,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u85 Z1070 85),Z4276,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1760,Z5318,Z1760,Z1760⟩,⟨(R u112 Z2376 112),Z5946,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7100,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3575,Z7494,(R Z296 u69 69)⟩,⟨Z1314,Z4794,Z1314,Z1314⟩,⟨(R u118 Z1969 118),Z5442,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u52 Z2648 52),Z6359,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3763,Z7696,(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5001,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2142,Z5649,Z2142,Z2142⟩,⟨Z2984,Z6566,Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3993,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1627 32),Z5173,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2286 112),Z5773,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3127 u57 57),Z6984,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z4407,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1810,Z5342,Z1810,Z1810⟩,⟨(R u48 Z2408 48),Z6089,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,Z7136,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3437,Z7404,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1186 85),Z4601,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z1869 u68 68) u116 116),Z5370,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u48 Z2466 48),Z6134,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z347 u69 69),Z3641,Z7537,(R Z347 u69 69)⟩,⟨(R u74 Z1353 74),Z4865,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2016,Z5478,Z2016,Z2016⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6400,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z640 u9 9),Z3831,Z7752,(R Z640 u9 9)⟩,⟨(R u85 Z1512 85),Z5064,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2191,Z5697,Z2191,Z2191⟩,⟨(R (R Z3021 u51 51) u57 57),Z6648,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z958 u51 51),Z4059,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1656 96),Z5249,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2330,Z5816,Z2330,Z2330⟩,⟨(R Z3182 u54 54),Z7019,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3496,Z7441,(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u32 Z1219 32),Z4705,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1899,Z5387,Z1899,Z1899⟩,⟨(R u112 Z2484 112),Z6294,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z403,Z3677,Z7585,Z403⟩,⟨(R u75 Z1398 75),Z4927,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u48 Z2048 48),Z5561,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6442,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u74 Z702 74),Z3866,Z7802,(R u74 Z702 74)⟩,⟨(R u96 Z1549 96),Z5092,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2228 75),Z5719,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3050,Z6932,Z3050,Z3050⟩⟩,⟨⟨(R u52 Z996 52),Z4211,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5277,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2348,Z5863,Z2348,Z2348⟩,⟨Z3260,Z7084,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z267,Z3540,Z7466,Z267⟩,⟨(R (R Z1279 u9 9) u57 57),Z4760,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1951,Z5408,Z1951,Z1951⟩,⟨(R u113 Z2556 113),Z6324,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3719,Z7610,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1426 32),Z4960,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5619,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2946,Z6532,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z768 75),Z3894,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1582 32),Z5141,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2255 48),Z5747,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,Z6957,Z3105,Z3105⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4303,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1765,Z5324,Z1765,Z1765⟩,⟨(R u112 Z2386 112),Z6048,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,Z7118,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z302,Z3591,Z7512,Z302⟩,⟨(R Z1330 u10 10),Z4803,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z1981,Z5447,Z1981,Z1981⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6365,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3769,Z7704,(R u75 (R Z564 u73 73) 75)⟩,⟨Z1473,Z5011,Z1473,Z1473⟩,⟨(R Z2158 u10 10),Z5657,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2988,Z6574,Z2988,Z2988⟩⟩,⟨⟨(R Z904 u2 2),Z4005,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u32 Z1636 32),Z5186,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2301,Z5777,Z2301,Z2301⟩,⟨Z3135,Z6991,Z3135,Z3135⟩⟩,⟨⟨(R u118 Z1134 118),Z4445,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1815,Z5346,Z1815,Z1815⟩,⟨(R u112 Z2428 112),Z6094,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3359,Z7143,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3451,Z7412,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4619,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1874,Z5374,Z1874,Z1874⟩,⟨(R u112 Z2472 112),Z6139,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3647,Z7544,(R Z352 u69 69)⟩,⟨Z1369,Z4878,Z1369,Z1369⟩,⟨(R u119 Z2020 119),Z5493,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2820 119),Z6412,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z648,Z3847,Z7768,Z648⟩,⟨(R u32 Z1521 32),Z5069,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2203,Z5702,Z2203,Z2203⟩,⟨Z3029,Z6708,Z3029,Z3029⟩⟩,⟨⟨Z967,Z4129,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5259,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2335,Z5831,Z2335,Z2335⟩,⟨(R u118 Z3201 118),Z7036,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3503,Z7445,(R u1 Z195 1)⟩,⟨(R u96 Z1235 96),Z4733,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5393,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u49 Z2501 49),Z6300,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u74 Z497 74),Z3684,Z7589,(R u74 Z497 74)⟩,⟨(R u75 Z1402 75),Z4939,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2064 112),Z5588,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6494,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R u74 Z715 74),Z3873,Z7830,(R u74 Z715 74)⟩,⟨(R u96 Z1559 96),Z5105,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2232,Z5728,Z2232,Z2232⟩,⟨Z3055,Z6938,Z3055,Z3055⟩⟩,⟨⟨Z1016,Z4223,Z1016,Z1016⟩,⟨Z1750,Z5293,Z1750,Z1750⟩,⟨(R u48 Z2352 48),Z5867,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7088,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3557,Z7473,(R Z272 u2 2)⟩,⟨Z1293,Z4773,Z1293,Z1293⟩,⟨(R u118 Z1956 118),Z5412,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6346,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R u75 Z545 75),Z3737,Z7617,(R u75 Z545 75)⟩,⟨(R u96 Z1444 96),Z4981,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2121,Z5630,Z2121,Z2121⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3973,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1602 96),Z5146,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2269 112),Z5752,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3113,Z6962,Z3113,Z3113⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4375,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5332,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2390 112),Z6062,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,Z7125,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z309,Z3614,Z7519,Z309⟩,⟨(R u74 Z1336 74),Z4833,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z1995,Z5454,Z1995,Z1995⟩,⟨(R u118 Z2772 118),Z6369,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3793,Z7717,(R u75 (R u74 Z595 74) 75)⟩,⟨Z1485,Z5015,Z1485,Z1485⟩,⟨(R u74 Z2166 74),Z5662,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2993,Z6596,Z2993,Z2993⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4013,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1644 96),Z5198,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2307,Z5781,Z2307,Z2307⟩,⟨Z3147,Z6998,Z3147,Z3147⟩⟩,⟨⟨Z1148,Z4503,Z1148,Z1148⟩,⟨(R u4 Z1822 4),Z5352,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u112 Z2432 112),Z6110,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3378,Z7150,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3456,Z7416,(R u65 Z127 65)⟩,⟨(R u32 Z1203 32),Z4673,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1881,Z5378,Z1881,Z1881⟩,⟨(R u112 Z2476 112),Z6158,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z357,Z3663,Z7551,Z357⟩,⟨(R Z1381 u11 11),Z4904,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2025,Z5511,Z2025,Z2025⟩,⟨(R u119 Z2830 119),Z6418,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3854,Z7775,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),Z5077,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2214 u11 11),Z5707,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3034,Z6888,Z3034,Z3034⟩⟩,⟨⟨(R Z984 u81 81),Z4153,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5264,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2340,Z5836,Z2340,Z2340⟩,⟨(R Z3232 u55 55),Z7072,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3528,Z7452,(R u1 Z207 1)⟩,⟨(R u96 Z1242 96),Z4743,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1929,Z5397,Z1929,Z1929⟩,⟨(R u113 Z2509 113),Z6308,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3699,Z7596,(R u74 Z501 74)⟩,⟨Z1408,Z4944,Z1408,Z1408⟩,⟨(R u112 Z2071 112),Z5603,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2928 113),Z6502,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z739,Z3878,Z739,Z739⟩,⟨(R u32 Z1574 32),Z5124,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2236,Z5738,Z2236,Z2236⟩,⟨(R u52 Z3067 52),Z6945,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R (R Z1038 u68 68) u116 116),Z4239,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z1755,Z5305,Z1755,Z1755⟩,⟨(R u48 Z2362 48),Z5871,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7096,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z289,Z3564,Z7490,Z289⟩,⟨(R (R Z1305 u73 73) u81 81),Z4779,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u118 Z1960 118),Z5416,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2617 113),Z6351,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u75 Z555 75),Z3759,Z7688,(R u75 Z555 75)⟩,⟨(R u96 Z1451 96),Z4990,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2135 u73 73),Z5640,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6560,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3983,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1606 96),Z5158,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2279 112),Z5765,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3120,Z6969,Z3120,Z3120⟩⟩,⟨⟨(R u85 Z1124 85),Z4391,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1799,Z5336,Z1799,Z1799⟩,⟨(R u48 Z2404 48),Z6073,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z7129,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3618,Z7523,(R Z322 u3 3)⟩,⟨Z1340,Z4844,Z1340,Z1340⟩,⟨(R Z2002 u55 55),Z5464,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 Z2776 118),Z6373,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z621,Z3800,Z7738,Z621⟩,⟨(R u85 Z1500 85),Z5035,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u74 Z2171 74),Z5668,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2997,Z6603,Z2997,Z2997⟩⟩,⟨⟨Z927,Z4023,Z927,Z927⟩,⟨(R u96 Z1648 96),Z5211,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2314,Z5786,Z2314,Z2314⟩,⟨(R Z3155 u117 117),Z7002,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z1171 u21 21) u55 55),Z4536,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5357,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u112 Z2436 112),Z6115,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3390,Z7157,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41662 ok41662)
