import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s30155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304192388087836) (lf 57349) (lf 57349)) (node (lf 401453) (lf 88520216551438) (lf 401453) (lf 401453)) (node (lf 114912724082885) (lf 9224281846451064619030) (lf 114912724082885) (lf 114912724082885)) (lf 1135041812513849524)) (node (node (lf 5167751173) (lf 1135009371618508858) (lf 5167751173) (lf 5167751173)) (node (lf 31339772796951) (lf 909817295487451172) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308438262711230532) (lf 9224471005331995918372) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1056895)) (node (node (lf 118208171548823) (lf 6863008529720864587792) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 7305604282303086018568) (lf 8389107771) (lf 8389107771)) (lf 67626072694811) (lf 3326251)) (node (node (lf 8191210140627843072142) (lf 837755300114546716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1459212463588810756) (lf 6567788565847425204238) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1827025) (lf 3506545))) (node (node (node (lf 11074084997) (lf 981891931754414110) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 945844441561317384) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 9002758790178584969242) (lf 14027448523) (lf 14027448523)) (lf 2039929)) (node (node (lf 9961593105863934074886) (lf 1135024764781297750) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1515577) (lf 1125991177113255974) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 7748542329347709157414) (lf 52232641470487) (lf 52232641470487)) (lf 3449251)) (node (node (lf 7969822190145161576584) (lf 7526974227183351070744) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341815) (lf 7748380183268449107976) (lf 4228341815) (lf 4228341815)) (lf 9224362949183415074970) (lf 3178821)) (node (node (lf 1315075283132653572) (lf 6420241643651337650206) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5302181895) (lf 9002893891570336563214) (lf 5302181895) (lf 5302181895)) (lf 581671) (lf 3277179))) (node (node (node (lf 13745036271623) (lf 1116987276527599660) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879686313) (lf 747686058896179222) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 9224263834251578359834) (lf 5436465229) (lf 5436465229)) (lf 1702428837122097210)) (node (node (lf 114908697059465) (lf 8043465042451602014224) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622837) (lf 909835985037639750) (lf 16711622837) (lf 16711622837)) (node (lf 14967038103) (lf 9224281861844227407922) (lf 14967038103) (lf 14967038103)) (lf 3211543)) (node (node (lf 837756402579759242) (lf 6346391615862070296604) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325175) (lf 9002902895471056437256) (lf 17114325175) (lf 17114325175)) (lf 14832804045) (lf 3440975)) (node (node (lf 3691307015) (lf 9371783745845017919518) (lf 3691307015) (lf 3691307015)) (node (lf 110514274869385) (lf 7453178242589612261398) (lf 110514274869385) (lf 110514274869385)) (lf 1687726) (lf 734172510832263184))) (node (node (node (lf 756688309946753156) (lf 981883685752750132) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 33538661834789) (lf 891797397272313882) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823237144659) (lf 7453286336677250744356) (lf 185823237144659) (lf 185823237144659)) (lf 139105067245789)) (node (node (lf 116560313417860) (lf 6346436645261274316816) (lf 116560313417860) (lf 116560313417860)) (node (lf 8254873627) (lf 7231763262812585050120) (lf 8254873627) (lf 8254873627)) (node (lf 16711885015) (lf 9002956972751445442630) (lf 16711885015) (lf 16711885015)) (lf 3473695)) (node (node (lf 52231030431771) (lf 7379472334386467536924) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 6125012664882062114830) (lf 1515697) (lf 1515697)) (lf 14967070927) (lf 3440987)) (node (node (lf 12416524455) (lf 7527172396562072010796) (lf 12416524455) (lf 12416524455)) (node (lf 181425459019851) (lf 7748380190965030502422) (lf 181425459019851) (lf 181425459019851)) (lf 2007157) (lf 774708756306296856)))) (node (node (node (node (lf 1597573) (lf 783715955963707422) (lf 1597573) (lf 1597573)) (node (lf 12684992677) (lf 725162012505718792) (lf 12684992677) (lf 12684992677)) (node (lf 14832738507) (lf 6567779565245240213530) (lf 14832738507) (lf 14832738507)) (lf 17114800343)) (node (node (lf 1207006484530069508) (lf 1144024267454660680) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 101717107859607) (lf 1157562554194542628) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 7748434242956652068902) (lf 134704470319301) (lf 134704470319301)) (lf 2105599)) (node (node (lf 117659959230615) (lf 8043618164838932889616) (lf 117659959230615) (lf 117659959230615)) (node (lf 8389107741) (lf 6125057697579801018376) (lf 8389107741) (lf 8389107741)) (lf 121510733439179) (lf 3277107)) (node (node (lf 270361) (lf 7527172387765978988572) (lf 270361) (lf 270361)) (node (lf 954875284611965122) (lf 7748380186566983991310) (lf 954875284611965122) (lf 954875284611965122)) (lf 1810641) (lf 3309941))) (node (node (node (lf 13221798021) (lf 837761900606865448) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 693632416597884942) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 7453286331179692605466) (lf 14027448463) (lf 14027448463)) (lf 2040053)) (node (node (lf 113810124972175) (lf 1144034163059310682) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 891810591411847218) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 9224317884044176670758) (lf 119311441748167) (lf 119311441748167)) (lf 3178761)) (node (node (lf 50031738724379) (lf 7526983234382605828120) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 7305712368694143107080) (lf 4228309039) (lf 4228309039)) (lf 8389369947) (lf 3293509)) (node (node (lf 95119098552453) (lf 8043555122140730982430) (lf 95119098552453) (lf 95119098552453)) (node (lf 963883583378350274) (lf 9002902898769591320590) (lf 963883583378350274) (lf 963883583378350274)) (lf 2031784) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 927837191689322542) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284441139) (lf 891801246972297238) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 9002956948562189631514) (lf 7583965257) (lf 7583965257)) (lf 139105067229371)) (node (node (lf 936845490254913678) (lf 6862891436130552741904) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1531963) (lf 945866983227408458) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 7453376426261984362564) (lf 5973401685) (lf 5973401685)) (lf 3424537)) (node (node (lf 981886983952621706) (lf 7526983236581629083676) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 516145) (lf 9224281838754483224584) (lf 516145) (lf 516145)) (lf 14832738461) (lf 3227987)) (node (node (lf 95668787273890) (lf 8043699237328807100446) (lf 95668787273890) (lf 95668787273890)) (node (lf 119310502125705) (lf 6125057705276382412822) (lf 119310502125705) (lf 119310502125705)) (lf 1657395039200477232) (lf 819744752043212816))) (node (node (node (lf 900812294652559497) (lf 927841589735833654) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685058227) (lf 1098966830100152346) (lf 12685058227) (lf 12685058227)) (node (lf 133605361377491) (lf 7305793448880598712356) (lf 133605361377491) (lf 133605361377491)) (lf 9445872513900345000124)) (node (node (lf 47830836387863) (lf 6862963493724590800912) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610971) (lf 9002650693891923230728) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 9224471026222716846154) (lf 14564368537) (lf 14564368537)) (lf 3227941)) (node (node (lf 86441664369572614550798350) (lf 8043555121041219354652) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 7453178238191565750286) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 17114587351) (lf 3408225)) (node (node (lf 101716168319113) (lf 837765195719196718) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416439435) (lf 7305712376390724501526) (lf 120410416439435) (lf 120410416439435)) (lf 1675405039931916340) (lf 819744752580083736)))) (node (node (node (node (lf 1089541) (lf 837759151492251678) (lf 1089541) (lf 1089541)) (node (lf 4228243495) (lf 747686057956655112) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 7748371185964799000602) (lf 1695823) (lf 1695823)) (lf 17114751159)) (node (node (lf 43431850270727) (lf 113260637323342) (lf 43431850270727) (lf 43431850270727)) (node (lf 100617327796375) (lf 882796797234806822) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443449557) (lf 7453367402570055188518) (lf 16443449557) (lf 16443449557)) (lf 3195139)) (node (node (lf 10330428900450345598984) (lf 7600977371862391160848) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091067) (lf 7453223270889304653832) (lf 16980091067) (lf 16980091067)) (lf 138003407855819) (lf 3350935)) (node (node (lf 1319065) (lf 8043708243428550230044) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 7305712371992677990414) (lf 1630279) (lf 1630279)) (lf 1777825) (lf 3424633))) (node (node (node (lf 4764803079) (lf 1116985077504344104) (lf 4764803079) (lf 4764803079)) (node (lf 3288703017) (lf 882794047180668942) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 7305793443383040573466) (lf 122609439694991) (lf 122609439694991)) (lf 16712114361)) (node (node (lf 783713206245908618) (lf 1144052856904466556) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639529) (lf 891820489163980868) (lf 8120639529) (lf 8120639529)) (node (lf 14564384919) (lf 7748515314347014651954) (lf 14564384919) (lf 14564384919)) (lf 3293453)) (node (node (lf 1270064576834273307) (lf 7896026202248525037592) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341871) (lf 9224173752363426136072) (lf 8523341871) (lf 8523341871)) (lf 6241820701) (lf 3490121)) (node (node (lf 810742502000967812) (lf 7527091324072197799966) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 9224281842053018107918) (lf 1646665) (lf 1646665)) (lf 16980222125) (lf 3539325))) (node (node (node (lf 79791760533807327459983364) (lf 981891932828155950) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 168229171806259) (lf 1098966829831716886) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448465) (lf 7231871364596804927524) (lf 14027448465) (lf 14027448465)) (lf 1144052860663513274)) (node (node (lf 14295474329) (lf 8043483056850111528976) (lf 14295474329) (lf 14295474329)) (node (lf 67624059232283) (lf 1126034055449444385) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385289) (lf 7748542345840383574084) (lf 5973385289) (lf 5973385289)) (lf 3277083)) (node (node (lf 12684861595) (lf 711654510547943452) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 6124994650483552600078) (lf 1564857) (lf 1564857)) (lf 8523604059) (lf 3391829)) (node (node (lf 22542605918217) (lf 9150566932148176764958) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 7453223278585886048278) (lf 13490495625) (lf 13490495625)) (lf 16443662547) (lf 927831143100301328))) (node (node (node (lf 1946296325) (lf 918836589504331834) (lf 1946296325) (lf 1946296325)) (node (lf 12416622757) (lf 1157516374705487908) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970954113218) (lf 7453376408669798318116) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 14093889002893577273406)) (node (node (lf 47830836371463) (lf 7895981161854204739600) (lf 47830836371463) (lf 47830836371463)) (node (lf 9224227824150620029082) (lf 6124994647185017716744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1794139) (lf 3211559)) (node (node (lf 122606218076311) (lf 8043564128240474112028) (lf 122606218076311) (lf 122606218076311)) (node (lf 1728707) (lf 6125057700878335901710) (lf 1728707) (lf 1728707)) (lf 17114587295) (lf 3514795)) (node (node (lf 12416524425) (lf 8043681238323460374586) (lf 12416524425) (lf 12416524425)) (node (lf 981897982089117834) (lf 7453367393773962166294) (lf 981897982089117834) (lf 981897982089117834)) (lf 139104664576181) (lf 954852741401444376)))) (node (node (node (node (lf 303109) (lf 927831144039825438) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 1157532865501102088) (lf 97318524477583) (lf 97318524477583)) (node (lf 100948774286038799349235726) (lf 7231871359099246788634) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139654621708470)) (node (node (lf 43433863536647) (lf 1117009266760155220) (lf 43433863536647) (lf 43433863536647)) (node (lf 12819292327) (lf 1157533967026012198) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406084) (lf 7453376409769309945894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293443)) (node (node (lf 10268893321) (lf 9372080975723843518480) (lf 10268893321) (lf 10268893321)) (node (lf 12684992669) (lf 6567788562548890320904) (lf 12684992669) (lf 12684992669)) (lf 9224371956933029675210) (lf 3473729)) (node (node (lf 1466531) (lf 9150566931048665137180) (lf 1466531) (lf 1466531)) (node (lf 47833655336967) (lf 9224173755661961019406) (lf 47833655336967) (lf 47833655336967)) (lf 1990851) (lf 3539321))) (node (node (node (lf 2617434119) (lf 927836092177694764) (lf 2617434119) (lf 2617434119)) (node (lf 7583703057) (lf 1098966829294845966) (lf 7583703057) (lf 7583703057)) (node (lf 13893165199) (lf 9224254827052323602458) (lf 13893165199) (lf 13893165199)) (lf 68727731871803)) (node (node (lf 927837191354310794) (lf 6420151563962208682000) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639129) (lf 1098986072023400516) (lf 12416639129) (lf 12416639129)) (node (lf 14430134471) (lf 9002902918560800620594) (lf 14430134471) (lf 14430134471)) (lf 3375377)) (node (node (lf 120407194837147) (lf 8043618169236979400728) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 9002893888271801679880) (lf 12819325087) (lf 12819325087)) (lf 14832853205) (lf 3260747)) (node (node (lf 3691323431) (lf 8043618172535514284062) (lf 3691323431) (lf 3691323431)) (node (lf 48933166948361) (lf 6051225692985136201750) (lf 48933166948361) (lf 48933166948361)) (lf 16913105068) (lf 3473791))) (node (node (node (lf 110510650499205) (lf 918841538447507508) (lf 110510650499205) (lf 110510650499205)) (node (lf 1089973376486105250) (lf 801729254693158938) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 941365585509941392) (lf 9002758795676143108132) (lf 941365585509941392) (lf 941365585509941392)) (lf 68727732084797)) (node (node (lf 98966516727940) (lf 6862900443329807499280) (lf 98966516727940) (lf 98966516727940)) (node (lf 67624193450011) (lf 5682236760618164142088) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973286937) (lf 9224471022924181962820) (lf 5973286937) (lf 5973286937)) (lf 3440925)) (node (node (lf 17044242358287) (lf 6862945485923151052828) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 7453160223793056235534) (lf 1548473) (lf 1548473)) (lf 6376054815) (lf 3473751)) (node (node (lf 11342766245) (lf 8043618178033072422952) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 6567788570245471715350) (lf 1663051) (lf 1663051)) (lf 1990835) (lf 1116982327450206224))) (node (node (node (lf 5167620113) (lf 981886984287633466) (lf 5167620113) (lf 5167620113)) (node (lf 16443154597) (lf 891802890870751265) (lf 16443154597) (lf 16443154597)) (node (lf 51132995625029) (lf 7748542328248197529636) (lf 51132995625029) (lf 51132995625029)) (lf 17114816703)) (node (node (lf 10256777031044749778950) (lf 7527055287578597376016) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1548349) (lf 9002686722688942260232) (lf 1548349) (lf 1548349)) (lf 52232909905995) (lf 3195179)) (node (node (lf 7010483411371519295630) (lf 7379535384781250838556) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 46734143692805) (lf 7453223274187839537166) (lf 46734143692805) (lf 46734143692805)) (lf 761937) (lf 3375473)) (node (node (lf 19998818348) (lf 981886980865081402) (lf 19998818348) (lf 19998818348)) (node (lf 5167996997) (lf 7748524306153106620438) (lf 5167996997) (lf 5167996997)) (lf 139104664330421) (lf 734173611149213724))))) (node (node (node (node (node (lf 17314136068) (lf 918823944650850332) (lf 17314136068) (lf 17314136068)) (node (lf 368677) (lf 88521021857818) (lf 368677) (lf 368677)) (node (lf 14027432139) (lf 9224317875248083648534) (lf 14027432139) (lf 14027432139)) (lf 17114800371)) (node (node (lf 5167751197) (lf 1144016570873266234) (lf 5167751197) (lf 5167751197)) (node (lf 30239992635415) (lf 945846092506480676) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 7231925408891845099558) (lf 119311307530437) (lf 119311307530437)) (lf 1056893)) (node (node (lf 118209782210711) (lf 7527109330774125920272) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 7453178234893030866952) (lf 4094074909) (lf 4094074909)) (lf 67626072629275) (lf 3457327)) (node (node (lf 1318945) (lf 9150422815860589019164) (lf 1318945) (lf 1318945)) (node (lf 1459212463857246212) (lf 7231871352502177021966) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 2105567) (lf 3539313))) (node (node (node (lf 13221568645) (lf 89620801781790) (lf 13221568645) (lf 13221568645)) (node (lf 11745419407) (lf 1125988426656464904) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300559) (lf 9224119719063502241818) (lf 114912858300559) (lf 114912858300559)) (lf 1693423836756607064)) (node (node (lf 87420906365067) (lf 1144031964036055126) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825655861) (lf 882803394304573490) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 9002920926362240368678) (lf 47834326425623) (lf 47834326425623)) (lf 3482023)) (node (node (lf 1269787) (lf 7895909108658213191704) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 9002758780282980319240) (lf 4228341807) (lf 4228341807)) (lf 9224371956382669815962) (lf 3195205)) (node (node (lf 1315079681179164676) (lf 6862963501421172195358) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 5839052807) (lf 9224254820455253835790) (lf 5839052807) (lf 5839052807)) (lf 24025546790) (lf 3309947))) (node (node (node (lf 22541129293831) (lf 837765199141748782) (lf 22541129293831) (lf 22541129293831)) (node (lf 11879686289) (lf 801729254424723478) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 7748542322750639390746) (lf 5436465225) (lf 5436465225)) (lf 1702429936633724986)) (node (node (lf 114910844559503) (lf 5829873768000938803216) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416524441) (lf 945864784204152902) (lf 12416524441) (lf 12416524441)) (node (lf 14430036119) (lf 9002956961756329164850) (lf 14430036119) (lf 14430036119)) (lf 3277079)) (node (node (lf 981871590655615114) (lf 6715326497336932417564) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819226783) (lf 9224263824355973709832) (lf 12819226783) (lf 12819226783)) (lf 16980353237) (lf 3457359)) (node (node (lf 10846928735012546469894) (lf 8043681222930297585694) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14027399367) (lf 7748326147769501958166) (lf 14027399367) (lf 14027399367)) (lf 17047339182) (lf 734173610343907344))) (node (node (node (lf 900803498022609028) (lf 1144021519816441908) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64325524299827) (lf 909815645750247450) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505580115) (lf 7748434241857140441124) (lf 185823505580115) (lf 185823505580115)) (lf 139105067245757)) (node (node (lf 1237015) (lf 6420223621556246741008) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 7305550239107557474312) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384921) (lf 9224317901636362715206) (lf 14564384921) (lf 14564384921)) (lf 3490079)) (node (node (lf 52228882882575) (lf 7527046286976412385308) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515681) (lf 6567734522651896659982) (lf 1515681) (lf 1515681)) (lf 17114587355) (lf 3539291)) (node (node (lf 11342766217) (lf 7600977387255553949740) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 9002758787979561713686) (lf 120410416455883) (lf 120410416455883)) (lf 66528305913909) (lf 878296495538143256)))) (node (node (node (node (lf 1335435) (lf 810737553727979550) (lf 1335435) (lf 1335435)) (node (lf 103365905588388) (lf 725164211529007112) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027432133) (lf 7231862351899992031258) (lf 14027432133) (lf 14027432133)) (lf 17114800311)) (node (node (lf 1207006484530167812) (lf 981896879892283468) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 12416639143) (lf 801731996492808225) (lf 12416639143) (lf 12416639143)) (node (lf 14295916741) (lf 9002812839971183280166) (lf 14295916741) (lf 14295916741)) (lf 2105597)) (node (node (lf 963870386419859607) (lf 9297996761853464100880) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 6567779555349635563528) (lf 12685107381) (lf 12685107381)) (lf 122610245066955) (lf 3309875)) (node (node (lf 270353) (lf 8043681221830785957916) (lf 270353) (lf 270353)) (node (lf 918844288368394372) (lf 9002758783581515202574) (lf 918844288368394372) (lf 918844288368394372)) (lf 1810593) (lf 3342709))) (node (node (node (lf 1006706695) (lf 900812295390167080) (lf 1006706695) (lf 1006706695)) (node (lf 3288719405) (lf 738678859104550926) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 7748434236359582302234) (lf 13893198023) (lf 13893198023)) (lf 2040025)) (node (node (lf 113811198713999) (lf 1144034165206794330) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 909824992068845618) (lf 3825639449) (lf 3825639449)) (node (lf 14564384979) (lf 9224471006431507546150) (lf 14564384979) (lf 14564384979)) (lf 3211529)) (node (node (lf 50031738740763) (lf 8043492068447412797464) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 7453286321284087955464) (lf 4228309023) (lf 4228309023)) (lf 6241869853) (lf 3342661)) (node (node (lf 810742502202319010) (lf 6862972508620426952734) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 113263121064130) (lf 9224263827654508593166) (lf 113263121064130) (lf 113263121064130)) (lf 1638568) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 954858789453594670) (lf 40133852274697) (lf 40133852274697)) (node (lf 1378133375436881971) (lf 909809593067249686) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965201) (lf 9224317877447106904090) (lf 7583965201) (lf 7583965201)) (lf 139105067032763)) (node (node (lf 7674638256168252850312) (lf 7379400270195359711248) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33539064487963) (lf 1098989370558283850) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401673) (lf 7748524331441874059332) (lf 5973401673) (lf 5973401673)) (lf 3473689)) (node (node (lf 1286173) (lf 7600770212876601507868) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 9224317867551502254088) (lf 499769) (lf 499769)) (lf 16980353181) (lf 3277139)) (node (node (lf 100066833784994) (lf 8043735266125826129950) (lf 100066833784994) (lf 100066833784994)) (node (lf 13490512009) (lf 6567779563046216957974) (lf 13490512009) (lf 13490512009)) (lf 1657395039200477232) (lf 837759150552727568))) (node (node (node (lf 10403045515) (lf 963870386754863158) (lf 10403045515) (lf 10403045515)) (node (lf 12148170917) (lf 1125988427864424474) (lf 12148170917) (lf 12148170917)) (node (lf 981902380739748034) (lf 7453367401470543560740) (lf 981902380739748034) (lf 981902380739748034)) (lf 2089087)) (node (node (lf 47830433718279) (lf 7379472327789397770256) (lf 47830433718279) (lf 47830433718279)) (node (lf 138001260109979) (lf 9224011622776840503304) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885001) (lf 9224471030620763357266) (lf 16711885001) (lf 16711885001)) (lf 3260709)) (node (node (lf 86441664369572614550765582) (lf 6862972507520915324956) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1614019) (lf 7748326143371455447054) (lf 1614019) (lf 1614019)) (lf 14967038111) (lf 3440993)) (node (node (lf 12416524453) (lf 9150422825756193669166) (lf 12416524453) (lf 12416524453)) (node (lf 981897982156300482) (lf 7453286328980669349910) (lf 981897982156300482) (lf 981897982156300482)) (lf 1675407238955171892) (lf 837759151089598488)))) (node (node (node (node (lf 73733) (lf 878304192522305566) (lf 73733) (lf 73733)) (node (lf 3154436111) (lf 1157516372826439688) (lf 3154436111) (lf 3154436111)) (node (lf 44535523139599) (lf 9002749782979330211866) (lf 44535523139599) (lf 44535523139599)) (lf 16309215415)) (node (node (lf 25840603766799) (lf 1135020366734786638) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388647) (lf 1157532867514368038) (lf 12282388647) (lf 12282388647)) (node (lf 14832804037) (lf 7748515307749944885286) (lf 14832804037) (lf 14832804037)) (lf 3227907)) (node (node (lf 10330573028833030774806) (lf 7896125277042280857616) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685058221) (lf 7748371176069194350600) (lf 12685058221) (lf 12685058221)) (lf 120410684874907) (lf 3375425)) (node (node (lf 1319057) (lf 8043735265026314502172) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 7453286324582622838798) (lf 47834058006599) (lf 47834058006599)) (lf 2105553) (lf 3449251))) (node (node (node (lf 1543626759) (lf 783720904101576748) (lf 1543626759) (lf 1543626759)) (node (lf 3288702993) (lf 891801246435426318) (lf 3288702993) (lf 3288702993)) (node (lf 13893197967) (lf 7453367395972985421850) (lf 13893197967) (lf 13893197967)) (lf 2056315)) (node (node (lf 927828394321764490) (lf 5756068777307456864272) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639513) (lf 1157533969039278148) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 9224254840246463135794) (lf 122609976631495) (lf 122609976631495)) (lf 3326221)) (node (node (lf 1270064576834289691) (lf 7527109335172172431384) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341855) (lf 7305793433487435923464) (lf 8523341855) (lf 8523341855)) (lf 8389369933) (lf 3162443)) (node (node (lf 1368103) (lf 8043600158137004769310) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9002956941965119864846) (lf 40136939708425) (lf 40136939708425)) (lf 2064588) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 1116988376039227438) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816619602099) (lf 1125988427595989014) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432137) (lf 7305658340891777351716) (lf 14027432137) (lf 14027432137)) (lf 1135045111048782010)) (node (node (lf 14295670937) (lf 9150287701274697891856) (lf 14295670937) (lf 14295670937)) (node (lf 4228341811) (lf 1126034058066739316) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 9224281871739832057924) (lf 8120901717) (lf 8120901717)) (lf 3293467)) (node (node (lf 14832345243) (lf 9150296715071022415900) (lf 14832345243) (lf 14832345243)) (node (lf 1564849) (lf 6567716508253387145230) (lf 1564849) (lf 1564849)) (lf 6376087583) (lf 3359063)) (node (node (lf 31338833158153) (lf 9298140884738121613342) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399305) (lf 7748371183765775745046) (lf 14027399305) (lf 14027399305)) (lf 16443662515) (lf 963859940119330832))) (node (node (node (lf 3020038149) (lf 927843788759089210) (lf 3020038149) (lf 3020038149)) (node (lf 16443187381) (lf 801730904430362660) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 7748524313849688014884) (lf 1744981) (lf 1744981)) (lf 1720445434923302974)) (node (node (lf 47832447049751) (lf 8043555114444149587984) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 6567716504954852261896) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 51133398278171) (lf 3309863)) (node (node (lf 122606218076303) (lf 8043591149838238384156) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 6567779558648170446862) (lf 1613893) (lf 1613893)) (lf 778333) (lf 3539297)) (node (node (lf 6789194545579406164104) (lf 8043699252721969889338) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 7748515298953851863062) (lf 1679437) (lf 1679437)) (lf 139104933028053) (lf 963859940656201752)))) (node (node (node (node (lf 565253) (lf 954852741804097566) (lf 565253) (lf 565253)) (node (lf 11879702695) (lf 891801246032773128) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720623630) (lf 7305658335394219212826) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 136355683942582)) (node (node (lf 43433863667727) (lf 1144030864524427348) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292311) (lf 909818394999078950) (lf 12819292311) (lf 12819292311)) (node (lf 1761367) (lf 7748524314949199642662) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 119307280507017) (lf 5829873772398985314328) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091053) (lf 7231871349203642138632) (lf 16980091053) (lf 16980091053)) (lf 8191345281055680184474) (lf 3506497)) (node (node (lf 1351717) (lf 9298140883638609985564) (lf 1351717) (lf 1351717)) (node (lf 4899528711) (lf 7305793436785970806798) (lf 4899528711) (lf 4899528711)) (lf 1990819) (lf 3187075))) (node (node (node (lf 4764917767) (lf 954857689941966892) (lf 4764917767) (lf 4764917767)) (node (lf 11879702701) (lf 1125988427059118094) (lf 11879702701) (lf 11879702701)) (node (lf 14966972559) (lf 7453376403172240179226) (lf 14966972559) (lf 14966972559)) (lf 69827243499579)) (node (node (lf 1187857) (lf 6862873421732043227152) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 1126007669787672644) (lf 16711622839) (lf 16711622839)) (node (lf 14430134423) (lf 9224263847445717893170) (lf 14430134423) (lf 14430134423)) (lf 3440913)) (node (node (lf 102814874558603) (lf 7896125281440327368728) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325179) (lf 9224254817156718952456) (lf 17114325179) (lf 17114325179)) (lf 14832853197) (lf 3293515)) (node (node (lf 2751782919) (lf 837756399626174494) (lf 2751782919) (lf 2751782919)) (node (lf 12101460473106039095304) (lf 6567734527049943171094) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 17114456239) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 927840490224205876) (lf 92919001391241) (lf 92919001391241)) (node (lf 1089973376620322978) (lf 882790193923629082) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728595) (lf 9224119724561060380708) (lf 1728595) (lf 1728595)) (lf 14020102025499227422780)) (node (node (lf 116558702772356) (lf 7526983229984559317008) (lf 116558702772356) (lf 116558702772356)) (node (lf 3959840795) (lf 6051171642093026263048) (lf 3959840795) (lf 3959840795)) (node (lf 8120901657) (lf 7748542346939895201862) (lf 8120901657) (lf 8120901657)) (lf 3490077)) (node (node (lf 34636696870935) (lf 8043537106642709839900) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 7748308128972945932302) (lf 1548465) (lf 1548465)) (lf 6375989279) (lf 3539287)) (node (node (lf 97318121824393) (lf 7527055302971760164908) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 7231871356900223533078) (lf 50033081294923) (lf 50033081294923)) (lf 16846315731) (lf 1144003925214478352))) (node (node (node (lf 5167751185) (lf 981891933633462330) (lf 5167751185) (lf 5167751185)) (node (lf 9002857885867424759972) (lf 891802896977936420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045651) (lf 9002920925262728740900) (lf 64327672045651) (lf 64327672045651)) (lf 17114816703)) (node (node (lf 10256777044238889312262) (lf 7600842263873569800208) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094124085) (lf 9224047651573859532808) (lf 4094124085) (lf 4094124085)) (lf 67626341195803) (lf 3244331)) (node (node (lf 8191075032088930599054) (lf 7527109337371195686940) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412128261) (lf 7748371179367729233934) (lf 46734412128261) (lf 46734412128261)) (lf 106390194915959185433296928) (lf 3408241)) (node (node (lf 19998916652) (lf 9150566947541339553850) (lf 19998916652) (lf 19998916652)) (node (lf 6241755211) (lf 9002902903167637831702) (lf 6241755211) (lf 6241755211)) (lf 1135043461982863572) (lf 878288799225069596))))) (node (node (node (node (node (lf 1138821) (lf 981874339434151964) (lf 1138821) (lf 1138821)) (node (lf 499757) (lf 107762945105988) (lf 499757) (lf 499757)) (node (lf 121509793849541) (lf 9224470997635414523926) (lf 121509793849541) (lf 121509793849541)) (lf 16712098007)) (node (node (lf 1206988891270283268) (lf 109962102440008) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 11437260579666835849238) (lf 1098968479837356068) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564368595) (lf 7305712385186817523750) (lf 14564368595) (lf 14564368595)) (lf 1056889)) (node (node (lf 100066162573463) (lf 7600896307069098344464) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107765) (lf 7748326140072920563720) (lf 8389107765) (lf 8389107765)) (lf 104576584825608357357961242) (lf 3162419)) (node (node (lf 270367) (lf 9297996768450533867548) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 7305658328797149446158) (lf 117111747322053) (lf 117111747322053)) (lf 1826977) (lf 3178869))) (node (node (node (lf 1351813) (lf 1144003926154002462) (lf 1351813) (lf 1351813)) (node (lf 12819226767) (lf 725162012908371982) (lf 12819226767) (lf 12819226767)) (node (lf 14027448519) (lf 7231925402294775332890) (lf 14027448519) (lf 14027448519)) (lf 13872528070710125068344)) (node (node (lf 96216999387275) (lf 1117012565295038554) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825655833) (lf 891810587452260385) (lf 3825655833) (lf 3825655833)) (node (lf 12617996333166656897046) (lf 9224281855247157641254) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3514795)) (node (node (lf 32437673631771) (lf 8043483061248158040088) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 9224119709167897591816) (lf 4228341791) (lf 4228341791)) (lf 6241869909) (lf 3227973)) (node (node (lf 1315079681447600132) (lf 7527046288075924013086) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12027664488512367419398) (lf 7453376396575170412558) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16711753897) (lf 3342715))) (node (node (node (lf 40134925950983) (lf 900815593925050414) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879653521) (lf 882794047717539862) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 9002920919765170602010) (lf 7583965263) (lf 7583965263)) (lf 140204713140467)) (node (node (lf 114910844559497) (lf 6420169578360718196752) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622825) (lf 1098987171535028294) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 9224317890641246437426) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375385)) (node (node (lf 981886983952629915) (lf 6862900449926877265948) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 7748542312855034740744) (lf 17114325167) (lf 17114325167)) (lf 14832803997) (lf 3162451)) (node (node (lf 100617059377319) (lf 7600977379558972555294) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 9002704744784033169430) (lf 114912455614601) (lf 114912455614601)) (lf 17047339182) (lf 756694357259911184))) (node (node (node (lf 900812294115631236) (lf 837769597188259894) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987412517) (lf 945844442769276954) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505596499) (lf 9002812838871671652388) (lf 185823505596499) (lf 185823505596499)) (lf 16980598973)) (node (node (lf 17044108140551) (lf 6420241635954756255760) (lf 17044108140551) (lf 17044108140551)) (node (lf 138001394393243) (lf 7453124191697502322696) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 9224471024023693590598) (lf 14564368585) (lf 14564368585)) (lf 3522847)) (node (node (lf 86441664234464075638292494) (lf 7600833263271384809500) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1450145) (lf 7231817309306648477710) (lf 1450145) (lf 1450145)) (lf 14967070879) (lf 3318163)) (node (node (lf 97318121808009) (lf 7896044228741662457902) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813212455051) (lf 9224119716864478986262) (lf 113813212455051) (lf 113813212455051)) (lf 68727329169461) (lf 783715955561054232)))) (node (node (node (node (lf 1597579) (lf 878300893987373086) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 738678858701897736) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 7305649328194964455450) (lf 14832738501) (lf 14832738501)) (lf 16711868599)) (node (node (lf 1171471) (lf 1144026466477916236) (lf 1171471) (lf 1171471)) (node (lf 12416639127) (lf 801732003941990438) (lf 12416639127) (lf 12416639127)) (node (lf 16443416787) (lf 9224173768856100552742) (lf 16443416787) (lf 16443416787)) (lf 2105593)) (node (node (lf 117659959279767) (lf 9371783738148436525072) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107373) (lf 7231862342004387381256) (lf 12685107373) (lf 12685107373)) (lf 122610245066907) (lf 3326259)) (node (node (lf 1319071) (lf 7600977378459460927516) (lf 1319071) (lf 1319071)) (node (lf 954873085387358340) (lf 9224119712466432475150) (lf 954873085387358340) (lf 954873085387358340)) (lf 1777873) (lf 3252619))) (node (node (node (lf 1543577607) (lf 927833893154439208) (lf 1543577607) (lf 1543577607)) (node (lf 3288719401) (lf 747686058359308302) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 9002812833374113513498) (lf 113813078204559) (lf 113813078204559)) (lf 2039993)) (node (node (lf 113810124955787) (lf 136350381572208) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639541) (lf 945853789087875122) (lf 8120639541) (lf 8120639541)) (node (lf 14564384967) (lf 7305793456577180106802) (lf 14564384967) (lf 14564384967)) (lf 3178765)) (node (node (lf 1270046982769180699) (lf 7527046284777389129752) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341879) (lf 7748434226463977652232) (lf 8523341879) (lf 8523341879)) (lf 6241820749) (lf 3342663)) (node (node (lf 774711505958748292) (lf 8043591150937750011934) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117661167575234) (lf 7748542316153569624078) (lf 117661167575234) (lf 117661167575234)) (lf 16644636840) (lf 3473789))) (node (node (node (lf 40134926016521) (lf 963865988708352046) (lf 40134926016521) (lf 40134926016521)) (node (lf 168228903354419) (lf 909815645481811990) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 9224470999834437779482) (lf 14027448525) (lf 14027448525)) (lf 140204578660539)) (node (node (lf 936845490254913672) (lf 7600761199080276983824) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094124059) (lf 1126010968322555978) (lf 4094124059) (lf 4094124059)) (node (lf 8120901719) (lf 9002902928456405270596) (lf 8120901719) (lf 8120901719)) (lf 3490073)) (node (node (lf 4093878299) (lf 7895918118056491204636) (lf 4093878299) (lf 4093878299)) (node (lf 96718788214909369626001440) (lf 9224470989938833129480) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1826911) (lf 3293523)) (node (node (lf 100067236438178) (lf 8043744273325080887326) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027399365) (lf 7231862349700968775702) (lf 14027399365) (lf 14027399365)) (lf 2007283) (lf 900809545336029200))) (node (node (node (lf 13624270987) (lf 981884785264377910) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 747687700647411745) (lf 134702322573477) (lf 134702322573477)) (node (lf 1089988771796639938) (lf 7748515306650433257508) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 1720445434923532350)) (node (node (lf 47832447000599) (lf 7527046280379342618640) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295844221082) (lf 5682272789415183171592) (lf 855787295844221082) (lf 855787295844221082)) (lf 14564270233) (lf 3309861)) (node (node (lf 87421577519247) (lf 7527055294175667142684) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630403) (lf 9002704740385986658318) (lf 1630403) (lf 1630403)) (lf 17114587343) (lf 3473761)) (node (node (lf 11342749833) (lf 8043618185729653817398) (lf 11342749833) (lf 11342749833)) (node (lf 927853687049044106) (lf 9002812831175090257942) (lf 927853687049044106) (lf 927853687049044106)) (lf 139104933028083) (lf 878304192119652376)))) (node (node (node (node (lf 2483101701) (lf 900809546275553310) (lf 2483101701) (lf 2483101701)) (node (lf 4228243471) (lf 801729253485199368) (lf 4228243471) (lf 4228243471)) (node (lf 43435743043599) (lf 9224110711864247484442) (lf 43435743043599) (lf 43435743043599)) (lf 17114521783)) (node (node (lf 43432789811215) (lf 1144027565989544014) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282388631) (lf 891803996489564198) (lf 12282388631) (lf 12282388631)) (node (lf 16443482325) (lf 9002893904764476096550) (lf 16443482325) (lf 16443482325)) (lf 3252619)) (node (node (lf 84628054252200188107210760) (lf 9298140877041540218896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9002749773083725561864) (lf 12685058205) (lf 12685058205)) (lf 138003407855771) (lf 3408193)) (node (node (lf 1351843) (lf 8043744272225569259548) (lf 1351843) (lf 1351843)) (node (lf 43435608825863) (lf 7748434229762512535566) (lf 43435608825863) (lf 43435608825863)) (lf 1712289) (lf 3473785))) (node (node (node (lf 2617368583) (lf 837764099630121004) (lf 2617368583) (lf 2617368583)) (node (lf 3288670225) (lf 909815644944941070) (lf 3288670225) (lf 3288670225)) (node (lf 14966972615) (lf 7748515301152875118618) (lf 14966972615) (lf 14966972615)) (lf 69827377979483)) (node (node (lf 927837190414786698) (lf 5829855753602429288464) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639157) (lf 909834887673495620) (lf 12416639157) (lf 12416639157)) (node (lf 14967038163) (lf 7453376416366379712562) (lf 14967038163) (lf 14967038163)) (lf 3211535)) (node (node (lf 87421711769739) (lf 7822257240352062128152) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819325111) (lf 7453367386077380771848) (lf 12819325111) (lf 12819325111)) (lf 6241755165) (lf 3195211)) (node (node (lf 30239724216359) (lf 7527109338470707314718) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 9224317870850037137422) (lf 48933166964745) (lf 48933166964745)) (lf 2064556) (lf 3383707))) (node (node (node (lf 79791760605869319544422404) (lf 837768497676632116) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8929061901273753084066) (lf 738678859909857306) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027432081) (lf 7453232293481722200100) (lf 14027432081) (lf 14027432081)) (lf 1144052310303523002)) (node (node (lf 12147990661) (lf 6346391609265000529936) (lf 12147990661) (lf 12147990661)) (node (lf 34638576115739) (lf 1126034055919255668) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385241) (lf 9002956971651933814852) (lf 5973385241) (lf 5973385241)) (lf 3375389)) (node (node (lf 990895282853224602) (lf 9297870667660967264284) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564833) (lf 7231799294908138962958) (lf 1564833) (lf 1564833)) (lf 6376054863) (lf 3408215)) (node (node (lf 10920724719606218145800) (lf 9371927861033094037534) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270217) (lf 9002749780780306956310) (lf 14564270217) (lf 14564270217)) (lf 2056435) (lf 981874338628845584))) (node (node (node (lf 5167521797) (lf 954865386523361338) (lf 5167521797) (lf 5167521797)) (node (lf 12685058213) (lf 882795697723179044) (lf 12685058213) (lf 12685058213)) (node (lf 48933972369477) (lf 9002902910864219226148) (lf 48933972369477) (lf 48933972369477)) (lf 2089211)) (node (node (lf 47832446984199) (lf 6862972500923845558288) (lf 47832446984199) (lf 47832446984199)) (node (lf 1126003273486450842) (lf 7305586267904576503816) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 67626206978123) (lf 3424553)) (node (node (lf 122608365592731) (lf 6863008536317934354460) (lf 122608365592731) (lf 122608365592731)) (node (lf 46734412161093) (lf 7231862345302922264590) (lf 46734412161093) (lf 46734412161093)) (lf 778329) (lf 3359079)) (node (node (lf 3959808045) (lf 7896134307331279798330) (lf 3959808045) (lf 3959808045)) (node (lf 44535388921925) (lf 9224254824853300346902) (lf 44535388921925) (lf 44535388921925)) (lf 139104933028021) (lf 981874339165716504)))) (node (node (node (node (lf 4630814725) (lf 963859941058854942) (lf 4630814725) (lf 4630814725)) (node (lf 11879702671) (lf 1157533965012746248) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720590862) (lf 7453232287984164061210) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 139654621479094)) (node (node (lf 9961448981879765196806) (lf 117658683834454) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12282290327) (lf 945847192018108454) (lf 12282290327) (lf 12282290327)) (node (lf 48934106587207) (lf 9002902911963730853926) (lf 48934106587207) (lf 48934106587207)) (lf 3326211)) (node (node (lf 12416393353) (lf 6346382606463792283672) (lf 12416393353) (lf 12416393353)) (node (lf 16980091037) (lf 7305658325498614562824) (lf 16980091037) (lf 16980091037)) (lf 9224371956933029675162) (lf 3522881)) (node (node (lf 29140078370853) (lf 9371927859933582409756) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839118407) (lf 7453367389375915655182) (lf 5839118407) (lf 5839118407)) (lf 1597603) (lf 3219847))) (node (node (node (lf 4765048839) (lf 963864889196724268) (lf 4765048839) (lf 4765048839)) (node (lf 11879702697) (lf 725164212468531222) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 7748524308352129875994) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1702429936701104218)) (node (node (lf 1140973577) (lf 7526956208386795044880) (lf 1140973577) (lf 1140973577)) (node (lf 12416622761) (lf 909835981346619425) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 7748542335944778924082) (lf 14967038151) (lf 14967038151)) (lf 3457297)) (node (node (lf 120409073885339) (lf 8043744270026546003992) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 7453376393276635529224) (lf 12819292335) (lf 12819292335)) (lf 16980353243) (lf 3342667)) (node (node (lf 3691372583) (lf 9150422816960100646942) (lf 3691372583) (lf 3691372583)) (node (lf 12101460473106039078920) (lf 7231817313704694988822) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2080974) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 954870335466537012) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 882794047985975322) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 7231925407792333471780) (lf 50033618231379) (lf 50033618231379)) (lf 14020102025498824769596)) (node (node (lf 116560313417880) (lf 7895918111459421437968) (lf 116560313417880) (lf 116560313417880)) (node (lf 8254873651) (lf 6124958618387998687240) (lf 8254873651) (lf 8254873651)) (node (lf 14564384981) (lf 9002920943954426413126) (lf 14564384981) (lf 14564384981)) (lf 3359007)) (node (node (lf 52228882915351) (lf 6420241642551826022428) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 9224047654872394416142) (lf 1548449) (lf 1548449)) (lf 8523603999) (lf 3359067)) (node (node (lf 11879653543) (lf 7527109346167288709164) (lf 11879653543) (lf 11879653543)) (node (lf 181424653697099) (lf 7305658333195195957270) (lf 181424653697099) (lf 181424653697099)) (lf 16846315699) (lf 734173610880778264))) (node (node (node (lf 3020136453) (lf 102265521045562) (lf 3020136453) (lf 3020136453)) (node (lf 1499191) (lf 891802894830452772) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 9224281854147646013476) (lf 64327135158341) (lf 64327135158341)) (lf 2089183)) (node (node (lf 10256777044239291965446) (lf 9297942718657935556624) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124077) (lf 6051225685288554807304) (lf 4094124077) (lf 4094124077)) (lf 67626072694859) (lf 3260715)) (node (node (lf 8191210140627843104918) (lf 7822257242551085383708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459212463857270853) (lf 9002749776382260445198) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1827037) (lf 3457393)) (node (node (lf 19998916654) (lf 9298140900131284402234) (lf 19998916654) (lf 19998916654)) (node (lf 5436448837) (lf 9224263832052555104278) (lf 5436448837) (lf 5436448837)) (lf 1135043461982863540) (lf 774708756574732316))))) (node (node (node (node (node (lf 1335429) (lf 981891931620196380) (lf 1335429) (lf 1335429)) (node (lf 11879686309) (lf 725157614459142152) (lf 11879686309) (lf 11879686309)) (node (lf 13758980293) (lf 6125057707475405668378) (lf 13758980293) (lf 13758980293)) (lf 16712097975)) (node (node (lf 1207006483456327684) (lf 1135017068199903304) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 12416639155) (lf 1125990077601628196) (lf 12416639155) (lf 12416639155)) (node (lf 121510330785989) (lf 7453286337776762372134) (lf 121510330785989) (lf 121510330785989)) (lf 1056881)) (node (node (lf 117658348617879) (lf 7896044212248988041232) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094009373) (lf 9224065665972369047560) (lf 4094009373) (lf 4094009373)) (lf 104576584825608357357895706) (lf 3227955)) (node (node (lf 270365) (lf 9371783744745506291740) (lf 270365) (lf 270365)) (node (lf 117111747289221) (lf 7453232281387094294542) (lf 117111747289221) (lf 117111747289221)) (lf 1810649) (lf 3277173))) (node (node (node (lf 1613957) (lf 878301994170105896) (lf 1613957) (lf 1613957)) (node (lf 855780697969049742) (lf 725164211931660302) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858267791) (lf 7305712378589747757082) (lf 114912858267791) (lf 114912858267791)) (lf 1693423836756377656)) (node (node (lf 96217938927759) (lf 1135026965952036954) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639543) (lf 891810593559330866) (lf 8120639543) (lf 8120639543)) (node (lf 12617996333166656798742) (lf 9002956955159259398182) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3547567)) (node (node (lf 50029859676187) (lf 6862900447727854010392) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 7231925392399170682888) (lf 8523341883) (lf 8523341883)) (lf 6241869901) (lf 3260741)) (node (node (lf 99517413531813) (lf 7600833264370896437278) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 7748524301755060109326) (lf 118211393167559) (lf 118211393167559)) (lf 2031816) (lf 3375485))) (node (node (node (lf 13745036271621) (lf 918829992434565166) (lf 13745036271621) (lf 13745036271621)) (node (lf 1466419) (lf 882787998994300950) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 9224281848650087874586) (lf 5436448841) (lf 5436448841)) (lf 139105067229403)) (node (node (lf 936836693155233928) (lf 6715317483540607893520) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16711622809) (lf 1126008769299300422) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 9224471013028577312818) (lf 1777753) (lf 1777753)) (lf 3408153)) (node (node (lf 981886983818403978) (lf 7379409283991684235292) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325151) (lf 9002920909869565952008) (lf 17114325151) (lf 17114325151)) (lf 16980353229) (lf 3195219)) (node (node (lf 819750800968704162) (lf 7896125284738862252062) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14564270279) (lf 9224065673668950442006) (lf 14564270279) (lf 14564270279)) (lf 202318730371120) (lf 774708755769425936))) (node (node (node (lf 900812294652502148) (lf 918834390481076278) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416622771) (lf 1157540563290570778) (lf 12416622771) (lf 12416622771)) (node (lf 120410953392339) (lf 9224173767756588924964) (lf 120410953392339) (lf 120410953392339)) (lf 16980549821)) (node (node (lf 30238650343447) (lf 6715389541134645952528) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528610995) (lf 7748272096877392019464) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 9224317903835385970762) (lf 16711885013) (lf 16711885013)) (lf 3178789)) (node (node (lf 86441664369572614550798358) (lf 7895981168451274506268) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105521) (lf 7305604285601620901902) (lf 2105521) (lf 2105521)) (lf 14967038159) (lf 3375457)) (node (node (lf 11879653541) (lf 8043618181331607306286) (lf 11879653541) (lf 11879653541)) (node (lf 120410282221707) (lf 7231925400095752077334) (lf 120410282221707) (lf 120410282221707)) (lf 1675407239156768852) (lf 878297595049787416)))) (node (node (node (node (lf 106663500660868) (lf 819744752982736926) (lf 106663500660868) (lf 106663500660868)) (node (lf 3288719375) (lf 1157515273314795528) (lf 3288719375) (lf 3288719375)) (node (lf 990906280989769924) (lf 7453223280784909303834) (lf 990906280989769924) (lf 990906280989769924)) (lf 17114751191)) (node (node (lf 17043571204103) (lf 981897979403911246) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819292339) (lf 801732001794506790) (lf 12819292339) (lf 12819292339)) (node (lf 14564368581) (lf 7305793449980110340134) (lf 14564368581) (lf 14564368581)) (lf 3162371)) (node (node (lf 1253401) (lf 7527172381168909221904) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 7305649318299359805448) (lf 12685107357) (lf 12685107357)) (lf 138003676356763) (lf 3522871)) (node (node (lf 1319069) (lf 8043699236229295472668) (lf 1319069) (lf 1319069)) (node (lf 954875284410613892) (lf 7231925395697705566222) (lf 954875284410613892) (lf 954875284410613892)) (lf 2105561) (lf 3375481))) (node (node (node (lf 2617319431) (lf 963862690173468712) (lf 2617319431) (lf 2617319431)) (node (lf 7583703087) (lf 801729253887852558) (lf 7583703087) (lf 7583703087)) (node (lf 14966972619) (lf 9224173762259030786074) (lf 14966972619) (lf 14966972619)) (lf 16712114393)) (node (node (lf 113811198828687) (lf 139648916504688) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 1125997774183022642) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 7453367409167124955186) (lf 119311441649815) (lf 119311441649815)) (lf 3244301)) (node (node (lf 1270064574955225115) (lf 6862972505321892069400) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228243487) (lf 9002812823478508863496) (lf 4228243487) (lf 4228243487)) (lf 8389369941) (lf 3424585)) (node (node (lf 810740302977712260) (lf 6863008537417445982238) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117661570228418) (lf 9002920913168100835342) (lf 117661570228418) (lf 117661570228418)) (lf 16644636840) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 981880387217866798) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171789875) (lf 945844442500841494) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 6567788577942053109796) (lf 14027448521) (lf 14027448521)) (lf 1144052860663513306)) (node (node (lf 12147990681) (lf 7895909104260166680592) (lf 12147990681) (lf 12147990681)) (node (lf 8254890043) (lf 1126015366369067090) (lf 8254890043) (lf 8254890043)) (node (lf 5973401625) (lf 9224263857341322543172) (lf 5973401625) (lf 5973401625)) (lf 3244315)) (node (node (lf 10478164998020239958042) (lf 8043492070646436053020) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564861) (lf 5682272792713718054926) (lf 1564861) (lf 1564861)) (lf 6376087639) (lf 3342675)) (node (node (lf 1384489) (lf 981871587702292510) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 7305649325995941199894) (lf 14564270277) (lf 14564270277)) (lf 16846332147) (lf 918823943845543952))) (node (node (node (lf 13624369291) (lf 900822190994817082) (lf 13624369291) (lf 13624369291)) (node (lf 16443154611) (lf 747687708901818404) (lf 16443154611) (lf 16443154611)) (node (lf 1089990970819895490) (lf 9224254832549881741348) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 14093889002893577273406)) (node (node (lf 30238650327047) (lf 7600833256674315042832) (lf 30238650327047) (lf 30238650327047)) (node (lf 1126004373065261234) (lf 6051207670890045292552) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16711884953) (lf 3326245)) (node (node (lf 105014032031895) (lf 7600842270470639566876) (lf 105014032031895) (lf 105014032031895)) (node (lf 1663171) (lf 9224065669270903930894) (lf 1663171) (lf 1663171)) (lf 14966972575) (lf 3490145)) (node (node (lf 11879653513) (lf 8043744286519220420662) (lf 11879653513) (lf 11879653513)) (node (lf 981896882577490058) (lf 9224173760060007530518) (lf 981896882577490058) (lf 981896882577490058)) (lf 139104664576213) (lf 900809545872900120)))) (node (node (node (node (lf 4630585349) (lf 918823944785068062) (lf 4630585349) (lf 4630585349)) (node (lf 11142112670088899641358) (lf 882794046778015752) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 52232104534031) (lf 6567788572444494970906) (lf 52232104534031) (lf 52232104534031)) (lf 139654621708502)) (node (node (lf 43433863553039) (lf 981901280086278228) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642742935) (lf 891803994342080550) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416773) (lf 9224254833649393369126) (lf 16443416773) (lf 16443416773)) (lf 3260675)) (node (node (lf 10330573028833030774792) (lf 9371927853336512643088) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 9224110701968642834440) (lf 16980091061) (lf 16980091061)) (lf 138003407790235) (lf 3440961)) (node (node (lf 1368227) (lf 981870488190664732) (lf 1368227) (lf 1368227)) (node (lf 5839069255) (lf 9002812826777043746830) (lf 5839069255) (lf 5839069255)) (lf 9445732885817342951584) (lf 3506553))) (node (node (node (lf 4764852231) (lf 918828892922937388) (lf 4764852231) (lf 4764852231)) (node (lf 7583703081) (lf 945844441963970574) (lf 7583703081) (lf 7583703081)) (node (lf 122609439662223) (lf 9002893898167406329882) (lf 122609439662223) (lf 122609439662223)) (lf 69827377979451)) (node (node (lf 927837191354318991) (lf 6346364587667236257808) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639145) (lf 945863684692525124) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 7748524321546269409330) (lf 122609976631447) (lf 122609976631447)) (lf 3244303)) (node (node (lf 102815008792731) (lf 7896044216647034552344) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 7748515291257270468616) (lf 12819325103) (lf 12819325103)) (lf 8389369885) (lf 3244363)) (node (node (lf 3154452519) (lf 7896044219945569435678) (lf 3154452519) (lf 3154452519)) (node (lf 44535120437257) (lf 9224470993237368012814) (lf 44535120437257) (lf 44535120437257)) (lf 1671340) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 900827139937992756) (lf 92918464454789) (lf 92918464454789)) (node (lf 1089971177462849698) (lf 747686059164614682) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 14027399313) (lf 7748380198661611896868) (lf 14027399313) (lf 14027399313)) (lf 2072701)) (node (node (lf 14295670941) (lf 6715326490739862650896) (lf 14295670941) (lf 14295670941)) (node (lf 4228341787) (lf 5534662808028219293704) (lf 4228341787) (lf 4228341787)) (node (lf 8120901705) (lf 9224317900536851087428) (lf 8120901705) (lf 8120901705)) (lf 3391773)) (node (node (lf 1302559) (lf 9371657643955939688476) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 7305586271203111387150) (lf 2105535) (lf 2105535)) (lf 8523604055) (lf 3424599)) (node (node (lf 92919941079177) (lf 7527046293573482151976) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 9224110709665224228886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1990867) (lf 981891930814890000))) (node (node (node (lf 3020136465) (lf 963872585778118714) (lf 3020136465) (lf 3020136465)) (node (lf 134702859460773) (lf 1157532867380150308) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610195) (lf 9224263839749136498724) (lf 64327403610195) (lf 64327403610195)) (lf 17114816735)) (node (node (lf 10256632915856673923078) (lf 7379481334988652527632) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1126004372998078618) (lf 7453160220494521352200) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 51133398212635) (lf 3162411)) (node (node (lf 122606218043535) (lf 8043600157037493141532) (lf 122606218043535) (lf 122606218043535)) (node (lf 42336097181701) (lf 7305649321597894688782) (lf 42336097181701) (lf 42336097181701)) (lf 778321) (lf 3285391)) (node (node (lf 163831125229612) (lf 8043708259921224646714) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436448843) (lf 7453376400973216923670) (lf 5436448843) (lf 5436448843)) (lf 136905641074869) (lf 89620399128600)))) (node (node (node (node (lf 1122437) (lf 981874339568369694) (lf 1122437) (lf 1122437)) (node (lf 105015105872015) (lf 909815644542287880) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 7748380193164053757978) (lf 114912858300615) (lf 114912858300615)) (lf 139654218825910)) (node (node (lf 9961593097067841052678) (lf 1117010366271782998) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 7010591510958326464662) (lf 1098969579348983846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587159) (lf 9224263840848648126502) (lf 48934106587159) (lf 48934106587159)) (lf 3350935)) (node (node (lf 14563877001) (lf 6862891440528599253016) (lf 14563877001) (lf 14563877001)) (node (lf 9298010295745849426076) (lf 7453232278088559411208) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9224371956933029609626) (lf 3547567)) (node (node (lf 10773132750418941878276) (lf 8043537107742221467678) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 47834057990151) (lf 7748515294555805351950) (lf 47834057990151) (lf 47834057990151)) (lf 16241934498) (lf 3244411))) (node (node (node (lf 1122313) (lf 981879287706239020) (lf 1122313) (lf 1122313)) (node (lf 11879702673) (lf 738678859641421846) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 9002902905366661087258) (lf 1712209) (lf 1712209)) (lf 13946306041455445753914)) (node (node (lf 82209907429036952849072136) (lf 7895891089861657165840) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 909835987185123398) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 9002920932959310135346) (lf 122609976533143) (lf 122609976533143)) (lf 3490065)) (node (node (lf 120409073901723) (lf 6198817663272125448220) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 7748524298456525225992) (lf 12819292319) (lf 12819292319)) (lf 14832853149) (lf 3359055)) (node (node (lf 3154436103) (lf 9297996769550045495326) (lf 3154436103) (lf 3154436103)) (node (lf 13490512069) (lf 7305604289999667413014) (lf 13490512069) (lf 13490512069)) (lf 2080942) (lf 734170311808974864))) (node (node (node (lf 110512261177481) (lf 963869287243235380) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339638579237) (lf 891801247240732698) (lf 31339638579237) (lf 31339638579237)) (node (lf 1522266157846528083) (lf 7305712384087305895972) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 16980599029)) (node (node (lf 116560313385092) (lf 8043492064049366286352) (lf 116560313385092) (lf 116560313385092)) (node (lf 67623924949019) (lf 6567680476157833232392) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384969) (lf 9224281872839343685702) (lf 14564384969) (lf 14564384969)) (lf 3440927)) (node (node (lf 52228882915343) (lf 6862963500321660567580) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 6051225688587089690638) (lf 2105533) (lf 2105533)) (lf 14967070935) (lf 3391835)) (node (node (lf 101716168335497) (lf 8043618180232095678508) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459003467) (lf 7453232285785140805654) (lf 181425459003467) (lf 181425459003467)) (lf 16309182643) (lf 756694357796782104))) (node (node (node (lf 5167620101) (lf 1116994973108994106) (lf 5167620101) (lf 5167620101)) (node (lf 31339772796967) (lf 1157533966891794468) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230546) (lf 9224317882944665042980) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2089151)) (node (node (lf 100615985504407) (lf 6862999522521609830416) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 6125012661583527231496) (lf 4094124061) (lf 4094124061)) (lf 50033349713947) (lf 3309867)) (node (node (lf 8191210140627843104910) (lf 8043618171436002656284) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459208065542299652) (lf 9224110705267177717774) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1827033) (lf 3482023)) (node (node (lf 1417261) (lf 9371927876426256826426) (lf 1417261) (lf 1417261)) (node (lf 6241755205) (lf 7748542320551616135190) (lf 6241755205) (lf 6241755205)) (lf 1117027414004367540) (lf 837759151358033948))))))
set_option maxRecDepth 524288 in
private def p30155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa34ec69d00051a46348800282cb06140b24167830a059a0b4c18502d102fe0c580be82d706140b54d818ac236022fcc68b0bf136de0c98df29b07064c6f741af832a06ba6bdc1991af50c161828de89a5f009469747638a561d8a2e5c6870b9534de2728d369abb114c6c14717857a3572066c1930199031e0c980c68197064c065438b86d60e2a064c19301910fb61b783ec830306340c0417d831a05f21c7c36b071d11b61b8846c88d70dc4235438986d60e221d6c36d07590eae1b683aa88df0dc4237447186e211c21f5c36f07d50fc61b783f08393065c0e443ef86de0fba12dc19904b5072e0cb81ca838f065c0e341ad832a06b20d5c195035506c60ca81b084af066412b42558332095212cc19904b105ee0c6817a82ff06340bf46698d1619a237ac36b1b6d07560ea834d0e2e1e4c37a4d7584a21c240fd471d869a15ec6ba871c8e271c4c1a6471f869a1c7c38e4e0984a2354e0fe87099aa61c22703c16d016537ee21c874c9b3f05b46cf4dbb80d637ea6dacdb51b75381613e825093eb26dc4fa8095120d1a5e34b80028c27041430981069c0702f40504e0189e20b2468747598e861dfc3ac47a18eee1e826ffc3f30b6537f628183e09a67190c69984648e031c0432187110f4937ee0b680b89bf327744afc95f00f223a26fbc90300ee25ea6fac8f91222026c46d45ef8bde167a6f9c243019136062268d809be3114c29d85968b931a1c2e44def88ae03222fcc5f90a8619a26f6c3090cb536de0118db69b0b137c2b3844f0b2d1c5618286830456361438a8de88ec7061c17f8129029d1b960b385050ec61b926f5c4cf01d2044a0d7c025035d37a6341852f0bca1972680c0031a0204b26f3c5d106e212342374dc98566136c2bd8dc90225379634683bf0b4d36b66d683808ea71ed43a984a68d7f1dc435f4de38b36003a6edc36d00460f041c54d21832a348236dc7710db526762e6859e930f174c2cf47158f521c524abcddb133a261c09589569bb7376c4e0812713fd37861b6859e9bbf174c6eec19904de0962353c6a70dc9376e094812513a9376617081fa9baf09e41054dd58782018a6e9c01f001d3746013800e8f330d3408a87170d931e4c364470f8e2e0d3235dc6c90f261aea142c799050a1a9c3874dcf8f2e1b363b886cc9b9b01b40074dcb8d1a169a6e4c6c90f261daa35ec47301b51a8e35186bc8ec71a9c3b146dd8f6a1b726d5c36b1b5534362308d0d0499371e08c810887330e641c04db986d636e26e2c4fd1b41370e2808da09b8306540d74dbf8bfa36f606b85fa9b771a342c9858f07ae169a6dcc4971b5536de1e8838a9b4b36940d14db58d1a078c2d44db38d1a36c60ec85a89b5f0dfc6d6cda503411df6351877c9b57009c1c74da980de003a2e5c2390896172a3d4c7ab0f51369e00e83830e561bbc0d24da58dda1ca63b287289b4706642ee82eb04b5368616e8d0e9b3f01ac0a44d9d8d1616ca6cdc2ef02913666232874b80061d2c3bb86969b2f0bac0a04d9599e21d226c9c3f9040602f447646a98f361aa26c8c06b001d363e27e84629b171a242b685969b0b0ca4151834c9a6f114c6c2476f889e003c69b836b07ad04ee09d800e890315ec3b784808cdf15ec6c5866e9b1b15ec69c8d8b8f661d9a6c4c33d047a07141134d87831e0c3c19a836882ab063c0aa4ced86c20d446764d85870a0f5a2c1c5830b0a0da26c1c3850a82103a6c0c3e3087935fe006806f075a10f21c6c36b071935b66b6834c9afb06540cb81f29af7176412c4d798baa185a6bbc2dd04a135d635387729adf071414f4791865a35ba350c6a10f2135c60c78d708edf1da43a8c7ab0ea11a96352876f0af535ce0c7854502a935c62a481548aff15fc21e4d6f85460d3469c8d6d8e261ece3da87b29ad707cc0e6c197039935a663f84ff18f9359e2318d6582661d24367c78d0d9d358e24b827a9ac3090418981a704152a265438a8906d1357e2ea859e9abb069c6adc31304f505e60c681789ab3159428d4d578cf616fa6aac33505d934de1b6800e9a3f0dac69b46c188ca347c3604d538eee1bf26a8c4e90241353e13580d89a9b0f7467dccfb03f504860c881209a97118c6a4c3df1a8f1cdc3a446b78f1a1ada339c6810aae19ca6a2c1991a8717742cf4d4186da10ac1f84d3f8cea187a1d4c36d075134f633a85bc9a770fcc1ef4d398d0219ca36bc7ab0dad34de245846e9a6b1ce41f04d338e921e7e3c6879e9a6317642cf43af801a0eba39fc7b50e7d1d361b683ae8d37118c3a685eb0d361e22697c27903611b0e3bb86c29a5b340c1f04d2b9a4e07f2349c693000534a610981fc9a033404367469f8d3e1c02693c6ff0d33000c34d86989a4b0f84691ccfb03f91ad63ce86b49a4300940074d1f8f3a1d1a39bc78d0e6d1bee00e81a48d2b1bec0d086950dd11bbe34f86ee9a3b1b9c37b4d1b8e421d1268cc47d08c533ce0018cf30349345e1278d159a1a118a689c7650e9934463bb874a9a1f11941288d0d8e9a1d943854d0b8e0a1b9e3cd86e69a13099412746ad8f361ab2683c7770e1134161ef8d0380061cdc680c78d0d2533fe00e81a099fb33e41bf4cfb8dfe1cee3b2873a99f31ccc390c79b0e4133de0d18cf5800633ce373879b0d1d33c63c686fa8de31e743784cef8936117a676c197044d) (ReplayFast.packedGroup 6 0x4944cd4cfb824e2692148c29102092ace37381a2953313fc2314a93803a0dfa53fc01d07620e0253bc47d070129c6683824c943b33ec1ef4a19936e26bc0768926938318d44e04a13832e167a1afc02106bd283e0b386a70af51a3624d84648d1700741c1458f9a460f721b3c4f1059234921afc1d703590d5e1ab83b11b950d5e789820d0d1a1a2c1b3835f06ae37942d383d10b6a07fc1058db30b1e287454c81f90026164e0178d268b1f168450981f9002600c469343578d1a1a2c2c9858f0b52169c0e783571b6a0f5c0f68d9d0b6a0fcc0ff8a0f1b5e29c42d08a7e941f36d455985a115250d5e6ce83f30d1a16a47898357038a36cc2d383cb0d16283c53b8a19002a3cc47104a0f8d1a16a41ab8db30b4e0f2c0e7868b141e3cc60ff85b4941f3c4c1068daf141e005c0fc837f0e421bda6d7c01d1b5d3cbe39384fd1a22118a742cd1b08c11a2674283dc86af3c4c344836706ae089c21c85bc8f731ee42e44f2d832e357a795c1cf19fd3ca621585bc8e031c040fe4f2785921942792c49b1be53c8e23e845e9e4306542cf405980b2033278fc77f0dfd3c761f984731bd53c6e27e84649a2b34541264f1989fa3a7270ac2030dce38523dcc77d0f713c5e67881fc9e2b0b746ba4f138d1216fa788c0050192031c12280669e1f055418a80de8a8b151418781549e1b14e428f4f0b815e3c1a778c5dd1de13c26014838a9e0f0d0c0bf4f058bb614542374e739ce602e2781c23f01993c0668984649c8308347204eff835a370477ec1ff04ba3ad277dc73b07b93a5e13e8e969df309f40e54ef79a4e07ea77ac1d903953bce106827d1c113bc613582589c8f391c0d84eef80363b0a776c30b05d93bae0198ec29dd30dc46c8412f8d2e1b440974ee7862608ec1b44a6780563b0a532ca6714ca0da26abc2211aad3b9669381f89d3f11f42f5437d86fa1c9439b83dd08223a7c3a64ee397b611f45f14ee1971e0ecc56f4edf83fe06b26b6cd6d0ce13b7639b83de9db709b412b4ed984f206ba76bc4551b6d3b5637f870b1c210df61be83b1075a3a7e24d8e9e9da71d243a78cf10e1a3842768c0171d353b3e2308ecd8762126c1d64ecb83b20722742ce850e79381670281cc9d93005c5844e7d87a239f2763c017005a1a4a74ac0311d293b1610681fc9d871a4c74d87371c493b061288ebf9a0e1a5a75ec52507053aee16d82509d7310941e183aa9d6f1ba467881fa9d6b07ec384824e9d670f041d64d3b89e234ea372c5530dc93ac61df838a9d5f13c42378ead88e63aae73383829d531bfc394873b06fe389671283dc9d4f324c1098b9e9d4b12242364ea38bb611c2750c1e103913a7e23087490e8a1cdc39083dd1c4a0df274ecd4908c93a6e733837e9d33078414481ca9d2f09741264e9580562dda749c6b101153a461f08d4708c53a3e10d8e8d83ba072206ac0d5028d38e627f8e389d171d2c2304e8988e6118a359c37f01121acc3954e8788220ec467e83dc9d0b1a7c0fc4e8385661c72740c3bf0755390e0e88e429cff1a5c2398d1108c139f6011838c9cf700640d24e79802a38d273bc6e3069939d61df83ac9ce702cc10e80cc9ce30dac2cf4e6f8232007c0334e6d99f20f72735c01d002a2c6a734c2650499399e39080029ccb097416482549cc7084c0fc4e61839e072a72fce4f1ca13976015869c81f703ec36186969cb700ac34c4e598d321c2c1264e578d3a395639e83dc9ca71df42e44e4f85ca393a728c5cf0caa194c33d866306d1393e17483689c9b13bc06f4e4b8c8a167a724c0bd0111391e12e824e9c8b09bc6e44e43802a0682720c27d039938fe3c28e3d87c2126c208874c9c7713fc1d583ad0822126c71cc3e11a8e1e126b7c4ff1add38de349800319e21b9c0fd81a50f0f0b243c34e35805a1a62719c0890d621bfa718c223039138be21c83aa9c5b09f4710c1cd039608340e78e209c57342c0d2827d0dd207346788e29841a07e2713c4ff0f0a0b6c3a48d0f19e209f40fe820d039938961d88e2388220eaa710c69503f1387e01580bd00261a4c35780889c3b0994685c24d1a16069270dc7330e7a1b9c34f81a11c3307e470bc1cf041a072270ac0190341384e1b5879c9c230b6c707c24f03f6383612e81ff0361382e1b687aa9be711f42304def8232036a6f6c2170e061a3a6f5c029071d37a620883dc9b93177417582589aff00a40d84d6f9a921e123dac4611a360e0a3d5c1950f3b173c2cf479b89fe0b6c1f082510e1a1cf23c9c5c50f1b13c420883e08f0f097412c478589fe11923bfc73b07c11dde2e4877d0ed11b960c286e48eeb06246e4477380d635fa3b8c1891bd51d963418dec8e630adc6b746278d0a189a311c6850c45053e0c3814e8ce31a04338466d8d0219b2312c6850c49171e34385c6822f062408b41138312044a088c189022104560c481148cbb1a0c32e465b8d06196a388c7710e611b8e3b886e28d3b1c4434e470d8e221c32359c7110d651b4e3b286d28d631d9435847438efe1d0a381c77f0e051d5e3c987568e5f1e4c397475f8f561d7a2d1c7b50b451d763da875c8edb1ddc3c346d18eee1b42357c78d0d5d1aae3ce86aa8ed71e6c3c245a38eea168a2bdc7730af51da63b6857a8ecf1dac2bd471b8ed215ea38cc7670af50d3638d834c8d1f1c641a640038d1e)) (q (ReplayFast.packedGroup 6 0xd741b2820b106a167a2f8c18d031e051453582dd0606063c2e680770ffe20042cf4303831a063c0a28a6b03260d742c58915121634bc33485f90be2174c1818a588bf306340c7814514d6245469785f90606096452c4303832606340c7819105ba236445d88c9121a23fc2a9852b06660c0c36a80e71ae917e61ae858b031a063c0a28a6b0326245448586691a5e0d942fc8a5905ba375c47445f986ba06340c7814514d6064c48a890b06c60d941aa81990bf2409e53284fd14c6245e1b7859e922b06340c7814514d6064c1ae858b1212245c16e863714b224546ef86689a5f06340c781451a5e40961018a54a047298c27e8de714c917e612c85f908dd34be1ae858b031a063c0a28a6b0326242c33481ff12330654697490b921618e431a890c9217242c31d8918a043064c0c8901f83da018280ec06d08663f6a80dc06d03260634809501983da06b280bc6290b4d275631485a89383270431c863713a927064e089b8a02b299427e8a629e7308340c9818d08223ce236dc6db06993ce605b8f38a02708340584f39812e289a3bac18f031a064448d84cf09b6253430489528613157479c41618472136c15983090eea05840ae834d0d9a044a3bac3090a6e112c11c84db05661c740ad8774a02306344dc818f06660cac4ab860b13d9267e0c682af0b4a267a807c7bd0ce140360c7819108e603724cdc4a308c91d9e3b389998eae12924c2c18d031e04ac094863912a9260e0c9818d11b208e44dd4927831a063c4de81271305247e0c6818f13090b660c6818f0322247c093892685a3064c0c1818f032225fc4cd899911a224944cb82d105b21a0c159823908961c7c3c185c893a3266409289d093a7049429b89d2925706340c7819112560494492500b81ce0a9473b816aa01306340c7863b0c6e27f24dfc18d031e18d44c2c985137d095614985d904ae176414986750c320b040e582930bb219d480382e704aa3e2c0cb81dd0b3e16f417b858306de0db42ca843ca00f0a4c7e1c5d904b509561718fc3062e0952802c3ab0e9a0ec424d8fa2a0070f2c71d5001840606827ffc55f09893ff60c3818b01093fee081856b02f93fe620383ee9fef0a747c54ff5875a113c3a64ff383f634740d24ff1863608ec1054fef8baa19526b2cfbd0a0235927f6c3ef089a0fc27f5c5cf0cbe194a7f4c3710ba23c827f3c48b1b553f9639e83e09efb1c1c3a4824f08c609747acc47301c13b9e19a81b11efa3702751c44d0bb63b9c2ed8ea31eb211ba241c48307193f8e25c874c9fc306340c884c3020d3c8e23e8d1b1e453f7e0c68191053a04127eec4a30506343a7edc193031a02ca7ecc193031a10b40594fd78762018a7eac5a114bd3f4e31485fc9fa3168455f4fcf953a168456146d5829e059c36e86d49f9b094c0824fcb8ba6095a7e4c41101653f1e1b18365004a007c0f94fc58d561a427e1c5dd05c619427e0c2bd056a072a7dfc26b035d3cce29c855f1e653ef628084649f770f2c1d54db780c2019c22b8db69f73237407388be9f6f00dc20a8e568d670fe43594fb580ce018426f845706d13ece2cc85fb0bfe0c5c15e82f6904f0ad415e88268d770acc26d81150d7602fa7d8c36d06de113c21e4faf856618927d6c57103013eae01a802b16393ea628084629f4f139426e83ac9f4b082410382f69f47118468dcd1b07013e8618b85f89f3f01b421683ec9f3b1d342e1c6150b853e6e21983ec852f0a5c0e6435f894611820ebc1d700423b2c6e0835f1f33072c19e82b506ad3e5e15c81ca9f2b0d1c2b8817e9f2711f47b74f9180520e3c1f78f0909ca158429c844f06d13e3e1d5874d1f03157c7c0437f87f20dfa7c6c4fd1d2107a601081e91b813e2e11181cc9f1315041b44f8789fa3dfa7c2c5610ace11c27c1c1e303913e0626f8d869eff0f846a384649efb0adc7bb4f7b867e040c2b581809ef315bc2b885c49eef090418682f69eeb0e9c21e4f73947e28247b8c193032200847b84291831a06441484f7183ae01826a7c025031e06446a74f6f8706346c2314f6d876201a27b5c2ef02813da62d08a8c9ecf009c06d4f65831e064406d4f638bbe11b27b0c5b50b6e0c5c7afc5470cd13d76018803d163d3d6e2b5817a9eb313747abc56706d13d5633a86168c9b193412d4f538a220fba7a8c5dd04b136b600e8dac9e9f177412b4f4d8b7a02ac2df4f4b80da0fba7a4c4bb0bae11b24b0c0b7016a15ac081833f00d605f2475c40707d9232e4658079010623aa465c96100f6232a7a3c4df09da04227a2c4c30e993d0e28885db08dd3d062e08f3f868a16f2773c53b0a8211ba72fc1e10516072a1abc3571dcd39461ab8e5e9c9f0d5c7284df186ae393a6c3c3571be136161ab8d848b2f0d5c6c3436986ae165a17bc35706d10bd617a834f05ed27f64fe89d2930b049c4c2478987061ca43c44f3d8e1a093a6d2c01d1b4a0e0279dc55d066619ba79cc3330ce11ed623e87b49e6f2534073892293931ecc338498f931e272409289f29e6b14540a14cfb93ba258c09289a4935333ec4b149a3928226a409489a29e67119c28d4f31934a23b4789c09501261a22703c59b0c9e04fc32846db8db6053a702c20d1c09379615984db0c4e372e2e4877d0f291a361f084110d1a1d326dac2e103f936ce20885bc9b3b01ac70349fd93fa) (ReplayFast.packedGroup 6 0xd3217fc2d1029a0d742c582ff069b18cc47a866885ff063c0a6897f06060b340c8818f029a2494168819311a20bfc024895b0096262c2d2888105661a144bf818d129e0c94402880703061c3c35083091c963fba184c191031e0534492895b1316169444082b309b60d742c586690bc2189217fc18f0326053446882ff017e1ae43d986bf12fe06344a7832503222494181830911021aec07380e902ba25dc4ca86710c2a255a184c2d1031e05344bf818d129e0c94402880703060a94184834d05f625cc2ba88fc8613063c0a6897f10a20c0a152c191031e053449282a5055625dc4b9860b11f90b460a6818f031a253c18182d112ae14dc17f897f06121ee447442d1831e06340a6894f0326234420c899105a2024c2dd897085a305340c78419132222ac168852f132606341818533131e15cc4bf83010d060bfc4a78325032224940c988d10306402c4bb860b11020acc347834d0d461b8c05f816b007e012c074898b132a0e9c69b4419831e053445582d10a5e264c0c683030a66263c2b9897f06021a0c17f894f064a0644492819311a2060c04a900b12ee182c44082b30d1e1a8c3a180bf007e012c4c58d5d1a6e0f641c884188a6f063c0a6897f05c20c0a168c8ab0a6e06340c78303115605344bf863712ae201440382d10aeb180c2cf4537831e05344bf83010d0606344a783250322249418181830cb61e9c3d887b30e3e0a9415989771102182c4ab855d0ce10bfe0c7814d12fe064c468853706050536181814d0aea237c16b82fe91bf0c0c0a688518d0e23a22bac193031a0c0c0a6812511be135611c88e885ff0634181814d024a0bfc4958183031e0d742c588510aea133c26a84db09b227344e58881138618244cf89570e3e403c31990090be619a2428c18d06060534092892b031e214415282b3055626cc44089ad0c16255c47e88ab13a640243b287af11fe155c30689cc91ff064c0c68303029a049446f81830a6e1a9247ec35d0b1617d4458cfef0cd121460c1814d05fe2144347877d03260634181812511be27ac474485183260634181814d024a237c29bc44b11d105862ed859e829b064c484814d00ee277a0a6c1931212053411c89f8829b23f445589f90a6e1a0c0a681931212064449c818d13720c0c0c1818f02c2112c44090110b961e0c3be871f11620a944ec88510b4a182c4f8895709b215743b448fd832624242d889e8829b053418148f5831e201c402899c91d306340c78997024a273a458c2af029a1c7a440c303110227ea455c303031a063c4fe48a7864e19c2440c18d031e2742428c303031a063c4f689af024e25d2410c18d0322041a3ebc6750ca91dde2158a5e8c8b167c2df86450b6518e60c9818f11e601e44b44303860617c633a8fee860706340c781450be20c0c31c8193031a003441088510fae02c44404639831a063c0a2830314d617c431c87770b7e06340c78145032619ac6988a5905ba26e4321890901261e8c79c8a270e7627dc21983e114c51dde0c6818f028a18e44f382dd1a622962181c35d0b161ddc33483028eef06340c7814514d6242c2f8899d0c731ddc4974303831a063c0a28a6b121617c40c98191114e0c0c31c88ab14b20b7446c88b11e42183c308810b120e24040798a3c91632964534836303260d7452a827b04ca23fa455c18d031e05143bb85d9116118e647a863911f9229e2f8818d031e051453585bf114e24bc50188ab0bb2180c52c82dd11d124be0cc884305ba2962474c18d0306063c0c889ab125e25ac2a9852b11d1229e0c6818f028a1ddc45388b1831a063c0a288ab9216167a453c363031a0d741b283550322175c2ec860f0c22299452c810b09fa0b7451e8a631432406c440c093144d1dde0c9818d0016065c52b80b10426289a309c5d7097211c22f8c35d0b161ddc2f88669110206340c7814514d6184c455863b0c6e229c48a48ab8332176445588b10b3d22ae2ec81990c7222ac2cf4881831a063c0a28a6b13e6245430946358332167a309c35d0b161ddc2f88669031a063c0a28a6b14b20b74309888310f218d44404613831a063c0a28a6b14b20b744f987770be2184c18149f3831a063c0a2890b10f5184e0c6818f028a296410689f314ae167c6a9861293eb10cc1f84613831a064412882830c2628f24f9ca5914d208341118a2703fa1bf46838d0914aa3dc405e8a0a8eef08340c6818f028a29ac1b1819306ba0d941aa81910cd616ec3bb8a27044e065c8038a5905ba07f438086fd1216341c4ce89f30bae183c3088a650e9a042c4fa8a5f094628f24f9ca6914b23c846848a548eef16ec3bb8193031a002c0594777831a063c0a2822314ae27cc2dd87770b3d27ce3078dfb1fa924560cc8d308eef064c0c687768be30c0c0c6818f028a29ac0c885f1122a174c52c82dd137224e44ff83330aba27e422589eb0b7e1de410686dd02ce039c70449eb847217224f4c07913e524562f8890d031a063c0a28a6b05ba377452c490d90f221ec2cf490b86c60d741b2835506de0dc480a48e993d227ac26d86d48eef003405946d58472112c3bb45f1831a063c0a285f114b21b5453548bb89b63a0a36ac5cd033206340c7814506c60d741b28355204e17e60cc83710b3d17c60c6818f028a29ac2e6836306ba0d941aa85f120460b741b78f2106de))) (q (q (ReplayFast.packedGroup 6 0x1b3639587270e1a1db412686cd0bd116be1d385ae91eb1cac1c148e9834629c437548df841a3c5a46cc66b0c312346377870d1001232627f8e3b08c60ec468d48bb84ca2002458c4ff05b6345a455c6750c31229e27f83de91031bb438588019002068a428c5690989201e3938d1106bd20060e78ef904991fee14982568f731d3c3958461072e0e021e2c3c507551ec65be847d16f51eb629c854107dd1ea634e874f0f091e6627f83e080ab043c02a479188223eea3c1c5111ea63a8c1f847818dce1c14684477b87620c22387c70f04991de61e583ac8eeb13fc68247698e7a0f7a3b2cedd0e491cc616d8ebf1a111c4613e861e8e1f09f430d46d589361b3613e86210c351b2e16d8d088d7f1c2c278872907de1aee1f9868a8d7308342e246a38a3a0102347c2650cdf0b7c2808d168cb703646a880e08c7710ac7dd46038d3a172e3a78fa88aef13c42bb45c988560fb42bdcf8f07e115e601d84a31d1515de1f983ee8aeb1d2c2314573831222ea29bc6810f2114ce0c28f3a8a5f0084810452b9f220fb2294c0411c9d148e2e88ea48a43006480044fb80263922023c4db008d13ce0138497071913662ef847089ab00dc7d54483879e120a20cc5d51a7d0ef62ea8f54869b0cf4398434b867e3fea181c06d1fb10bf61a38fac83af3dc40eb42d98bbe096a16bc45101910b461b68a12855f0d4c1b0829e854b148c2be8520846b086c0e64233853a07320afc5d9052a095a0a6c4d70c4d044629e8668811f08ec11340478566189a020c18d031e0c0c0a68041025204ac08880470ae615dc04789550602196c3d6877d031e064c0c688c313d62542047c18d031e0c0c0af8957029a010409581290ff21fec725835d0b16023a088c18d031e04a409587f90ff60d742c58633130a023e4ce8668808f0c0c02082d7031a063c181808f029a010409481910256246c26d819311861a1411a8783008e268c11981110af217244a84111830604442bd4047831e064c0c688c303060a94023857a854b06340c782ae846b023c181814d008204a40c68191031e04ac48d82b30326230c3428183046a268c15282af8a52149c4aa85b112910a96181818f031a0534020812b0306023c34281290326230c0c8891b09b61b544a8423585fa08cc38f415f811e0c0c0a68041025206340c8818f0256246c26d819311861a140c1863b0aa2057c4aa85290602196c3d780470d49057e0208327029a154431d808f060604a40c68191031e04ac48d82b30326230c342818302be149c4a485b112a2268c11c82fd1ad9057e181814d008204a40958111064e154431d808f031a06440c7891b09b61a140c1866e8223063c0c9818d1186011e2258950808305341818047024e0634020881110262672085c4db1f5d011e0c780410ffe20044ce4041831e0534181810b024e0b641ae858b022214a4293852509e6247c4be866900820c0c0a6810b024e063c0c988c91302112c11c808f05b20acc26d815f02b2045472986ca8083063c4bd88010ffe064c464804b008e01044bc8e9b0b3e0e142ed8ab682bf064c0c788c9017f112c11c80bf0d7e1e042e541118326063c0a683030216049c46489810aa6023c16c84db0d0a060c36a410b930606340c988d90216044422589ba82230c0c0a6818d031e255c0888551128a14ac04782d909b61a140c1835d0b161a943d787651162247a088c35d0b1618cc33489be821705340c6818f128a14ac0c988d9011e0c0c16c84db0d0a060c08586d51375042e181814d031a15dc08585c91375042e0c684fb031e2514295881310220d742c5877b0f521d9448f8e4b0cd1023e181814d011e04a40c8818d024e064c46c89bd102620440c7807700f2268c4da85b10b3e247c30186070c0a17544e08a190216294a047c14d0606064c0c7815f011e0a9416c88c9022208d42258980846b064c0c788c912b2012411a82d1017d04460c9818f1192256402482af031a25140ac89810b961e0436681108613130c1d642d18326063c4648959046a1afc3c085c913010a960a68303031a063c09582a5127e25440c68191031e0c0c0a6812b1236064c46180490b961de43c087b305a21dd44ab863b114d0b4636682af022d023e181814d02be16941688193031a060c0c782d9119225144c089790aa61a1c11c844b0b96136402587810d7e1c4435280bf077a149c292808f05ff006c75542d1829a0c0c0c9818d0306063c0c8812b1186246c4a889470d0e08e422585cb09b2012c3c0877d0d7e1c4405f83bb077a00dc00d869d0e560a943b485271d790a960a68303031a063c2a8854f12ae18244a6415f831a063c493812b12a505361818193031e05344bf88d109aa06340c7814d129e0644492819311a225fc18182d105fe0564049809512e226442dd82a506960bec4b988fd1102136c089818f029a0bfc0c6894f032623440498971012a26442dd897f0606255c1a6815f064a272436242a5831a063c181814d05a20bfc4a7819311a2024c4b88095132216ec4ab8681069a057c0ac897f064a064449281830612106444082a51ad9106626d82b30f310c261a6818f029a06344a7819311a20bfc181815f05a225fc1928191124a201440381830092012c4ad898b0b4a220434282b30e261c3c3d986a1061219c47258956869b0534168835d0b16) (ReplayFast.packedGroup 6 0x383a86bc3a10d3943562d08c1ca1a7137430d421f8532087c0e640f7830a062407b4ac5993a2b1463a50d188661702867c2db1f5e093c65590cd84ba41b2865c74919e243261018dd8a18f1d2c7de50c587463ef2861c01d0d39421668986d3210a41e2860c0171d8d3b7e6ba81ed1dbd42fe2e686290bf52fee5fd90bd9f5e327285dc5cd2093341c3d09049049d2b165628f98a093412432050b98e921d3c36790830d3942de00d869ca16b140466f50b38cbe16ca858c26d0361032e12280ca95672acc3a250af841a36d21e4c4af079142b67d490ab9a2629c2817c01d08fa40bc7c750a987e6429e0ff85b69f2300ac7c850a5841a1702324c6490b71428e6898f1aa143146c020509f83b206b281ec0392079427616e9004a13714f42d94e35802e38d284cc70d209d40ee34c8a70a0731b4c6898699210a00b45a64e9188fa3a42802c03920713ebe01c903a94e31c2c37f8a709d8f00b476386971b321b3c6838fae9d233a448025097887237ec84ac60f0b79424e1fc837c9c7b13f438ec69d1b321cf471e43f587ea1c72848c3f9040628724bcc47d12f13b0616e8ec0a11f13f416e8d24a11b195c2dc48b184ca22c2347c47d0d1d4086017904c9a37408468d5043806a0b748214e3f8d3e38fa68dc47d1a362a62351c3550b160d7417886a2a11713fc65250899ec206c2748c4fd08223a42843c1d1160d421628082e11f7a420e0788132a10310b43a64f0189e23c0283ad0750d2d38167028e9aa0b300e41419058a0ff0974832507d8cae19027d6c03302b23eb434b507b84ba342a83cc01b0d3141de53785c8a0eb1b0c07e507399e207fc4e9507184fa4102826c6970d324132837c5cd18b141b62e69064a0bf10ac82f506b9a7241a60b586a78d4e1ef2833c4111e89419631485fea0c73b4c7d4506184ba396282fc9750e9941762e6905b8c52185a82cc2df1d81415e7a284391759415637f8d28a0a710e47dd505185ba308a7cccecb03b237047cc81aca09f04cc0778250a09b341c37f8e10a09700b401c8b1e9f3b10e41118f9d1f15412632b825d0c011f5e28b87d6a08f130c6fd49fd806a27f2458c47d1161411616d84ff1c4e126c3a684110f36390469249f984ca27e47c750018322162c1ae818f06c6164424c900085130a2448f50439a4e34a2538c2db14e141061648250a07f00d434e503d8506396281dc2db20730a0c76050378e163aea81ac67b0ca140ce1d883f31fb140c610183f912fa1bb437f8ddca05f1bbc38688ba9567073c559502d87f225f2736ce6d152540ae1f98a92a053126c21bc42b0e99109e21b842706d1409e25e84370e9935062788d40a04700cc34c5021876238ea80dc0391f2136be6d782508ecb1d941c14e2983fe38a271fc4ff0e9e1cf471f501586d2404625e84350e99403e28b83eea017052c06e500988fa3e42803c19106ba063c1b1900184f603724fec69913f93fee01c8eaa9fcb25845c945af8b5e1de27ecc0331d353f5624d8dfa92c337ec21c82231f1638c44b0805f07553ebe09980f304a13eb636881329f5738ec01683cb16453e7e19e82269acf05646b34f579eae0e0a2bdc3030af53e4634e8f8f8e9e1cac4bc4f6f8d163d5e2bb84629eab00cc34e4f3d878e12b41d64f3b895a0f222bdcf9f085a15ea78bcf7902f93be620a89d91fc93bce19c817c9dbb128c3da4ed18f0a0e741f0470985b6274c3848d089d9f0b740fe4ebd8d42011a752c47d0af1352627f8d49153311f454c4ea38cea1ae2745c47d1c493a160f18e309d0700641018cf29ca715bc0be4e4f84063882725c29d1c41392623e835e9c4b0e8c1cd8fa285af091416b4e1980c2360c0334e058aee36626eece190a4126ae13289aa9baf1ad404f4daf82661b4c3854da184fa3e2a57cc03100762be24a8c01d006225426b6c699110135762d08c4e9aa7168462b4d518a2e0fc24ddc031137534fe05d80649a5f1bfc3858a719c0a07f250cce1919fd27fe37f81fa93fb1bfc73149fb841a08ca4fcc2db1e7927ce61c82db196527c601b869893db0a0c12849eb894627a601d8d9893cf0b7c6b246c78ebe1b1a4efc74f13b300dc34e49d385b607ea4e8c47d1d55273e0f189ac93970b6c4e4c1e303963bcc0e449c39d0a1a2a4e0c25d034526fe2518da0937b00c41d98ed0937700ec57949b580c601844d9c3b1039e36ba4d7c4a31b3126b614e81ca93571bb40d249a388fa36b24cfc70d0f49265e01d84a30f5126561d9847d100f201c1c0457589fe15d24c9c4ff1a5926461d2869d0e59263e1708ef6931708fc17b4985868605f24c1c3f107da13c41f98f6e88bf1d2c22f457d8afa161c262458385ee160c2c884c493031584786497f8dda25f6394873b1c4a2a4a2d7cfbb03c6072c30685ae92f71ca468989799d9e0e024bbc02f0d3925d61f883ed0abe14ec28e497384f60c5406d42bf857e138c090497186160b624b5c03b0d31071e0f081c692d313fc6a5495b86be005c1d98d1a92b30afc06d4957876636924aac5a116ed254e75f824e92a30ecc74d494f8532251e11081cc928b0f4c032493f866a0bda49cc1e30395249e19a892687930f241d6492f85b6093a495c3f11fda3d5a493c3370399247e0ef81ca92170d0c2e249098aca05ea480cb5305b62d3a47fc343030123f60c8818f01b1)) (q (ReplayFast.packedGroup 6 0x38c18282cb05aa18fc016803907ea314c46c8b1c8c7f18a42ea82470f5215d424d84731af2186c8328679056a0a7a1fac2d50596038c1fa849588e6359a1fac45b0ced0b5618282d51a3613fc1fa87a909361de424a85a385b63b1a24acfaf16450fd601c8faa85ab0c1485e847d15321d1439083f907050b2e1828495208a1254182801b059613fc68d82d50b9a0fd423990650d7e097481e827918b50b563478faf19550b2e27f801d05aa0b2c2e6862907ea11cc83286bf04ba40f42d18b25005a38d438787a88b471de41e5849b0b5a2acc3c243f58c7e15d401c802d20062c9216ac01d1a350b2e00e85a308f211d43478ad515a232ac01c8283200a40f43d4869905aa0b2c12f849b09421bb43798779169a074472181c304560fd43ba468f89fe0b7c8028ec720062c8a2d1c4ff08c615d43a4874f00721b3c38690e119551256182868f0036125427f85a30d96173446f847320ca1afc13c8c7691bf18fc2ba802d21c5168e27f847d153215d43a4874f005a1b3c38690e121c5125600d84ff0b46125423e8a990aea1d243a780390d9e1c348708c9e8d1f0c1427f801d0d1e22c436585cd13ce11cc832825d0d7e0b6c763824f16861c1c0f188df0391279e27f8463133f0b6c85c8e268e1f126c385870e8d97339416f8ec71682078c0e5827d1b86094438586d321061a62347c01d0d1e12542d1c5cd09fe168c239906504ba40f464f86bf85be267a2d1c63f0b451a3e00e847d0d1e168e2ba8039193d1256672905919390c1618285a313ce0db479686cb06da125400b8a131dbe11cc23e8ebb217e198435f8e0b15023c0675c901494270db45098c549dbf0b6c1b6828304a21c2c689846109361de45098b109d7731ec509c1951abd125636585d514262fec24a8f8f08e641947d7827918a9284e23e8f8f0e1a0b6c7d7869d049e3154825825d0f611b2e1b685d514261b2a4fcc47d13f134fe00f8d3e8d9700742ea86cb1f1e11cc23e8bfb1acf197c85f46cb803a1c3424a86cb17f512567aa870d1e7a0b6c7d7869d049e2a6c5c3904b04ba3eec8328495084d2fee7d78ca293cf0c142d189e718e22fec64c81d7167a005c01682db0d2633c40fe820d1d9535560048f9897f70a0c16d8faf0022005c76f8b3c93cf0c142d180e308b6279c66e865f0cee11cc85f49e7803a3ebc64c82db08fa099468487310e161c1401687290ed62cf41c085e903c6436a36ac47d04ca17a423086d504991e9e3a7872b1ead1afe256869b8c560ef22d1c5a30cea3ca22d1c36f0baa048c071824708b6168c314879d0016065c33a83bd0c320abc34d84dd1ffe131421783f08d37175431486750c3209f41de849b048e419485f825d062e0ad41268d550a523c0438546778c52175432f90bf1fa6097434d827d0c32186c33b84dd09891a6e00e824d1a161c2c0ff87290d7616e22d1c67506de17540718d5f032a002c0cb87a708fa038c3d3869b0b46314a34dc2650d7e0b2432a865109e2195c34d47a798ea00745fd46bf84ca345c35f8d088cdf1d3c3958f6e860b0c143378cdf06da1e9c67489e71f5e32944f6c1971339279e00e801718fa2d2446cc2790f6307b40d747a788fa1e9c38587b1194a0b6c1288d0904fa3bd463e47b185063aea3d3cd1308c2126c3bc8e35169119be091845b06de19bc4ce81950016065c82f8c77193e00747d7466f8cde10ac7dd87a711b211f43d848d988b6048c84083af0e9e0b6c46c43af8856118c23084f109360ebc1f848d98e1a09441418b8d164a005c7aa47b199562d3400b8fae8cdf0b6c672847d0b46327c563866f18ee438c00b802d1d563b1c1f984f107de00147cc466f99ca11f400e82651a121c14373876b034617a40e786210b51168e16d90f0860b0b7c28083050b461ec431fc6290b9a0b7c2808fa90cde1d243a7825d0f3e1c347e982510cae09f446c863e8f6311cc4cf45a385be14042d187b1215a11f487547b185be1ec423e8ca30506370c128849b0e161de471a8b468f630b7c2808fa91ace1d3c38682510506328c5c384391bf63eec1d5849b163e0ec400b8f228b470b7c66e90ed08fa3ea4337874f04ba1c3412881af0506076464c430585be140409180e308b60dbc182899d0016417c1b7899d048e0bd443c8629133e173424885391ffe14742b18616860b0c1421585a30f4f0b4484a874c8b4710ac22d81232102168c2e08f41011e089c7b0823d0355168e7dd845b0246420416f85010b461ec40ac89e70266126c36790e50e0e27b22d1c2df1f52359c3a7870d04a20a0c5b8868f17150c1616f850121de0c140eb81d90b4611f48608b408b4719bc12e81ae860b06cc16f850121e6421438587a30b46093c32087a7060943ce16f8fa91ace1d3c386825104fa3e2c5bb868f175143c600d9004a1df038c877847d00362fea877c2df0a023ea43a4874f0d9e1c3482790b6a10301b42168975210143b6638868f19b91ec623e845b0f6200748744d6785be14046b350cf8d2e341c86750eb80363b1c2d78b46933f173483290bf04ba195c127899f0c8143a616f85011d8e2ba2873c1971b9b0dbc6e650e588fa32743bc90c11645438e63b81d7168538460128e108af701b42bd50e185be413a7e9c5cd1fa5437e32f85b8a1bb09746794fa3803a3e8a86dc3b10c4216b286cccf11a0e) (ReplayFast.packedGroup 6 0x136472680d7028a051c0358f7a9dbf0cbc0b4493f856a24fa143c65f1fd619442b185390a35099e143826704ad0a5e11082969b6f007c08c8db69d8f004c4fe42cb86da06543bc82cb0c0a167a75dc48d20d935ce06c8d7301bd09662e982589d4b14e42b183689d2f2dac5d685031769334e74b8ea509fe14046694ea599ae140c6684e97987230d427e8c329ad335a460a8c1109fa303a6b4cd690a06140463c4e539ca632a460f85031941394e729850109fa3072729d08b184539362ef846e99eb1eb467a4e1d8a760f8c28f4e058a76147a701c4bb052a0432360c5d90526187a07ec6c101f9378e16c825b0bba0a926eac0b11ca602d26a8c5df04ad35062a581549a2b3b9c12c4d018b6e16cc18d85430cd133d626e892a97f714e426e855f06d11d2e3a5838c963b113c2d34ad5800e037a530ce4d0bfd260e1fc83de8c7b13f431e47a785ea0bbc19c81428ebb15a432a474b871e3e0423746cb88fa3e8a337c2bd058216b22bdc38d071613747c444a18786169a24fc1410aca051a23ac197001d0ebe2808fac84c31adc701411783da3efa075c01b01d503d623e87a681d7168414180f900720f6407a80eb08fa1a7434b90051d561d3c39586c305ba0fcc2318461070203dc27885270942127c22383ef0a0e01bc3ae8a610e3103ae07a80eb050603e401c903d0d32401412e86f305ba06541b7859f0356045c21983af04c2173c61f43af933a33920d5c21313fa070c0ff81cf035503d601c80f50af610ac075819501f200e41b786cb207a11d412e806f075e06c40ff89fc875f26745b6425f8866260a116c36f1a4103d623e874b075d03ae2d080f501d603e43378b77045a410c2ea8c7681d703ac01c86ca81eb03ac12f80390d9606cc07a419d850600e40ce46cb800a1b2a075c1b30b4203aa29bc5570a6d2b4679e8f008d67006c35945338d0214ca562c36f02c12ace1b78d5e952f0dbc6a147d78bae1fea363c0231ba911e6037900e84c301bc6a840eb81d600b413086c706de03e4365800b00de1a747c7847d08f11b2e215847587e20fb427883f308e91b1e07c8261181a01bc1b78de3045919be07c8c0d00de10cc6a8909d18ed11e64ce8c1288eb366474d849b07620ea2130c0eb04bf0744141802d1c6a401437686f31c8607d40e1419d8d2240f43788213038606744fe4117933a2ea2075c0f901d601bc08b8c1b0c762bfa08bc0f9022e303431d8afc822f40f480283d904be03d416e902900721a5c361869d0e9e0a0c07c8d9901f6118407e847908ea154c28386c7022d03ae075826120ee314a1fac2c902ae0522130c0eb06de003c2cd80f904c208b2191c4f1029108b6606900505920b743eb8c7681d703ac116902904c20fd40198d411b3109868148039200a366416484f100821722116c0f5170a00cc11640f5807208b2075c36f001e15ec33780eb0d3a15ec07a847308fa08b42cd8c5318ea41fc81e422d80061b9c3498cf10d5e080c74185211ffa07e40fd825f04c208b40db8323152e075207ac74f0d96118a075c49b0b36038c123803901d603d46298b1d0406387464e86290c2e186c1578341053e0d6408e820b0fc119be3378039050640f434e80fb04ba1d3c0878461138711cc06f466f8af6166c07c8c531836080c337847308fa327485f906504ba06943748cf103f60b7432f8c9e8cdf19bc4e1869f07e607ec80782dd193d284e1098e0893eb06544ce49e78b9e0b424cfc30d05d924be32f864e91bf0ec481548c9804a2a12458c06d044610cc78b80b88d7f10ac33a85c90b8a0d541b28226859707b41e585ac81f3006c16580f90b9a25ac2bc870b08e6419412e892e81f31afc16589970076128c07c896b0d3a15e445886ff0e5a11f45a382db07660e942088ea303f922c64cb803b094615e46cc847d0a0233a207cc2cb01f224e413e896b206d1afe07c819705960dbc35f81d71abe3a944ce90390dfe1c2c70846bf86de03e40cb82cb1abe22c44ce803b09461afc75290c719011afe752803b094623241d988df133e27647ec86bf1b31267e8748bb691bf00ec251806d1c0923265a690cb1f7922c64e580f88e1f09740ff86cf85b6093c3838cf113a503e600d80f88cef3b1405840f9859619dc07c46cb89e227d233bc6290b9a178401d84a312d615e46cc870b08e61404832825d219e093413e88aa81f30b2c07c8ea50cee00ec25185a116461a741d98d991d361afe39684f107e60e9420883ea81f30b2c4cb80f91d4a2fea07cc57908fa007c251803b1b3213c42bc84730d2e1b0c3478faf17160b6c0ac8d0101f2052c08780da8d1f01b44fa46779d4a265c2d08ca2892b0dbc0cb879c87eb28b42e4430599ea390a16ac36d1ba50b2e071830505960b540cb84950cee005c33c84ff07e919de24a82d5032e0b2c2ea830509fe038c33b83f50cf30db43ce46778c5200b471a87a90aea1c2c24d84730c363a5c83243f5832e175422d859f0cbe002485f83f508e609f433b81cb03c619e224ac2d5032e0b2c2ea84950022007400b8de1139619e650d8f99161d125616a82cb092a18fe0cb85a38baa378224ac2d505960c142d18495032e06cc2ea84ff0b3e0024562899f1531168e27f85a2892b0b5418289cb11622d021fad0bf1fa611cc12e8d1485ab006c165830505aa0fd424a88c887eb)))) (q (q (q (ReplayFast.packedGroup 6 0x358c85e8d0d13be2a8c55581d909e229cc7b4896f0592192c1018a1d1ed70fcc2dc4f699a1a29cc1b1835d0032080c7b483f30b72197c87e4f6989e234340c9818d07be1ccc39e86ad0d3e02240fc820d216a13c41ef873d0d3e07e439986ad032606340c88a2f09f63c4c50a8097134a1b1c6c089a69ac7144c28b90f293bf343431d8373032606342ca858b03220764555840f07f2277c410806b020e28bc25d907714e6080c6c98cef936a2852410c58b0b2a0dcc20781d9031a063c41049df8c76162c2ca8373081e07640c6818f000a20860a090e30c9616e231dc63b1a1a2a9c7ef8f688c7734344ef8aa300362084556908309e206340c88303020e28bc24d84650e9e1a74015863b1429277e6868821155a420c2788193031a063c0c889df154e0c0c3638a2f142a00ac009869d0e9e009c06d810708e633ba4efcd0d1ac629cc4ef80131ed5277e6868d6314e600a46868aad2106063c0c880db203a11cc51789df08c5358e1ae8363031e06440cd802711fa358c06d4f6b942a3dc47b449e18976041a4c4c35d06aa144402082ed21f63daa487c06b1ed5232e0c9818f11962624487807713c143f613d88fca1f70d741aa806f05d93d9e0c7819109163d9a87cc407071534366868821897620821c3c38708dd410600a81d119ed255e23e89569f9f342400a8ebe8d7b063c0c8825d0d7a345a700c6a31566420a687cd990d3213c438590410081343612390f31a1e3f7c68683911f9e06340c88105020e126c13e8e0121db002c0068d5e9a1f06340c88105053a06440c68247020e126c082827d1a1a0d741aa82ed008213c487685a11a1e0b6c52b50f589e23662700c18d031e050470081429f8f384c3514d0d9fc243e4297818d031e064453d8d0d01b60374008801f04ba041450d827d053a23a40e88a949a1b43e487a8591031a16540c884971a1a23f4410801f020a0f5c306829d1f8e16b287cd0f5048e063c0c89001004e036c47e8d0d88e609740c68191020a041c13e849b1a1943de1df838ca1eb3f8456150018b22162c24c818f0322036c0129000a1e71a8c0c6818f06ba0d5485e82ef21e301bc0a046a38b0a1a8a877c3bf061143b60c68191020a041c14e84c31f9d3f4617990cf210525be0028585031a063c2c580410282146a477cd4f11de06548718d5f00120dac1b89064929706340c8896e91df00341b38f20918b064c0c688ef1296231404188d501362392462c193031a063c462809b1185252e0c6818f00f6025403c894091df233403c894a919b064c0c788ef010623321b3c5d921d90766845836703b23e2c82f829321da3f42860c585031a063c2c5800d06e214640a141d9a18216142ca843d06ce422c0ec81cb052643b47e88d3d21c543b62eb85d5217943ae2c2818d031e162c179851921d301ac0a150e589e23dfa870c3db1b3142b62d08a4886cf43042c2859506aa0d9c047843d0b810d9e8708367001a422c03582f32196420a7edc2eb0a2a01027e8c00d1e410d9e0c6819121ca0d9c4b7c29502090d9e0c9818d12de02c47ed8411041a3f440c790e3215a420c0a083670285439686090e121c643948569082a1cb0d8c1aa829f06ba0d947b585830831438e1798f6b217943866a7908aa15b0dc42ed90ac9fa32a6c8608fd092df43042c28595087a0d5404785c0929706340c7896f0126252a86dc6f90de2070a867c36d1a85432e2ed8f2085e716141ae858b06aa0bca860d08b1a9e0db484590c1218f175c79050c186da42f42ea90aca17b16141ae858b06aa0bbc28c8040a173064c0c68439016542d603580b0a10716141ae858b06aa420a7b5c18d031e0d741aa8f351ed50bce179851f008142b6790908aa14316142c5851b05d6146278fcf1f03f142760f985aaa12b001c004859ea073069437686e90e7633c481c83e0a1170d941ae820aa10b078c030508385da4282840c03500662902795c01d0326064474d800307621b9c7958068860b00bc18243e584ba23f20d4c373031a063c1ae85950b160d941aa820b081e06540d483e307ca420c020452f804a09e447e41a9a1020d941ae820b035214bc2c5859506e6103c1b785911e4216ac2d483d70c0a1d32840c58b0b2a0dcc207836f06ca0d74105819506aa003c3af83e721020102841c14321030bcc54bca9705d914be1b2835d0a5e082a83fc1930322018a7ebcfd71d3541de1b990658b22063c2c5819111fa036c13c8498a0bf064c0c69059844602c281cc1fb206f13c41648040936b064c0c889b48d1b344c39d868c891f123c2498368850b0a14313502b8bb2095a814c33b05e53b6e2e98eda92e300944b8501587f21d924b8c1af1eee06c23ebc29312e21f5a807c29304693ff6273846c9fb30c441794faf89c613a423647fb8bb21fea7d5c1d9035d3e2612280cc9f030b8416e8c089ef713742a183689edf0cfc084817a9eaf04240be42e385c63d426d4cda9187642d466d4da98fc6338c2818c3c8fc713fc27e8c408ebf0dbc6d445078e361d7c28343bb87260eea20ec39308391f863f587e30fc2003a3f6c01f08e91f9e0cc8197053d1f863f081f50fc91f8e3f181f50fcd1fae3f587ed001d3cf618c820a9e530904105498b867a262a791c2430415204e4088813001d3c5e1ba8cd29a2b174c1368d149e0300d434c40d784a6) (ReplayFast.packedGroup 6 0x103c385847307f2240c394807307051af60048d0d04ba0fa451285eb149a1e3451f8d4f148600941488a8d121e13c416486bd149d1e360c9818d0032080c0d286ed0dd21cec67881fb03f20b2410680410f1a02da2f5c00907d2407451243e98bd625741f484111a1a097400488e1148a26a451f8d4f148625b434c8eab0e160fcc1fc824f120a293403782db147925b6004802b12d926a6004819303223a0c0158a09003e018403181cf07623692470c5eb12ba343412e800919de3d9c527869d0d321d3c385846309e20104164824f1486353c47045eb8012064c0c8801b002600642f5495d88e63ce2482c00907f20fb452648e19d0628fa1f4ca49033600240c9819107d2006c00985eb92ba29121f4c0091492353c52188e103260d741aa85eb147a26a4526836f05da0b6c020890507d234824d4c009149217ac51e819b1e7211cc6b189a91489358e239800919de122c2ba8a4e93530fe41c18eab13521caa2f5ca491a9e17ac324c18d031e01bc6b181428bd700245248d4f1e723434239825d03b21924399873d0e421dac2f586571ed60e0c5228cef0d3919260048a4d03b206541ae835507ba0f841f983f909e22914020836b05de19242cf4a499a1a09740048a3f0032292472e806f040640e45264a49801228fc00c85e11a1a0d7479c88e104ba16440c9818d0b160d9451e8a49034a1bb437486b119e202140448f69148a12641fc8a4d0416376446a8a53024e14444794f6999de1a6279ccd0d04ba00246c98a3f1eca007c504802b1d05397600c818d031e050416482031fe5364e0c78191004a036a470c009017a282400f8f6511c234342398009017a282400f825d032606443638a4500c2018c00d81cf076236946c9838091c3002405e8a09003e23840ff9019149300241018a3e91c300245248037017a343412e8df51ee623826fac01919e5364e39580091ee6420434e4d438d8e42b250ac18d031e2852686cd0d004a23f2686c9b71a1a350c1f985e10b22063c1ae858b0322037424c908b11fa00147a986690b71350e0048a4507f22932686c0091a1a289480689b7148a006c47e8383003e1cac72e8a089a1b40344db8009148a064c0c688fd000a02cc05884111a1a0fe42198a4c9a1b006c00483830e4a1cdc6868a4906060f745264d0d801216841118a40951b06340c78a8c99df00240c98191005600dc50486c714912a360358140942b144c508c06f028527963a780310d39275e0cc8d90936f009c47e49a9801239744b6cf73210125765048f730d8e252e8568a4091f3175430d48f7801229745188fad1489238e004803d00722922470c5a11481232e2c2858b06de0dc428d48b99f8a014a31dc4731ec5164e6a78a82801318ec020835d06aa0024148894b05d90a460c6818f21d10026004863b00820b2468689d7117228bc5038a2b0522004c1018a2d0b2607ea45cc36500120d8c4eb89e503e60d5411389a911f226dc0ec863b00820b240c98191119629bc50685a1042602f453d88e31172013c1df88f69197064c0c6818f040607ec37f86b11196284410988e51342257403c8f129197080c2c28193031a16540c880bd12da13ec46a88b711c2026c1f988cd009e10f41df88ca93cb275c4d488f906d626dc00481d90c7601041648d0d03260d741aa819705220bbc5398a15040600ac05e81fb11e61be437f86b50d6213ec1f983db0142083432249d791f623e24d4c8f9001226dc0ec8d0d03260d941aa8aab146a2a0414882271536084c4b68a1f11f7008c1e8907e91f300244db81d90c76010416481930b2a162c1b28355081e23ec14882271352275c4628411151a23e454d8a1f13ca2a0247cc3f911f12a360c98a91142e29d44f2c21312d923e60c989db14de283410980bd11f1276e1018d4c93af0d941b181f30b16165420781d9140e28ac5168a351462080c0e883f913ad26a61b2835511f60a44113858b0b2a26dc207800903b218ec02082c9032606340c789e5145628d4518820321220fe44da88ed13b626a46a6800502863ce24f2c191031a26dc08388fb06ca0d5414882270b16165420781d90b0a231421e83a7003e41fa47dc58b0b2a26dc207800903b218ec0208d0d032606340c7835d06aa0bb45558aa314e628bc0a18d9307f2080c0028cee801326dc0ec863b008206340c7835d06aa002414882ed0286001484f4009832606440048021203d00260c6818f0c7623ec0a1800891f706544db81d90c7601040c68191000a003447d810504a606c2004c9e506ba18ec020835505da26dc179819503b206c40048d4293cb0d7431d804106aa0bb40c681911f9923ee4db863b008234342c2819306ba16541b2835505da2aac5468fe1142a364421e8aa7145e089c20a8213017a23ea4dbc94b0c7601040c6818f06ba0d5417690fb0285241e0c9818d13ca26dc049890693c3004c34c49c580263c024b6c0bd04062392489c0130d3918ee4a5863a91e3233c4788083122523160c9818d031e23146fa89c513b601dc4b649c58126025c4e249df89e20f7c1f08411118925be00e81a28c7706340c889e11a1a18ec6b189df15460dac55581d909e242f44b78195005236445178fdf07be1cf47b4907720fe28540098e5ca0ef063c0c8838501b53da61b58f689fbf0dac1f98f698b72191c790496f8c76)) (q (ReplayFast.packedGroup 6 0x240e6a78203145523b6470807c91cb2b0c50a8a5e91c73c842dc85d30cd123861b78914919301cc0198fc4918f01ac14880b3016213c4208820d1a4920ce0ff8ef68f1b007c06d47699a9e2a02387cd4f14e91c2603e82c90a6e17e62ef85f88cef29741708aba8cb301cc01c803b152904be0198159025d14de0208585031a063c2c5851d21e21462297c69d01e90fa6072869880ff064c0c7807f00ea231a1f2c18d031e0502168c4111a590986130869280fb19dc87982d106ba0d541778363031a063c03e81410c92243c00281d911fa09ec29b801b00260a0680c8a1680fb19dc2c5835d05a219a403e8ab914ba09b453a802511fa1c3c2dc426d84061c2203ec2f300e643cc1ae835505de0104278801b00fa29a456982db1f5a14bc8028a3904062a7c46490e680fb0bcc879835d06aa0bbc00d807306e20104278836306ba0d941aa826d200a0a047d6807d14762a84036830321ce1fb45638025144600ec7e78a8885030d8c1ae8a570502282c7b8801f21f90a06039802d1c6a3f3c3858a55049e00941f2407d803601cc020900509e206441f4852f00fa3eb434186590402190c14086d320f204c409980e5010624ca140c07303061bfc38581fd1aee0cc41408dec8cef0d741aa82ef008213c40398193031a2a8c557876905e62964170801b1f5a28bc0368303154e00ec83c86ff0ced1da602084f1031a063c0c881410c92001455580db00360fe4239876485a30b4487946cf92d627fa168c35d06aa0bbc02084f100e60b44324890f03b21b3c29b8aa315561da4517453783b201cc02084f10a6e2aec5668a3b0ed30fe47aa87688a6f064c0c782dd0a6e28c451a83f91bee277229bc2dd00e6010427885850306165401986990dfe1c2c3d181fb03fa35dc1278643040208141068537118a241c25c843c8d9f006c00c891914e917ae7208d768a5f01cc02084f1032237646ba86ff0dfa1b4c6838133209e039c0798699126624dc1bd846712690b46179835d06aa0bbc02084f100e60b445518aaf14b2006c1708fad145e0c0c553803b0d321bfc6ec852f040629ca168c0730ba20104278826d0bd62974535801b200a295c36786570c821e8c168896b14bd1b3e2e8837106ba0d942dc86399e42082a2f5c26d008213c403985eb157618e403e908d0c8101f63d187a50da61a7c386813103f6413c03e86988c730d741b2852f041517ae1ae83650bd63fa410545eb84da010427880730326063c2dc865707d217ac1018df88bd73fa454343e98c821e8c3d286d3213241e2136c2db05ba29aa039c00900e6294441986cf07d20fcc0ec90df0bd6080c51f8deb1afe09b424490bc8bd700240398a5107d20fcc41986cf03b2293486f8a530b0a162c2f58005071e1224527851909fa18e22f5c6cf001201cc52883e907e620cc0ec90df0f1a28942f5836b130e438a419c0090d9e29341f483f914891e36367800900e629441b583e907e6076486f90eb09120e3c2e880070b3d1b3e3c686cf0332245a367c6cf1ece0024521807314a21b3c1f48193031e0d741aa8649147a3f1c17682db0f9601e43ff478d801201cc3c68a508d9f00240398a510d9e1e362e985d10b9e43ca367c6cf0016245a367c00907d229141f989050d9e10cc51246cf80120dbc0398a51133a17ae046800906ba0d941aa8195032e28fc1058a41044e080c109883287d300241f48a4d06de01cc52885eb144a238452286cf1c3e28243c68f2b13da4202367c00904061b3a470c78d040600244708a410bd6289400481930322387c6a18a0891c300240398a5107d229341b789ec8f1b0024367c07314a20fa4526836f13ea28fa35ec20303f117ae00483e9149a064c0c6806d20b200241f48a4d0606252a1f4c3e900120f640ec807314a2064c0c6818f0d7a1e3436781990bd626944b188e1016e08340fc86ff0e760f7c278812700820bac51e48e18d7a0f640ec8193001201cc52883e90f1a1b3c0cc85eb11da063c4b1807111c22904208843907ba238c68145eb8b2a162c2f548e18f1a1b3c0cc86bd07d20f640ec800900e629440c685950b162384709840f134923863c686cf03321af41f483d903b200240398a51032606340c785950b16088c70980b1016e103c035841112c628f40928d4c8f1b1af41f483d903b200240398a51032606342ca858b144a1e340cb8e13081e3cc23c6c009144a0f640ec8193031a0d941aa8a41044e084c4728f1313411b3e35e80091486064c0c686cf008213c41ef8a1d0e7a0b6c34f8a3d03f201ac80946cf832606341ae835505920bb46a6806b1f911af600483e907b207640398a510b2a162c1018a3f032a197c2dc85eb9c26103a1f4c3d903b200240398a51031a063c1ae835505e617ac02082ef0286001435e85eb008200241648a5300e6294450e84fd07d117ae1ec82f3001207640c9818d031e064427883df0e661cf4356869f0bd605045468005144a1b3c00c820303f213ec0448a091e26025c4da89a5134e29143638d808d9f00240398a510a5e28fa2f5c00900e629442c2858b0a32174417990c1059217ac0fd46bd840642c451f45eb8012080c7908a3e87d3379c5274073801217ac52683e9144a343412e8193031e0d742ca858b06aa06443c68a3f1a9e009452186bd147a0bb484182db0d9e3d9c12780db148a) (ReplayFast.packedGroup 6 0x2ac205bc45b0b22063c2c5819111fa036c12e84730932345c1378aa280ff0f8c03980331b32126c251874d156101f603e80b708f203941ae836506aa01fc27880411196082a03fc07307d201f405b847914ba0574518815900120d8c0c6835504022a8c1668019002629d450b8f7115220a7c141807f13610b361f4815d00fa02dc23c8a5d05b623da100c07307d20574518803300fa02dc23c80e503fe238c47b82c91a9e3d4486e8a7482bb1c2405b40e587d201f405b847914ba01cc39881590e1228c205bc073032606440ec8731016e0394097891d00f2056e04188b6816f1ddc410870f09e20fa40c9818f11b628c40ec88e300e62974398815b02ba2ad4502818d06ce1a7434c82c9059a049439e86ff1bc624741ef83e101d20fdc1fd8411016e08340fc820100f615cc467860d11a51c3e3bb83e911b628c40ec88e30e622ad44108a5d00e601041648903024e247407286990dfe07ec101870e923b064c0c78191025e247403d88b29207010416480730326063c0c8836701ca04bc49280791181236e1f4882114ba01cc0ac81d90e61208603e87770bba0fa455a8073031a063c6cb82eb001a01ac0ec80411462238c0198f550d321cf437f89df041a240c0fc477783b21dda096c07300661a5c368812c8eef1ddc1f48aa3156a064c0c6818f06ba0d5441088db14ba0bb416d895f19f5236e1f48ab50eee208403e88db21be2ae246dc3e9154601f40c7819101b2178412e88db0a2a01041648eb490430fa403e820314ea437c41088db12370dc48654821840629d4551835d06aa297417682db1daa0104369873b09e20f7c04181308eef0fa43bb801f142d1dde1f481d9004a29d40398aa3005a0fa403e90df157218d61328e8287d3006c039835d06ca0fa4410863502b21cc41058777004a41923bbc195158a01f231ac07d07d20dbc3bb85db0c6a26223bbc07d07d211e4039882100660d8c0c7835d06ca0d540c88a650eee0014496892109e2010448d90fa925b01cc24d84a3086e297a3bbc07300660d541ae836306ca29941f683ef09e22484251877692430d541ae836306ca3664532482180fa0fa423c807306c60d741b283551042289c03683031e963d4c52f84f113d62992410c07d07d211e4039818f03222084002800b00da2b1451b80f9145e246e06d89078b220d742c58191093209bc6b9482180fa0fa47a988210e1228da410c3e907da10ac1f480731042128c3848a328c9b175436082930c9920861f483ef09e201cc0c9818d13d228cc2328d990e9200b432c8cf10162286c7b8820d0d7a29ea3b9c77307510fa61f4807306ba0d540ec8731120e04bc072869d0d261cf4678882114c60f7c278804105920bb40fd8d4f2049208603981d90e62241c09780e500fa20847568f04904301cc0ec8731120e04bc072807d031a063c0c888db1d5611cc06e80db04de00144108142920f07641f4807d031a063c0c883f914c6241c86f88db1e6a3f6c28a80051556010406c82c904ba254a46dc591031a063c2c581910932400406d80051b2d1cc63988934825f063c0c88921032606444968077117904b60ac812d206e04ba461c1ff21bd1cc60c9818d031e1cc44a4807711b51cc60c9818d031e020c03d88c287d301f40ec90df07d242dc39e87311b26252c540891b150a401c23e8a831c9a2a042788982929706440c780dd12830974741473187d242dc395807d0b22162c239849906e2176c4a0868b07f22b2c10187311c6e2aaa4a0ceab07f224a67908a8092370fe475548cb9a9e0bb21f4c12300fa16142c5891b03b2241c1f482c90082146c164818d031e0fe467d85db024601044658073005a00ec101894112523c8450649418bb601cc01c8f2114dd24a67b8896114f5241e0c981d900e600b401c8191143e2a6c7b88a81040624d4072890687d301f40ec80730072048c494865907f20fa41b6820314de06548658fd09253246c82f81d9000a427c0ec8073005a24a450683f904060fa2494c00503260644842491b80e600cc0168039032606445168a07146a3dc4515891b000a018403181cf07620fe4549872b11fa1bbc4e0491b80e600cc01c8a2d005a281c01d8a3306da1fb2476c02d0066281a463c25d1be922d62818fac8e1301b47cd463b925222d403c891a80fb18ec3848193031a23b41798ab500fa231c5184907922e22da1b3c193031a1a74695873d041a0f8420880b680fb23b41b388ed05e6430403e863b11c61c244834935832606340c789a5128201e446a490780e600cc77b890384063c8453a48e380321c3a31dc70900fa064c0c688ed05e6430448388e3146a43ac03589d7016602c410681fd0dfe1bdc39486e70c76240c50f463b8bbe006c03981930322008454082030a42073c71b806900760ec455f8381074e18ea481cd4f1502080c72182231535238e17981d900360fe41f4890307ba244439e88e30d3e3b12481c193031a10444818291016e13c41068d2313050fa6039818d032207ec49689a507d21bfa488c193031e24444f180771319238e17990c103b2064c0c6841113b642d41ae858b11c628aa483c8ed03b2006c38480730066241c1068213118a104449a893787f2395a49aca9b0392073c4998ecb150124ce1018eb70a41245e0c78191123a01e449649078036241603980331a55))) (q (q (ReplayFast.packedGroup 6 0x2dc038819303220394363829100fd04b618180e5016e048c096830307f62392181c0b7025a01bc50a807103260644363830300fe0edc1fb845f017a192405b807100e6064c0c6818f06ba0d940c88d970a6e0fec2c9802701b2353c10182530416239c07388d488bf02dc50a8303032201c40c986c700fe0edc05e8193032202dc4608517016e285429b82c9031e06440c988b300e20c0c363807f00fa20cc45b8083080e22f21ebc03300fe1b1c519412d825a02dc03e8193031a063c1eb806b1e6a117c34e873d016610446cc83e11591117e05b806b00e201cc0c9818d032200b4059841108be1b1c82f865888bf28847bf8a1e87af01c4039818f03220f9c22f8a33158600cc01380db08e60f5a22fc07103260644363807f00e2063c0c8802701b2036c12e847307ae117c741859288bf01c40c8818f004e036c24b80d906c60d74477827a87f701f46cc43f780fa3664510412d825a0f9e7b38070852301ac85c412d832201c40c980090b0a164409684c50d8e162c28c80b7031a063c85e814305220764002807f1eca11cc1db83d71442164c05e820311e50f5e03e845e876f01f46cc8a36825b16142c5851900820d741aa82ef032224f4039818d139a039c4f7804104a604b2072c07111f603921d4c41507b90d9e12e8d7e860f066486742f38332177c73842f180e20a061b58d5e816f01c41b58915016d06a620385b282c713f41ef412d936e01c205bc0711ece02dc004836306aa04b414f86a300e20dac004836306ba0d941aa8d5f0832002c2c183030d7d02de841812d00e2058c0d4838f07e602dc1ae835505da0104278807d0cb21a7439e82810b420f7c54d428187be2afa0d4c35d06aa0bb402082f300120d8c096829f1e6610620b1c2f300e20dac0038d5e825b01c41b581970259053e2eb859e81cb01cc01d802d143502de03884b91ce901f6038807d0032004c47d8a0c80fb353c0388f67032a380400881950ebe23ba038c07101ca02dc0cc864880e306340c780b701ca01bc0a78d9706de01f403881a906ba162c4c386690b69053e05b864901cb02dc1b7807d06ba0d541408307029e167c07285db0bbe0bc402083e308d20ea2072c14f016e0dbc072879d02c5053e1838281016e01f41ae835503320bb41d583e300810396072819b016e0dbc2c8858b0932245480340e586ce053c05b807d01ca01cc140830300e20fcc5158a85150600cc4e8414f829e02dc1b7807100e60edc54180f914e60ee60cc8986876f06543d58162860f02dc03e80e505020c0c03883f307620f2c03f8e9a82c7261c351414f832606440a78a0b07ce01c405b807d003601cc14083032066289a0a7c07100e602dc1408303144e00cc03e801b0d261adc3578a0307e6060c70f80bd010e0c1c74d8eab07620edc1dc8531029e1b5c38d81631c46027a140c36707ae29ec1fd83f70ae60a040c98191000e018a2b9c36306ca35f414043f78ae60f5c1fb86ed0a4115ce1fd83d7032606440e780691436074454a819705010fee038807d00360fcc1d88e9b0502065c32c43f780e201f41f98073032606443948e3515263db450d43e7803e018a1ebc3e707ad0fa6010901887cf01f40728073007601c41f9819303220a040038fd687af16542c883d706c60d941408d7d0b550a0605b836f050104b6096859e86cf02dc1b781950503167c48a812d8bae3802072c01b00e101fe476807280e301f42ca858b081e039403f807109e201041ae835511c6192417640e580fa01cc2ca858b007600cc5588a310606103a03fc07109e206340c7807f142202de03e85950b16103a03fc07d0b2a162c20780b7082201c4278804106ba0d5417683f1000a353c53a820300fd02de2c5859500fa103c03884f1031a063c07280b7156e28440ca807109e201041ae835514ba140454b8aba816f03942c5859500fa103c3498cf10d6e01cc50a8a5d050228c40968159013e01dc6a780b68503162c2ca807d081e01c4278868e81cb162c2ca807d081e01c427882810d1e0392140c07109e205760c6818f142103965188a750d261adc00186e700e60d740c88a5d025a056404f8077017a285c00f81a504ba35ca03fc35d0322231c6b9407180fe2adc03e807300120d8c0c9818d031e16542c58355081e285452e80e500220064471801314ea2a8c50b81951b9a3dc45188a91053e0564141894300e2235a072c0e500fe2adc2c5859500fa103c50a851100820b2434788f681cb162c2ca807d081e01fc55b8a150cee407447b40b7942a29744c48dd9157501fe03e80730b2a162c207807f06062ac401d84a31b3202dc52e858b0b2a01f4207807f06062ac4039801911c6004c0ae8a751546285c7b88fdd152102de0728011016d0396039858b0b2a01f420780e500fd02de2c5859500fa103c03f806d031a063c05b814080ff01f403f8a3107e607fc70f8a1708b60d741b2801f20ca082a0aec8e305b62a8a03fc58b0b2a01f4207815d00fe0f9c02080b7859202da03fc15d0b16165403e840f00fe0c0c558828113d601ca03fc15d00fe0a0600c8013050229d203fca3102ba116c03f8a5d11ee0b6c55189071ec901fe2c5859500fa103c03f82cd831a063c0a1415d80fa0fcc0ae8a31003e009450b8a750403080c70f415d8022162c2ca807d081e01cc072c30313d6) (ReplayFast.packedGroup 6 0x109405b46bf878602da259c59b09661d342b084708d6f080c00c8ee4824f001c0058879024e204a351c4530b4d1a561208d7c82ff3dbc0bf467786220bba330c347097605f232cc199032a3e040cc819518ce0b6c60a46498a061526170887886270c4c2a4854b0b6504c637f86d302610c360ca830d0415189e00380d886270c4c00386270a86038231dc3cb0611189e189800701c215042d94623820a046406645938016066418587a68627164c18985b48c3b16846d445c983320f9a2d2cc45189213f462645938b26001c0cc8195062e152c2d2895904f5169629e800b0a8e0fbc2cd859308de152c18985e10bea19842d2861d0b92050c19c81468b9306640ca82f50b9118762cd85930a7a11bc2a3866106260c5c2a585e10bea06640ca85a500160fbc17781470b9335a42e482030ff91726101883b108220d426987630db21a8431145a5907e222c04188048b2b01dc03c8836862716541898199032a356c1b0820a8b2b0c4c0ca820b048227522c9c5410a8616ca08ac03f0229164619c8eec8b170ac43134585804e122c1db40d78a2a368c06b8dc88b07080c6ee457b82da041a2b9ce030976014c09f84d88a6f13f4848453184060692295c143061e0bba27cc5650ad61362247c29d09861d341d681cd039616942dd861c83bf046408341db83b6077c03f4469889a117e1e6838a874f159c1c5844d074d109e236898108e10fee34a81fa82c30dc40b043f7804a07621f3cc4b05ba30aa1ccc00107310f9620a8f86876f0edc23643d7889e34f2004c0091a290ede004874a875300244c543a7801215ea1c2c009091d0da60048f7a86cb002467a4363801224aa1aec0091d490d5e0048bfa86ab002449f4303801225c217bc00915a10bce0048d5485e300247cc42cd8012109a151c0090f050a4600485c884a700247d9422b80123e92102c0091f6907660048ee6832700247bb4191801214aa0c7c00906ad06360048e5082bb00246f8415b8012361a097c0091b0903960048d8a816f00241b4407f80120bda03ec47d0ec901ce23e8d4a80e3005c4ca4053852a3f0a020c06b02e639ca004c0b700fa01cc0c781910012001403582f301b611cc34e874f00fe0d7c03f804100fa02dc004806b05e601c47b3869d0e7a014c1f983a9146d01fe09780e5008202dc004806b05e601f40388f670d321c2c0c8818f000a036412e818d00fe13c40a282c9158613f4563824f05d62a9a097c04100fa02dc004806b05e61a7439e8053025b0fcc6f440e580e2014c0048191031e001409780da808301f405b800900d60bcc03780711ece1a743a78191031e001406d8053070a11cc03985850b2a2b241af8461157e126c3b9400982b601cc0ec805302ba01f401d869d0e7a0fcc05b818d031e010416480e51b2e00240968aaa801300242c283910b22116c2628073094600ec03e86990dfe064c0c6818f0322343c79b8fb900ee07ea020c15b00e60764251807d007643d402041d9816e076416483e483b3014c1f9815b02ba01f4039803b0d3a1cf405b818d031e039479a8ac907ba34ac2088ea281cb014c0ae807d00e6056c01d869d0e7a0fcc07284f107be438c05b83e501ca42842ef807100e600ec03e86990dfe0dac0fd82031251060e1b589ec82bb01c4203805282b701fc27880e4825b04b41ef412f870a0eaa096c4f10285014e096805302b60f9c51982f300fa01cc00485910b0a28dc26284a30d3a1cf4097815d09e20eda097c18f03b228d40c1812f07be01ec03c896682b7014c09682f3016e01c400485910b0a064c0c6818f06ba0d940ad806f142a11e40ae84c509e201fc10281ff041623ac208822b04a60a444e3894d00f22372148c073094603b41484253832606340c781910c7508ae0388f090762064c0c8822b0546094c45f42a380e6128c07982919a9e2b3c78a8aac84a7063c0c8892300f224ea115c07d00e603a44c8420580e201cc398812f017a0b3407486f507ed056e03880090b2216142ca81d9087a1cc41488095025e3d9c262412f80e61cc409780e90326063c4784053825a0bcc05b807d031a063c1c8807f09e20514164820500a634ac1c8807f09e205740ec873100fa0bcc039869d0e7a1a6437f820d0126026c462812f01d2039c687818d031e02dc1c8807f09e2051416481fb0406056c3b48aaa82b70e4403f807106c6064c0c7835d06ca0d5427e83dd01061f0446783a71e120bc45444053840a01c40968f6700a504be0c98191025e056c48e4053872201fc278818d031e02dc0a282c9032201c40c986c705e601f41b1835d144202f44648905041a084c54e81cd0392073c02983b102863c24279800501b2094c13d4205872201fc278815d025a060c1f38a3682bb057405b418385e601f434c870b0dfe28040c6818f016e13c40a282c90246060c51a81d909fa13e43988a3b1a5607ec175822b065e3b7c1028a2f0dba1c4c12782a304a10bce03880730326064401d83d6825b02dc035818d031e04b40a142cd825e01ec48b4291831e2444466807b00f22592096c0b700e204b4179890e825b161438484f100fe0e4405b806b025a417c004859106c60d5487590a1098a0a7c20c412d951a02da072c2cd016d01fe03f807d0d3a04b4072874f00e2063c0c880271ece2b0c74480da81cb01c424d8e7480ff)) (q (ReplayFast.packedGroup 6 0xc9669e8d790c5a166c30f831308860cf43f383250ac21d8c31685ab03be08f46be43258b36187c6bc862d025234f4221833d0fce041c277851b064a038c00581990c66195418882ed0246050c353889a8a370cf43f380e30626166c0cc8633087e02dc2b0865506220bb41d481230d4e22bc22587da864b166c30f8d790c5a110c19e87e701c6061409481990c660c9432a831105da048c35388a3115222bc26485250d0e21aa192c59b08e611b46bc861f0c5a110c19e87e7020e13bc071870f030a34f409483130c66192c2b08541016e108428d81230d4e22344518883115e14b426483250d0e283a44dc0d1113504a66bc859b0ca2193c30f83350c5a1f9c08384ef02520c4c2a08d3c8ea71d4c38c488d902e2234353c70f06661a9a4d4c45100c904a66bc862d0b361944327861f066a1f9c08384ef033226a428a812905d926a66bc859b0ca2187c19a862d0fce041c82d859b0ca2193c27789b1135204a61ad812893630c4c003849907160f341c285610f4d26a631680070332065413d82ed027a0382094c313032e110c69e82270ac2049e21480b6824b049c0948125103d269e3438685115926961a283370ca11fa632985630ca1063e19b818e8efb055c24d80ed01e61fa2336c55d20d219b22e3c77d0b8d19ce29d855f016d17d62fa86729343011c26d81139b9e044a034c3d11cfa1ec40f68068920f0db448a42998d3a1cb439e89070f710a2e14c828b00fd0afe15f846c932b101c87c84e5071d26463b183ac931b1ca4689897881a7175c238406981a601a23abc98d17c60dac5ed837117c2006c3ab836f17be18a48368fd30b4e11cc32f83b117ca3cbc1c0498d86d62f6c1b88be100360db45ee885188fa262a3abc37117c20dac5ed836d17ba21443ab801b131738944c4c69d0f71214642882791791214612e836b17b60074314826f17b20dc42cc836d0b52073c474827d0c3618644b58850930f0fe403e498583da0f442d54981806227824afc3bf12bd25ce32f85b492e3046442c496d8166261405a414f86e2053a431c0151cb5022e356872101160e0c0a58f5890bb30cc6188c25187230d45b28415211d2166002806290af0b94328480d8c3a394a299c18b0d49134642b885d10b2218c40684d1088e14b429945438be6150c24c42c1862e0b023abcee317c119ce19686728beb1d5c25244d38d02134a160c2c10bea09ea4b5c4df12cf13842d349658b02163426241d99de209ac0ec8f4e925f173c49742e39aa20b8c16c49638b0a009c2cd875e85c70c2c493823512c509a613482e284af009c13581d904ad258e7e0807e92c3113c22b80b289831734314861b0962130405b495f875a0e9c1d548ff8ade02bc47f495d8bb616121c3c4890ba20e241c3838c92b30ecc00b8031074a0f8424d84f1070211cc235482182320412286c50d104125361328e58929700a417846c7886a1b1a473ceb311ce0eaa4a4c4551e21250e137815e927f09bc7e5493d8426436c694493b84d635ea49ac4a9016d24b63148498925713fc39d8d131da124a62af851e924b09d403f492385ba3ad2490c1e7035924760f3807e8aff16342bf447583c611d248bc5651e0d244601580bd1bae1a42487c15709360432483c3a508ba0f82482c5d904ce1fec149900f04b620140e64903897211c423688fd8e9a3fd42b085391f4e02da1aac30b06a915062b0844d016d11a601187791cfa376c7dd84dd0a82159c23480b691f718a42e6906d0a8617f2179c19505e6167a465c4e721a511d60e4836b07a2008c37a806508aa11d405288ca91ef0fe473648f3869e0d6c11348f19cea3a041df88e78ace239a12cc5d708de11b428484ab016d04ee2e9860103320dac013825901c20c4409d8d4091df099400c82031a1523b611e81f306a2089a3abc7570f6d23ae316828d0c35239e013838b071a11341c248e5804e04640ef806302ee03041c240a3823211c40ef80a30aca05fa471c6ed12dd23764b980de907f050c41f81468ecb13c43b248db86b60d8413d4135803e046406d80df02a204d413d82b50209235e78780da857f0afc06d48d5818202ca41ac0130d2d16262b0843d0b121462362c3471069059e36286dd02cd234e07f8180888719d42df441d88861072467c2c303e52336195855b02d5232e11f80c8890f121c6d548c98b42308a463c5b31fe216da462c4df016d230619a8192917f0c4403f400980123b6a45ec5ab0b4e08f445bc2c500fd22ce2e8848d08d90f3e1e7838c911718ac05b44d38aae3632156c4d3055921ae22e854f0ecd0b1e16384ef024120fe19c8180907703fc41ac57102f920ce2a0882b88a602da20ec555083920862eb84b508e1191e2cf864702212016185833700fd17966838d110f42093c23185e50c811fbe12e89c28fc311447c446b98c8607f433586b88f57166c30f476389d6113c05b404980921d8c3df47a78cfa16f23c1c00700161f823bbc4bd0e991dce2b485bc8ed3012c4154763809a1fba027c5a1161d0126024804f0f991d2e57d8af70c922bb2398c5690c9d1c6e25980b681db03b443580e7103903b607480ed101d1a9e0b386a70ce11c3e2ac855d11450ab62f182ad0c4914ae005819905ea0cdc29543c7878e02da369c59b0da51b662cd848508d91b5e11e82268da7139426f846c8d8f) (ReplayFast.packedGroup 6 0x3623f4c0030dce1fa23fec1cf1c311fe619b88be8d770af4402460180d602e20e2c2b7038916e630085b908e61aea096c5c1025a16da0edc1db03911fa635b8e170a411f7e7f683ef081202da3eec031007a2c22218c431016d17ae27e868d0dfe1c2c2f58ece8fb710bc05b4751878238ba398c75100721cc23a8c75116a200bc56b4751806a00cc3a847c7807200d45ac47739eb605ec2b7874c8ed30b0c7cb47618ec233142818cbc8ec313fc2808cc08ebb00ac6b6475180562bc2398c033005a2b7236bc27d1cb11a9e1f98968857f0afc07045098a1202da34dc4c31e8a077c08c86718ade05fa13bc27703d624721aec4e506b919b62b38f74838b08f40e281f28cc30a7408644ad804a09ac49d8fbf205612b40d8464f804e122c1c6463989921da2143c2871acd18c62488a608c4f0ccc33645f5806a24f22f6c5570be916c6009891080831604020413b892e04ea2cec5710cc116461b7899c861b0ccc186454389ce150a2bec33f11a5149619f883a87ef09e41fb451b803a0e0226dc5611c3912b615b88c08933175c481445789ca20ca18bc6290b9a17ec18b906c84ef09dc3338fd287af078431885a88197167c2f685b280bf115c02f80ca86c30dac6e841558c3e18642be89650ad6138405b413185b604c40fe40c985b634aa047c18503121f7203cc67506c201e40aa808f01920c4c05b84010b7e065c1eb4401885216f21ebc3370dad081627184dd01b5023e1028313011e02da1b0c079062616ac0978773062601e41eb85aa80cb001c03280c1818219c2047c08f0b7a11342db430d8aba05aa11dc4df08ae02da102c0790b36157c3ae41278506284a064c5670ee5030e059843b024d023e06183130b36065c00580c90b6208ec1028155016e14cc05985c1134a023a102c1550409090e25680b6847701e42cd855f0e61081606485b10626166c1218455061a1fa405b415592d601e2064c19500f2231c06485670b81032603c8313019225ac05b40c98b3616742d9831b047618e2049c8110f96024c42140c39a7a001c18980790ad6030c0aa8451016e138c06480c7048a0812176c1970a35055603c82ed09ba166c27083610bf6001c2718199032a05541ac88dc82ab01e417684dd06c2001c27180db06261a9c0aa436186c2030c0548401068e126418b87c6893301e4176800709c6137406f4361818601e4176856b000e163418984e309ba0d840668205057a037a200c0c30152029c2e242ed8186029c03c856b062618bc05b40c38a4a166c45580790ad60c4c06184e3016e040400582ed1eb610a44b642ed8332065403c80c302021a6c271860905da0b0400382c700ca18b4189859b0ec203842f981ef02ba195428a8fff11ce1262176ce0700f215ac2cd86c51de61942061c0790ad60c4c2cd8199032a189c17683150fb618b42708751058202dc2c88651068e3e54061807e85db189c17686750ec10bb631382ed063a350219cc7df09b620c2176c6270d36001c03180790ad60c4c2cd8197032a1a9c56a84dd016e10042fe862d05da19447ca80c321390bb619c82ec880301e42b5831309ba02dc353859b000e10043278653068e0bb2200c4dd0801136e26d81128803119c799849908020e2a313c7f90c4e1a6c00380630ffa16aa2c8c1990b21200e0cb81950c5a42723fec313000e065c0cc8195057a169c0f988db0bee235a3fcc0070fb61d4406c47e58d2a16aa3edc69b0b4d1d561e980b68ea306640ca82c100f21824703469b80f215ac18983d68a4b01e42b583130a4a0f5e26f83d7016d149603c81030332065c19f829f056e18342d642ed800e0664176830f0616036223fc8a51132149444f854f08ba11fa089c2b30226042a23fc4a508fe1d443aa407b868e13bc3058f5680f301e403d83130d3602da3e7c18b03121efa3e3c7c100fd1f1633188568f87214c43f81f510811f0610e85c08ed3149443540798f8601e42cd8197033215942b887c10c9e0ce418882ed02e20a7c30f404980921f143b487de8f8718b41de47c18b3615942b886548f7b001c06d477d89ca16b203dc6750b2a01e203bc07700f620da3b0c59b027204dc32a4595832e16fc2de84290686113c113823d0b55020e15989a080f701dc04187fc80ef01ec03b859480f71f0403d88028d4f166c09c86a68b2b1f3c041c59501061f1a02dc197032a091402d81f28777132c1dd470f8b3623aa353c1370ca508ee11d82410b82113c2d54671832e114428d85c08c9700fc05f462f88521702061c4290016087406180b48a83065c0058195047a07cc46a82268a6711342d9451b847e089a282c62d000e06640ca84e70c5e2372192c77d01da1f72155c80901d21f9203cc67500f104a62cd8199032a0c546de827a80f3166c003800b0c66187c6bc862d025234f4192881d104a155c340807910361324155864b10260c9c33887bb0c5615841898541016e205c21f84510a5a14cc3e142ab899220942ab859b033218cc32a881f06220cd4176852508ba1f9c091850501c626643b04079864a209440e85571a7a04a46bc862d0b36187c005819900f21954188833505da1f9c0a180d1020d01e6273868103320654160880b0626001c00586330c9615842a08813016e205c19382fb08a219c441187c30f7a08e40c5871f00f20aac3fc80d10fb9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3360d0820d0b821b641e18291019a0f8c85281a0819b0f0c148831300f2157c28e81a100160fb409785a700161384066820d07c617020d0c3c3001609640d083ed076e13841b143b78522096400583c303420fb41db86a30ce50ede1488259062601e42af84ab0a39068603c819905ea068414882590626157c28e846710ea166c00383b70786065c26d812f084221c443780b706ea12a464185a11959096603c829107860c4c2cd825908ae1584210851d0f5b3ff405b44578b7a0a4412c807903320bd40d0884307860c4c2cd800b0ac616ec28e83ed08da139c44d425980f2066417a81a110860a441e183130b36002c3a685630b7614741f6846d08ae169a0d0c1a10b7a096436c45f38be634023a6c59b0c2d1b6603c8291078615842cd83130a3a11b42a48421016e139c2d3425985220f0c189855f04b204bc35fc4210793259c05b42598b7a068614883c3034201e4189859b000e002c0cc85630a3a0f2423383b710d61afc1f682590c121a8a35fc31300f2158c28e846709b616ec097884710960dd442243c985220c4c03c85630a3a0f0c2cd800b033211b447e88c107920fb42dd884d0a920e5c42245498016113c3d643c980f20a44189851d07861b6444d42918786002c1e482910d7d0f261e18365034201e40cc82f5032e0f242a48197033214042d08c888d7f0f0c1b281a100f2066417a8c27118232dc280887886cb166c00583648787068403c819905ea166c1e186bf0e9a248c4b2842712da1924613496d8b3611bc26e83130d8d25961e189230e9a1afc0d0807903320bd425f8879118210940cc81a10e9a12fc1e189230626259435f807905ea21e412188c092cb1afc0cc807905ea0f0c4918879118225941e3c313078d25961e189230e9a1afc0d0807903320bd42cd856708e212fc43c893d886a2302491c0790626158428f474d8d7e01e41898199196a1d34259851f13111afe0cb819912fe0f0c189859b00f21afc21385670a3e25b235fc079054a25b43a643c380f21afc152874d133216841e1474d80f20a940cc82f5185225943b088788787068403c819905ea0c4c25f887911820eac3a683c304851afe0d0807903320bd42cd892308de24f44c486bf10e621e428183db184e21c4259845707551afe2cd847108de137403c83130332230425986bf075526660d0807903320bd40cb8649182d26260cc8613196925fe2d08c86927b248c49e896512db068403c819905ea065c32483c892cb06840cc82e1185124f6491807903320bd443c85a10342065c0cc8c870a06305a491c0790626247628f89038ac616f225fc4fd0a0630aa1f7c5a111810f262d08c16859b168462f41a180f206640ca8c670342007400a8cb31662066403c8197191a11a42d08cba8343066403c81a119660b34003838b033201e44818197191a0654633830507a22cc2166c079033206846598c2f032e32342cd83f311e232ec01e86930e6e1614203819900f233043b083de8343066403c8903032e32340ca8c6703420fcc1828b3107de00d401e8b9919760b3401c8bee859b0c4c1e482cd097d0fbe0ca819900f2319c4818007085906860ca819900f2319c4818197191a001c1828b3103420fbc216c00319e6097404543ef832e01e40cc8c8d062600d401e8039173232ec5f783c9059a3eea0d0c19900f2065c646819518ce240c1828b310626002c1fc8cc107de0fb42b0851d03423c0483c8b99007a10b465d41a1833201e4481819518ce002c37681a1039e16ac1ea80cc9223175c1b2c46f06ca034a481c1950406319a11fc197047d23ae2f28d3491cf43dc46ac3f308e60f7c6a38d8e91a739d474087db893610447c347419e6614e46ac810c89f313e478643eb8986043212cc5d704b2142c23741a987d610843ed411183523fe408885b68863113c0724423884610c2088c31b022103361f683ef0842142202bc24508aa015c066472f8e5e1d02460c8c105b60b8465d48c1984e0b74620446b891611aa3cec0a900c5102610183fa848712f4121440380f21e721b1c409080619cc1b1416180f2058211fc5d10b3d01666c8806b1b7602cc11f8058895f12bc05b47658b6e17047a0822b118d0bf67a484bb08e61d94069415585fa055245fc5d70b090f1e7fa83c707590c1600a8304916f2ef40198b64915f14041708fbd1a661d243358cf1215e1712455c2e1075d22a65b58c2b2086307a284c50b0a11226e2048403016d22364f9886b85c20b74612485385ba049a420c01900262c32415c01d002e2c4a307c1d112dd12fe1d5874d097e20aa215c42b0b7a0dbc14884370016183c2cf46ef9c2a1bda0f8c62d03e216a234fc2030dde1a7c50c483b877e38ba41bce8b1311198e2e786630bf9090612088b6906700840d64831802206b46e0882583fe0974491453b80da1c2434784330a7636ec05c81770a39208e6308c0f18f203e45e847d7992e13f464947ad8f5a139405b478d82321e32360ce8f00fd19363eb84670d82193481440a588fa406a033c1cb039e33da030c00500ce0184052823f1b05145e1b8899c827709bc09d40d5800a0bac6e4851701a90a8e03782a2864301e46af42858bd20c8415382848bcf1a0c34285e690370a641ba87b8872b0e541ee45838dda1bfc2c148179c2e1af2408c3f912fe14822a2c0df0a8a) (ReplayFast.packedGroup 6 0x187a080c095019216ec0bd40c9812602541898101024e0a44064819d048719c4083419d8ace12bc21e4127812a01e4189859b076e109c49a843c819303240808095012601e40cc82f50626049c12182d30ace10f405b84a903390b4e03c819905ea025404981010192049c121859b084e0672121c00700161fac0bd85670ade068643b80e9102505ee189859b087a090c4c88616824f0254491807903320bd4259884310f2084c5ac8b4f0a062d72064c101012a248c049807903320bd4189859b000e002c0728f95019215fc7d3846f052205ec2598813108621e409383630426184a0bdc59b012a248c189810101ca15fc7d3846f0522024c06480cd00f2066417a828302f618540ce886482f702542b683c6820302544918093019a01e42cd8451089e04042df80c902f6182c0258609084e0684148404b800e018c03c819905ea002c259874b0fd621bc02587ca82f72c7404a412b867e0e32080cf950b7d024e0498f950b3602542b7817b020215f430f4093812602541898421085e02dc07dc4ed01cf13bc2d3409381ce025403c819905ea0c4c2cd80070016248c09580fb102621e442181850aa60cbc0498b6916de05a451484fd09ea1b7474b83b7084e0de41f1812f16ce10fc228886f0e321f2c43e83b5017d024e095807903320bd407d8843012a024c109845105220edc1f140fb8b36025403c80e702560fc41f1844f089a0dd4213849b08b60664003838b111a0e34491810f019a0b7432c82d3067e2dbc00e884f1012211c01a85270dca0a0c07d4375833201e4003838b111a0e3406685c905ba196419f8b6f003a211442380350b421a741ba8f8f11810fc604a807903320fc449e433f85ba084c5b7412b81ce025403c819902560de419f43f18b420e360668079032e41421bcc435084a0f8a095c19502560fcc463412b80f2066417a8095124621e4438844d07c60edc21a81258c3a0a42073c095019a01e40cc82f50b36001c16d83f101ce248c1f18879089e1134437838b10e204ac09287ff01a211bc78b887482570fc47ca8f070b7d039e1f880950626166c0738faf084202da073c3f1019a0b6c03c819905ea0c4c2cd8007032e14741e18879016e131c27184e909da13bc43b887510de0e3443f845d01ce04943ff80cf025617fc2f18bb319d6335465383792085039e1f880cd05b601e40cc82f51f2a05ec2be888301c6039a1f8c095085e01e40cc82f5019a0b6c04a856110f20edc2b685670b360a441f886490a022eb43888a1287e302541db8291001601e40cc82f5019a0b6c003856f1026158443c856706c6043413e8a13176213fc74b43e3862602dc21e84e309da0eb21e1c0790626002c2c0851d1fd904ae42a880b025621821dbc59b1f090cfe46080cd032e0b74464415b842600d435b40958016056c1f883ed012a16f403c83130b36158c28e8faf1135056e03c8313123a056a0bcc5630b89056e0ad8095062605e427185bd0ad202dc2e08ced068a18242a085a882f316f42cd847102b60edc086860b0b8236242d4415b812a166c0ad83c307c61dcc0bc833f02a90f8e04a8f950b36040407f861e8787166c1f1810108e1025604a80c90b79056e03c83130aca147a064cf95020e1854082409582b601e40cc82f50626001c00583c308b60f8c04a87eb1026032443c851f0a16158c43b888301d2133c2e284ab01cf17b443240c980f2066417a887300160f8c00388130192210c04d859b09e211c422b85c310ca039c26e86138c922d622e1c59b0b8611c222bc8731086026c03c8b5d01ce170c43240c989e2002c03c819905ea0f8c0038813019a166c0cb8195041a12ac43280e709ba115c5eb8be516ba00d42c280c9003a2fd226ecbc1169e10543098bbe88af033403c819905ea166c0cb81950c922f7c3e38bd10192161400e8bf0812b0f0c1f1815b08ae12cc33984ab0b3613c4238846f09ba033403c8313032e066416d82dd188e2dbc611828310d2203c1ed8415012a219c46087c908aa1c6a255c197033212aa339c4f1019a01e40cb819905b60b746238b6f1846084c4248613082a2302259c0cd05b6033403c82dd178d115e1e183e302b6066422b89010966142c447881f012a1f54339809b109d19ce79f82ec8a1701e4189892889670f0c0ad80790626166c48e847088af0f0c0ad80790626066422b851f0966157c28588c085570aac426450b87860f8c0ad80cd00f2065c0cc82db05ba311c5b78c23042610540d0884909570abc7cf445787860f8c2cd8197033211c43fa881f01ce21b4157861504b10f8e2cd89091eb611c21e1c15b076e3e544858178876f0a4403c82a5019a066417a80070016067443c8813024e0d8c281850117fe214c5d6436386c613fc5da815918050d8e5d881591801049e03c819905ea0a9443c8291019a0d8c5e3812716dd0d8e1b18b6b10a62f0a1b1c4fd1782049c5b4419d8522033403c819905b60b7432c8bc716de067400e8015111a2c1c23483ee852301e415280cd03320bd40cb8e5310f20b6c828415b80f20c4c2cd800b07e2056c28e89750ac6187c03c800b02b625d41f883130a3a15940838563032e066415782599f3e17120d0c0ed05060c94498415b80160fc41f6850b0342056c1898007016e11540318195032e16ac47685c083430c4c003848511ad)) (q (ReplayFast.packedGroup 6 0x358403b40a98626159c27180b7008e01e400580d1107e119c262841f0a310126024804b000e0e9c2b3804700f20c4c0cb800b033206544b380b708a2018c47685a70c5a35ac1a9835b03020bbc0a480a908ce24b2054c5a70c5a001c0cc81950c522372053c04d066a1f9a04ac197032a08f42d3862d03e501ee1018f14809b01e40cc804c809710a4025404d86a20d64177404b8626049a024c60d0b4d011e02580470092013403d804b008e01e40cc901107dd01ee025804700f20c4c0cc807b016e3ae41f7407b812a01ec0538079008e066402583ab07dd029e2cd819509d60f5426f81c50c35025603d8313032a025405b80af0b55025604a862b0b59025627585a8812713b42d6407b80f61702047c3150f7901ee02380490096013603c819908720fba025c047019a0b6c1c6404780f2066417a887d00f2066417a859b011e0c4c023867d0092013431780b7119621d4263886510860ca404680cd000e002c11785c10866248c43c846f05220a0c0da882900f61f2c05482451026154c0b5804b0dbe18b415e86a110fe0ab442a407b80f2066417a808f10ca0334024804d0b8210cc2cd8313008e19f431780b71196248c2378291050621e434388750cfe002c05d818b0896375431c84b110ed013603c819905ea023c024821d008e19f42cd80930c3618b443e8095014e1f2c04680ab10520c4c03d80b7032a02fc026886f015f114c46340ab8c9635f204ac07903320bd402385bb10e6024c43b85550cfa166c047861b10ca01240468313000e002c409832b01e605ac3708743083a21bc2758961016d024e03c819905ea011c2dd887310fa1114343867d011e2194024808d0626001c005860910fe0a9c0498813016606142ad832b047621bc0a684d70f1e1e5c39f86dd0d4a106c0b483d909ee147c43c409380f2066417a80470b7619f4024831300161b142ce90470a3a25d40928878808f01e40cc82f50092220c0238843012602bc2de409380f2066417a8883008e210c047859b0c32187c2708865065a012404680cd0626001c0058813018610042ae80ab016e34e443984b50f7625d4371829105062332047c049011a01e40cc82f5000e065c00580930692023c43f80950c2a0d2c4418813008e15744218d39044a1edc3dd86e3061a038c14f82b91d7a1faa047c07903320bd4305808f11050256049807903320bd42cd86210c2e02542dd8843045e21f204ac59b0c42185c33f809300f2066417a8197012a0a7c15b8829046e21f204ac07903320bd4439859b0c42185c33e8877099a024c024808d0626002c071810110de170404a810712c213b405b4095809201e40cc82f5014e21f411c87ca812701e40cc82f5000e002c04988830c2a182c43b887f012a149436287eb051a032415981890d8a038c34284cd0cfe19f4024808d00f2066417a8313108618bc05b80ed10e61f042aa807f05f2040443786d309ca147429d887510f20a4422e84a504221c7c3ad41018aaa0e4c20e8759094d03b60c486c501c61a14024807903320bd421980a9124621f43e588790896041431c886f09ca21d204ac07903320bd404988830c1621fc30a8877099a012433f800b012a1f9c08380ed0162016c2d440ed809201e40cc82f5001616ec43980b310fa016c22288291b96162a04ac00b00f2066417a80071026024c441860b10fe185443b8049011a0a8415c87eb033a02541978843019316ec439887d088a379204ac55902d61b7c36487708127012404680cd00f2066417a859b000e065c005866b0d02011c4218225011e21fc30b834b102606142ae83331a721edc3dd87b30d421b8c18680e3053e0a8415c82b50e261fac42a82630215023e024807903320bd40238843044a0234003800b0c5a18343f3887701c6155c047817710260ccc835408f8cd6012403c83130b36023c238846d0a3e139c21185bc811f01246fd807903320bd418981970a3a21e4347880c808f19ac024807903320bd4189820d066218bc2e284330876248c05b88790aa234e43db86a10c5601e40cc82f500920c4c21d80b70b36001c005887f0c2e138c02387ea809701e40cc82f510ca210c1978049011a0334003800b032a05ac36f86e10d921c0c10b827f036a20a402d8d6b022a1faa024c04b012a0c4c09785670d7e0122025c049012a10bc025804901260254066807903320bd42cd8007032e002c0bf808f0192040422d836508da13c426d8549071603b43f58877102621c40ce886f099e156422381a1177a2f6c5aa8a47042604ac09841a1809603341bb8079032e0e5c5ab8bfd20862f72095c5350ecd03b6049817f009612cc07684ab0556033403c82db02550676003800b03421faa080c04b01260c4c02483c3016e04042cd81970332141430b867f053e05ee15b85a8820b11246f241018b3618ac30d40ed81da0c943f940c9886e0122025c093012a090c024804b09760f0a025c0950ace0c4c25880b68093024c04a80c9020216047838049020a041a024c0951246024c080844f000e114403180c9032a065c4768049009601e40cc82f5032e2c9457f8649163d0416082860d1639012e04a80c90202109422784511246024c066807903320bd4255804b05060fbc4324101812a0c4c080812f024f159c1e44101812a03242dd80930b3604042b781070956) (ReplayFast.packedGroup 6 0xd0414f8d9f02da36742b180b70236020a026c0b30b360134053861a809b01340248077008e367402d85aa816701dc18984ef016602da06dc049008e048c44a881910b620b406d883881cb011c091881d1146217c41e882f01b706140b28333055208c473b40d98092224c44388a1012b132c080406580f20664032407780ee0c4c04a888a816701240238079001605cc05986010a56158c7a640cd81b201243bb80470b36033206cc50d008d03360b8817502e61f9c0aa40c985ba13f478d81fd07be190c198844109a502ae0ca83191e4501de02583130b36001c0cc819500ee169c05585fb01be237415a861b018f157c46240ab8b4e01dc1ab835d0e99020e0248047018e3c0c30040778106011c03b804b0626166c003800b033206540a480c90ae20d1c05b80ab030212c46df870f02162372055c0c9008e020c00581490ae20d1c18980b7009201dc0a8859b000e1f0403f80cd0c36232c26f80aa819b011c03b815100920324041800b029215c41a387c100fe0c4c05b8007056e0ad43be80de8193011c041800b02920c4c2cd80c90c2e18642b58103016e0adc26f85ac8193011c03b804b0626001c1a88175025202dc08580de8107011c03b8151009201e40cc8137027a0bbc29580c880ef01e4189800701b2020c05b808f00ee164c19d80f2811f011c005849e8107001c06d80d9040a12440cc819511b6011c2cd81970016185c465834106aa0ad40a0829f04f6356c071816d11e61e0c04187c28097011c03c8313000e002c02580cd01ce041407280b7011e050408380d91f42036a083c59b032e0664271861b057203fc14f408f8626033408280e5016e012c03c859b063a19a404784e9019e17fa047c04b0626033408280e5016e042c0258313019a041407280b700f20c7433484c70b3617fc4b58049008e166c0cb81990c360ad414f80e30af6041c2e082ed011d042e27285a681cb15c42b180e4820b0414025810a820b0414066804b0b36040c08986170ad60da2081c59b0fce040c30b411380f20c4c2cd8359056a17fc3344105819a039c025804700f20c4c2cd800b02820c743348105016e1d341b485ff02160ad425887e68217166c30c4105819a039402580f38abe1d32073c079033219da072c04700f2002c0cc814302920c7417740cd80960124023831300160d441a980cd01ca02dc07680e70e9903b6023800b0ac60cec0a440e78abe05243fc85c481cb012c2d384df0b361d341a0861a819b01241a3890a81930cec2e240af808e002c067814102860d542af810c812b01243d3404b8c52012a02fc049008e002c0b980b28097011c03c8313001619a418e83110282051c2b2888a8093012c04a80070092017c0cc8195015e0b0406c40af8092039c02f83130a66222a024c3130092159c02f84e1016e03940258095000e017c3168199032a405c46e40498096025402f8049008e0c4c005810702e204e40578fed111502be02f804b012a012402381070212182c0b8857b075a165421e404b80be0c4c097804b0ec5025602f8049015e04644018609012a16aa025c04b019a0c3c07340af8092046402f84ef062606640ca80ed01920b0406780af01cf0124023800b01cd03b602f84ef0092011c189800b01a2039405b80e782e215840a140e5889a017c03c85f30a65032602f84ef008e0c4c00380e102a2033406480b6819b01240238079033205c4025810d066a0bba064c05f0c5a11343f285b6815f14cc05b40ab8cde037a04ac23d0b7d017e02f85a680cb0d4c1ad82ee80bf0c4c2cd812f089e017c072861680bf0c4c097804901c6011c26384ed09ca3d1c2bd810700ca0adc02f808f934e1f3c02380070332065406d88dd0272178404a81130fe61fdc3fa87f1011e1efa04ac9a7113e226445688a50fb2023e225863880cb01240238313025e13b4083816f1e8e139426380e3000e06640ca8065056a023c03f827b0452036c2f08139067211fc158862502261e542e387f680ef01e40cc830b05dd019627284ed15a9012618980650b36012409780a700961d8c30b834102f61f9a032c313009204bc2cd861f0c3615b43b1404980ca166c024861f0b5601940cc834d0b7d019604a807700ca13bc2d64065809202542b6807700ca0d441898007016e26a409040658b36019430d80a985721f9a032c31309de0b1c03280b680ef0254189807701ce039203bc077008e002c0ca844d01520d4c1a381411e7a16da054c09500ee16ec2b68047001618bc0c080ab01a2050203bc0950586016c03c856d00920c4c2cd8199014e0cec0c9861b05de13bc18780b7089a01da04ac0490192025422880af019a0cec05440cd815e029c02487aa8187080c00c8ef6815f065c06485ab032a025412281f3015e030c16b40a98b36065c0cc829f0152186a04ac0c9015e16ac02483ad008e01e400381970016066403180951afa169c1a9835b055e0bbc02580a90c5e10840c08589029103262d580490b3618b415b861a8187012c02380790626001c005879d018502be2d385ab0092001c31680af089a114403186950b6d030e0a484330a3102be189859b076e1eb2054c3130b36187c31580e48097011c00585610ade0522024c5ab0096159c189804909c602dc05480ab889a011c0ca80ab02a23ca42db40ab889a0b0c02d800701c2))) (q (q (ReplayFast.packedGroup 6 0x359c609411d807200f45df40958976025208dc0070b4504562d08c3082271684606410d800a257a085c489070e148c1c4855f1c0904260038e12820f001c7384105930e3082081c1cf03fe16ac46f85b682033b3c0fd820d03fe04b207fc5a1187903ee31085a681e70fcc46140ed9ace17dc4b98d610b51039e24d8dc681cb0fe417f40e1800e19e206fc6110b7d036e115805f9ec235fa02ac109039e015202dc05f00ca016a066c9ad0466057c02981dd0d75017e607805f019a3114003836b1abe311c6988c2900b611d458188f1187600c406cc2dd1f9d033602f818300b5017e6078c3300b6017c06681cf01b2311406d8c3b03c62c0c4ab825d04ca1fec61440db80b6017c06289051851036600380cd00b6034431481e303c207744ce85a7129e094c03f8d370cce16ca068c0070b9a3782066c05b003a017c4d68bc113aa311423e80cd1876201c1d885aa819b017c02d801d0396263414986ed0e1622ec61440c588fa0074132897b11c5030633e85be817f09e424b906c8167176412b893a8153008c08c8497011f0e3c6f780df062a35c202ec26500b9016e60e805b11e2023a049c00706d62672047cc1d011e024c165805a8127303c049805a814b371c24d801f202e0ec41e98fa3098211cc85f854b1bdd024e61980a5188a02a4614800700be0294622801d05aa01345e08039207a1a7412e80931f1d0296003801d00be0b5402680a5178102a613786290ef241b47e984a1097a0da2047cc33183a023c6228b03002e00bc02d900900bd023e054808f18662c0c60e8017005e016c31485cd0166382c7608c46816709f4141861b09862f02057c473015b09e483640a980be023c5818c33183a303c0e880a9188a11f4132895700ba369461d877b178102a66198c0f183a023c58181d1002e02a4474825d00b623ec17b40ab86b2196a054c6290b9a09f4141861b1782130c02d409388e641b2047cc3316063074614808f188a024c2568c0e8127001c02f85d901260a545e080711bc230ea049c05f08fa1764815825d0c1e1bb43758d130eda17a43108f250c35023e6198c29127e0a545e08b030bb2017c047895b00ce30ea047c47304de41b203cc547081d019e0038de080bf019c02f81d700f1017e033807912962c0c619801700f2019c049807900ce023c02f8c3b160600c48308faa8147001c0a74067981e023c621806701a602ac0538c4504ca175c02f8c3b0b0a30cc00e80a3178200ec0548c1d0dae24e2051c00708da121429c83711ba6077c08c80a30aca1d5442c40ab9606310c2eb806708da11cc0478c430bae303c033805f187622cc2c28c4518660994366808c8153017c02d40a7800e145a04ac4d91ec60a54701841909f1023e6218c2900ce3d8c26c80790526193416c408d8766146a033c07900ce3bd43068db080cf303c62185d7012a00740468079052630a462184bb1782017c61d803b00ce023c4a68c44811f01e462189d503ba0a2c2468316811b01e4033808d127230a45818015011e31141328e6111d1023e62185d1011e02562c28c3280cf019c03c809384fa3bd2033c067186622fc6214067981e09f40468c2900f2023c622826500be30ec49c8b0300620074033408f80f2017c61d8c4313aa073c047825d1d75023e49c8b030062007467b408d98860b8c03c40838a7e147a03cc05f21aa30ea03bc02912bd019601282f080bf1264621405d802a074414188e880b7168461d404d89863d1434d80ad03bd012e13881e88093001c2c84047882a3fdc5af400b816e1b1c1e240078092002c21f8047007e012c22980068097012c02485c10b7a0d1402380c10015012e024804700160f4c22c400788aa1a8c003808d0b7a182402680bf0f9a1f4402587d2809b011c00583d3007e10fc024888511222274025c41d0e5e0eea003c047000e01240cb804b00921702025cf3f044d011e02485c1008e08f46be862d00161a8c0ca88c6808f002c2d58453009216a43168764800f002c062800703de2512005c05b00ee0124189811f016e002c2b885bc8017065c025800b11e60c4c02d8077023e02dc02e804d0b36017c30f400b8626016c03b811f016e0124023800b00ca01e40bc814280f30c4c02d8077023e3de405b40658626016c03b811f016e04740238151019a01242e2805f808e01e4005819901da158c6cd405d809216f403b82b900b6011c1898197001606641a0829f023603fc05b85630292050c032859680b7013403b859b00b60b1c30b861b068202a202dc049009a011c189800b0e1e016c02e80b7019a240c0a4405d81f601da02dc0770626065c0ca8065119e016c05b84ef0125016e032805b009a1c3c03b8007019a0434057859701c1016e026870f0092012c03b80470626065c00584e9016e0344066808f02860434032856304b1013603b8049008e01e4189800b09c602dc2b5855f0ad2052429585c4809701dc024804700f20c4c005804b09c602dc2b5855f0c0214ac0a4404b80ee01240238313009613b405b805f00ba0102025c0770096011c189800b009a020c31684ef016e1534047817300be052402d85630092011c30080ab011a166c0cb81990c3e0cf41d4829f05f20c5407180d90d06039406d8095102a222443786370c4d020e02680770092011c189859b032e066430d86170572) (ReplayFast.packedGroup 6 0xf9413e8f8b16bd03362eb85850135011e04d805300b608cc051820d02fa05a402380cd030a06640ce81a108ea08cc1068b07211e10547fb8ad8834300c435b419d988223043f18ecf0dfe1bf468985e51b1e30fc23990ba833330f40cc8475160906660bb8c4a830b05a40238185019a30bc27e817d184e08cc1068ff716c610541018f1e830b2414615404782fa08cc1068c15182230340c28047211d06164828c0882fb08cc14e8f4507d615bc785417785ba05da0bdc1cf081105de00a8175806205d2092c3c11d661f6c1d5410191e2026a077c2031cf5026e04d810100a6016c0648c2501de30c40788c39024a2ef425183e51b8a36845b2412588b60a74119820d1f162172077c10101360324612805b08b6014c08d82a519a630e417a888d091e302c07788b7024903be2478bbd1816087c813817d137203bc092c0190e3903264828052813703c4064801d013604040298905024a00747fb822302ee3e0c01d817a824b061409281779cbe3a3c0bb828b128e01fa0c2c9ad04663a6414b823d03c601fc0bb8031006e2b620bbc69d0f7211cc23e8317185a05e46264127806e047e27e8d2c81e3014c48286750baa16fc4a7821b1cbe01fc3328651133e16d2064c10108b6014c02d80f1054a35a44828c1518120bd47c0887b0256304c2f287390dfa0322078c101023e014c04d825508b60614609801b106d026e0298101024e026c22d82a500b603c43f1890505ea309c460887b02ee04ac61f40f180b6116c4828199205e034462685a505ba4242077c0ef01e237120cccc2f032f13f434f81958e7a260a0bfc2c90be1049e029810108b6026c482811b184e175400e817f177e064c5b380331eaa1a643a7872b0f161bb4385812710020a1c32f825d129e267c2dc41938446110a0bfc053013600740bf409b8202116c029805b181a123c08d82a51ad224146048c1506da0bd47c08f9d16be1dcc4dc812b182611f42f28f8d0dfa026c0fe418b84323a320c4c02b0e39060e015801502e9041613280150eb9040602980a3186a304402d8183189600740c48c2b07ce041461e8101178600ec0ba4101853a08cc7fb8e21041a2dac0ff8415020104160c48c2b18960db40828265025631220c4c01d0526033449c8bc3160a00b414985d9039607340e7820d19ee399469541838baa00740338183187906162ea8629050e197c2fe89271dd9060e2ea8e5f0cea05fc2df894f1d1e2f0c106807f007634ac3328f2682ff0a74727417b80622bb20bcc2dd02eb3b047208d2a824b00ec01b8b4e820b007416e810504fa092c38287070dce33c40d18e171d9d04160e581cd039e08344b78d1d1d9d04062c783f30b6d03267c08100818f0dc411f405380b6014c06381050192308c60388d31836308c00c84fd024a11cc73e8dab15fe0fcc0188d04824b363c7c690d70e9d04561f984731b5504160298c071832007402d80c71846032422d84fd054a04142e68c2309fa049460b82f505ba2432064c0530146307a063c053018e05a460c40c780a6301c063801d0baa03b4610847d023a0db441b8c1a818f014c0b08c1e810710446a6405d8bae009c2458d1f1e9211b415f84b50105014e029805b018e168408a8169019201743f18c41184e024c61f826502ea00bc820405da1de11a4049805d11a6016a02ecc2f178e2c1c02e8c4c82eb2c040b9ce7d11aa1bd208ac05302270dac48a410b84060c12064cc1511a63032063c05306d6168445f8c11187a43bc2348bc3160a024c624891500ba30aa062c3d11cdd01662eb8489021642fc1e6852308de14f4063405380a6016422d805b018a302c6698113184a30e452d888d022a30dc13285e51a12345c39c86fd0e161c1c23d847707c2344c3cf80c8822b034408a4113920e045207fcfbb0fb61de2062c05900a605cc089805b02ea031407f84fd0b42309c4608c3f02ef099423e8d16818b00741b680c509fa05dc08e909702f211f47c68d8f08221d3c7dd87310d3905e6616904316d905de00e8f45061210441d8904707c21ccc39e872114ee40fc5b640c5803a30bc6268265207a2f1c2618779210e03120bac45b054a016c2e682f502ea13f406885a1118224320bac5a100ce31020b9c11300b6116c152890702e616843f141738bb20074092811d0b4230fc23e807d112e0fcc680411388b6016c6b48113182a019c2e68c1308fa01cc6c783f30e9233c484b85b716be07fc731405980a6016461a8173022903fe2d08c4080b3014c02c8175014603fa0bac90706da0074051811d1896425c45441738bae12e42138fe2824b377c137893f1fa60a3c7ec405981463042029c0530baa019c08a405380a60492003c00700b1032e00380ca82e3001c1b0416b800e191a0b4c00705010596003875e82ab001c16a414f800e37320a6c007156504f60038644826f001c6e94131800e3ba2097c0071b2104b600385ee8257001c4ce4129800e1dba007c007001d0476003859e80a7001c00e85d500b637842d0867500a6309c08e8c3f04ca04a40dd81c111d104a600e8cf70372396208ecd67125e3ccc82e4053800e17546f085a10cea16f420885bf0b3e007409480350376070408e8b6702be014c10e8827100904a671b90a91cad049e61386d5187d03b62ea86290cbe03b42fe41258236044a08fc47308fa)) (q (ReplayFast.packedGroup 6 0xc4c19f836d207e410c3a7872b18fa100c4bc8c7a860b06ec12242c3893206ec63c424580160db412285af19220c1462a8203058604ac65142c3931a26aa122c00b093216bc650400b88d2002a0cac0191c5a23ba005c2cb001500860ff8d071c8d002e026800b00420654023801b07f209143bc8fbb093610443da83dd1cae1ce46838d1108c211cc0dd836d0382093412e801f20da04bc5be424587f2006c01a87911cad08de0bf8e08832b0b2c0108195001506de1fc8ea90d7a06dc40841958932006c0dd8fbb07f210441ee873d207e414c5bd415b80360652010c2cb00160ca408d802106da007c0978237048a2f340ad8b54846f0b7442981b920090086637815b20a62e8a005c5af046e0ca41b6802102363cec00d83f902fa3b0c1be84732022002c00f812f02a61e3416140218932046c65482dd06da12641fc801b1d523b3c0fd8ec303fe080c62b80210362003c12e806b049e2e2438580991df50ca602682cb008d08de2d7804d18320db4190801f1e76126464987d7192e0b74808800b02a63df4678873702cd075e10181fa82fb13f41fc832d1d9a3c620b3c79f057e0f82079d0230b0501362348329009a03cc64381bb05963182079c329009a03cc0eb8c6081e70ca4026812302fa2fac11b8caf1fca0074091849900663d543a7872b12f232fc0b380f311563302073c27d01cd0ca619983290596013409184990c76208a19fd05316f10ca6199804d06510cee0e081bf1c110cce0dd823706660cec00e89f88677013406885af19450cce02685af19210ca61658c6a846f126402685af194206ec1658c78809b11a402641a580360dfa0acccd713ce3352026d0530596126408d8333009a1d842d790030932318c6448b95003a08da026c333023616bc80181230932069462b8b7b18fe05640268bd2834b00740d2850306760ca4184433b85be007424c833b171240145ad433b8a06007424c88b517c208de01a8236834b007424c8bb5034a32a219cce3b00360ca61d883288667046c2d790030246126466b8b9f1962324c0ac804d17e5056614181588663006c4c3432d80360ca213dc01b04f50cae00d901483cb0794419432987f233f44c141218ed2048203cc0790b690c9600d8c6e86472ec418cc2031c4209f478a4315839e01840e4431380360064635430d802e2c42182cc55003a324216bc01b05ad0bfe00d801316350be617c801d002e2c2a17ccc5d002a2c9a138ce6b04e10bde00d801315c106e600c81b885db0bb456d801d15c10bb600a801716e90b9e00c801315b50b8e00d8bda85b3004c57842d780262c9a16ac01300362cea169c01316490b464e5804684e33b24628415982b20b7c13842c780323142138c5031b5d06ae12e81aa835f09c40d741ab806a06aa0edc07f0436076a161cb8d00662f92160c92503610afe20886b8857b00b40bc42b98e161bfc16e81fb049e07fc1b342b78b6e16cc1048668856b10446fe40d980560362088c407022100060008e24812b15cc04a42b3880a121a158c01b10810abe227866c847b08f435d42678bb2099a0b3c5cd197d03a62ac80e902ce1dc2045c01b0115061e0c386da855b080c07842ab87f220447548816854f007c09742a180262c4a14fc07f043a110a149c2db008d0a4610182db07f5001e4b08006851f01ac029428d84060fe46d34287841a090a003c16d000d0a0623e8da684ff0fe421640f38d321bfc1438d67059211cc0fd80f31d55040e34e872b19e6040c67b427b8d3a1cf41fc8eaf130503c613280f084c7087403f425f99e2095a12cc3f304af170471485b6837700640dd86990dda1adc0db8520837706fc0dd86ef0d7909568618f8e84971bb43948d130d16146c230824b08c5094e0ab83228497153c29384cb088e141a122c1551f760f2c4b882d71cdd043e12e810f2015090e33a87930be108fe7f58d3b21bd08ee1ee8cf90705014e1b5805284730ec445e423785a23eea118c40319b908be1fc88f484530d6c46d8d7284231bd41088e7c843313fc77c42178aea11cc1c783f30ee9084623986a6809b01340aa4205839e34fa0cac69d032907ce00d8c6883df168463941e9885632da0f0c36f0805035603780d483bb05fc80240d586de035400741d18856309a0e5c06d038b0dbc09b41b980362dd20dac4110141069678082db20a9068e2158c72834300d456d419d88562dda0ccc5dd051e0b9c12d41858a22176c68f4183892e39f20bbc36f080e032209ec02f006a2b82080c02f15c503c63c081a4819b01b423e825e8193231c09e409b891a359a02cc2031c6d014e011800e808f026c029805b008e03340788101019201640bb8475030613f40c2803b094626bc1f28dc5002a368456c418585ba11d4580802d1f9e024c61f418388ea05dc58380151cf21bb43858093117631320bbcbc7177e05dc23a8aec80b3060c23a818505ba016401d88bf160a3f3c0498c48830b22fc6254059987a2c0402c802d1f9e30fa0c1cbc717862efc16e847500b22bb45e280311f9d0326080805b01e20334023809b00a6032422d8183120a30bc61384bf007600644d7418382262eea064c09b019222fc615412585ba060a066c0470136014c02d8bb9120a30240788c15019a30446b48185181a06640928afc83330614606802d00261c720c2c4a31b8a) (ReplayFast.packedGroup 6 0x11cc11740f1829a046c0b480f104060064715825d0cbe3f4a078c6330032080c0788e2b04ba099466683f91c3e2d047c1801f041a022c37b86bc81e32af45608cc919ba099423e80f10df60b6c1254363817a22e218dc06f06de1fb2105c20b063637fc27d436188fa3e421aec01316210d5621581d4869b0fe4045434b86e23cb2188c16d02810c3e668800b19610c2e6b38cb8857b1a7c1fc8e54845f007434f822e856b01ac0b8429189fe359c239896908c60fcc3a4907321bd088e172815d0516247a0c9c66510ad015e0c98056839300c40c5c7a902eb0e744c941439cbe01fa03dc475165101b67d48d951bb1015e02b806d069a011c03d89051c62073c1118cc500320a4203dc05700da0d340238c791ad23e2c13e890518fe0b8463182510e161c1c39d8cf10f3e0ad435c406d9f3a241402b834d028605d40368da911820c2c15e406d828605d41a68057008e3e2c13e818b1fee140400e89eb00f601b20c5c14302ea0d3402b80471f1609f47fb818b039200744cb806c831707246604175869a015c7c5827d1ad2062c63b817518e1062e1a680571ad23e2c13e804705ea0a941878ff703150c3e7fb83608617007418c909119690af68488cde84a729c40188698843f0b740eb4143920a3e7410f805702860d340238e31039e088e1708932843f015c0a1834d1f16011c13e8ff7039232ec660835d17dd072616d82510e0e33c416d81d6833f349c0eb41439f3a050a0cbcc67208a31f20a1c05705ea050c10f8f8b1fee22c413e82a51ad2062e0238f81031605d40cb84110f3638e42518bca832f27dc1ce88ae831731c463089bf17a105d60b38c5e828731dc60a8c6f004e3e2c873829d06c104e627e82031c36260a02bc90500ad04861a58c6280af3e74742805681fb0b744e4405780ae0d34035817101fa32dc65e8b2d1962318c1d98cb1061e1cac0d240fd80ae01ac0b8812102720ac418c80fc827305b411181c88243015c035817118e631fc5898c6d05ba005c0ba40fd99c60d543f440579f3a3a1402b406d97de065c5f5405780d605c402b82f901fa317c5948ff700d903f617c82231f163fdc0e4827d1376055c09081391fee26ec71881cf1f1609f407e8af30766080c6d689a308e60d8c5f6413981fa2f9a090cbcb01fb128c83a406d80da2fa206ec0190631015e742814309e201ac0b882b100823fdc1118f8b1c62072413e81cf02ae04e402b825d049a1c2c38286e701ba03f4101819e81fb31a45878e35179d037615880fd11d2062a02bc2231d42196c02b85190b0e14e409080dc83172f5c1298ec0828701ac0b8814305620c2c15e82231f1638c4750827d039e23a412e826506ca087c035818b1fa601fc188831d028d0af663b8b0f057a2f3a185c36900d6087c0b881430562062c72f807f02a2051c164830b06223f4c7c58e3104fa073c12888e90e16099457c869886d301ac0b881430562094c7c5827d1d7e0944164814702a20d9e747828a808315840204365863233920e4c06b0c0202c43f081c886c7087c0c58e5f062e01fa0b3c2dd1aee1c2c383873b19e2059a1b0cc6718fa2f5c2518e2686bb00644cb4359925629c20a1c16d00d6050c6cf435789fa35dc0bc8dc50e160e7c3bf4355806200ec57d434d80ae439a036c02d0fd1015e03684330446015c384430f8d3e32c207ec03b094603f202bc0b500ae07220eec22b0b6d050e0a1830f03b905260a48597028506861a681a086a300bc01c8aee869b00ac0178b708697002c63c4349805e1c72130c02b04c10d16017802d17910d0600d8c50867f144c4884333802634b2194c72d0e7a1cac4ac400f80da003a069c4bb0466034c48b86608613168462840558d56126c14e80551359034e25d80d2811f008c2458119011d0c1601b803115b50b0e13e890e84c3004c13042b389160acc4b1802708ea0b0c241812111ad0bee2e885848587009c3278483079a0acc05b8509096e11aa129c03100762bba0acc69d02b1077649382ee836f080c75a419587e608020acc74f0e7a0efc73a8e810936104423083dd08e60fcc1c4415588fa424a03cc2030329011603c85b680870554184400b8932010c0ac8c6d001643bc5e9400b8932010c1ec824700162c4c0098045005e0db41418ec1064231fa0acc49907b2091c005804316260114017801307f2395c20881591e8a2f4a0acc499008601141ec824700162c4c009802f0d3a1cf44c184f105063b040ee8c7e808b23c424c804318ae12640218c6d07f20f64123800b1626004c761802b1f3a2dea021c8f102b206dc08580150932324c1fc820310223b0c02280430d6506de1ec8247001612645908b37105606da0acc8f104a60054818849904060c640ca815884a70f64123800b093240c44788b36840b00ac2d882531a59075616581d50586013463082c3009a080c00c905313fa2e4a0eac2c3009a16bc643404d88d20b2c02641559d0e3d12026c04d0586011c0aa81d5040a006c1fc877906da007c09784c3060908167dd841107f20f7439986ad00360f2c1018811040a02220eac1bb18b9055623482cb009a011c0ea806b02a90756161803f0b5e320c5478a8b1702313c101881107f225f437686ff0df61af40fd82a9041e085417d81d4860b2dcc7758bca85870b2c122c46900160914161830518d6)))) (q (q (q (ReplayFast.packedGroup 6 0x322042c08700c2043c0428adf02ee2e3c018869d0d2626f43958cf107e602342398f431732429c6ec417780621a4c678818521922e62042c10f010e01840bb818d13e21bfc4ec872b006e05841018dd919660ecc042418d93e21bfc1018dd902c22cc20bbc2b3021f021c0308177021e2b7c5cb8b951dc22e3c0188134821f021c0bb8061031a32c459683b3006e27643958085811a11cc00186ad0d5202f41018e83010a043c028418d86de063401b89d90e561a6437f811d0baa0734079888d033d07368648cc6832f0ecc09a418d965e2144593417786de05dc0028407071e3cb4680417782ee04420c3c219165905ee5958b2f165a2a645934139882a1e6204cc73d165602641908b30826b399c53b4087803201840788087008e2b64069804916d9034e0188634810f03c40308087014640ec0188ae706b22b92043c0f100c2034c09a80f100c2125481d8031010e2b9c5388d13218904d6078813500c1034e81d803b0062034c56b413584a60b6c1568ae8820b26f42bb89ea81e711f404640f180c2037e01b87e8815327c45384099882a37f2043c03700622baa019c03302f1018603080f1010e026462f80fd18ed027606f81cc813301840438c5f01e231dc5878e95002605e2043c06101e212640438c6716e6318c21581d518c22c2c27e808f0311024675c8044811f004c585408786aa12640308087085604840478091013217ac1ae4099805605e2048c5eb16f1023e2f58b10810f126403080f116fe31fc58b801300561a642158c7d032e34bc0c48047059201ec0fa8e1f010e0fe4637408782b2002a03dc4f10056000c35686910d6a02f4130809d07b6055c043814b028901860828061015232d45c8807b155203c465d8203011e048c0488b29030e387c65683f31fcd02461018019003e03cc65683f9057a09fc04c80911c661af2079c3710fda006417d848b026a03cc5f440a980c2041403d837115522e440788cbb011e048c4b1806f195a1fb40c38b28811f041403080f1197601ec1018b91184e23046ec80c30dee00cc01586e717d22ca414b801f02320a2404781db195a0d6c3fe8cfe80f704140308cb7015232d400c8061020a03c465d807b027232b203dcb9100f613f45528aa9002a00ac72d869d1a5a366437f87a30e9e1cf42088413082e363c1ef8473099214b41f986a50f5e36ac656847d0436197418086b8815304140308cb701e2063400f816506de03c4082806119762e4461388c1015232b400e83af0fda2fa408c8315126502a6078810500c232ec00c8c27003e2e441d78be9023202a4114817b1c3106365c88aa919762ca4015818d195a08140918187802a00ac00186ad10c61bb405e82030d6e030c74185211c3e02141078215059e0aa41ff8186840b2304061418d972200ac01380c302ca2302086c6d11a0e0be2030c10501e2018406e8baa80c3043407e80f1020a018403c80c719c9043600c80f1020a0c640c6406180c203f408641259b1e04541ef4061821a04140788061003a11d46674061821a03c40828061003e337c23a8ccf0fd200cc5fe8119040638ac3f7822e821b0814082810d024a2cfa086c20501e20414030810d003213f4105802b1cb634b437f87a308220b7435c421b89fa18f4320832709a5082e16e84fd02f200cc57a8233041a423c38084110cd616f2102c0f1020a06361258b42821b337c0928b3c81970b740db406181ba041407880cb08ea078c49c8f83199e09f44778ce500c2029c671406186de1fb403780611882046407c8bfc81970414078836f168600ac43186ed0406387c1f98e830a4209940e78ce5019616a2082c0f1020a04345cc842b172612645ca903111a62e3a086c42b020a04341b9824b03aa086c595410d820a10ac0ea801901e212640c68cbd198a2cb4187810d1d02104401580c305920b8410283e6831b082c155820b0056006471e818c855700ac00c8cc11966043474084111a5a264c06185b109e20fd4023420b83aa2cc459381d511a62caa082c105041610ac12282e70631082e082849901e22ed4215824517622bac00a848f16ba00b40ac82ab1745041624c80f108560914082820b001604945a2420b81e210ac082812501e210ac08282450416007418c420b8bd623c459a4105848a041400e830b00561a4c35783731d723a3c0228203041504161b68363020a23c40958cd886c709144788b3a861700741558b4885f33444099c2df0a023ef409982508587126c6e1429180560d8a099c2c3026505c6037817081e303c41488c5f16e60c2c21581d5161600ac17c8c6118ba0fe47618c6086170a4407888f118bd0a46078863f06d218fc0788291195a053465a830b045d0da60b08cb6861711cc23e830a852303c431f847516522e44125c02b002a1fa20d4c463092613c40d4421b87b207548188b26831b23c465740f182360534078821b049631c41488c0d1ace11cc74783d7216606341f984f11a950d962e787c48437046c078821b04970584639421b823603c40a6824b181a050e6ab85d50cea110c0c9821b0285092e63a8c71049631a48558a9884970dac79640f1829a046c078824b0b9e2e946b3810708e608bc5cd424b823603c403c8ba88463355c4cf40f182d203c40a6811b0462058403c824a8463336c1b880790461092e6658ce11ace) (ReplayFast.packedGroup 6 0x31745b9806100aa006c1b780370d3a1d3c4e7812b17963924632405598c6006c58583b306de00dc34e872b14ee04ac6324051800600cc5b9806100a2318402a8475011d015663181690156319a028c107080e0272019c0030066014402a807080a3000c019809900c20c1400d805100ab0584001803316f602a402a807181fa2dfa02ac00300662dec04c8373037202a4001803300aa0264030885116fa272403882928153000c019805516f20264030830500362b6c0bc83b316fe0a642088d3c8133000c0198b7508ea026401982e68133000c0198b7508ea0dac001803300c20c140bc832116fd01560198055037200cc02a847505cd01560018033029a2dfc07e8033000601840a68b7f060a05e2028c17916fd00ce019800300aa026400d80f08067000c02a80330132018402880a8813b231c04e40a9806e31bc63e8415126d014601b8178806700cc0288003013202a407a801b181502a6030800300aa00dc05480c68067043c00d810f000601540308033006e034c63f8c79082a395c16e90a91ded034e01b812701bd00ce0308003021e015401b80d306de00dc019812b020a01bc29781791901041601b869d13e21a5c3a7870b0da221446098bd502663202019c36f025600cc037831b006e14bc0828b14806703e40198c14821f0184001809900aa043c078cc6f05ba03c2087c03702f231ba02ac1610006026402a8c6d003601540a180610006053463c8415006e3edc69683f309e2043c2db405580aa006c02a80610006053409c804702e224e47c18e8f0442175433a89cf0516088c0a486510a1e0c740c090ed028105c601b812716220ecc34e80710e5629dc63d413980aa0184001814d006e03e434e874f0baa19d40b88139139e049c5e841718c52417430c849b053a1e145e84139806e049c588819718f50156030800301320534635841500aa0ac44e489cf05922f342f884a321c901c633a85d50c5201c202acc6b082a00dc34c869d0dfe1c2c39e8139008e34b427881490be20b2417481fd04a2083413e823500a903d616d80f193920ac204cc475117e01840018099054205a4074835d0026105458b83e509462bbc119820d211d03a62038db91a0236aa04cc003013205a40788b1300c2105407440f180c2105401b8003023e2c5c074c261020e083404e409980c200dc00181690132037e0bc8c7c8133000c03080370132034e0bc8c7e8133018401b86971a22009c04c40c782f2305204cc99501a5000e00c80a301e2000c030809901be2e540638b9906362e4c27e89eb02e1037e04c80df01e2000c03080c701d203f45da40e9863624e413e832306ae214407a8bb6818f026400189391d1e19d42ea81930515026606f80f100c202645ca8b6301d22e6428080c681d32e540748851172e19d45ca8b631726265c5a9829d1ace1d044974171939e2d4a074c851092a2e5a04cc0df01e2000c03080e901322ed40bb8b6a81330b440b88049013105c6132847d11a222043a7872b0d320e646f940e98006053416840df81e2037c0018061171e03a45b2817117462d940bbc2df139105c65cf835905b62e741b78403055a2e820a4c2e50be103a649c81e30b520aec2d58e8f1f0603a44d6860b001a16f447f8fb10ac20522093c41501e503d60f189d481e700dc34e881b1f6d03a608e81e31272181c2d440df88ea000a069c407071e11cc0d440038032000a063c20313d6392c5a94003800603c40308adf00621fa2055c415024d021e2db85b51ec23d7c18e80aa80ab0a2c0e3807e80070154078800300c2021c05380ed01a6031c5da82dd01bb18a42d481cf1265031e01880c7010a2e8a063c03107660a644de839d21c1015600180c701e2000c030808700922b945d68b9d00aa11cc8368317129e09cc3604055876600c44ad851b1f462d6402a872281a7037457540878126000a03cd0710c3101c61b283670c31000e0518061000603c4038807915d22ecc0188085176e175433a810717420ecc6d98298810b1a5c68884fd1e360e74696407195ca034c5d74003810a000c028c06f067d000e043808500c2000c03881b30132037c02880dd1769014623e805115d60b74684870d0f71037e06e8ba280e311e41f9806f00e2099406f80e912a22b9a074c47d01ea000486140df95c200c4741407188f20fcc57489bd1741000e0308171000501461d9826501e611f403886cb0e561c9c24e870d0eda34241428e688007037c0308087010a01bc09189f10dfe014400180dd1699014610f8cd880070ecc01b80bd0522000c34e89bd03a61aa439683f300a20fb420885b104c20e9419780e882e3099401b8e8281bf0dbc796409981ba2eda043c171010b0064043808500c2037c5b14085810e0184042817701322e4c0bd80c7172905ee0e48ade82ef02140638061010a021c04c89d90e56024c0bb817b0b9a02342398d6705ea0a943b08ef919820b84486417b995e08646584177830e2caa04cc049010b021c030808501322e4c56f80310316028c5ca40c9873a366204cc0a3010e0264042806113b21d3c39e872b02f6032420a8ef907ba13c41f985b70ec2043e11885f0819332fc65e80f3195d026604c808512ba017204cc085010e01844ec89f10e9e1bfc04c87611df232f4660899b1b6a27ec5f5409986d6276404c836b032a)) (q (ReplayFast.packedGroup 6 0x6fc34b40b98242009406d8cc903aa04e459a8cd3020102c606d8121004a333c0ea813916760b548108c38810f168409080db010e33646668ba103aa410c0098b38810f168409080db0366021c66b8ea7173e332c767803510a6075437c8bf3166e1ad47a280bd0369021e06d808705ba02c427e85e50e721bf40b18d2903f62e6c04081d5027a1a5a058cb9d1992410c0ea80131669021e06d8121004a2e8c667821303aa2cec763826103fe10447a28086815301040b6806b01ea02a417780b901620d4c19a84510c4501066cf806b02da0c440a985190abe077c020412182c2046c090416783aa2caa09cc36d025d048609085a102ce17540a68675196a04442df85bd041a02a420881390ca9059e01281d8829310ac66841418d1a3b52090c11b024104ee01789128243048476c81e704f2173c04c906d0c5212441de86630cea01fc30c829b07ee3ffc2944121822205342d08121174e336c10986750b7a16fc20880a90be204e62788d81214e3c7a090c099004a06cc090820d015204947a0867b06860cf42bf82470c66036c2ea83210be2106430c865109e2360424d82af1ffe150c2db84650b5620840ff87470e92073c38b803d0de233c426881c3049207da099c3e903da36da092c22b1242089a088c099004a044433d822b035a06c40f38924824316fc06085c10cf610f422681dc8223043c2df40a98132009419b80a9047a063c0d6410f81320094112821d04560b0206dc16901b503d61a782750151036e45f80da81e700d40178ae480e303cc038403d806a00f206dc0f511e2036a065c265019503d60dd80f480e3009c03840f38816117a06dc0f3017e168406d410580264132079c0bf00c1036e04c80b7130a0adc06d83f3069e3d0433f8669082216fc2da820d044a07fc0fc86890dfe03cc5d2410388223d0207ac073004e0dac00780930226040c47880f5059a16846398c71179e13f414181668207009c03988f101ea044c166836b025e011c16d8d69020a16840818c72820b0dac08e83d11cfa169c30288e4820731d458781018bca00bc41a40f591e203d207fc73b1a260f7c78e8d8e807b00f408040fd804e0dac00740f58b4231da079c9c5167901a637a83e91dae01a2062c1ed018903c624c812081bf006c16340a981320c0a04ec05718ad01361ec804c813307ac0d7405780ae000a039c07300062dc404c8b7b0932255204cc00300e62dc44aa811b00e60e4405480730132037c5bf800316e20f6427e809d03aa0bb40d0871c81bf01cc1c880a900e62dd45be847d16fe02ae27e832a815306745bc409980e62dfc21588d316f101ce0518073015231e404c81a28153028c039809918e60f64483812080e702a404c800300e602ac0708c52815701cc001809918a602ac03980990006314c62c80df18a211f48498c5081bf01cc04c800311e2314a054c0730006026462980a90156316c53683d909fa037c04e8c4f009a0b741388b090056396c34b8ef71a563b0438587a31a22093c32087151b1d037e27e85e1027636e424b8c4f07e60b741ef873920de4122054c0730006026462980a9015710ac62a40a980e6000c62d84fd18b202a41988c508153009c04c800300e6314c0558c5a80e70264054807301be03c408481f281e305346388213006a34ac4fe903f059207fc39e823e81bf037c62f8c7714f229f42f0821320860b7469486ff0e76344c078804918e103c627e908f07be363c78d8417082614b4264837b0901037e49f827d1bbe0b242fa80c7839e2752054c0d100e502761b683b880e7026404e807318ea02a40b481f28153084c01a903f1a561d3c16485d5020e17c463484f11a310276039814d013a23c46358c7b062600d4804409d80e6053404e81d511e20ac41b680351e021a7437f873d01520b2469440a98cea175400185f10ca2090c479816a813b0c1c039c099013a031c63a8c7709fa02a4634847d00e6363c7c683f30e92104412f40a9813a02640638c77006a034c58780130151034e27e817281531a7405440c7813a23c401a80c701a603fc15840d389fa00d4780869d023e1bfc39e841104b20f7a063cc8118de0c941fc89d0816f10342498daa815713f44738eb0815313f43a7873d0249027604c809d01520db4215891518c102a663888e118bd027604c8247013a02a46388c7d18d609141869042815310ac63b8c690036410a04ec09900c231c463e885321de2f4204cc0a30006354c00185a1013202740558109015102ae04c809d0b42000c0f08c54813b168404c800318b6027420a84fd07c21ce43d080ab189e377c13782c920fa3f4a055c09d082a13f41f087390006168404c85e120de3e3423982dd2091027600185a10132012462a40998146000c6a985a10006026404e40a9882a31441a080f2813305a405180031aa6026400185a1013b314462c834110a1026605180031aa6026400180610b42316c62c8c5505ba105427e88ea8133028c001809d1aa602644708d5c81331684184809918b6315423e84151f19027600185a10226313a04cc5a118b1023e21785a90b5613ac3b1889b21361f7a038c385079e02da030c4071a020444002838e80ab1ad4050405188fa007412a4033803a040a001c905014600cc001805518c2014462e8b7300c2006c0938c6280ab000c0198c6300a2) (ReplayFast.packedGroup 6 0x7c08c826f0a8a377a0c2c01d0bb2060601d805882db0b2416e8ddf190d03ee23e80d1194503a61b0800280d301dc64c403388e641b412e803280c723c464840539932000c029803708e611f4651906d04ba09e40198c5480a7006c40388510762405c65140038006014c0768b8c80a703a45c38053030e2e0a001c0531706006c0748b8701462e24001818500d1014e02985e100c5014e001805301d3028c5c4814d171a03245c18049000611f44708b81030200140378b6120c609b403940c9829a03a2034c8511709018e049800280a723c45c28b8702262e0402980c901462e240348e7d07a201cc239826506be1d143b580fb0bd1014e0138b5102da046437a83d100a62524031416d970e032656e81131702028c5c4836b06422e3427e80c901fe01ca064c8f102da028c5c48b85002a032419941858006061408d8b8c830f028c5c484fd02a605f45c24185814603dc5c44181830210ac5c24181809206040518b8910a2000a0c0c017038a2b720bdc013005a02a2001c003023e2e2a071c0e30071000e032800282db00c40b641518cca082413a8151063d05e600d8c9682ef175417940b580d602d20b9c5b51ebe16da0b8c247007103fe15c84fd01fd05b60158b8482b305640b68be482b32f7424c8be10eae10ac5ef815902562f8a0b6c757064105665ee816d02b22f720b6c2e31d222f6a0acc15908562f7a0acc83b08d21cc424c8be105b205620b5cca302fa32aa0b3c47308fa04ca0b1c2650501054e196839b02b504f60958caa827700c45914133993a359c64f410f93e22e2201cc1bb00710416816812c807300e40078073020a411c215905310760d44630808718b9041648380398376003c08285a118be04cc639803906de043c1dc8c74821f003c01c801b019a01ca01cc00f18e204f463a813b12860fe400d800f179e00e40ad8775021d04f609d800f07f20cc46a4810f89e2043c606413b801e31dc09d8bcf01ee250c63a413b801e31dc27e803902b504ce00785a10bf2317a096c6ff0dda080c0eb87870df504a610181d7069a1bda092c5c10b7e23ec2189016824309a41338199053d047e00781bb00e503ce08f869d0d3203ca082c1bb020903ce208873d0dfe03cc12b410581b60412087c2eb0be103d627e80f4820b003c2d08c6882030ba403f40f789fa0cc207ac50100b503ce1f98162800f01ac003407f80fe08ac0f240eb92a6383477b40bd8d321bfc34e87a505ba13f415f811e8173089413140b184ba1b5a050c4070321001e0b6836d1c5e10e4003408f87d220943d8408187d23bf43d8400f8146003a02ac371218d00f62eb827a806b0fe417e4021804a0592007c4ad007a00842d081e90b4210ac1b78025001e048467182dd013200940d98ba7006a084c4298d2917f21be409986b5167e2e9c05e80a1082217047a08124807b00842d0803d00aa10ac090802501b632b466781ed1062410c0a78b9a80ab10ac2d080db195a2ccc09080db199e004c821808f173500f6010803d085600940a785a100aa2e441f481ff003627f202ac025029e03ac0908055003602e202ac025029e04ca01ec0210092168401080b1004a053c215801b0242009465c803d16522e4465d847d013202f4109860303a201bc04081b103fe08ac7318f410df2104402a40819ec2069c040822a81630084090802501b602c205cc5a108562d5c8218bfc816316840a780b1085600f2058c42b029e02c405c825d036207fc00d8ef681630b74460806f016102e6127870b0e0e33c469482f70d3102c667282d50a5d02a634b869305ba4362047c10f21a102060478f408043008476c8279004a1ec42e68fd30c5241b413b8631025a169c7a0800d02510086256802080830b842818a1c8043048404080210b4201046638cb9198632fc27e81d50036260c59789770e7901062d080210102010465b81d5165a00bc0438cbc808311f40548121004a330465a816700822e4c09c805b0276172a020c167005e006c75590a913f9008604081210b4201040108ceb0036038a010c0b10242009400d83f9017203cc16e84fd02c62874010873881e704840128ce503aa04e45a68c4d005e41e476a40b981e62edc05c8f01050640f437981aa81e7410c0b18ba90e7a075409d8ae8817333945db8c05006a419c72b40b18242009466e8ce903aa006c5a39043005e2ebc34c81391daa016a020c0810b4201040588121003602e4071c2dd06760b7476081bd1a5502e61fc801b19c60754761802f169502c60908ce719b60b7400d900517fe410c82b4041808202a623e812100360cc41fc80e509fa3fec01a90931b522eac0548bfc808300940588039005e02e40208bf703aa2bda020c121037e070470482c905b6010402d40b1803611f4755869d0d2e1a6405883fd07fe1d3c395878b0d86341c76a8df308c629dc2f3854f0996038c1418d7701ee141a071ca4b0ea502e601a80f303aa2e92058c0e3003611f4755869d07fa0ffc3a7872b0f1637cc2318a770bce126c2a783b109960eb455e8752810f0fe477740818242036c2d08081195a32cc6578cb103aa13f459382d7069102062d0802501b6021c0408ccd03aa04e459c80b1186d020606d80250102332c0ea8139166e30d4058c02f0209020605882dd017213f42f287390dfa058c76781fb0102))) (q (q (ReplayFast.packedGroup 6 0x224076801f04ca01440db86ed0dd20b24033408982d2037c0408c5101120236076801e811321440b0809c8103046c0a1802080fb0d2c02b40218102326c03e8c5302d2323c00d808d003e11f4012802100020fe43da83830476126c392872b0e4e1abc678870d0eda02240ff81b104ba09342f4827d0c4223e2044c411011207e405d8097041a02d4001408d8cbe173c76c8279123217f41038209058a09040ae9034810301f448d8c5280fb05a4647807d19360a8c782800108e60a34132809b003d01f60b48c8f0c6601f4000847907e6080c0b3836f1b4e0994201801e80fb05a4647863300fa007c09985cf08e60cac14684f104ba3fac1649095025101f60b48c8f04ca11f4146407b804e04ba006c5dd020e091c01c80d705d63bc402b8dc904ba035400080df001a314429886ed0dd2019e39d8cf1050e1af2006c00d01ae0bac778805701aa0fe4000400d81ae0bac77880571c8a007c06a80011b920974006805701be314429882030dda1ba4358873b19e202241ee86bd0176104404b820d016a2e0a006c05701be03540008dc904ba1774175806709e2194c0068657029601a404e82031d2604b2034c47d0f123a7a033c05701be0f7c39986e70a62015c04e807d18a100361758147001a3512031c1ed09a9016e01c8c8480ab080c71f81fa80a7176400c82032056096c12e82c91fe500ce0968c5a803f028c65380551916007c62c802500a600cc64a805b193a0134591801700c6000c72d8ed5184200ac07582c9031201ec1fc81f51c3d018e00f8c59004a016c64e80a3194e015464580531bf604e424d8c211da61e1202dc0551916014c0518ca7003e316402d80631956023c09d80f280c7028c6538033192a014c02d81270006007c0888c5880b700cc00d8c9480ab007c2568c5880a7014c655814d0001014e000805311c2322a029c2dd000210ac64e8033192a007c62c80531646005c018802501d5014e00f808118b100ce00f8c5906d605a465580610002028c65380ff122a322a00fc033192a007c591801500a6000402a8c9d0932329c1b6811d0642425c6558003005603ca02ac031076626f434c83f30dfe028c12b8ca708220a62029c01f16460dbc2158c9d006224541908c8b19560b740614033820e00cc00085d500c100ce083801f164600540198c9d0932329c2ea8cab1c7a00ac41d800280670dac018891501460c846458ca7017a32aa00fc019003e00042158c9d029a23846558c8b05ba072c00180370185007e00f80a3194d007e00f8c9506d6034c019401f80a6013464e801f04060fe4216839b074223da029c3d900a6015464e846902d6325202ac053195613f40a980d31929014e2ee8107192a0c1c64e81270242000a019c3211955001e1f98eb08003023402a8c550066321c000805b00c609b46514001800e00040838c90800f00046488033190e018c651805300aa31545ef8007193218d47ae8037051e000a031c05518aa00040588c90806700040898c9080030004483800100aa315464c818d030e046402d803305d601a4652403380aa315464c818d1bbe0006643805518aa00cc6518265031a3264057805b000e2f7c000904b1d0500ce02a8c550002321c0198c9900c6019a034c16d00aa037462a406380aa31542e78ca502da087c49986ff039e1ca402a8c5501f629fc2d5405580aa324403480a300c5015602a80d1194502960f68efe80ab009402a8ca100c632641b682cb163e005c052811c80ab066c02a406381a2018a052c0a500b623c409c80e91921018e6518ca1014e00946438063194a06140b48c9080c70b7477f81ed00c503460518ca111b20364648803301a2326206cc0b1017e3152058c20301621bfc0fd816d02123292058c0b10006060c58f898110763262058c18310c62c7a031cb1f1eba004c054405184ca03ba003c4991942075458f8007000600ac0288062815f241c23e81d5163e005c643897b0dfe1c2c708826d18a9029e0898c910bc2063462a8117015d02960538b1f016232942e785dd1946321c009826d18aa00947698ed50e520292058c0a7163e1764643805317be043441a85d9190e048c0298bdf021a1bf407a80a7163e00ac00180b118aa00947698fd508c902c610f8c86814f048c22d85d5194a394c2ec8c8700a60b7c5ef80a702ae20840ef827d0585029e6b280e71b5d02964bc806280a7014c64c824703aa412c052805b014e02c462a40a785b6030a052c0a5004e014c64c824703aa2c7c09c80030162029c62a40b1814a014c03440a5814a3242053c5cd1946175406c8ca4814b091c0298c9903aa2c7c00b904b2012173465140538b320e440528c9101f2014c02d806b026e00ca052c0a518aa17342ea8ca301963292052c027130a2c7c2ea817b1949000664380a71942075464c818d003a00045ef803b0af211cc4a0906c8003063400e80010d3a1ee423980a5016241b2000c203031a00740008473014a41b413e907a814f075464c80a7031b328c00e88510119062e2ef8e36830f00cc046c0a3194100ce7ae8b1f002e02bc428869d19461cac019808c815f31540578055030a3282057c1870e5602ba0c3cb1f002e3d7434e40af963e0ecc00b80af0701015602a8c54830b328c00d8850823306145ef8123023106160c381851931061e48381d48233) (ReplayFast.packedGroup 6 0x36c1b5805d01b6004c00c801118a602cc02d40118026006400880db00be2c240598b1880bf036c02f40138022006406d800102d2005407f8b0918a6004c3ee805880bf004c018805880bb0c840034059810a000200cc8f1003100ee00680068033036c01d80010406066c008836b0642005400c804700da0454020401981b6004401d800100320ad4001401981b60dac1908093003e005406584fd0032135402e85d900b10176101805b082a3c7c01ec20d016e0304038403b8406006401380db029a024c00a801f019603f400184d5131e23840b28c168023028c06d8011013a028c06d80b31912026405f836b0642026c00a82dd00c2017c115800103fe020c7a040118146036c1b583210126005400f80cb122a3222004c0110012037a01bc01b01c500d603982a7161100ce0b88c50805313fc0148e3907423662014c3a302e9008e23e8066802f001c1b88017218e316a00bc0070932327c00b8be50076005464b8081007a000200bc015192e00740038081006a000200ac015000e126464f8081000200dc17d80230006007c0988c230052316c1368017191a02545f24029930a005200bc007002a008c24c8c9f0102000401b80030262308c01d82fb003e09b400c82030316323200ac0070102000424c8c9f164a005c64b803700060dc403d80810002001c24c8c9f164a005c02e8c96800f00cc0038c5b002a01dc64f4015800e316c0198081000226145928ca900520dac01b8031000604bc16982171845001e6548033000e327c0408001006e000c1b58027025e308c0348015164901a6019836b010200040038c9f006e000c0138ca9025e023a003c033004e01a4001800708d22c92034c83b0067325c6548081000200cc62d802507f201a464f806b012e007c0018009123207540ff8e1f164901a60348b2503da3b6405040698102005c0004033806601a4040800107f2080c0464069810200041fc819b00d2327a019cca903360204000809f014e02b4019801e810302240408061192d02260408c97080e36e2040c081011102b61fc801b0e521cec34c83950349029e64f806b003e174c082805281030e4404040a1813e007a019c5d30065025e04b8c23004a04e2035cc9f093201aa04bc09700a5027e22d837302f221440354071804e01c203ec499029101be007835080d7327c03e8ca8802f005c01886990dfe01ac2088259137901ae01880170d3a0ecc19482991951001e0038200802b00c400a4037917e024c1ec80a11ca632a404f8be50722007c01b8c5b018a0b4c035806e806f00dc017863519190286654809f17ca105401b83e10e661b9c049801f0142316c028802f1919028606283331649027e04f8b250142261462d40a1813e2c94251803b003239fc73e409f804e128c00989e506be11cc232845b06d60e3c1f984070002394c7db812f000501be0508001164a327c02f81ff1302027c37f8411214a07e2035cb250052257c64f806b00de0b4c0018001082a027e01880931cae026e1f98d011bd5025e27f809702a6327a04bc4ff0671023e1088c22811310ac64f4015802a085a034cc5b191a007424c8ca906da022409e85b504ca195c034408983fe02340518c9f011232a41b68915003e058c646408d803a028c6548089003e11f476e8da717ca0974132815f191902264ea89b3202d02060408049003d020664f801b10a2028c654407f9daa0b6c4c08eff03da2c6a03acc73001e326a031c2f100ad014e215800080970f6412381d506da2c240258b1b01fe0c84592404b86e60f6412381d516360bfc02984fd09fe2c940258afe80a70f6412381d507f21a347c986ff0e16007c7058b2505ba009470740218932002c64440059936014c0338c990092326c0298067193200144708c84800b007c64d805300ce326400d80cd170a01d464f802118360b6c1368c53045a001477f806301d501d60338c9900360b7403a82ad18a501d6116800500de418c60d40678156013a029c47308fa327409980ad18a6080c02986e919e207ec10f82c91bbe3212029c01b08e611f464e80ad18a64334298404f87f2006c64f80530e661c841c18473026611f402740538042306c453804f82c2326a017c29500a50036017800d0286019a006c075001a05a40178c83003601fc044804e80ff00bc040800d02d2050c641802101c2007c027807d88560554000407582ee01f2027c16100ea013c017800d02ee322203ac04f02ee00bc033404f805e01f40278067829a012a027c00d00fa00bc0b08c88805f003c0dd814d001a00bc078816103dd00be08d802f0376003c027811f0baa19d422181f1032602e2017c02f02d206ec00785a1023631a2017c017005e047c0dd800f0b42046c07685d50cea31d42218193026a089411c4021801a0084642404b80ce00040408169011e000c01b8415012e055c04684f10a2a04fc1f081510e6a1ad404f8d2d02b60bfc03a8c93009601fc74e816f09462f6a046c081006e009404d816905fe012c046815100fe0d1c7f74097811e000c0338169012e029c17f804b011a05440a2807f06a600940f687b1019e3862053c081006e009404dc17f01d5025e0008081011e000c20a803702d213c428a83e10e6e1a4c17f801b19263dfc24d84a303be0b8a047c11100cd023617281008113214404640678002)) (q (ReplayFast.packedGroup 5 0x5c1fc800b000a04146fd8e2f09360ec46b7832d0032301a00bc5dd0ba6005c07b801e802b10ac0024013800a014c051800b013a002400285d90209002e0028053004a09ac00483f9036207fc045873301320f74081822a8013004400580050012241c64140098022002c002842b0002091c0268b1b00120bfc00a8c19001a005c00980bc802b004400580050856000400482db09fe015462880250281002e0088005001e002c0b8842b18d607540858b34801700e400283d9048e0754007836d00220ac407181bb064231ba004c0a31926003c01c800b00f900160048005001e168400a802318be1684007801118d2009c63a80ed006e31da013c00f0b420044634847d004e31dc0a68c710656039427881c1037e08da013c00f18d211f4039801b0156033463840238376001200ac0a3000a16840dd8074800b028c0048011000a00546498c890046000405686ed004e02740288521018e007a013c0a30dfe009476a8c1f004e07ec0fc82dd041a110c0034027804a07fc48c81b104ea00340b94023814632240088c9306de04ac00f8023013a00940a6801705ba009c0fd81ff2111009e051802500361bfc0a7810e8047028c13680cb0076307a00ac0a3000a002400880150046320c628802706de04ac00f826d019600ec60c40278146314406f80010052306401d8001043e016437f83a32145008e0118011002a037c0028851003e18a405185cd0092000405681530e1613c427e80070cea01e42f840238146004400a80df000a0024428801f009200040148153182e006627e803a802b00440048005004a006400d80148033028c641807f1832006458d82ff006202a401d40198146029416e803a802b214400f827920da11cc4c54005814600440028c8e8013028c00888e102e2000400a893f1bbe0fdc1648009191e326c6298537009d002600a8ddf059224fc1fb894304de23840b880110002002400c80ad0dfe07ec0fe81ff041a04942c68044803300cc5ed82030d9d00560b888e10022176400f8015095a037c00c8033005e06045ed4019814612b400888e102e2007c00a80010bb2006404e80ad025900664708171002212b406f801f10a200560518001191e008c64d401181b6004423a8015003211a41e884f3003e009c089805a804f028c13680cb0076306a00cc015002211d406d801918a61d4403940158032004406d86f5080e00540518475000200fc1b5809d006a0844023401581b6004423a836b0642005437a840700020fcc00c82030082011c1478003082a00f43444019930a0046051802700c60324478801080270e44015802d0006411c0ac40118146) (ReplayFast.packedGroup 3 0x28c000806500ad00060028009000200540dd817103aa003c03980f10006411c037400380360db48048087025631ea000c00508560014004800b0006028c0cd8001004200740be800d000d000e0518013004a002c00480050022006c00a800107f2006400b800302723aa400f8c89183e274c0ff8090803f028c0aa817d003e382c003401981460014005801503aa000458c804b1641005e004801500020fe4002801b14cd004e0058009000a004406f8c4f00a6028c04e804b010e0fe40218344801b00041b6800d0806011c68d801e8017005400080130012002c00280170032041403940198146002400980150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30155 : (runProg 6 (evenMask 217) (s30155,get4 s30155 0) p30155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h116 h118 h119 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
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
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u120 := (R u119 (R u118 (R u116 Z2867 116) 118) 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s30155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4148,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z5883,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1951,Z7376,Z1951,Z1951⟩,(R Z2997 u114 114)⟩,⟨⟨(R u6 Z266 6),Z4546,(R u6 Z266 6),(R u6 Z266 6)⟩,⟨Z1363,Z6370,Z1363,Z1363⟩,⟨(R Z2162 u10 10),Z7565,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z545,Z4838,Z545,Z545⟩,⟨(R u32 Z1523 32),Z6784,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2314,Z3525⟩,⟨⟨Z775,(R Z5144 u120 120),Z775,Z775⟩,⟨(R (R Z1736 u33 33) u50 50),Z7096,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u112 Z2474 112),Z3831⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4236,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 Z1192 119),Z6002,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2006 119),Z7420,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3052⟩,⟨⟨(R Z323 u5 5),Z4686,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1413,Z6446,Z1413,Z1413⟩,⟨Z2202,Z7605,Z2202,Z2202⟩,Z3333⟩,⟨⟨Z616,Z4912,Z616,Z616⟩,⟨(R u32 Z1573 32),Z6811,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2346,Z3632⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5208,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u51 Z1784 51),Z7134,(R u51 Z1784 51),(R u51 Z1784 51)⟩,(R u51 (R u49 Z2591 49) 51),Z3870⟩⟩,⟨⟨⟨Z146,Z4358,Z146,Z146⟩,⟨(R u96 Z1238 96),Z6242,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z7460,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z386,Z4746,Z386,Z386⟩,⟨(R u96 Z1452 96),Z6571,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2234 123),Z7711,(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3424⟩,⟨⟨(R Z665 u73 73),Z5058,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1605 96),Z6853,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2385 112),Z3683⟩,⟨⟨(R u51 Z956 51),Z5267,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1848,Z7299,Z1848,Z1848⟩,(R (R u119 (R (R Z2836 u115 115) u117 117) 119) u120 120),Z3978⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4450,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1312,Z6315,Z1312,Z1312⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7514,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3190⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4784,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u21 Z1486 21),Z6738,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2274 112),Z7779,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3464⟩,⟨⟨Z740,Z5092,Z740,Z740⟩,⟨(R u96 Z1652 96),Z7069,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2429 112),Z3737⟩,⟨⟨(R u116 Z1024 116),Z5464,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7325,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2946,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1139 118),Z5966,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1958 118),Z7400,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u123 Z3031 123)⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z4586,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨Z1394,Z6400,Z1394,Z1394⟩,⟨Z2170,Z7581,Z2170,Z2170⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4854,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),Z6793,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2326,Z3559⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5148,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1759 u114 114),Z7100,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u112 Z2478 112),Z3848⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4270,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,Z6111,Z1201,Z1201⟩,⟨(R u119 Z2013 119),Z7436,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u123 (R u116 Z3080 116) 123)⟩,⟨⟨Z335,Z4706,Z335,Z335⟩,⟨(R u32 Z1424 32),Z6499,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z7617,Z2217,Z2217⟩,Z3351⟩,⟨⟨Z628,Z4928,Z628,Z628⟩,⟨(R u32 Z1577 32),Z6830,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2351 48),Z3639⟩,⟨⟨Z921,Z5217,Z921,Z921⟩,⟨(R Z1812 u115 115),Z7142,(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u120 120),Z3874⟩⟩,⟨⟨⟨Z158,Z4390,Z158,Z158⟩,⟨Z1255,Z6258,Z1255,Z1255⟩,⟨(R u48 Z2047 48),Z7471,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3138⟩,⟨⟨(R Z403 u70 70),Z4757,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1466,Z6602,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z7733,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3434⟩,⟨⟨(R Z670 u73 73),Z5064,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1629 32),Z6862,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2389 112),Z3701⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5280,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1853,Z7307,Z1853,Z1853⟩,(R (R Z2865 u52 52) u55 55),Z4002⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4482,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u74 Z1339 74),Z6338,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2121,Z7522,Z2121,Z2121⟩,Z3207⟩,⟨⟨Z519,Z4802,Z519,Z519⟩,⟨Z1508,Z6745,Z1508,Z1508⟩,⟨(R u112 Z2281 112),Z7816,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3491⟩,⟨⟨Z748,Z5097,Z748,Z748⟩,⟨(R u96 Z1658 96),Z7074,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2433 112),Z3759⟩,⟨⟨Z1029,(R Z5538 u120 120),Z1029,Z1029⟩,⟨Z1912,Z7344,Z1912,Z1912⟩,(R (R Z2970 u50 50) u57 57),Z4074⟩⟩⟩,⟨⟨⟨⟨Z35,Z4210,Z35,Z35⟩,⟨(R u21 Z1159 21),Z5978,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1977,Z7404,Z1977,Z1977⟩,(R u123 Z3038 123)⟩,⟨⟨Z307,(R Z4634 u120 120),Z307,Z307⟩,⟨Z1400,Z6410,Z1400,Z1400⟩,⟨(R u74 Z2178 74),Z7589,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3319⟩,⟨⟨(R Z586 u10 10),Z4868,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1549 96),Z6798,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2338,Z3613⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5167,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z7119,Z1765,Z1765⟩,(R u112 Z2483 112),Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4302,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1212 32),Z6130,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,Z7444,Z2018,Z2018⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z347 u67 67),Z4732,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z6534,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2225 123),Z7690,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3378⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4996,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z6838,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2361 48),Z3658⟩,⟨⟨(R Z934 u114 114),Z5249,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1818,Z7151,Z1818,Z1818⟩,(R u118 Z2780 118),Z3879⟩⟩,⟨⟨⟨Z163,Z4404,Z163,Z163⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6282,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z7491,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3153 u117 117)⟩,⟨⟨(R u74 Z498 74),Z4763,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1476,Z6705,Z1476,Z1476⟩,⟨(R u48 Z2253 48),Z7741,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3446⟩,⟨⟨(R u74 Z703 74),(R Z5069 u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1644 96),Z7055,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2404 48),Z3708⟩,⟨⟨Z992,Z5304,Z992,Z992⟩,⟨(R u116 Z1860 116),Z7312,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u113 Z2927 113),Z4018⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4518,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u74 Z1347 74),Z6352,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2135 u73 73),Z7531,(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R Z3235 u55 55)⟩,⟨⟨Z530,Z4807,Z530,Z530⟩,⟨Z1515,Z6766,Z1515,Z1515⟩,Z2295,Z3500⟩,⟨⟨Z763,Z5110,Z763,Z763⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7082,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2437 112),Z3763⟩,⟨⟨(R u116 Z1035 116),Z5712,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1923 u117 117),Z7354,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2979,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4222,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1180,Z5992,Z1180,Z1180⟩,⟨Z1999,Z7413,Z1999,Z1999⟩,(R u123 (R Z3047 u115 115) 123)⟩,⟨⟨Z319,Z4662,Z319,Z319⟩,⟨(R u123 Z1404 123),Z6416,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2183,Z7597,Z2183,Z2183⟩,Z3325⟩,⟨⟨(R u74 Z593 74),Z4903,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1559 96),Z6807,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2342,Z3617⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5184,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z7127,Z1774,Z1774⟩,(R u113 Z2518 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4338,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1221 32),Z6158,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2022 119),Z7452,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3115⟩,⟨⟨(R Z352 u67 67),Z4737,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),Z6558,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2229 123),Z7702,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3392⟩,⟨⟨Z648,Z5007,Z648,Z648⟩,⟨(R u96 Z1601 96),Z6845,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2375 112),Z3666⟩,⟨⟨(R u51 Z945 51),Z5263,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1833,Z7293,Z1833,Z1833⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3884⟩⟩,⟨⟨⟨Z180,Z4436,Z180,Z180⟩,⟨(R Z1305 u73 73),Z6306,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R Z2079 u120 120),Z7498,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3165⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4773,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1482,Z6733,Z1482,Z1482⟩,⟨(R u48 Z2260 48),Z7767,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3454⟩,⟨⟨Z735,Z5077,Z735,Z735⟩,⟨(R u96 Z1648 96),Z7060,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2408 48),Z3721⟩,⟨⟨(R u116 Z1019 116),Z5368,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1871,Z7321,Z1871,Z1871⟩,(R u123 (R u113 Z2934 113) 123),Z4038⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4534,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u74 Z1353 74),Z6365,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2141,Z7539,Z2141,Z2141⟩,(R u123 Z3250 123)⟩,⟨⟨(R Z534 u9 9),Z4817,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1519,Z6776,Z1519,Z1519⟩,Z2306,Z3519⟩,⟨⟨Z771,Z5138,Z771,Z771⟩,⟨Z1727,Z7087,Z1727,Z1727⟩,(R u48 Z2462 48),Z3826⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z5743 u120 120),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u6 Z1931 6),Z7363,(R u6 Z1931 6),(R u6 Z1931 6)⟩,Z2991,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4154,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 (R u6 Z1101 6) 21),Z5895,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u118 Z1953 118),Z7382,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u123 Z3026 123)⟩,⟨⟨(R u6 Z267 6),Z4550,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1374,Z6374,Z1374,Z1374⟩,⟨Z2164,Z7578,Z2164,Z2164⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z557,Z4850,Z557,Z557⟩,⟨(R u32 Z1531 32),Z6785,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2315,Z3540⟩,⟨⟨Z777,Z5145,Z777,Z777⟩,⟨(R (R Z1737 u33 33) u50 50),Z7097,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u112 Z2475 112),Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4238 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 Z1193 119),Z6026,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2007,Z7422,Z2007,Z2007⟩,(R (R Z3073 u52 52) u59 59)⟩,⟨⟨Z328,Z4690,Z328,Z328⟩,⟨(R u32 Z1414 32),Z6494,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,Z7609,Z2204,Z2204⟩,Z3335⟩,⟨⟨Z618,Z4915,Z618,Z618⟩,⟨(R u32 Z1574 32),Z6815,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2347,Z3633⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5211,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u51 Z1785 51),Z7136,(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),Z3871⟩⟩,⟨⟨⟨Z147,Z4378,Z147,Z147⟩,⟨(R u96 Z1241 96),Z6250,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z7461,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z389,Z4751,Z389,Z389⟩,⟨(R u96 Z1456 96),Z6574,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2235 123),Z7715,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3427⟩,⟨⟨(R Z666 u73 73),Z5061,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1606 96),Z6855,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2386 112),Z3684⟩,⟨⟨(R Z957 u17 17),Z5272,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u116 Z1850 116),Z7300,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R u119 (R Z2838 u115 115) 119) u120 120),Z3982⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4468,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1314,Z6318,Z1314,Z1314⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7515,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3191⟩,⟨⟨Z512,Z4785,Z512,Z512⟩,⟨Z1499,Z6739,Z1499,Z1499⟩,⟨(R u112 Z2275 112),Z7781,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3465⟩,⟨⟨Z742,Z5093,Z742,Z742⟩,⟨(R u96 Z1653 96),Z7071,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2430 112),Z3741⟩,⟨⟨(R u116 Z1025 116),Z5473,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,Z7329,Z1899,Z1899⟩,Z2962,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4202,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5970,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u118 Z1962 118),Z7401,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u123 Z3032 123)⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z4602,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u123 Z1395 123),Z6405,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u74 Z2171 74),Z7585,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z563 u67 67),Z4857,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1546 96),Z6795,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2332,Z3560⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5152,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1761 u114 114),Z7104,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u112 Z2480 112),Z3849⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4274,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1203 32),Z6114,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2015 119),Z7437,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u123 (R u116 Z3086 116) 123)⟩,⟨⟨Z336,Z4708,Z336,Z336⟩,⟨(R u32 Z1425 32),Z6502,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 Z2218 123),Z7631,(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3352⟩,⟨⟨Z634,Z4932,Z634,Z634⟩,⟨(R u32 Z1578 32),Z6831,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2352 48),Z3641⟩,⟨⟨(R Z931 u114 114),Z5224,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7144,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R u116 (R (R Z2677 u114 114) u115 115) 116) u120 120),Z3875⟩⟩,⟨⟨⟨Z159,Z4394,Z159,Z159⟩,⟨(R (R Z1275 u9 9) u17 17),Z6261,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2050 48),Z7473,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3141⟩,⟨⟨Z404,Z4758,Z404,Z404⟩,⟨Z1472,Z6618,Z1472,Z1472⟩,⟨(R u48 Z2247 48),Z7734,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3436⟩,⟨⟨Z671,Z5065,Z671,Z671⟩,⟨(R u32 Z1632 32),Z6868,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2390 112),Z3703⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5293,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u116 Z1854 116),Z7309,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2866 u52 52) u54 54),Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4490,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u74 Z1341 74),Z6346,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2131 u73 73),Z7523,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3211⟩,⟨⟨Z521,Z4803,Z521,Z521⟩,⟨Z1511,Z6747,Z1511,Z1511⟩,⟨(R u112 Z2285 112),Z7831,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3493⟩,⟨⟨Z749,Z5104,Z749,Z749⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7075,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2434 112),Z3760⟩,⟨⟨(R u116 Z1030 116),Z5539,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1918 u117 117),Z7345,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R (R Z2971 u50 50) u57 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4212,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 Z1160 21),Z5980,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1981,Z7408,Z1981,Z1981⟩,(R u123 Z3041 123)⟩,⟨⟨Z308,Z4642,Z308,Z308⟩,⟨(R u123 Z1401 123),Z6412,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u74 Z2180 74),Z7590,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3321⟩,⟨⟨(R Z588 u10 10),Z4870,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1556 96),Z6799,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2339,Z3614⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5173,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z7120,Z1770,Z1770⟩,(R u112 Z2484 112),Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4314,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1215 32),Z6134,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2019 119),Z7445,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3105⟩,⟨⟨(R Z348 u67 67),Z4733,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z6536,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z7696,Z2226,Z2226⟩,Z3380⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5003,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z6839,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2362 48),Z3661⟩,⟨⟨Z936,Z5253,Z936,Z936⟩,⟨Z1822,Z7155,Z1822,Z1822⟩,(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u120 120),Z3880⟩⟩,⟨⟨⟨Z164,Z4410,Z164,Z164⟩,⟨Z1281,Z6290,Z1281,Z1281⟩,⟨(R u112 Z2067 112),Z7492,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3156 u117 117)⟩,⟨⟨(R u74 Z501 74),Z4765,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u21 Z1477 21),Z6706,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2254 48),Z7747,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3447⟩,⟨⟨(R u74 Z704 74),Z5070,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1645 96),Z7057,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2405 48),Z3716⟩,⟨⟨Z1003,Z5305,Z1003,Z1003⟩,⟨(R u116 Z1863 116),Z7313,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u113 Z2928 113),Z4026⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4522,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u74 Z1349 74),Z6358,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2136,Z7532,Z2136,Z2136⟩,(R (R Z3236 u55 55) u59 59)⟩,⟨⟨Z531,Z4808,Z531,Z531⟩,⟨(R Z1516 u85 85),Z6768,(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2302,Z3505⟩,⟨⟨Z765,Z5122,Z765,Z765⟩,⟨Z1712,Z7084,Z1712,Z1712⟩,(R u48 Z2456 48),Z3764⟩,⟨⟨Z1036,Z5720,Z1036,Z1036⟩,⟨Z1924,Z7355,Z1924,Z1924⟩,Z2984,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4226,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u119 Z1181 119),Z5994,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2001 u55 55),Z7414,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u123 (R Z3049 u115 115) 123)⟩,⟨⟨Z320,Z4670,Z320,Z320⟩,⟨(R u123 Z1405 123),Z6418,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2189,Z7598,Z2189,Z2189⟩,Z3326⟩,⟨⟨Z600,Z4904,Z600,Z600⟩,⟨(R u96 Z1560 96),Z6808,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2343,Z3618⟩,⟨⟨Z883,Z5185,Z883,Z883⟩,⟨(R u51 Z1775 51),Z7128,(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u113 Z2519 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4342,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1229 96),Z6166,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2023 119),Z7453,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3121⟩,⟨⟨Z353,Z4740,Z353,Z353⟩,⟨(R u96 Z1446 96),Z6566,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2231 123),Z7704,(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3394⟩,⟨⟨Z652,Z5023,Z652,Z652⟩,⟨(R u96 Z1602 96),Z6847,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2376 112),Z3668⟩,⟨⟨(R u51 Z946 51),(R Z5264 u120 120),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1843 u52 52),Z7296,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u119 Z2833 119),Z3885⟩⟩,⟨⟨⟨Z184,Z4438,Z184,Z184⟩,⟨(R Z1306 u73 73),Z6309,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2083,Z7500,Z2083,Z2083⟩,(R Z3182 u54 54)⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4775,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u21 Z1483 21),Z6734,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2261 48),Z7769,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3456⟩,⟨⟨Z736,Z5083,Z736,Z736⟩,⟨(R u96 Z1649 96),Z7061,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2410 48),Z3724⟩,⟨⟨Z1021,Z5422,Z1021,Z1021⟩,⟨Z1873,Z7322,Z1873,Z1873⟩,(R u113 Z2936 113),Z4046⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4536,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1355,Z6366,Z1355,Z1355⟩,⟨Z2142,Z7543,Z2142,Z2142⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z536 u9 9),Z4818,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1520 32),Z6778,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2311,Z3521⟩,⟨⟨Z772,Z5139,Z772,Z772⟩,⟨Z1730,Z7088,Z1730,Z1730⟩,(R u48 Z2471 48),Z3827⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5744,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u6 Z1933 6),Z7367,(R u6 Z1933 6),(R u6 Z1933 6)⟩,(R Z2993 u114 114),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z5915,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1955,Z7396,Z1955,Z1955⟩,(R u123 Z3028 123)⟩,⟨⟨(R u6 (R Z268 u5 5) 6),(R Z4574 u120 120),(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨(R Z1385 u59 59),Z6390,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u74 Z2166 74),Z7579,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4851,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1532 32),Z6786,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2318,Z3553⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5146,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z7098,Z1749,Z1749⟩,(R u112 Z2476 112),Z3842⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4250,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u119 Z1194 119),Z6106,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2009 119),Z7434,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R Z3075 u59 59)⟩,⟨⟨Z329,Z4698,Z329,Z329⟩,⟨(R u32 Z1419 32),Z6497,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2212 u59 59),Z7611,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3337⟩,⟨⟨Z621,Z4916,Z621,Z621⟩,⟨(R u32 Z1575 32),Z6817,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2349 48),Z3635⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5213,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1787 u33 33),Z7137,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u116 Z2674 116),Z3872⟩⟩,⟨⟨⟨Z151,Z4382,Z151,Z151⟩,⟨(R u96 Z1244 96),Z6254,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z7465,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3132⟩,⟨⟨Z398,Z4754,Z398,Z398⟩,⟨(R u96 Z1457 96),Z6590,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,Z7717,Z2237,Z2237⟩,Z3432⟩,⟨⟨(R Z667 u73 73),Z5062,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1607 96),Z6856,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2387 112),Z3697⟩,⟨⟨Z967,Z5277,Z967,Z967⟩,⟨Z1851,Z7304,Z1851,Z1851⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z3986⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4470,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1316,Z6322,Z1316,Z1316⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7519,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u118 Z3193 118)⟩,⟨⟨Z517,Z4799,Z517,Z517⟩,⟨Z1502,Z6740,Z1502,Z1502⟩,⟨(R u112 Z2279 112),Z7795,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3467⟩,⟨⟨Z746,Z5094,Z746,Z746⟩,⟨(R u96 Z1655 96),Z7072,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2431 112),Z3756⟩,⟨⟨Z1027,Z5536,Z1027,Z1027⟩,⟨Z1901,Z7331,Z1901,Z1901⟩,Z2965,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4204,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z5974,Z1148,Z1148⟩,⟨(R u118 Z1967 118),Z7402,(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u123 Z3035 123)⟩,⟨⟨Z300,Z4618,Z300,Z300⟩,⟨(R u123 Z1396 123),Z6406,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u74 Z2172 74),Z7587,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4858,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),Z6796,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2334,Z3561⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5157,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1762 u114 114),Z7106,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u112 Z2481 112),Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4282,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1206 32),Z6118,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,Z7441,Z2016,Z2016⟩,(R u123 (R u116 Z3087 116) 123)⟩,⟨⟨Z341,(R Z4710 u120 120),Z341,Z341⟩,⟨(R u32 Z1426 32),Z6506,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2223 123),Z7688,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3372⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4957,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),Z6832,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2359 48),Z3651⟩,⟨⟨(R Z932 u114 114),Z5242,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7145,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3877⟩⟩,⟨⟨⟨Z160,Z4398,Z160,Z160⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6262,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z7487,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3147⟩,⟨⟨(R Z405 u70 70),Z4760,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u21 Z1474 21),Z6626,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2248 48),Z7738,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3437⟩,⟨⟨(R u6 Z679 6),Z5067,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u32 Z1642 32),Z6882,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2401,Z3704⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5298,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u116 Z1856 116),Z7310,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u123 (R u113 Z2921 113) 123),Z4010⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4494,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,Z6349,Z1342,Z1342⟩,⟨(R Z2133 u73 73),Z7524,(R Z2133 u73 73),(R Z2133 u73 73)⟩,(R (R Z3233 u55 55) u59 59)⟩,⟨⟨Z522,Z4804,Z522,Z522⟩,⟨(R Z1513 u85 85),Z6764,(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u112 Z2286 112),Z3495⟩,⟨⟨Z761,Z5106,Z761,Z761⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7079,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2435 112),Z3761⟩,⟨⟨(R u116 Z1031 116),Z5658,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1920 u117 117),Z7350,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2973,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4214,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1162 21),Z5986,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1990,Z7410,Z1990,Z1990⟩,(R u123 Z3044 123)⟩,⟨⟨Z309,Z4646,Z309,Z309⟩,⟨(R u123 Z1402 123),Z6414,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u74 Z2181 74),Z7594,(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3322⟩,⟨⟨Z590,Z4896,Z590,Z590⟩,⟨(R u96 Z1557 96),Z6803,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2340,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5178,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z7121,Z1772,Z1772⟩,(R u112 Z2485 112),Z3862⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1218 32),Z6138,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2020 119),Z7446,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3108⟩,⟨⟨(R Z349 u67 67),Z4734,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z6538,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2227 123),Z7697,(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3384⟩,⟨⟨Z646,Z5005,Z646,Z646⟩,⟨(R u96 Z1599 96),Z6840,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2363 48),Z3663⟩,⟨⟨Z941,Z5259,Z941,Z941⟩,⟨Z1827,Z7157,Z1827,Z1827⟩,(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u120 120),Z3881⟩⟩,⟨⟨⟨Z165,Z4426,Z165,Z165⟩,⟨Z1302,Z6294,Z1302,Z1302⟩,⟨(R u112 Z2071 112),Z7493,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3157 u117 117)⟩,⟨⟨(R u74 Z502 74),Z4769,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1478,Z6707,Z1478,Z1478⟩,⟨(R u48 Z2255 48),Z7751,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3451⟩,⟨⟨(R Z721 u70 70),Z5071,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1646 96),Z7058,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2406 48),Z3718⟩,⟨⟨(R Z1014 u52 52),Z5306,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1864 116),Z7317,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u123 (R u113 Z2930 113) 123),Z4030⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4526,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u74 Z1350 74),Z6362,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2138,Z7536,Z2138,Z2138⟩,(R u123 (R u119 Z3248 119) 123)⟩,⟨⟨Z532,Z4815,Z532,Z532⟩,⟨(R Z1517 u85 85),Z6770,(R Z1517 u85 85),(R Z1517 u85 85)⟩,Z2303,Z3510⟩,⟨⟨Z766,Z5127,Z766,Z766⟩,⟨Z1723,Z7085,Z1723,Z1723⟩,(R u48 Z2457 48),Z3784⟩,⟨⟨(R u21 Z1044 21),Z5726,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1925,Z7361,Z1925,Z1925⟩,Z2985,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4230,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u119 Z1184 119),Z5996,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2002 u55 55),Z7415,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u123 (R Z3050 u115 115) 123)⟩,⟨⟨(R Z321 u5 5),(R Z4678 u120 120),(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u123 Z1406 123),Z6422,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2191,Z7602,Z2191,Z2191⟩,Z3327⟩,⟨⟨(R u74 Z605 74),Z4906,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1561 96),Z6809,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2344,Z3619⟩,⟨⟨Z894,Z5186,Z894,Z894⟩,⟨(R u51 Z1782 51),Z7129,(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u113 Z2520 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4346,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1232 96),Z6234,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,Z7454,Z2025,Z2025⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R u6 Z354 6),Z4742,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u96 Z1450 96),Z6569,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2232 123),Z7705,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3395⟩,⟨⟨Z654,Z5042,Z654,Z654⟩,⟨(R u96 Z1603 96),Z6848,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2377 112),Z3670⟩,⟨⟨(R u51 Z954 51),Z5265,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1844 u52 52),Z7297,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R u119 (R (R Z2834 u115 115) u117 117) 119) u120 120),Z3886⟩⟩,⟨⟨⟨Z185,Z4444,Z185,Z185⟩,⟨Z1307,Z6310,Z1307,Z1307⟩,⟨Z2084,Z7512,Z2084,Z2084⟩,(R Z3184 u54 54)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4778,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u21 Z1484 21),Z6735,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2269 112),Z7773,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3460⟩,⟨⟨Z737,Z5088,Z737,Z737⟩,⟨(R u96 Z1650 96),Z7067,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2411 48),Z3733⟩,⟨⟨(R u116 Z1022 116),Z5455,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7323,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u113 Z2937 113),Z4054⟩⟩,⟨⟨⟨(R u6 Z264 6),(R Z4538 u120 120),(R u6 Z264 6),(R u6 Z264 6)⟩,⟨Z1360,Z6367,Z1360,Z1360⟩,⟨Z2144,Z7545,Z2144,Z2144⟩,(R u123 (R u119 Z3254 119) 123)⟩,⟨⟨(R Z538 u9 9),Z4824,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1521 32),Z6779,(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2312,Z3522⟩,⟨⟨Z773,Z5141,Z773,Z773⟩,⟨(R (R Z1733 u33 33) u50 50),Z7092,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2472 112),Z3829⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5745,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u6 Z1937 6),Z7369,(R u6 Z1937 6),(R u6 Z1937 6)⟩,(R Z2994 u114 114),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4172,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 Z1134 118),Z5958,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1956 118),Z7398,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u123 Z3029 123)⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z4582,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u123 Z1390 123),Z6398,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2167,Z7580,Z2167,Z2167⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4853,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z6792,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2319,Z3557⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5147,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1756,Z7099,Z1756,Z1756⟩,(R u112 Z2477 112),Z3847⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4268,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1195 u85 85),Z6110,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2010,Z7435,Z2010,Z2010⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨Z334,Z4704,Z334,Z334⟩,⟨(R u32 Z1420 32),Z6498,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2214 u59 59),Z7615,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3339⟩,⟨⟨Z622,Z4926,Z622,Z622⟩,⟨(R u32 Z1576 32),Z6829,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2350 48),Z3637⟩,⟨⟨Z920,Z5214,Z920,Z920⟩,⟨Z1796,Z7138,Z1796,Z1796⟩,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u120 120),Z3873⟩⟩,⟨⟨⟨Z152,Z4386,Z152,Z152⟩,⟨Z1254,Z6255,Z1254,Z1254⟩,⟨(R u48 Z2041 48),Z7467,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3137⟩,⟨⟨(R Z401 u70 70),Z4756,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1458 96),Z6598,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,Z7731,Z2242,Z2242⟩,Z3433⟩,⟨⟨(R Z669 u73 73),Z5063,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1608 96),Z6860,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2388 112),Z3699⟩,⟨⟨(R Z984 u115 115),Z5279,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u116 Z1852 116),Z7306,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R (R Z2862 u52 52) u54 54) u55 55),Z3990⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4478,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u74 Z1336 74),Z6324,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2110,Z7521,Z2110,Z2110⟩,(R u118 Z3202 118)⟩,⟨⟨Z518,Z4801,Z518,Z518⟩,⟨Z1505,Z6741,Z1505,Z1505⟩,⟨(R u112 Z2280 112),Z7802,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3488⟩,⟨⟨Z747,Z5096,Z747,Z747⟩,⟨(R u96 Z1656 96),Z7073,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2432 112),Z3758⟩,⟨⟨(R u116 Z1028 116),Z5537,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1906,Z7343,Z1906,Z1906⟩,(R (R Z2967 u50 50) u57 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4206,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u21 Z1151 21),Z5976,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1972 u70 70),Z7403,(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R u123 Z3037 123)⟩,⟨⟨Z305,Z4630,Z305,Z305⟩,⟨(R u123 Z1399 123),Z6407,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R u74 Z2177 74),Z7588,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3317⟩,⟨⟨Z565,Z4859,Z565,Z565⟩,⟨(R u96 Z1548 96),Z6797,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2337,Z3579⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5160,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1763 u114 114),Z7118,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u112 Z2482 112),Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4290,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1210 32),Z6126,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2017 119),Z7443,(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u116 Z3092 116)⟩,⟨⟨Z346,(R Z4718 u120 120),Z346,Z346⟩,⟨(R u32 Z1430 32),Z6530,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,Z7689,Z2224,Z2224⟩,Z3375⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4968,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z6836,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2360 48),Z3654⟩,⟨⟨(R Z933 u114 114),Z5247,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7149,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R u116 (R Z2679 u115 115) 116) u120 120),Z3878⟩⟩,⟨⟨⟨Z161,Z4402,Z161,Z161⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6266,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z7490,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3152 u117 117)⟩,⟨⟨(R u74 Z497 74),Z4762,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u21 Z1475 21),Z6650,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2249 48),Z7740,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3445⟩,⟨⟨(R Z694 u10 10),Z5068,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1643 96),Z7053,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2402 48),Z3706⟩,⟨⟨Z989,(R Z5303 u120 120),Z989,Z989⟩,⟨(R u116 Z1858 116),Z7311,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u113 Z2924 113),Z4014⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4514,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u74 Z1343 74),Z6350,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2134 u73 73),Z7530,(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R Z3234 u59 59)⟩,⟨⟨Z529,Z4805,Z529,Z529⟩,⟨(R Z1514 u85 85),Z6765,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2287 112),Z3496⟩,⟨⟨Z762,Z5107,Z762,Z762⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7081,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2436 112),Z3762⟩,⟨⟨(R u116 Z1034 116),Z5693,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1922 u117 117),Z7352,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2978,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4218,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u55 55),Z5990,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1992,Z7412,Z1992,Z1992⟩,(R u123 (R Z3046 u115 115) 123)⟩,⟨⟨Z310,Z4656,Z310,Z310⟩,⟨Z1403,Z6415,Z1403,Z1403⟩,⟨(R u74 Z2182 74),Z7596,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3323⟩,⟨⟨(R Z591 u10 10),Z4897,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1558 96),Z6805,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2341,Z3616⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5183 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u51 Z1773 51),Z7125,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u112 Z2487 112),Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4334,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1219 32),Z6142,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,Z7450,Z2021,Z2021⟩,Z3109⟩,⟨⟨(R Z351 u67 67),Z4736,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1444 96),Z6542,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,Z7698,Z2228,Z2228⟩,Z3385⟩,⟨⟨Z647,Z5006,Z647,Z647⟩,⟨(R u96 Z1600 96),Z6841,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2364 48),Z3665⟩,⟨⟨(R u51 Z943 51),Z5262,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1831,Z7171,Z1831,Z1831⟩,(R (R u118 (R (R Z2783 u114 114) u117 117) 118) u120 120),Z3883⟩⟩,⟨⟨⟨Z179,Z4432,Z179,Z179⟩,⟨(R Z1304 u73 73),Z6298,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u112 Z2074 112),Z7494,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3158⟩,⟨⟨(R u74 Z504 74),Z4772,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u21 Z1480 21),Z6732,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2259 48),Z7753,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3452⟩,⟨⟨Z724,Z5072,Z724,Z724⟩,⟨(R u96 Z1647 96),Z7059,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2407 48),Z3719⟩,⟨⟨Z1018,Z5318,Z1018,Z1018⟩,⟨Z1866,Z7319,Z1866,Z1866⟩,(R u123 (R u113 Z2933 113) 123),Z4032⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4530,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1351,Z6364,Z1351,Z1351⟩,⟨Z2139,Z7538,Z2139,Z2139⟩,(R u123 Z3249 123)⟩,⟨⟨(R Z533 u9 9),Z4816,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R Z1518 u85 85),Z6771,(R Z1518 u85 85),(R Z1518 u85 85)⟩,Z2304,Z3517⟩,⟨⟨Z768,Z5133,Z768,Z768⟩,⟨Z1725,Z7086,Z1725,Z1725⟩,(R u48 Z2458 48),Z3823⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5727,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u6 Z1928 6),Z7362,(R u6 Z1928 6),(R u6 Z1928 6)⟩,Z2988,(R Z4106 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4234,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1191,Z5998,Z1191,Z1191⟩,⟨Z2004,Z7416,Z2004,Z2004⟩,(R u123 (R Z3051 u115 115) 123)⟩,⟨⟨(R Z322 u5 5),Z4682,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1407,Z6438,Z1407,Z1407⟩,⟨Z2193,Z7604,Z2193,Z2193⟩,Z3328⟩,⟨⟨(R u74 Z606 74),Z4910,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1570,Z6810,Z1570,Z1570⟩,Z2345,Z3620⟩,⟨⟨(R Z904 u17 17),Z5203,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1783,Z7130,Z1783,Z1783⟩,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z3869⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨(R u96 Z1235 96),Z6238,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2030,Z7458,Z2030,Z2030⟩,(R Z3128 u57 57)⟩,⟨⟨Z378,Z4745,Z378,Z378⟩,⟨(R u96 Z1451 96),Z6570,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,Z7709,Z2233,Z2233⟩,Z3397⟩,⟨⟨Z660,Z5057,Z660,Z660⟩,⟨(R u96 Z1604 96),Z6849,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2378 112),Z3680⟩,⟨⟨(R u51 Z955 51),Z5266,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u116 Z1847 116),Z7298,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R u119 (R (R Z2835 u115 115) u117 117) 119) u120 120),Z3974⟩⟩,⟨⟨⟨Z186,Z4446,Z186,Z186⟩,⟨Z1309,Z6314,Z1309,Z1309⟩,⟨(R (R Z2105 u9 9) u33 33),Z7513,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u118 Z3189 118)⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4779,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1485,Z6737,Z1485,Z1485⟩,⟨(R u112 Z2273 112),Z7775,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3463⟩,⟨⟨Z739,Z5091,Z739,Z739⟩,⟨(R u96 Z1651 96),Z7068,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2428 112),Z3735⟩,⟨⟨Z1023,Z5459,Z1023,Z1023⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7324,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u113 Z2939 113),Z4058⟩⟩,⟨⟨⟨(R u6 Z265 6),Z4542,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨Z1362,Z6368,Z1362,Z1362⟩,⟨(R Z2159 u10 10),Z7551,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u123 (R u119 Z3255 119) 123)⟩,⟨⟨Z544,Z4827,Z544,Z544⟩,⟨(R u32 Z1522 32),Z6780,(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2313,Z3524⟩,⟨⟨Z774,Z5143,Z774,Z774⟩,⟨(R (R Z1735 u33 33) u50 50),Z7094,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u112 Z2473 112),Z3830⟩,⟨⟨Z1095,Z5746,Z1095,Z1095⟩,⟨(R u6 Z1942 6),Z7370,(R u6 Z1942 6),(R u6 Z1942 6)⟩,(R Z2996 u114 114),Z4146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30155 ok30155)
