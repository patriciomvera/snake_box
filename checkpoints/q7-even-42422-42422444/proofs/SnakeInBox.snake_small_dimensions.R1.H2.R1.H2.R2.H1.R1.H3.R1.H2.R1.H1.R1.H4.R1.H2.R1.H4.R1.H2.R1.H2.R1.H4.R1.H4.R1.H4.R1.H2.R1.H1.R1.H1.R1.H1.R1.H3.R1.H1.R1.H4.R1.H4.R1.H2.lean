import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s38689 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3490133) (lf 9003074065242245660740) (lf 1138823)) (node (lf 1433647) (lf 7379535385880762466334) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 1117024657305698416) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642313) (lf 9002920913168100835342) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198713999) (lf 981902379597906006) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 783720901484331052) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 1044923634303172630) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011597586640) (lf 1107996566926999572) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 31887850700827) (lf 6198817661073102192664) (lf 31887850700827) (lf 31887850700827)) (node (lf 12685107373) (lf 8855419035764380090414) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 882796797234806822) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077753) (lf 9224110711864247484442) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3020234789) (lf 8043564128240474112028) (lf 3020234789) (lf 3020234789)) (node (lf 47284235075655) (lf 1116994970491748410) (lf 47284235075655) (lf 47284235075655)) (node (lf 14832853149) (lf 1126035157578367094) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 9002920925262728740900) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 9003074066341757288518) (lf 11208351879)) (node (lf 3288719405) (lf 8043708244528061857822) (lf 3288719405) (lf 3288719405)) (node (lf 5302214727) (lf 725164211931660302) (lf 5302214727) (lf 5302214727)) (node (lf 132506789159081) (lf 1107967979624251412) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11879456911) (lf 6862891436130552741904) (lf 11879456911) (lf 11879456911)) (node (lf 12282290327) (lf 9371909854331165917228) (lf 12282290327) (lf 12282290327)) (node (lf 119311307530437) (lf 882794047985975322) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867061) (lf 9076491721079005593622) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8043492070650799079562) (lf 7600878297068635340824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 1080962874937835572) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 891820487016497220) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979483) (lf 7453376403172240179226) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 127005875314855) (lf 9150422815860589019164) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 9372026963314640552008) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070927) (lf 6124994650483552600078) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 7748515307749944885286) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109962438312070) (lf 3383707) (lf 109962438312070) (lf 109962438312070)) (node (lf 16174686377) (lf 8855211866882985787432) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378695822) (lf 1157560353694859278) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68177238007884) (lf 909817289648668692) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 47830836387863) (lf 9371720687753653223440) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 9371765740242601426990) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587159) (lf 1098966830100152346) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440148023) (lf 8707610882799672016918) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915351) (lf 9150666008041444212760) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 981884782647132214) (lf 1564857) (lf 1564857)) (node (lf 121510733439179) (lf 1157552660871446598) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372076526007534436538) (lf 9003056027753991962650) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 101716168335525) (lf 9371909845535072895004) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270277) (lf 9150548944137946316878) (lf 14564270277) (lf 14564270277)) (node (lf 1056849) (lf 6125057700878335901710) (lf 1056849) (lf 1056849)) (node (lf 3490079) (lf 9076707902657212792870) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13758734493) (lf 954870334929666092) (lf 13758734493) (lf 13758734493)) (node (lf 133053390700690) (lf 8855355982071061905448) (lf 133053390700690) (lf 133053390700690)) (node (lf 14027432137) (lf 141301337702420) (lf 14027432137) (lf 14027432137)) (node (lf 8456634446) (lf 891820483057057812) (lf 8456634446) (lf 8456634446))) (node (node (lf 7896026205551422750854) (lf 9371900831738748370960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325083) (lf 918829989817319470) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631447) (lf 909817295487451172) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310323383) (lf 9076689879462610255894) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122608365592719) (lf 8855148809891132719132) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 927843786141843514) (lf 1630403) (lf 1630403)) (node (lf 8191345281055680184474) (lf 1157559258746617938) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243728959) (lf 7453367401470543560740) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 376876) (lf 9371720695450234617886) (lf 376876) (lf 376876)) (node (lf 129207314768011) (lf 1144030862041382996) (lf 129207314768011) (lf 129207314768011)) (node (lf 9445732885817342951584) (lf 9076545759876487626766) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408193) (lf 8560181070686570725444) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3539291) (lf 7748542346939895201862) (lf 1597579)) (node (lf 516143) (lf 7896044219945569435678) (lf 516143) (lf 516143)) (node (lf 130306155323589) (lf 88521021857818) (lf 130306155323589) (lf 130306155323589)) (node (lf 65978214719560) (lf 9003056021156922195982) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 113811198828687) (lf 136352529088632) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633159703) (lf 8043618180232095678508) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929206034056095482002) (lf 1098966829831716886) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1108000964973576212) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421711769747) (lf 7600770210677578252312) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 1080959576402952238) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 909818394999078950) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 7748380193164053757978) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11544101029) (lf 6862999529118679597084) (lf 11544101029) (lf 11544101029)) (node (lf 5772001351) (lf 9150503904843137646664) (lf 5772001351) (lf 5772001351)) (node (lf 1826911) (lf 738668406630416398) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 8707809048879858073636) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 8707908148962381332554) (lf 13356032135)) (node (lf 7583703085) (lf 7896161313535881281566) (lf 7583703085) (lf 7583703085)) (node (lf 6375989319) (lf 747686058359308302) (lf 6375989319) (lf 6375989319)) (node (lf 1080992019110232232) (lf 882790193923571732) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403111059) (lf 8043483056850111528976) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 9150666019036560490540) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 891801247240732698) (lf 134704470319301) (lf 134704470319301)) (node (lf 68177774944308) (lf 7305649325995941199894) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 8043618172539877081226) (lf 9371765728147973521432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 8855274924974350483510) (lf 17114325175) (lf 17114325175)) (node (lf 67626206978131) (lf 945863679390810145) (lf 67626206978131) (lf 67626206978131)) (node (lf 69277555056730) (lf 9002902905366661087258) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 819750800968704134) (lf 9371846795140289593372) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12101532535098593321028) (lf 8855365009061525962828) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 17114587351) (lf 9002686725987477143566) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 9076680881059448520742) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1663115) (lf 981891930814890000) (lf 1663115) (lf 1663115)) (node (lf 12282405011) (lf 7600842277067709333544) (lf 12282405011) (lf 12282405011)) (node (lf 7583965263) (lf 88521021014036) (lf 7583965263) (lf 7583965263)) (node (lf 132507057873101) (lf 1098968476816801812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47282624118807) (lf 8855220860888101011472) (lf 47282624118807) (lf 47282624118807)) (node (lf 12416524441) (lf 8043618181331607306286) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 1125988427864424474) (lf 65426781003847) (lf 65426781003847)) (node (lf 65978684325942) (lf 7305793441184017317910) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 34636696838159) (lf 6198817663272125448220) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 9372062982216054931510) (lf 1548473) (lf 1548473)) (node (lf 121510733373595) (lf 1157562556476244038) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 9224470999834437779482) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 128104984289447) (lf 9371927859933582409756) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 9371927887421373104206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1827025) (lf 7748371179367729233934) (lf 1827025) (lf 1827025)) (node (lf 3506473) (lf 9002956955159259398182) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112161730035850) (lf 1144021519950659638) (lf 112161730035850) (lf 112161730035850)) (node (lf 64325524299797) (lf 7896161319033439420456) (lf 64325524299797) (lf 64325524299797)) (node (lf 16174948497) (lf 141303619682324) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 1062957271447273492) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210772) (lf 9371927853336512643088) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 8043708253324154880046) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068487) (lf 945846090358997028) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957968363702) (lf 9076707893861119770646) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8191210140627843104910) (lf 6862945485923151052828) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 9371900854828492554298) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956382669815962) (lf 1157554862176436328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800639) (lf 9002893903664964468772) (lf 8523800639) (lf 8523800639))) (node (node (lf 7315267629) (lf 8043564129339985739806) (lf 7315267629) (lf 7315267629)) (node (lf 8634058123378647646346) (lf 9150666042126304673878) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990891) (lf 7748515294555805351950) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 9224263857341322543172) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 565269) (lf 3473761) (lf 9076707920249398837318) (lf 565269)) (node (lf 105015105872015) (lf 837756400431480862) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738501) (lf 141303082745889) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803303) (lf 693636807732150292) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600842271574581174410) (lf 6420151563962208682000) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639143) (lf 8043699245025388494892) (lf 12416639143) (lf 12416639143)) (node (lf 51132995624981) (lf 1125988427595989014) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846348531) (lf 6051225692985136201750) (lf 16846348531) (lf 16846348531))) (node (node (lf 102814874558603) (lf 9371657641756916432920) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341791) (lf 1144009971320455214) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 1157552658723962918) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456473) (lf 9076545766473557393434) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30239724216359) (lf 8043600157037493141532) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520135) (lf 9371873840927309676616) (lf 127007083520135) (lf 127007083520135)) (node (lf 6376087583) (lf 909805195020632078) (lf 6376087583) (lf 6376087583)) (node (lf 3457285) (lf 9003056033251550101540) (lf 3457285) (lf 3457285)))) (node (node (node (lf 13490266247) (lf 3375485) (lf 9003074072938827055186) (lf 13490266247)) (node (lf 11879702701) (lf 8855419026968287068190) (lf 11879702701) (lf 11879702701)) (node (lf 122609439695047) (lf 891801246435426318) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906726091) (lf 1044919782924828692) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161240211) (lf 6862900443329807499280) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 7600869301964008489006) (lf 3825639449) (lf 3825639449)) (node (lf 990910679573217476) (lf 909811795781828634) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136355885498580) (lf 8707601875600417259542) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10478164998020239958042) (lf 9371864807339775852568) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 7896134305132256542774) (lf 516153) (lf 516153)) (node (lf 67626341195851) (lf 1157552660737228868) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204578791643) (lf 8560199061995336056858) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1035927981531652230) (lf 8043708243428550230044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512069) (lf 8855419052257054507084) (lf 13490512069) (lf 13490512069)) (node (lf 17114587295) (lf 6125012664882062114830) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 8707755006783841157158) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11611021451) (lf 954870333855924252) (lf 11611021451) (lf 11611021451)) (node (lf 12550856851) (lf 9371729708147047514152) (lf 12550856851) (lf 12550856851)) (node (lf 5436448785) (lf 91270269943828) (lf 5436448785) (lf 5436448785)) (node (lf 131957302050988) (lf 891803990382395412) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 118208171532435) (lf 837748703850086416) (lf 118208171532435) (lf 118208171532435)) (node (lf 8254890043) (lf 9371783754641110941742) (lf 8254890043) (lf 8254890043)) (node (lf 65426780905495) (lf 747687706754334756) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 8707745990788493377558) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550798350) (lf 6715326497336932417564) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 900822188377571386) (lf 1515697) (lf 1515697)) (node (lf 122610245066907) (lf 1157554860163170378) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658419804) (lf 7453232293481722200100) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 128104984289445) (lf 1144000075715805212) (lf 128104984289445) (lf 128104984289445)) (node (lf 5235114059) (lf 9372062995410194464846) (lf 5235114059) (lf 5235114059)) (node (lf 1810641) (lf 9224110705267177717774) (lf 1810641) (lf 1810641)) (node (lf 3506477) (lf 9003056034351061729318) (lf 3506477) (lf 3506477)))) (node (node (node (lf 43432789811215) (lf 927853686511222860) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622757) (lf 9371927866530652176424) (lf 12416622757) (lf 12416622757)) (node (lf 6040485971) (lf 725164212468531222) (lf 6040485971) (lf 6040485971)) (node (lf 7584161873) (lf 945864778902454292) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563877015) (lf 1116971880747565072) (lf 14563877015) (lf 14563877015)) (node (lf 4094124061) (lf 9371873826633658515502) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 1157554857613033508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372058511608756486326) (lf 7231862351899992031258) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270365) (lf 6862963500321660567580) (lf 270365) (lf 270365)) (node (lf 46184589230149) (lf 9371909862027747311674) (lf 46184589230149) (lf 46184589230149)) (node (lf 6241869853) (lf 1157562558757945448) (lf 6241869853) (lf 6241869853)) (node (lf 140204578693311) (lf 7748524313849688014884) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 11879686309) (lf 8043591150937750011934) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710789) (lf 9372062999808240975958) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 7453376396575170412558) (lf 16577798375) (lf 16577798375)) (node (lf 3457353) (lf 9076707919149887209540) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1237127) (lf 3408241) (lf 9076743949046417866822) (lf 1237127)) (node (lf 104465417232526) (lf 8043699237328807100446) (lf 104465417232526) (lf 104465417232526)) (node (lf 1695823) (lf 88520215658510) (lf 1695823) (lf 1695823)) (node (lf 136904835915945) (lf 891795194289242132) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10035389090458612408334) (lf 9371630615761105649680) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 135802102669479) (lf 9371873825534146887724) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 738675009941438490) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056435) (lf 7453178242589612261398) (lf 2056435) (lf 2056435))) (node (node (lf 120407194820755) (lf 6715398552731947221016) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341871) (lf 9371864822732938641460) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 1125991177113255974) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 7748515301152875118618) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3624255527) (lf 7527109337371195686940) (lf 3624255527) (lf 3624255527)) (node (lf 8486466154191170060422) (lf 981894678251782216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523604047) (lf 1107963581577723918) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 9076897052742051069988) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490266265) (lf 3473789) (lf 13490266265) (lf 13490266265)) (node (lf 11879686313) (lf 9150666011339979096094) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728646) (lf 1157540562485264398) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 68727060930637) (lf 1125984577425457172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46731190542357) (lf 9371657637358869921808) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 7822239238048180518958) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269854716100) (lf 1157540563290570778) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136355885252788) (lf 7305658333195195957270) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 990895282853224602) (lf 963853891463200792) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056825) (lf 8043744286519220420662) (lf 1056825) (lf 1056825)) (node (lf 50033349713947) (lf 1157562556342026308) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052310303654074) (lf 9224281848650087874586) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10920724719606218145828) (lf 9371900838335818137628) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15638012103) (lf 9372026965513663807564) (lf 15638012103) (lf 15638012103)) (node (lf 761937) (lf 7748326143371455447054) (lf 761937) (lf 761937)) (node (lf 3522845) (lf 7748542329347709157414) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13758734475) (lf 963877533244899358) (lf 13758734475) (lf 13758734475)) (node (lf 102266796671122) (lf 837761897989619752) (lf 102266796671122) (lf 102266796671122)) (node (lf 14027448525) (lf 141300532297748) (lf 14027448525) (lf 14027448525)) (node (lf 8523751503) (lf 1062940778772611092) (lf 8523751503) (lf 8523751503))) (node (node (lf 7895918115861830975622) (lf 7896134284241535614992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091610) (lf 9150485876150976970798) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804250415303) (lf 882795695575695396) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775308983) (lf 7453376400973216923670) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 105014032031887) (lf 7600770212876601507868) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 9371864826031473524794) (lf 2105521) (lf 2105521)) (node (lf 120410684874907) (lf 1157562556744679498) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 9002758795676143108132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8560118009301034123428) (lf 8043537107742221467678) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129206509478091) (lf 9371909876321398472788) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105561) (lf 7748380186566983991310) (lf 2105561) (lf 2105561)) (node (lf 3359035) (lf 9224471006431507546150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42884040736783) (lf 963883583041880142) (lf 42884040736783) (lf 42884040736783)) (node (lf 16443154597) (lf 9372062974519473537064) (lf 16443154597) (lf 16443154597)) (node (lf 133605361361107) (lf 1157532866440626198) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279994892218925104) (lf 1126008766681628692) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 32437673631771) (lf 6862891440528599253016) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 9371900848231422787630) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 1157560355171254308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393785) (lf 8560027925209495666714) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319069) (lf 9371720694350722990108) (lf 1319069) (lf 1319069)) (node (lf 116561655931074) (lf 9371927876426256826426) (lf 116561655931074) (lf 116561655931074)) (node (lf 6241755165) (lf 1126029660020228204) (lf 6241755165) (lf 6241755165)) (node (lf 1153061709118423230) (lf 9076689887159191650340) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 130304812884133) (lf 7822239229252087496734) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 9372026973210245202010) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 9002902898769591320590) (lf 16577781927) (lf 16577781927)) (node (lf 3457357) (lf 9076743947946906239044) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 1204359) (lf 3539285) (lf 9076861041537218084932) (lf 1204359)) (node (lf 401455) (lf 7527109338470707314718) (lf 401455) (lf 401455)) (node (lf 13758980293) (lf 9372063014101892137072) (lf 13758980293) (lf 13758980293)) (node (lf 66528037642281) (lf 8560235084195285319694) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124955787) (lf 1080983770423492698) (lf 113810124955787) (lf 113810124955787)) (node (lf 65424767508519) (lf 9371729710346070769708) (lf 65424767508519) (lf 65424767508519)) (node (lf 8043744303020015894674) (lf 1157552657650221078) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011597390000) (lf 1126010965704917012) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 49480036745243) (lf 6420178589958019465240) (lf 49480036745243) (lf 49480036745243)) (node (lf 12685107357) (lf 981880384600621102) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 882796795087323174) (lf 5973401625) (lf 5973401625)) (node (lf 66528305946681) (lf 7231871359099246788634) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 28590255439909) (lf 8855220867485170778140) (lf 28590255439909) (lf 28590255439909)) (node (lf 47284235075655) (lf 9372062984415078187066) (lf 47284235075655) (lf 47284235075655)) (node (lf 14832804045) (lf 1157562559697469558) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 9076707901557701165092) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 9076861042636729712710) (lf 13355835527)) (node (lf 3288719377) (lf 8855364983772758523934) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 1157509776159227918) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835670185) (lf 1125982378402168852) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14026940559) (lf 7600761199080276983824) (lf 14026940559) (lf 14026940559)) (node (lf 16577388711) (lf 8855419034664868462636) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771155) (lf 882790198017556506) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528305913909) (lf 9224065673668950442006) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8043618172539944263826) (lf 7822239225953552613400) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 9372026952319524274228) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 1157533969039278148) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979451) (lf 7748524308352129875994) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127004935774343) (lf 837755300919853084) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874311) (lf 1117002667073142856) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587355) (lf 7305586271203111387150) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 8560172046994641551398) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109962438312080) (lf 3506559) (lf 109962438312080) (lf 109962438312080)) (node (lf 16174686353) (lf 6715398561528040243240) (lf 16174686353) (lf 16174686353)) (node (lf 999912930287337614) (lf 1125988427059118094) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68177238007852) (lf 945846087204503572) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 47832447000599) (lf 7600842263873569800208) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622761) (lf 7379535394676855488558) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254343) (lf 1157559254988521498) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 9002758787979561713686) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870927) (lf 1080947481775046680) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 9371927874227233570870) (lf 1564849) (lf 1564849)) (node (lf 138003542139091) (lf 1157554859894734918) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 9076843004048964386842) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11342766245) (lf 8855419025868775440412) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 963883578277150798) (lf 15638012101) (lf 15638012101)) (node (lf 106390194915959185433296928) (lf 7231862345302922264590) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 9224281855247157641254) (lf 3522847) (lf 3522847)))) (node (node (node (lf 94568470151306) (lf 927848737299611694) (lf 94568470151306) (lf 94568470151306)) (node (lf 1482805) (lf 9371864816135868874792) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 141302814277652) (lf 16174948557) (lf 16174948557)) (node (lf 8456634414) (lf 909834881834975252) (lf 8456634414) (lf 8456634414))) (node (node (lf 31337759301653) (lf 963849493416689680) (lf 31337759301653) (lf 31337759301653)) (node (lf 16845889723) (lf 9371864819434403758126) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164807) (lf 1157536165915082788) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 9224263832052555104278) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7010483411371519295630) (lf 9150296715071022415900) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1663171) (lf 9371873833230728282170) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675162) (lf 1108000967859552338) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833439) (lf 7748515306650433257508) (lf 8523833439) (lf 8523833439))) (node (node (lf 475180) (lf 6862972508620426952734) (lf 475180) (lf 475180)) (node (lf 8634058124478226456770) (lf 8855419057754612645974) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925351) (lf 9224119712466432475150) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 8707755023276515573828) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 8560199086184591867974) (lf 1597587)) (node (lf 385039) (lf 8043618172535514284062) (lf 385039) (lf 385039)) (node (lf 14027432133) (lf 141300398063649) (lf 14027432133) (lf 14027432133)) (node (lf 65978214719528) (lf 9003074035555431710734) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 6420178585566483398790) (lf 139651063988348) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437260579666835849238) (lf 9371783753541599313964) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1744981) (lf 1157559254720086038) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1126015363751493652) (lf 16846332147) (lf 16846332147))) (node (node (lf 102815008792731) (lf 7822131139562495524888) (lf 102815008792731) (lf 102815008792731)) (node (lf 851282596235411612) (lf 9372026949020989390894) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 8120901705) (lf 1157536166049300518) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955257345633878072) (lf 8560036932408750424090) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12080971941) (lf 8043591149838238384156) (lf 12080971941) (lf 12080971941)) (node (lf 118211393167559) (lf 918844283468480584) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087639) (lf 747675606019375118) (lf 6376087639) (lf 6376087639)) (node (lf 2105585) (lf 9002956954059747770404) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11342585991) (lf 3473785) (lf 9076843030437243453514) (lf 11342585991)) (node (lf 3288670225) (lf 8043735266125826129950) (lf 3288670225) (lf 3288670225)) (node (lf 5302181903) (lf 1157516373229092878) (lf 5302181903) (lf 5302181903)) (node (lf 1117020816129196200) (lf 891797393312530452) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1237139) (lf 8855139796094808195088) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 1080958476891324460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 1157533966220705818) (lf 134704738771141) (lf 134704738771141)) (node (lf 65978550091828) (lf 7453223278585886048278) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 1286173) (lf 8043618169236979400728) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 837769594571014198) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905995) (lf 945863684692525124) (lf 52232909905995) (lf 52232909905995)) (node (lf 69277555056698) (lf 9076689881661633511450) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 1035927981531660455) (lf 8043699236229295472668) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614661) (lf 9371873843126332932172) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038111) (lf 9076473702282449567758) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 9224254833649393369126) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10403045515) (lf 954870333587488792) (lf 10403045515) (lf 10403045515)) (node (lf 16308953269) (lf 7895990182247599030312) (lf 16308953269) (lf 16308953269)) (node (lf 5436465169) (lf 141297579147284) (lf 5436465169) (lf 5436465169)) (node (lf 132507057873069) (lf 1107975676205760532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615582834835) (lf 9371765723749927010320) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622825) (lf 8855274920576303972398) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 1157562553523453978) (lf 47834326425623) (lf 47834326425623)) (node (lf 69277219209270) (lf 7453367393773962166294) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 52228882882575) (lf 6346391615862070296604) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548465) (lf 1144014369366966326) (lf 1548465) (lf 1548465)) (node (lf 138003542139035) (lf 945866983227408458) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732019261) (lf 9224480007033692536858) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12416524455) (lf 9150666010240467468316) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9150666037728258162766) (lf 1663051) (lf 1663051)) (node (lf 2105567) (lf 8560027918612425900046) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 9076743931454231822374) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112161730035856) (lf 954870335869190202) (lf 112161730035856) (lf 112161730035856)) (node (lf 64324987297813) (lf 963862687556223016) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 141303753916436) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 1107993268392067092) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330573028833030774806) (lf 9150666003643397701648) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548349) (lf 8855364992568851546158) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 1157540563961659428) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957968232630) (lf 9224281846451064619030) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8191210140627843072142) (lf 7600815248872875294748) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5167980613) (lf 8043744288718243676218) (lf 5167980613) (lf 5167980613)) (node (lf 6241869909) (lf 1157559260223012968) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 9076680879959936892964) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7315234853) (lf 8855220868584682405918) (lf 7315234853) (lf 7315234853)) (node (lf 8634058124478159274122) (lf 1080981566635507798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925315) (lf 8560172033800502018062) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 7748542345840383574084) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 565285) (lf 3490145) (lf 9224281872839343685702) (lf 565285)) (node (lf 855780697969049742) (lf 9371783745845017919518) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906480325) (lf 134151224172660) (lf 15906480325) (lf 15906480325)) (node (lf 132506789404873) (lf 738672804676943892) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842271574581174406) (lf 6715299469142098378768) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639127) (lf 9371864818334892130348) (lf 12416639127) (lf 12416639127)) (node (lf 64327135158341) (lf 1157562553255018518) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 6125012669280108625942) (lf 16577880275) (lf 16577880275))) (node (node (lf 120407060603019) (lf 6715371531134182948888) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341883) (lf 9371765743541136310324) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 1157554857747251238) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456441) (lf 9224119719063502241818) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29689901285415) (lf 819740902410338332) (lf 29689901285415) (lf 29689901285415)) (node (lf 8486466157489772093634) (lf 8043744296414825070664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376054863) (lf 945833992576466958) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 9224416962136467374116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11342651537) (lf 3391869) (lf 9076861061328427384936) (lf 11342651537)) (node (lf 11879702697) (lf 9150566932148176764958) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 1157533965415399438) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 1062934181702746132) (lf 16846250187) (lf 16846250187))) (node (node (lf 1728659) (lf 8043492064049366286352) (lf 1728659) (lf 1728659)) (node (lf 8120639541) (lf 7822230230848925761582) (lf 8120639541) (lf 8120639541)) (node (lf 1098999269854716114) (lf 1157536165243994138) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136355885498548) (lf 9076536757075279380502) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 10478164998020239958036) (lf 7896134288639582126104) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516145) (lf 9371873831031705026614) (lf 516145) (lf 516145)) (node (lf 52232909840411) (lf 1157554859760517188) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578791611) (lf 8707773014585280905242) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1384489) (lf 927827293467426844) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 981896877275037772) (lf 14027399367) (lf 14027399367)) (node (lf 778333) (lf 7231817309306648477710) (lf 778333) (lf 778333)) (node (lf 3440925) (lf 9002902911963730853926) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13758505099) (lf 981891931620196380) (lf 13758505099) (lf 13758505099)) (node (lf 16308986039) (lf 7896026211044618059816) (lf 16308986039) (lf 16308986039)) (node (lf 7583965257) (lf 141298384551956) (lf 7583965257) (lf 7583965257)) (node (lf 1080994218401956012) (lf 909818389160312852) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 100615985488007) (lf 9371783738148436525072) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228341787) (lf 7600959373956556062766) (lf 4228341787) (lf 4228341787)) (node (lf 119311441748167) (lf 1157516374705487908) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 9002893895968383074326) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550765582) (lf 6862900449926877265948) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 9371846811632964010042) (lf 1515681) (lf 1515681)) (node (lf 138003676356811) (lf 1157559258209747018) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658419772) (lf 7748380198661611896868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416524453) (lf 6715371534432717832222) (lf 12416524453) (lf 12416524453)) (node (lf 6040420427) (lf 1144027563506499662) (lf 6040420427) (lf 6040420427)) (node (lf 2105565) (lf 7231871352502177021966) (lf 2105565) (lf 2105565)) (node (lf 3391797) (lf 9076843010646034153510) (lf 3391797) (lf 3391797)))) (node (node (node (lf 43433863553039) (lf 954875284275494988) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443187381) (lf 9150666016837537234984) (lf 16443187381) (lf 16443187381)) (node (lf 6040502355) (lf 1157509776696098838) (lf 6040502355) (lf 6040502355)) (node (lf 7584161841) (lf 1062958370958917652) (lf 7584161841) (lf 7584161841))) (node (node (lf 14564139161) (lf 1143993478646038544) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 7896161322331974303790) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 1098968476816801825) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 7305649328194964455450) (lf 2039929) (lf 2039929))) (node (node (lf 270361) (lf 7895981168451274506268) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 8855419042361449857082) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369941) (lf 1157559260491448428) (lf 8389369941) (lf 8389369941)) (node (lf 1153061709118619870) (lf 8560181053094384680996) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 130304007577765) (lf 6863008537417445982238) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625469003) (lf 1144031961553010774) (lf 59929625469003) (lf 59929625469003)) (node (lf 15638257863) (lf 7748524301755060109326) (lf 15638257863) (lf 15638257863)) (node (lf 3490121) (lf 9224281871739832057924) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1368199) (lf 3441009) (lf 9224317901636362715206) (lf 1368199)) (node (lf 855780697969049742) (lf 9371864810638310735902) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523139655) (lf 141296773791758) (lf 44535523139655) (lf 44535523139655)) (node (lf 128108608430249) (lf 909809593067159572) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035389090458612408334) (lf 5829873768000938803216) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12819292327) (lf 7896161321232462676012) (lf 12819292327) (lf 12819292327)) (node (lf 64327135043605) (lf 747686059164614682) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990867) (lf 7748326147769501958166) (lf 1990867) (lf 1990867))) (node (node (lf 120409073901723) (lf 7600842268271616311320) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 8855364995867386429492) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 1157562554328760358) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302006923448) (lf 8560172040397571784730) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100617059377319) (lf 7896044218846057807900) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 9371927884122838220872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6375989279) (lf 1125977980355641358) (lf 6375989279) (lf 6375989279)) (node (lf 3375377) (lf 9224480012531250675748) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92369178460294) (lf 3506557) (lf 92369178460294) (lf 92369178460294)) (node (lf 11879686289) (lf 1080950780309930014) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 1157552657113350158) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 747687700647411732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801155093) (lf 6862963493724590800912) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 7896026214343152943150) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1157552657918656538) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7453232285785140805654) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 9371909843336049639448) (lf 1302559) (lf 1302559)) (node (lf 1056817) (lf 8855401025763917086774) (lf 1056817) (lf 1056817)) (node (lf 67626072694811) (lf 909835987185123398) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052310303523002) (lf 8707809043382299934746) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10920940896786848227366) (lf 8043744272225569259548) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128107132035269) (lf 9372062994310682837068) (lf 128107132035269) (lf 128107132035269)) (node (lf 729169) (lf 8559982882616152113166) (lf 729169) (lf 729169)) (node (lf 3359007) (lf 8560199068592405823526) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11611119761) (lf 981891931754414110) (lf 11611119761) (lf 11611119761)) (node (lf 133053390700724) (lf 9371783751342576058408) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027448521) (lf 111061479538708) (lf 14027448521) (lf 14027448521)) (node (lf 8523751471) (lf 1098969576328445972) (lf 8523751471) (lf 8523751471))) (node (node (lf 7896026205551489900690) (lf 8043708236831480463376) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685107355) (lf 9371846805035894243374) (lf 12685107355) (lf 12685107355)) (node (lf 119311441649815) (lf 891802890870751265) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421719) (lf 8560181045397803286550) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 105014031999119) (lf 7822131141761518780444) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105505) (lf 7896134307331279798330) (lf 2105505) (lf 2105505)) (node (lf 138003407855771) (lf 1044950573076250706) (lf 138003407855771) (lf 138003407855771)) (node (lf 2089087) (lf 9076545771971115532324) (lf 2089087) (lf 2089087))) (node (node (lf 3959808045) (lf 6862963501421172195358) (lf 3959808045) (lf 3959808045)) (node (lf 129207314784459) (lf 9371927890719907987540) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777825) (lf 8560036925811680657422) (lf 1777825) (lf 1777825)) (node (lf 3506491) (lf 9224480013630762303526) (lf 3506491) (lf 3506491)))) (node (node (node (lf 113809185431687) (lf 981897981551394894) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025317) (lf 1144006672785571880) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410819158163) (lf 1157533965952270358) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507057856721) (lf 945866977925742612) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50029859676187) (lf 7895909108658213191704) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 8855401021365870575662) (lf 8389107757) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 1125990077601628196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 8707601877799440515098) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319065) (lf 6715398554930970476572) (lf 1319065) (lf 1319065)) (node (lf 116561924366530) (lf 9150666026733141884986) (lf 116561924366530) (lf 116561924366530)) (node (lf 8389369885) (lf 1157562559026380908) (lf 8389369885) (lf 8389369885)) (node (lf 1153061708849987774) (lf 9224263839749136498724) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15906218149) (lf 8043600158137004769310) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323595) (lf 1117012562677792858) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 9076689875064563744782) (lf 15503777959) (lf 15503777959)) (node (lf 3490125) (lf 9224317900536851087428) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1597575) (lf 3359067) (lf 9224434994127162933316) (lf 1597575)) (node (lf 3154436111) (lf 7600896314765679738910) (lf 3154436111) (lf 3154436111)) (node (lf 14832738507) (lf 1144046255204171888) (lf 14832738507) (lf 14832738507)) (node (lf 62129453998121) (lf 9002956941965119864846) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198697611) (lf 131954482577520) (lf 113811198697611) (lf 113811198697611)) (node (lf 65424767508503) (lf 819749698503360556) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 1062938032812687382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011328954544) (lf 1044950569250865172) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 49481915793435) (lf 6862900447727854010392) (lf 49481915793435) (lf 49481915793435)) (node (lf 12685058221) (lf 9371927869829187059758) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 1157532867514368038) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943288) (lf 7305658335394219212826) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99517413531813) (lf 783712105391308828) (lf 99517413531813) (lf 99517413531813)) (node (lf 5235081287) (lf 1144016568390221882) (lf 5235081287) (lf 5235081287)) (node (lf 14832803997) (lf 675618010907705358) (lf 14832803997) (lf 14832803997)) (node (lf 1056881) (lf 9224281854147646013476) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 9224471024023693590598) (lf 11208417415)) (node (lf 7583703087) (lf 927828392979054622) (lf 7583703087) (lf 7583703087)) (node (lf 6375989323) (lf 738678859104550926) (lf 6375989323) (lf 6375989323)) (node (lf 1117024664621465800) (lf 738675003700232212) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1450129) (lf 7822122127965194256400) (lf 1450129) (lf 1450129)) (node (lf 16577388695) (lf 981879285088993324) (lf 16577388695) (lf 16577388695)) (node (lf 121510330785989) (lf 1157532866709061658) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 6125057705276382412822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8043618172539944263818) (lf 7896026202248525037592) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 1144013269855338548) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 909834887673495620) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 8560181047596826542106) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100617059360903) (lf 9371783744745506291740) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101460473106039095364) (lf 9372062992111659581512) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 14967070879) (lf 7453160223793056235534) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 8707745999584586399782) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1171595) (lf 3539327) (lf 1171595) (lf 1171595)) (node (lf 8855234388183685070992) (lf 6862972514117985091624) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465229) (lf 1157562552718147598) (lf 5436465229) (lf 5436465229)) (node (lf 61579966644268) (lf 1044925280483049492) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 47832447049751) (lf 7822203192758487072784) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 7527109347266800336942) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907539) (lf 1107974029354909722) (lf 65427317907539) (lf 65427317907539)) (node (lf 69277286588502) (lf 9076545764274534137878) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 52228882915343) (lf 9372026936926361485336) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 1080963974449463350) (lf 1564833) (lf 1564833)) (node (lf 121510733439131) (lf 1157559257941311558) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084829) (lf 9224416956638909235226) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 128104447402149) (lf 9150566931048665137180) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638077641) (lf 9371909873022863589454) (lf 15638077641) (lf 15638077641)) (node (lf 1827037) (lf 7305649321597894688782) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 8560235097389424853030) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112160656195722) (lf 954870335063883822) (lf 112160656195722) (lf 112160656195722)) (node (lf 64325255864341) (lf 8855364989270316662824) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948553) (lf 141303082745876) (lf 16174948553) (lf 16174948553)) (node (lf 7516831790) (lf 945863679390810132) (lf 7516831790) (lf 7516831790))) (node (node (lf 48929945346069) (lf 9371909838938003128336) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001528610971) (lf 7822347324439237607470) (lf 138001528610971) (lf 138001528610971)) (node (lf 118211661586583) (lf 945846087204503585) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 8560199059796312801302) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191075032088930599054) (lf 711654511353249820) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1728707) (lf 8043735281518988918842) (lf 1728707) (lf 1728707)) (node (lf 9224371956933029609626) (lf 1157560358258262098) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523833407) (lf 8560172045895129923620) (lf 8523833407) (lf 8523833407))) (node (node (lf 475182) (lf 7600842271570151194654) (lf 475182) (lf 475182)) (node (lf 8043708269824413548682) (lf 981902374833176662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990887) (lf 7305793436785970806798) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 9002902928456405270596) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 106662426919046) (lf 3408225) (lf 8707773038774536716358) (lf 106662426919046)) (node (lf 3154436111) (lf 8855274911780210950174) (lf 3154436111) (lf 3154436111)) (node (lf 15906513101) (lf 141300800765985) (lf 15906513101) (lf 15906513101)) (node (lf 61579698176040) (lf 9076897040647423164430) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 7600770206283894702214) (lf 5756068777307456864272) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544570728486) (lf 7527172396562072010796) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 48933972369477) (lf 1107974029086474262) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 1099008059235991572) (lf 16443662547) (lf 16443662547))) (node (node (lf 102814874558611) (lf 8043492068447412797464) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 1116988373421981742) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 945847192018108454) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554793) (lf 8707610884998695272474) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12081004709) (lf 6863008536317934354460) (lf 12081004709) (lf 12081004709)) (node (lf 127007486189767) (lf 9371864833728054919240) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376087631) (lf 882783596853755918) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 9076743930354720194596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490069639) (lf 3506553) (lf 9224416983027188301898) (lf 13490069639)) (node (lf 7583703081) (lf 9371900839435329765406) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 882794047180668942) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117024664621220008) (lf 909811792090447892) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14161207443) (lf 702640715028725776) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 9372026947921477763116) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 909811792090505242) (lf 134705007206597) (lf 134705007206597)) (node (lf 68177573347380) (lf 7748371183765775745046) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 33537051025429) (lf 8855274908481676066840) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 9371846809433940754486) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195859) (lf 945863682545041476) (lf 67626341195859) (lf 67626341195859)) (node (lf 68177976049722) (lf 9224263834251578359834) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1035923583082487942) (lf 9371864809538799108124) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125765) (lf 9371900864724097204300) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587343) (lf 9224047654872394416142) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 7453376409769309945894) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624270987) (lf 963877532842246168) (lf 13624270987) (lf 13624270987)) (node (lf 12550840467) (lf 8855220874082240544808) (lf 12550840467) (lf 12550840467)) (node (lf 5436448841) (lf 90162369667092) (lf 5436448841) (lf 5436448841)) (node (lf 132507057627309) (lf 1125990074983677972) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118207768879251) (lf 7600896307069098344464) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622809) (lf 9150422825756193669166) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 747687700647411745) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538391) (lf 7748515298953851863062) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 52231030431767) (lf 6420178592157042720796) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548449) (lf 8043681238323460374586) (lf 1548449) (lf 1548449)) (node (lf 122610245066955) (lf 1157540566511796298) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727329366109) (lf 7231871364596804927524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15637749927) (lf 1080949680798302236) (lf 15637749927) (lf 15637749927)) (node (lf 50033081294923) (lf 1080977168588996686) (lf 50033081294923) (lf 50033081294923)) (node (lf 1826977) (lf 8707601871202370748430) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 9224317884044176670758) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1171471) (lf 981891933633462330) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136868) (lf 9371909852132142661672) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 49483795300435) (lf 137449758998548) (lf 49483795300435) (lf 49483795300435)) (node (lf 7584194641) (lf 1126007667169984532) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330573028833030774804) (lf 1080943083728535568) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094124085) (lf 9150512897748741242926) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068439) (lf 1044925280483049505) (lf 135804653068439) (lf 135804653068439)) (node (lf 9150697582724241866934) (lf 9002956946363166375958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1318945) (lf 7895963154052764991516) (lf 1318945) (lf 1318945)) (node (lf 5704851525) (lf 8855401027962940342330) (lf 5704851525) (lf 5704851525)) (node (lf 6241869901) (lf 1157560359734657128) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889951) (lf 9224254832549881741348) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 7315365933) (lf 9371729702649489375262) (lf 7315365933) (lf 7315365933)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 1990851) (lf 9002893891570336563214) (lf 1990851) (lf 1990851)) (node (lf 3375433) (lf 8560199085085080240196) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 142941075308564) (lf 3514795) (lf 8560235114981610897478) (lf 142941075308564)) (node (lf 104465417232550) (lf 8043681222930297585694) (lf 104465417232550) (lf 104465417232550)) (node (lf 15906611405) (lf 141303753916449) (lf 15906611405) (lf 15906611405)) (node (lf 132506789404841) (lf 747680004065902612) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600842271574514024582) (lf 7600743184681767469072) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16577405111) (lf 8855364991469339918380) (lf 16577405111) (lf 16577405111)) (node (lf 46734814781461) (lf 738675003700289562) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023667) (lf 7231817313704694988822) (lf 2023667) (lf 2023667))) (node (node (lf 120409073885339) (lf 7895963151853741735960) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 8043618184630142189620) (lf 4228309023) (lf 4228309023)) (node (lf 16711885015) (lf 1157559255793827878) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238745) (lf 7305793443383040573466) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3087335463) (lf 9371765730346996776988) (lf 3087335463) (lf 3087335463)) (node (lf 7896134315035445444742) (lf 963880279742267464) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523604055) (lf 1044913185855012878) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 9076861023945032040484) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490135185) (lf 3416479) (lf 9224435013918372233320) (lf 13490135185)) (node (lf 11879702673) (lf 981871588507598878) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 909815644944941070) (lf 122609439694991) (lf 122609439694991)) (node (lf 137454793089226) (lf 1098962979258581012) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 1946361877) (lf 8855148803294062952464) (lf 1946361877) (lf 1946361877)) (node (lf 3825541145) (lf 810743598760230958) (lf 3825541145) (lf 3825541145)) (node (lf 1098997070630109380) (lf 945840589646340122) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1117027414004367540) (lf 9224110709665224228886) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12684861595) (lf 7896161310237346398232) (lf 12684861595) (lf 12684861595)) (node (lf 499761) (lf 7896161326730020814902) (lf 499761) (lf 499761)) (node (lf 67626341195803) (lf 1157559257807093828) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578660539) (lf 9002920919765170602010) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 57727112241189) (lf 7896161312436369653788) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 9371927886321861476428) (lf 128107668906183) (lf 128107668906183)) (node (lf 778329) (lf 7305604285601620901902) (lf 778329) (lf 778329)) (node (lf 3473693) (lf 9076689888258703278118) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11611119755) (lf 878304192522305566) (lf 11611119755) (lf 11611119755)) (node (lf 16308953235) (lf 9371765736944066543656) (lf 16308953235) (lf 16308953235)) (node (lf 5436416017) (lf 107762944606228) (lf 5436416017) (lf 5436416017)) (node (lf 130307833036972) (lf 945847186716147732) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 118209782210711) (lf 9371864802941729341456) (lf 118209782210711) (lf 118209782210711)) (node (lf 8254906427) (lf 7896107279136445759534) (lf 8254906427) (lf 8254906427)) (node (lf 135804250415315) (lf 882795691481792545) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775440087) (lf 9076680872263355498518) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 87421577519247) (lf 7379409283991684235292) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105529) (lf 8043699252721969889338) (lf 2105529) (lf 2105529)) (node (lf 138003676356763) (lf 1107996569813041226) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658288700) (lf 8560036937906308562980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15637749925) (lf 6862945487022662680606) (lf 15637749925) (lf 15637749925)) (node (lf 6040436811) (lf 9150548947436481200212) (lf 6040436811) (lf 6040436811)) (node (lf 1810593) (lf 7305658328797149446158) (lf 1810593) (lf 1810593)) (node (lf 3359031) (lf 9003074048749571244070) (lf 3359031) (lf 3359031)))) (node (node (node (lf 43433863667727) (lf 1144026468625399884) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058213) (lf 1080956277868068904) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 1157516373765963798) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695729) (lf 1098987168514752532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878685320454294) (lf 5829873772398985314328) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 9150539919346505515054) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571222) (lf 1098968477689872420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393833) (lf 7453223280784909303834) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270353) (lf 8043555121041219354652) (lf 270353) (lf 270353)) (node (lf 954875284611965122) (lf 9150566947541339553850) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241820701) (lf 1108015261510713452) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118619838) (lf 8707755005684329529380) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 15906250925) (lf 7379517371482252951582) (lf 15906250925) (lf 15906250925)) (node (lf 12249124504285802504266) (lf 9150666044325327929434) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15638257831) (lf 8560181040999756775438) (lf 15638257831) (lf 15638257831)) (node (lf 3539273) (lf 8560235113882099269700) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1630343) (lf 3457393) (lf 8707908146763358076998) (lf 1630343)) (node (lf 104465350049934) (lf 7822347315643144585246) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436465227) (lf 725162012908371982) (lf 5436465227) (lf 5436465227)) (node (lf 136905372803273) (lf 945838390622994452) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1225023082331373585) (lf 6346382602065745772560) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 12819292311) (lf 9371900847131911159852) (lf 12819292311) (lf 12819292311)) (node (lf 102762974726248130400632852) (lf 1157516374034399258) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 8559982887014198624278) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868939) (lf 7895990173451506008088) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325111) (lf 9371909858729212428340) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 891820483057057825) (lf 14564368537) (lf 14564368537)) (node (lf 9445854496202495295672) (lf 9076680874462378754074) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 96218610196615) (lf 8043618171436002656284) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 8523603999) (lf 5682272792713718054926) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 7305793449980110340134) (lf 3408145) (lf 3408145)))) (node (node (node (lf 109961364504710) (lf 3539325) (lf 109961364504710) (lf 109961364504710)) (node (lf 16174686381) (lf 9372026940224896368670) (lf 16174686381) (lf 16174686381)) (node (lf 936862535504150670) (lf 1157554856136638478) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129722466349) (lf 882795691481792532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 8043555114444149587984) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 8855256906177794457646) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 1062938033081122842) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827109511255) (lf 7748380190965030502422) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 17044242358287) (lf 981868289972715544) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 9371909859828724056118) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072629275) (lf 1157536168196784198) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052309766652090) (lf 9076743924857162055706) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 10920940896786848227364) (lf 8855401011470265925660) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027399365) (lf 1144026463994871884) (lf 14027399365) (lf 14027399365)) (node (lf 1056857) (lf 9002704740385986658318) (lf 1056857) (lf 1056857)) (node (lf 3408159) (lf 8707773021182350671910) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13758603409) (lf 954870334661230632) (lf 13758603409) (lf 13758603409)) (node (lf 133053122248850) (lf 7527172394363048755240) (lf 133053122248850) (lf 133053122248850)) (node (lf 16174948559) (lf 141300800765972) (lf 16174948559) (lf 16174948559)) (node (lf 7583948847) (lf 1107976775717404692) (lf 7583948847) (lf 7583948847))) (node (node (lf 7896026202252887867526) (lf 8855364976076177129488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845873339) (lf 7600977388355065577518) (lf 16845873339) (lf 16845873339)) (node (lf 122609976631495) (lf 891802894830452772) (lf 122609976631495) (lf 122609976631495)) (node (lf 135805995245751) (lf 8707754997987748134934) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 122606218043535) (lf 7895918118056491204636) (lf 122606218043535) (lf 122606218043535)) (node (lf 9445588753034933305504) (lf 8043708259921224646714) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003407790235) (lf 1157552661676752978) (lf 138003407790235) (lf 138003407790235)) (node (lf 8523833463) (lf 9224119724561060380708) (lf 8523833463) (lf 8523833463))) (node (node (lf 3892690988) (lf 8043555122140730982430) (lf 3892690988) (lf 3892690988)) (node (lf 129207314800843) (lf 1080980467123880020) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105553) (lf 8707610878401625505806) (lf 2105553) (lf 2105553)) (node (lf 3522875) (lf 7453376426261984362564) (lf 3522875) (lf 3522875)))) (node (node (node (lf 96217938927759) (lf 963886881576763476) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702859460773) (lf 7600842279266732589100) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605361377491) (lf 909815645481811990) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856689) (lf 1062960569982205972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 50031738724379) (lf 8043483061248158040088) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 9150548926545760272430) (lf 8389107741) (lf 8389107741)) (node (lf 1777753) (lf 1157562554194542628) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 9002749782979330211866) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319057) (lf 7600842270470639566876) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1080966173472718906) (lf 1630279) (lf 1630279)) (node (lf 14832853205) (lf 1157560360539963508) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 7748542328248197529636) (lf 2105473) (lf 2105473))) (node (node (lf 15906349229) (lf 819742001921966110) (lf 15906349229) (lf 15906349229)) (node (lf 14027432139) (lf 9372063002007264231514) (lf 14027432139) (lf 14027432139)) (node (lf 1108013067185733798) (lf 9224263827654508593166) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3375445) (lf 9076843027138708570180) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 1204363) (lf 3391835) (lf 9224480030123436720196) (lf 1204363)) (node (lf 385063) (lf 7822257243650597011486) (lf 385063) (lf 385063)) (node (lf 15906480331) (lf 1144050653250683000) (lf 15906480331) (lf 15906480331)) (node (lf 66527500509225) (lf 9224317870850037137422) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955783) (lf 1144046259834699888) (lf 113810124955783) (lf 113810124955783)) (node (lf 65425170161703) (lf 9371765739143089799212) (lf 65425170161703) (lf 65425170161703)) (node (lf 8929206032956583854226) (lf 1157554856673509398) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445818463007429755056) (lf 1062964968028782612) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 49481915809819) (lf 7379409281792660979736) (lf 49481915809819) (lf 49481915809819)) (node (lf 12685058205) (lf 9150666020136072118318) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 1157533967026012198) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 7453232287984164061210) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 98967590600869) (lf 9371729701549977747484) (lf 98967590600869) (lf 98967590600869)) (node (lf 5771952199) (lf 8855355999663247949896) (lf 5771952199) (lf 5771952199)) (node (lf 14832738461) (lf 693632409685622798) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 8560235096289913225252) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 9224480031222948347974) (lf 13355901063)) (node (lf 3288702993) (lf 9371873817837565493278) (lf 3288702993) (lf 3288702993)) (node (lf 5302214671) (lf 1157515273717448718) (lf 5302214671) (lf 5302214671)) (node (lf 1117024664621465768) (lf 747682203089190932) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1712273) (lf 7895909104260166680592) (lf 1712273) (lf 1712273)) (node (lf 135802505322663) (lf 9371927868729675431980) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206611) (lf 891797393312587802) (lf 134705007206611) (lf 134705007206611)) (node (lf 68177774944340) (lf 7231862349700968775702) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 8043618171440365453450) (lf 819738703387082776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 8043618185729653817398) (lf 12819292319) (lf 12819292319)) (node (lf 51133398278219) (lf 1157536168062566468) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243499579) (lf 8707755000186771390490) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 127005875364007) (lf 8043681221830785957916) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593321030) (lf 1144024264971616328) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 14967038159) (lf 7748308128972945932302) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 9002893904764476096550) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1269899) (lf 927848735286345744) (lf 1269899) (lf 1269899)) (node (lf 12550856885) (lf 7379481348182792060968) (lf 12550856885) (lf 12550856885)) (node (lf 5436465225) (lf 82472029306900) (lf 5436465225) (lf 5436465225)) (node (lf 68177036410924) (lf 1062939679260966932) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 387339256781275159) (lf 8043564121643404345360) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 16711622837) (lf 7600896323561772761134) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 1157560354500165658) (lf 52232641470487) (lf 52232641470487)) (node (lf 69277286588470) (lf 9224119716864478986262) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 52231030431771) (lf 1143997876692549656) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 9372026953419035902006) (lf 2105535) (lf 2105535)) (node (lf 138003542139083) (lf 1157560357452955718) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084797) (lf 9076897047244492931098) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11879653543) (lf 981870488995971100) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 981897976786665550) (lf 15638143177) (lf 15638143177)) (node (lf 1827033) (lf 7453223274187839537166) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 8707809049979369701414) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112161729937546) (lf 963877534855512118) (lf 112161729937546) (lf 112161729937546)) (node (lf 33538661720085) (lf 9371873823335123632168) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027399313) (lf 134151224066068) (lf 14027399313) (lf 14027399313)) (node (lf 8456355886) (lf 1044942872669356052) (lf 8456355886) (lf 8456355886))) (node (node (lf 10330428900450345598996) (lf 981863891926204432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16845856923) (lf 7896134300734210031662) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164759) (lf 945846092506480676) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968363734) (lf 8707773012386257649686) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8191210140627843104918) (lf 9371657643955939688476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 8855392020763685584954) (lf 1613893) (lf 1613893)) (node (lf 9224362949183415074970) (lf 1157562557281550418) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800671) (lf 8707745998485074772004) (lf 8523800671) (lf 8523800671))) (node (node (lf 1417261) (lf 7822203200455068467230) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 9371927891819419615318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892547) (lf 7453367389375915655182) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 9076689904751377694788) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 303125) (lf 3440993) (lf 9002920943954426413126) (lf 303125)) (node (lf 97318524477583) (lf 9150422816960100646942) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 141302814277665) (lf 130306960629957) (lf 130306960629957)) (node (lf 65977744687144) (lf 9224470993237368012814) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 7600842263877932630150) (lf 5829855753602429288464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544570728470) (lf 9371846803936382615596) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 48933972369429) (lf 1157560354231730198) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007283) (lf 1126035154961088532) (lf 2007283) (lf 2007283))) (node (node (lf 120407060603027) (lf 711652312329994264) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341807) (lf 9372062977818008420398) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 1157540564095877158) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554777) (lf 9002758790178584969242) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1368103) (lf 7896026204447548293148) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8855365006862502707272) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523604059) (lf 891790796242714638) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 9224317882944665042980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11342651527) (lf 3539321) (lf 9076861044835752968266) (lf 11342651527)) (node (lf 7583703057) (lf 8043744273325080887326) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 1157532865903755278) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846266603) (lf 945840589646282772) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269907) (lf 9371648630159615164432) (lf 1269907) (lf 1269907)) (node (lf 8120639543) (lf 1144008871808827436) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 909815645750247450) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 8560027923010472411158) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 51129237069845) (lf 7896107267041817853976) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 9371864823832450269238) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 1157540566109143108) (lf 52232909905947) (lf 52232909905947)) (node (lf 69277487677498) (lf 7748542322750639390746) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1035927981128999046) (lf 7896134290838605381660) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147973) (lf 8855401037858544992332) (lf 128106595147973) (lf 128106595147973)) (node (lf 14966972575) (lf 6051225688587089690638) (lf 14966972575) (lf 14966972575)) (node (lf 3375389) (lf 7748524314949199642662) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624369291) (lf 878288799225069596) (lf 13624369291) (lf 13624369291)) (node (lf 16308986037) (lf 9150368779262130241576) (lf 16308986037) (lf 16308986037)) (node (lf 7583965261) (lf 90170758299668) (lf 7583965261) (lf 7583965261)) (node (lf 131957302051020) (lf 882796790993436692) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 118209782161559) (lf 8043618164838932889616) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 837765196524503086) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 747687708901818404) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672231) (lf 8560172038198548529174) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 86441664369572614550798358) (lf 6641539521041959993372) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 8855337977568157040698) (lf 2105533) (lf 2105533)) (node (lf 138003676356819) (lf 1157552661139882058) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366077) (lf 7305658340891777351716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11879653541) (lf 9372026939125384740892) (lf 11879653541) (lf 11879653541)) (node (lf 49483258363979) (lf 9372026966613175435342) (lf 49483258363979) (lf 49483258363979)) (node (lf 1810649) (lf 9076536752677232869390) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 8707908129171172032550) (lf 3457325) (lf 3457325)))) (node (node (node (lf 25840603766799) (lf 927851487487967304) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 981877086065737768) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5772050515) (lf 141304022384660) (lf 5772050515) (lf 5772050515)) (node (lf 7584194609) (lf 909835981346619412) (lf 7584194609) (lf 7584194609))) (node (node (lf 12416393367) (lf 9372026932528314974224) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 927837189072076846) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 1157552658589745188) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957162926262) (lf 6125057707475405668378) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270367) (lf 8043537106642709839900) (lf 270367) (lf 270367)) (node (lf 5704884293) (lf 963872583160873018) (lf 5704884293) (lf 5704884293)) (node (lf 8389369947) (lf 1126027460996972648) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889919) (lf 7453376408669798318116) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11068532865974057410596) (lf 6862999530218191224862) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59928820162635) (lf 1117010363654537302) (lf 59928820162635) (lf 59928820162635)) (node (lf 133056612319426) (lf 9224254820455253835790) (lf 133056612319426) (lf 133056612319426)) (node (lf 3424585) (lf 9002920942854914785348) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1171591) (lf 3539297) (lf 8707809067571555745862) (lf 1171591)) (node (lf 96768768655502) (lf 9371846796239801221150) (lf 96768768655502) (lf 96768768655502)) (node (lf 8707854109071898132676) (lf 141304022384673) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915977) (lf 882787994900283412) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187857) (lf 7895891089861657165840) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 927836089560449068) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 738678859909857306) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 7305604289999667413014) (lf 16846315731) (lf 16846315731))) (node (node (lf 102815008776339) (lf 9371720692151699734552) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341879) (lf 7527172400960118521908) (lf 8523341879) (lf 8523341879)) (node (lf 14564384921) (lf 1157560355305472038) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360888) (lf 7453367395972985421850) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3624206375) (lf 7379535384781250838556) (lf 3624206375) (lf 3624206375)) (node (lf 8486430125394151096454) (lf 9371909869724328706120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6376054815) (lf 1098956382188765198) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 9224434976534976888868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490266257) (lf 3441021) (lf 13490266257) (lf 13490266257)) (node (lf 16174686383) (lf 9371927861033094037534) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 1157536164438687758) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 1107970178647539732) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 711647914283483152) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 7600878309163263246382) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269653364932) (lf 945844442769276954) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706416484532) (lf 7231871356900223533078) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 14832345243) (lf 8043744270026546003992) (lf 14832345243) (lf 14832345243)) (node (lf 466993) (lf 9371900852629469298742) (lf 466993) (lf 466993)) (node (lf 67626072694859) (lf 1157560357318737988) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052310303654106) (lf 9076707896060143026202) (lf 1144052310303654106) (lf 1144052310303654106))) (node (node (lf 57727649128487) (lf 8043735265026314502172) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564270279) (lf 9150666036628746534988) (lf 14564270279) (lf 14564270279)) (node (lf 761945) (lf 7453178238191565750286) (lf 761945) (lf 761945)) (node (lf 3490077) (lf 9224263840848648126502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13758603403) (lf 927848736225869854) (lf 13758603403) (lf 13758603403)) (node (lf 16308986003) (lf 8043618178033072422952) (lf 16308986003) (lf 16308986003)) (node (lf 7583965201) (lf 141300398063636) (lf 7583965201) (lf 7583965201)) (node (lf 131957301805228) (lf 1044926379994693652) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 6715326495144419672198) (lf 7822347307946563190800) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8254873627) (lf 8855337970971087274030) (lf 8254873627) (lf 8254873627)) (node (lf 119311441748119) (lf 882795697723179044) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775440055) (lf 9224254824853300346902) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 105014032031895) (lf 7526983236581629083676) (lf 105014032031895) (lf 105014032031895)) (node (lf 1450145) (lf 918836586887086138) (lf 1450145) (lf 1450145)) (node (lf 138003407855819) (lf 1157560357721391178) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 8707610890496253411364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15637815465) (lf 7895963155152276619294) (lf 15637815465) (lf 15637815465)) (node (lf 120410416455883) (lf 963886876812034132) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 7453232281387094294542) (lf 1777873) (lf 1777873)) (node (lf 3424567) (lf 9076897053841562697766) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42884040622095) (lf 954876383787122766) (lf 42884040622095) (lf 42884040622095)) (node (lf 16443220149) (lf 9372026945722454507560) (lf 16443220149) (lf 16443220149)) (node (lf 118211795902611) (lf 882794047717539862) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722499121) (lf 1107994367903711252) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269787) (lf 6715317487938654404632) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 954858786836348974) (lf 8389107765) (lf 8389107765)) (node (lf 9076770979996205891734) (lf 1157559255659610148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440393817) (lf 7748371185964799000602) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319071) (lf 774704906136551452) (lf 1319071) (lf 1319071)) (node (lf 112163609419970) (lf 981886981670387770) (lf 112163609419970) (lf 112163609419970)) (node (lf 8389369933) (lf 1157560360003092588) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099733975230) (lf 9002902910864219226148) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12684992677) (lf 7600878300367170224158) (lf 12684992677) (lf 12684992677)) (node (lf 12249124504285802504260) (lf 1080983765658763354) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16577781959) (lf 8707754993589701623822) (lf 16577781959) (lf 16577781959)) (node (lf 3391821) (lf 8707809066472044118084) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 10134610055) (lf 3482023) (lf 9076843028238220197958) (lf 10134610055)) (node (lf 1450033) (lf 7896134291938117009438) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 1157507577135939598) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803241) (lf 1098960780235292692) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187983) (lf 6715317483540607893520) (lf 1187983) (lf 1187983)) (node (lf 16577454263) (lf 963864886579478572) (lf 16577454263) (lf 16577454263)) (node (lf 102762974726248130400518164) (lf 882790193923629082) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 9002704744784033169430) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6862900449933387776138) (lf 7379517368183718068248) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 8855419039062914973748) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 891820489163980868) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 9224254827052323602458) (lf 2056315) (lf 2056315))) (node (node (lf 127005338443943) (lf 8855274910680699322396) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964805) (lf 1080973870054113352) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070935) (lf 6051207674188580175886) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 7453367402570055188518) (lf 3440913) (lf 3440913)))) (node (node (node (lf 109962438246534) (lf 3359103) (lf 109962438246534) (lf 109962438246534)) (node (lf 11879653521) (lf 1144001175227432990) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378728590) (lf 1157559254183215118) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68726792233005) (lf 891802890870751252) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 30238650343447) (lf 774698309066784784) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 9150404811357684154414) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254355) (lf 1157554856941944858) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827109511223) (lf 8560036930209727168534) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870935) (lf 9371927857734559154200) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 8855419040162426601526) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357895706) (lf 1157540566243360838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1130536563082215610) (lf 8707908122574102265882) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 97318121824421) (lf 963856090486456348) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 8855401038958056620110) (lf 128107668906181) (lf 128107668906181)) (node (lf 729121) (lf 9076491716680959082510) (lf 729121) (lf 729121)) (node (lf 3440927) (lf 9002920926362240368678) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13758734481) (lf 878297596391964716) (lf 13758734481) (lf 13758734481)) (node (lf 133053390684306) (lf 9371846801737359360040) (lf 133053390684306) (lf 133053390684306)) (node (lf 14027448465) (lf 115459526115348) (lf 14027448465) (lf 14027448465)) (node (lf 8523472943) (lf 1125991174495322132) (lf 8523472943) (lf 8523472943))) (node (node (lf 7896026205551489900678) (lf 9371873810140984098832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 138001394393243) (lf 8855355985369596788782) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068499) (lf 1157533966891794468) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310323415) (lf 9002902903167637831702) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 122608365592727) (lf 8043492070646436053020) (lf 122608365592727) (lf 122608365592727)) (node (lf 1614019) (lf 8855364999165921312826) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029675210) (lf 1157554860700041298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243728991) (lf 7305793448880598712356) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3892690988) (lf 774706005648179230) (lf 3892690988) (lf 3892690988)) (node (lf 129206509461643) (lf 9372026969911710318676) (lf 129206509461643) (lf 129206509461643)) (node (lf 1712289) (lf 9002758783581515202574) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 7748524331441874059332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 113810124972175) (lf 1117009268907638868) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675520925860) (lf 8855220876281263800364) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605092909203) (lf 1157540563022135318) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507057660081) (lf 1098989367538040852) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738740763) (lf 9371648634557661675544) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 9371909855430677545006) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 882796790993436705) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077785) (lf 9076536759274302636058) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1351717) (lf 7895990175650529263644) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 9372026955618059157562) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853197) (lf 1157562559563251828) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 8560199067492894195748) (lf 1056895) (lf 1056895))) (node (node (lf 1062952877965025444) (lf 9371765731446508404766) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793849541) (lf 1144034160576266330) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 8560199055398266290190) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 9224416979728653418564) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p38689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ec3c3878b168e1e245a48601165a180c52a87cf10d202cc3c586510c9e00c48a0c059001944ee3c587cf2276194432784130f0e1e2c5a387891692180c52a8355069e45048a6c18504fd45063c3878916922d2c58986a11ac217642e984af1a6a2cdc24a8c68a2771e1c3c58b470f122d243008b2d0c0629542ff87cf10d217742ec865122760f24347913d8f120d641aa85ef0d6617ec0c281d8a2771e2c3e7864f0f0e2d1c3c48b490c022cb41b9868f0d611f3e3c3878916921e2c5a385d90ba60d6c1ac8355069e0d1c2f185e90c5e1f3c8a086b1227617fc301860114aa2cb40ec8037006206c410c8045209a02cc05784b10272104c032513b8f9e1e242f4862f22821ac434e85e30f0e18c431b878b0bb2174c89d86270c4a453425884130cae44f4597514d8f0e21a41a78347016609841748047228700c4006513ba276450c8a5c0b32099450e6a78d710f0e174c2e5855f1aba14dc5a147cf8f9e1a748a1514998d61bd463147cfa29205fc31886370f0e1e2c5a38b4b0efa174c0fd8a8704520bec0f787cf0f2620e43ac857b0ade26545a1913b222641328a4c5e90f121acc8a1514781fa45163928ccaa28718bc2f486370f0e1e245a4878b168e2d2c3be85d90ba645040bf81fb150e195c11482fb03de104c3e784b90f262cdc41c869f0ae61d628a0c355069e0d1c13f825d04b644fe05782e8a27b1e1c3c58b47089e2d2c2bb8789169221a43be85d306b60d3c358913d132a016c02a8139119602bc0ba822f04c2003408a810b22722d0c4ff89290b22143c2e188110f261e8404c806d227544f62bb877d0bb2174c1a7834702e20bf43ac883910761e4c3ca87f90f6e0fdc098836701ee12c41749060a2771e1c3c58b470bba172c1ac8347043210fc560865d166544e62ec835b06aa006407a51378d320b9c0578260a26b081c689513388423522838c68f20e144c60258128a25f0b9c08f512d86b20d1c0148023042544ae272839aa25302c4025800ca24f079c0f051258f0e16b42f049778c3e1c72177d12505e60bbc4bb512592e20bec4d1439b86c20e6a891d0ef026544862e58440a23f0d1c2e58168a23b0444086800ca237011c0335119860e445e0bc8138a22b170c3b5883f1015444e183911182f2043c09c510f86ca13ca886d0fd0ac1442e03980711205442634585ee824b14642594123824a001c09150f986be116c2d0910721f217841eb851906f51a1e3c58686a20f15f42bf837aa20b2424037891aa2071f8419e51018cd6199287fc25f0d361a3c25950f988b643e42f050fd8906121434b8564a1f70d7c1bc50f9875a10ea377c6350bdd1bae37585e50ddd43de0238062a1eb1a4437350f38f2e205a878c78f104d43be2e187b1106a2032876c19d0425204e3ca88130b851fee17d85770c7e07bc1fb87d1102a1fea41fc841107d43ae1eb8560a1d33e3c29c8f84a1cf147c38d50e585c61a6414d825aa1c718bc32a50e185c60a6c86fc69904c14376311871ca1b718bc32950d98c66105a67dccfb19fa0d7286bc6910bdd43562fa85ee98a718bc2f74c5198a2314c1ae50d380520032868c3ed00d5433e2fd85eea19b0c7c17450cb83ee07c41ae416382ee0c840b150c986be17ba863c4cb070d131e26384c10b851f6642087d8a18b02cc721439386c20e4a861c7810af60cf409987e1218320d43d850bf867a207440f87e4a17b1e043c28642a17720d440c50b986be0ebc1c950b78d2a17ba85ac20503c142ce3c5878717a6196c5e64ae1a0b22b82858c5d30b960d6c1a381190ac602b40b350af8ba6172c05980af0ac542b61ac8347042942ae10281e4a153005c04650a788320f52852c019007d428e272802701c1428621183d4a13f1e2c3c4909d8c4a426e1ce8384a1331a2c358507b86ca0e741d08d37002e41ec1bc505b89920e22822c78720b6411434c8736a12f12cc59b5083892611c2822d0450ba6172c841856106c6416c84ac6990bdd42263c59088a1270d8c201837aa08b416c3c385e52089424625d8472a11f006400646a58d4a11c2846c3af0c49422e10381e0a11310043275087841a0662842cd7d092634da841d05b21031e1c34b9045a08a1ce283fc1b5032d41f62108d46a0f711ec0065079813e005c83bc045011d41d61f683d2a0e71b0c587506b808a41aa838c78904f21aca837c42107a941663c5905d20b141ae011800c94e71e2c3c4878714f229cc32d8a4ea0b71e1c2f4862f0c66411439d905b0ba6172c2b08525031e0d1c1ac82150bd617a42f1906b040e0f540c7878b0f0e0d541a38419084e108461e8d43004641a41cd8d7709ca321c1558289157a1964560506ba0b614940c7834706b208541e9820720d541b6059800ca0d741740f050698f121e1c27186e6a0cf0114832c09f011d418e140906181660982041c5dd0b9602b401384e50736038421f80830019417e8268c32a0bb1e2c31e863f1611416e2e985cb0ac217a46a8820703c2079c0f58ce3016609840c482810366064a82cca810c7229fa82bc4210cc9415632c83d4a0a70a240cb50518156413e00f800ca09b17ac825c0452093005c0065047808a0032822c2cf2075410e3c48ab115da1a8457750418dce0a94279503f8c7a18fc5fb503d88420e2281dc20703c940e612386b2a06f17742ec838b0791) (ReplayFast.packedGroup 6 0x1e2c5dc822f02ea21d43be87e1067a00c488e800d16b204241888a1a84df1e243c38bbb0a1e0acc5de82f70f162ee422b822f02ea05fc3be85cb06b60d1c13787d30f1a1e743d387e1013203a419e806d017a05240b58a1a968f0f0c25c4b338f161e242fa81c50c4d2cbe280870a965b1e1c1ac8347042a34541038ae296271e2c32b81fb165a18dc3c38bb90bba174c2e5835b06b20d3c1a3864f0c5e18c458989ad027202bc8268219087e2b8c32e8baa965b1e243c38bbb177a0d541a7869d0d4209fc58c47b18f6220d43d34b138f0e2ef43be85d30b960d3c1a381710af60bf43ac883b0f2a1edc09880f705d215945ac80fd176920763c9881c950f0d541a7827e94ab0d641a781fe93ff1e2c3c48627007218924cac78b0f1235ac67b81d50c5920ae38583a910561fc640f87f0919707ec328481b805600323e7c021001900be3c587890f0e1df42ec85d316962d1c5a48b33165a114c285860114aa00bc3e78a87045218ec33c881b0f1e1fbc434c8cb075120ce0bf827e8f9f1e1c017878b168e1e245a48b33165a18043e78b4b06aa0d3c43486a1162620cc59786391ad209fc3c58789030a18b2465c367097120ce3c38789169220cc49482b902e62ccc596850b0f162d1c229806100be2654465822f22d21e743cf87a10f1a1e3c3c987b10f521f94408916301d51f2e3cb87ca90d31e1c41989ff125120ce419802f14aa2ccc3c388690bb2174c25c915100b20dda419c02f0f0e1e2c5a3878916922ccc59686010f9e2d2c1aa834f150e18ec6b48d730d422c4c13f881983aa0622017c7870f162d1c3c48b4916662cb4300850b08a62d2c434877d0bb2174c1ad8355069e1a7401786250bca1acc8b28a87045218ec17d86791032206c3c6878f1066209c3ac870b0af615bc15c8995168624a409c911301ea044c8475165805e1e243c58b330c4a1794359862d0f9e0d641a79161830a07fa4ffc7870f162d1c3c48b4916662cb4300850b08a61df415c870b104e1e3c4ff81730f3e265402d88cb045e02724ffc7870f162d1c3c48b4916662cb4300850b16961df48ad89ff0c72232c02f8b2ea2a317641ad835501ea44e459ec0ab001900be3c3878b168e2d2c3e7878916922ccc59686011ad218e4597863b150e1a7428588690bb20d6c1aa805f00c201644658995005e27fa59bc0ab211d29563c38b3310d20de43c38b4b0f122d2459b869f0f162d1c5998b2d0c021f3c1aa834f22c22cbc8b591651ae618ec543805f00c2232c4ca8b3d056e0acc8a88a54a2d7174c2ee87cf0f0e2d2c3c58b4716662cb48b08b2f082e01243c48b490c0221a42ec835b06aa35a431d8a8700be01844658995167a00be15b82b914aa24a4017800d015603d28b2c78b0f121ac42f28624a2c318e41b48d3293ff1e1c5a582fd0af61e2c5a38457045e05d43c48b490efa0d6c4ff4b3d8f0e2d2c17e857b0f162d1c22b822f02ea1e245a4877d06b61a7c28389ff8e162094413878d0f1e1ec43cf880f026202642e180f7028a01b488f89fe96671e1c3c58b470f122d248b0860314aa17fc3e78b4b0efa45948b58039006e24a446581730a1e115c8b68b2f0aee18e404e879d0f3e1e843c6878f0f261fdc3d4881107ee0fd407585c306ce10945999037167a1bac2678d76a2db1e1c3c58b470f122d248b0860314aa00dc4658039125200c48b5916522d945c6027800ca2db1e1c3c58b4708ae1e245a4850f02e621a42e9835b069e02743ce879f0f421e343c787930f621ea43f2881101d6458c4ca80570272459e057800ca2c702f43c38b4b0efa172c1ad83470af60bf42e18131067a053407b816713fd45863e787870f122d243c58b47169621a42ee85d90ba60d6c1aa91670c7618e45438b2f22e245b48b184170092017c03088cb132a05d4117857b05fa45a43ce878d0f6204c48b084b10a02143c59e892908ee423c07a51718f0e1e248b58b48a2df0614313516d8f0e1e245a48b370a0e2d2c34f877d0e16209c3c7879f0f162d1c8b38639165e18ec543916522d3017c465909782ea425a8b3c7cf0f0e1e245a4878b168e2d2c3be8d69077245948b3881b0f1e209c8b59169166e1a7c283870aa2d31e1c3c48b490f9e45ac6b483b907861e2c5a3916522ce206c3c787c51a6645a428789290072295400981bca2d70adc15c8a55007224a28b4c7cf1ad20ee41e187870f162d1c8b2916710361e3c413878916921df42ec85d30e161a7425c51678f0e1e2c5a3877d0bba172c33c844908ae2ccc465809f08814596116822f14aa00dc46551638f9e1e1c3c58b4716960dcc5978639078635a28b0c0f70f0e1e245a4878b168e2d2c3be85d90ba60d6c1a784b902721a744ca870b22b6209c31d86390f1e2a1c597879f00be232c8aac22f212f115c04e47cf8f9e1e1c3c48b490f1617642e9864f22aa425c283850b166e2cb41b984b0a2bf14f46a6515d845e115c33c513b85ee1d6284bd1550f161f3c32786510f0e425c89d8061132944ee89d86370f0e1e245a4878b168e2d2c3be857b05fa1d648ad8833066e0adc15c878d14aa24a440c86790072114c59650978f0e1e245a48b4b0bb2174c34e869f212d456e17e857b0e161d648acc82522af20d441951558f9e1e2c32881e70d3602cc1309153859e078a8a8d14d1625453e1b983c8a277)) (q (ReplayFast.packedGroup 6 0x1eac40f87c6965b05cc59649ad8f0e1e243c58c030bb2172c64784f513592f3e3c484a917431a343584b3d81522c2e023800c955b0cf407587e30f5320a43d448ef900210a43c3878b110e003446ac5cb06b60d1c05580af02cd1ec64e7857b016e2ee43d880e890030d6c0228aac8f27174c1ad834f021204e23c7c4290f161e1c4438793167a1e2c3c3835b06b20d1c0228047179e084c88f8b0b147a01bc477805300a208a432b88d50f1e344a3c9c7870f161f4c4a2879317422f3c2148887001a30143c48c030ba60d6c1a7912116461a844008c69016e02bc8bdc139139d20063e987930f0e1e2c4a28ba1179e10a4443800d22421e24359878b0f0e17642e58355068e1a2434682ab09ea2002890c78b0f0e172c1ad8347049202bc0178167017e28f2876c0bf005d2f3e3c3878b180a174c2e5834f068e01140238049185641141748565188a2dfc3928bf897431e4c21487870f161f4c4a288870b960d6c1a3806d02d628f405f813d005e2e8400680470f1e32725d0c78b0f0e174c1ad834f049202bc5918139189602dc4e74a77877218923c7c78b0f0e0d641a3806d0f1d1e4e8568c750f0e1e2c1038b0a885310a400b87870f121e2c6018359068e006c016802b143618b461d8d110f1f084c1028b0a88531e1c3c58359068e23bc53b80170032007400d80311742115421485ff0f1e086c585478f8f0e1e2c2e5834706b605ac51e878918061f4c4a282b90a1e05cc3be822300de027460f879f22f61e3c35d88270e1110a63c5878700360d641a3801711de29dc0188ba108aa084c585801d0bba44848b48a770f0e1e2c477878918061f4c4a2850f02e630143be8bcf21da2c2c03982231866026421484210f4230dc3c98403102208a42bb85c2a1db0d641a390ec94ef1e1c3c588ef14ee08ac3e98945000600043c48c030572143c0b98c050efa17742ec85d30b960d6c1a78347002e006400e801b008605ac51e9181013a1e7c3c787a9104e03ac8bd80c1017e1aec5f6802f0e121c1c27985ff0d3e1a841e48bdf16460dcc23a824700ca04a409c51818f0e1e2c2ee85cb089611045e7517f82e603b404e917d8f5220a43cf517b8f161e1c2ec85cb06aa0d1c27c82ab10032fb4061802e8f2b1e5440047d3a27245d40559175017a1e2c3c388870f12174c2e5835b001a011402380490fa6447c4e78a3d22ee45e4145802f019e2fb42cb917b01f603e45fc8b7f0ac2091c34d86b2a2f71e1c3c58c0505fa15ec0b8877d069e0d1c09887af0f6e1e643ca87bb1076053c3aa83110e3e0ba45bf428b8f0e1e2c60282fd0af605c43be85d30b960c5414581310f5e1edc3cc87950f7620ec0a787550b221c7c2b28bf885170c543c387890f16300c1578c0505fa15ec3be85d30b9603ec5fc85650e3e41143aa828b10621f5642087d4a2f31e1c3c58c0505fa15ec1ad911f147a02f43c48c030efa174c2e58cc3187e03ec0a18bf90aca1c7c82287551a2a20c41508799005e1f54157828aa2ef1e1c3c5835b223e28f460288870f12300c2ec85d30b961a7434f86a117be2c8c259869b22ee038424482a1048e15945bf904501f232728bbc7870f160d6c88f8a3d0bba172c23a84e517f210ec07d8bcf184632cc2118caa8fa7174c1ad834f0fa545d61ad83550bb203d28b9c17101f61644877d0ef026145b6416916b902a1eb2112c2250cf145a689d9163074245961038d10a2c7081c683513b840e341285dc04d0f9d33de6a084211a9d2eee15486e897730bf40994bb58d4244ea5d6c6250062189a531c78b0f121ac42f4865094371e2c3c38a1b0c02298a50dc78b0f0e286c5d04bab8b8605445c6cb4710152d662e187a91052203a5a4c7930f412d1e42087ba965b03b43d8813296330a043654b138386062a571c43f07352ab6023911e9527014400649319a86357c2648d7691ab1e2c3c388d512623012531c60714ed297e69b83f11aad286e3018a5e935b1b045f6439f8f0e172c1a3835b02d628fc3c48c070efa17742ec83c9187634c46a08c83174e052c1cf85c30e1643c440749318c7a2aba46ac78b0f0e18e431f8aac90eb02fc3608c8e845308a458987870f162ee45de88750c7629545494875962608a4678800f18c920961e183768fc31e2c3c485f5039a189a3c6c475025109be3cb87a484db04f461d422984520624838826d03ce1e243c38bbb0f162ee41148a630c062c4c43a8bbd04de1e346b487431ae21f844128ae306b20d1c10a8219004201140d78249001920963c4878717761e2c5dc822914c6180c100820b040e30ec688802103591f863c385e30bca1f368a987388f1b1e1c3c48bbb177a09bc34f8bad0f161e24114862d0bb2174c5a3426f8f121e1c5dd878b177208a453186031ad62ccc596426d831608a60bf87870f122eec5de878b17721df41378b8d0a16114c30082291526061458c86a105ee0acc385826d10491ae63c485d90ba61acc35c868d096108a6114863b05f607bc33c90bb0f9909be0bf8787177a1e2c5dc803711aa05d41178457013a1e743c687cd04de2c640c28a930c760bec0f7426f8f0e00e4498803711aa1e245dd8bbd0d4209ba3e9c047027109be3c4878717760acc5de82f702fe174c1ad834f04de02dc4d68139008e1f84136c78d0fa609b23f0c7890f0e2eec1598bbd05ee) (q (ReplayFast.packedGroup 6 0x29ec3588175045e115c15b84b1013a02b43d1800d102a01143e4821303761e361038b108d7309b42ff869d0f0e1e24603828b0efa05cc15c850f0e16209c414879f0d721c168aa88f28d731e1c3c48c070a1e0ae40b9869d04da17fc3be870b105a20543d680eb017a133c1dc878b06b617642e58347013e00dc0b58627147e17c406084f917e5133e13687e10f0e1e24145878b0bba172c1ac83470c4a17cc35c803d013e110426746b98f0e222c14585dd0b960d641a391510092011421c84cf84264632263c787128e222c1ad85d90ba60d3c59e813913a202e45f084b1015a1394006880101b10e7e34486e684db0e7c1a785d306b609b409c80470f0e222c8b3439f869e174c1ad826d0272011c34e87870f12301c145877d0b960d1c0019139128e05cc15c801d0032005c0b58a3f098e2e9c22986011056318c6418367018202fc35c839f0e0a2fcc5a5849917c2091c3c644c7803200743c38789180e0a2c2ee85d90b960f240188bcf14f613cc301917a84db1e1c3c48c0704da44e44a382b9000600044e8869d05161df41ad85cb068e007400c801702d628fc2638ba70c0220ac6318c8318760d9c05c80c1027a1c145f08bf3197611d409044c78bba176426383c884db133c3c389d102e21a743c48c0711160a2c3be85d90ba60d541a38b2f0572143c13686010c062e9c53d803711e608bc22b917f013a02e43d187a117c2205440f84b1105a1eac38380eb0d7602f4059800d100228fc06080bf17e62d2c81b82ab033646365e9847b8cba2c42136c7870f12301c597850f0572133c4e881710d3a222c3be835b0b960d1c63187050e1602e44168be1102a1eb407580bd04da0034058847b02ce32ec5ff80fb147d09b63c38801008e011451f826d1975462e0259048965f133c3c389d102e21a743c48c0705161df41ad85dd0bb20d544a380f523160f2401a803911e629ec11784570c060adc04e87050f46139440a8bf3105a2cba8c5c787099e1e24603828b174e18048c0cc63002234c2382c7870bb2174c258918117c1133e3c389d102e21a743c48c0705161df41b384cf174e114c300850b10560ea419b82b705721fbc53d8947105200cc3cf809d11e5133e3c389d1098f1e1c3c48c07098e0adc15c8a7b0072251a263c3b1179e1a743c38789180e0a2c3be85d90b961c144a3850f098e180c53d803711e608bc22b918d0e0e1aec2788bf3099e2ef41b98be1017231848c58c58899f05c42bc809d0f4a1e843f5881f102e1eac2e184cf01d546361458457045e05c48c644c78f0e1e246038705128e143c1d88bcf02e21a74145877d0bb2172c6318d5d0e1602e4413882d17c220a440a8373101e1eb45de80eb089e15e405e84c709e62fca382c3b1179e05c434e87870f12301c145877d006a00e44798a7b045e115c3018d5d1a82462c382918d904e20a43cf809ca3171e1c2ec85cb0d76462626484f117e520ae22986010a1620aa8c0cc631a6212546ae517b9a82357464184cb17e545e634491778be217ba30dc61b0bdd45b62ee85cb087d43b60f58cee977315ec5dc90ed0eb1456627280d8a28f070c0c4514586c20ec41bb512182e60ae428780e922da1c2a876c83b0f6f20543db50bf8d1217ba645c3b100812c8e3c585e30bf617cc3288d110cd6344a4d2cb231392269407f896696472c8c50980fb16f1312e3358cba983742bc0064c0581fe332a3e1c7870ba6172c2b285610c5e1a5c39c47978f2e1f0a601c603056e2f7e85f867896ff0ec401f4a5b85161e243c38b830c06296a591c0fd01f228da4e7c1c30359261e3c389cf130d28f616b81e2939f1e1c5888b05228e2b424d6c0fd1995251616b8ad091df0d841d88378910f0ec401e47d38bb2172c27a84f30bee0e5a3d8c2fd0af61d548ac87068f330d3c1a3863305d11e3e27382a50dd510a62ec835b06aa033407a428b8f0e1e2c602878918061f4c4a281730a1e0ae41458b230f1e1ec43c787870f1623bc51e84290fa625140b988870ba60d6c1a7813901ee011c88e89ad001a2dfc418810f06221e645fc87bb0b22053a4d6c7870f1630143c48c0305162c8c35082f70852221c3be8047223a00345bf810f17f215bc392875490eb05cc2bd80b717711e3e3c587870fa625144778a3d01822fb405e828b16461e3c21488870bb2174c2e5835b069e461427a80b3001a0114023917b016e312c09e8c1a85171e1c3c588ef147a1e3c214878918061f4c4a282b90a1e301444385d90ba6172c1ad834f230a21d434789ad001a011c09c89cf0af60bf459680b917be0a2c05e80c1017e2fb401784f508ea091c5fc873b16fe03ec8a2428b8f0e1e2c1a785d306b610a444387d3128a1e3c8c28875135a00340238139139e012434e88ef147a0a2c01782a1048e31cc07c8b7e935b02ac0598249224226b401748758f0e1e2c4778a3d08521f4c4a2888710ea45dc00680ab049243b464551778f0e1e2c4778a3d0ba60d6c1a78045008e012461f8139198604f44e79179191521d63c7918523021e1c3c588ef147a10a43e98945180a221c3c48c030bb2174c1ad834f0d3e2f7c25980b3001a411c02380490272273c8bb918701f203ec5bf8bf9048e11d4017887517d9461e65d86f5198d45268a48c68a30b1e243c385f90546460e34a86e8a3031f843c747c78372) (ReplayFast.packedGroup 6 0xba41ac8bb300da086481b8055130d40de0239036a23b1e1c54c878b152a196c53e5037976640dc2f285e30f0e301439b852520e7109c1ea4c0586b201b41a38219069e0ba4602842704162b1a602c3cb0ba6172c2b2835b00da447c3c3820b084e288c5788aef15d21c8c6024bb3808a2eca834c5dd0b96318e2fd843897672ecc6319037879601148b64cf18c9e33be1f683d0976701145d949879966356416b85d30b9615944c3875d1aae17e4685820718d32b243908ace930f1e1c14589870cba2d8a5d9cbb318c7012461b4bb3808a2eca630ca890e462a925d9c5e30f1631843288789187a011c5d99045185617d42fd85f9187630cc335842117962a5426381eb20e2309a630c5e30f161e241ac834f008a011c02c864f03fe30f46309045185617d42fd85f920e230ec61984c70cd610845e54c61808a2ece0238c230796174c2e5834f068e0ba42b28c4517660b5c29e8b5c935b0f2c2e985cb0aca0f4c1e889ad18af197c32e828a935b1e2c4c386591596260c39389ac97e708040f04bd38eba355a463cbbd116601d44634bbd80e201cc4f44bb38f0e0d641a38c23188a108429e8c330bf617dc10d8c410eba0a2c32e8b0494471e2c3c38a271446196c4f248dd97662ec431d8a90900320043c58aeb14462f3403788dd00a601445d4863f15292e9e2f1878b171f104c3274b8d95a62e4432d8b8e970b05c405c82b501d92d2e2d1877a964b16a42784abf957e41cc57e4aaf8326198c30186c6932b11842bf85e091170064070482b8d2a02cc24447bb85fa1d5a3d5c0cf057e0bd23d0c5130b4e116c2f04705803e022a222c16f088a01d42e18b8d02a504ce0ba8579026512660b882f902650bd628b80f4821f005c05081cf007d00ae17a804500da1e1c445828b06b6174c1a78017013e0034479802b02ea08bc22b809b13a21e6c09c911d0f26043c42080f7170a28fc5ff87bb062216440a8402b893200ac3c3888b0bb2174c25c8be10e0a02e48a889468e0b1e1c01585d90932174c25c8be118d2315c24980b318c11ae61038d0a89330bd402282f50f0e222c8248499078600ac3c3888b0bb2174c35c837889330bd403687870f12301c445828b06b6174c1a784990e0a2f84283882b0c02180c5d38a7b006200dc01c8cf1001a23cc4a3817508ae026c15c87a1103e1eac07680b913a202bc09c482b98c61e1c3828be1005635ac24c82f51116125c6ae87a581664122382c49905ea1e1c4459049005617642e986b9816612ca24cc04505e911ee3c587890be6423217ac2f50d720ee435c849905ea00ac3c38789180e0a2c2ec85d306b20d541a7827f0e0a2c943018a7b03b20ec401c847b0972251c05d8be08d7312643c38789180e0a2c5d386010d721c160158d6b19de1e1c1aa834f206d1ae63c482f50f161e92263cc3f18761bd462042b7856e06f224cc17f05ea1c1401587870f12301c445828b0f1617642e9849911e6131c5d38601132a1ae455787a58be6189235cc37906ee12cc029906c898f00ac3c38789180e0a2c1d883b9006e2abc53d86031ad512661458457045e05d417a837d0f0e1e24603809d0f4a1e843f5881f102e1fd43d58499174e180428583a689330bd4382802b0f0e1e24603828b0efa0d6c2ec85d30b960d1c1d883b909722f84283882b155e30fc6b58d350c06126453d85c30072251c26382b90d7203aa557c7870f12301c01585d90ba612e45f0882b092e2f4c6978d310dea34dc543c69b0bee41a2415cc6918ae452424985f718c21a4c834482788061f2602480648f47143c22b822f02ea180404e83a90f4a1fac3fa42f58e0a1e1c3c48c0711160a2c1ad85dd0bb2174c2e5834f068e0bd42ff86010c062e9c53d8cf1079200e401b894711e605cc15c850f08ae02748bf87a1103e1eac07580bd02d628fc0608bf309e61e8c09c87ad81622c2a3d1c02b0f0e0d541a789d1017202dc5f08b2506e609fc0c2806a88f700ac3c38789180e46148a442f5969633c441583c322aa1e1c17a88f302ea11ec40a87a3013911ee3c38b4b105633c43c48c070f9211ec0c781cd14f60adc0dd42f5969620ac1e18cf100561e1c3c48c07006e00d453d8947056e05cc2878827231a2f845de8aaf00b6274405c917b01da0bd43d68b25102a2a1c3e4817f03792ef63c38bbd00560a2c3c581e70c7a195c6b98d3317a631928c6c02b0bb2174c25c48278f0e1e24603850f005617642e9805f00ba2abc4e882f9104e45ee05c85751659455601587870f12301c14585d90ba616ec2dc8457089e23cc5de8037006a017c02e8a7b128e2abc4e882b705f22cb405c8826a06f318c13f826b164933c61458787045a08bc53d803711e52d2e5a5882b987635043c385dd0b9610ac4154bd380561e1c2ec85d306ce126c4134b4b8f121e2c31681cd08f717742e58359068e11ea597c55909e127fe6b98cf104d63192415c44117a5209e25c8be08e0b172c1a3801b003a17741ac847b8882086c3c38bd308f60a2a267c82104db20543d1402b8f0e1e24603828b0efa1a7413685ff099e44e44a381730572143c385882710521e7c382878b0f1200b4015862c813308bc22b80988d7305ac0a58a3e899f09b426783c30fc217fc3c38789180e222c145835b0bb2174c1ac8355068e1ae44a380f513fe00d401c85e511e6)))) (q (q (ReplayFast.packedGroup 6 0x14ec2658472870317e42fd878b0702068452d865b16fa1c845b990af20d10e06360838114892b362f1878b198e1d74145866b197e2b0e203864e8d8317fc2f1878b0f121e1c2ee85d91a8e1d741458b830cd618045618d4287032d7c62b85ff130e178c3c585dd0bb2174c2e583810eba196c5be872116e6158c83d83d708d62d3c32783c91aee0d9c3a18be6870317fc2f187890f0e17742ec828b170619ac3008b53079242246bb86c10701292e4968139069e0d1c17489ad188a00842fd8d490bf2360c3c587890bb2172c5668b29034e0a840d084f91926134457e8a4b0c062bea594c0210bf617e46c189870bce17942f1835b0bb20d548d78261033e42bc05583eb01ea020401d4acd8bf617e44c385e7001a315c6a48d830166416c6b34acb8cb60792561cb5316c6193a522c78b005e196c594492d82720d3c1a382e9130e179c3c587890f0e0d6410a90b1234e461c14091ad125a2b3c5668acb15a21c8430186011592291456190af228524b609c90b10bee469c1a7834705d2461c14091ad0b960d6c15281670dca26b43c585d906aa081c8d48c750cb62db450680c101ea24b28d6c2d7193a46ae1038198a35317fc3c487870bba17641458b83235619ac300913516a62d8e20083c896bf315c3c5878716be196c5b151a7868e0d3c1748d1b233246848c3c5f70bca1e243c385d90b961bac8d68260a1630d641a38215027217fc1a782e9135a1e1c2fe90b1188a469c61150b1930e179c2f1843300460fac04a90b1001904e61a7834705d21e1c2ec85cb027217d42fd85f91ae232ec6b68d410eba0b5c4a282a109f2320c2688b70928b1e1c3c48b830bca17642e5802f04c21b0405584f916e104e609c85f11ae232ec8b28cc282730d641a3821523520d3c17489ad236225142f99187027210648cb8cc3198d04e61a7834705d2179c2f2878706b617642e985cb231e081c64e875d05ae46ac1eb8b790a76343c059848904c213e406a8139134925163c38cbb22ca35b43ae8944a363346c6c18d71233217cc8d091af8bca17642e58261157646b605580b309e5461e4c385e70bca178c1aa834707d642bc8c351ab851600ac2f1878b0c9e08a431c9134a3530d3c1a382e90f0e0d6462282191876308c2fa85f1234f0b5c6158c41040e1d7456851a5899211ca8d1c9870bce2cda8cac01f23294686140819899e3261c00649ad935a33c45df8c36a27b02bc8244cf1935a17742e5913d0be217e42fb8439177e33c28cfcacb0e462c228cec78715e22bbc8cdc72107a929e63c48787143629e28ccc2071a3533c61ac8347042a1e2c61d8c2b1866081c2108aeb0cd633c461e513d935a2efc89e51978eba199a8cac9870bce003255dc7890f0e2aea569c78b0f122bb4575860115a52efe0579068957f2f1432d8bbe95772afc8ca86bf0d7a2aea8cac7870f122afc01786c115fd464e00f81550129463e1038d16a29f261c04a811b231d44f62f285e30f161e243c385dd0bb20d641a38c4522da310410c875d051644f41038c5718562f442fa85fb1876131c33586010d6230f45c8914f0c9d44f614585e70bca178c3c587890f0e2c3c5788421186617cc61d84c70cd6180c61e8a51227a19425f3cd7d1aca2f3c69b4be597ca1c8c5f35191859e07928c7c9870bce17941aa8347230f098482782aa94eb1e2c3c4863f0c7a300453a8607173d41a64c385e7209133c62f1878b19e12cae0178b270e422caa634c7270e4a00aa625c52507a92f4e0328109011526b64d68abc978f2d845e48723178d2af62e985cb0aca0d3c1a382e9157a356465982d71896353c5e98c69206d2f4e1ac8347042a067c2fc8bd314b5312e1ac83470bea17c410a90691aad2af62f1878b16462af42e985cb0aca0d3c1a382e90f160d6462585f30bf617dc10a90370eba35dc6b68cc70cd60b5c8c74c4b957a174c2e58565189607928aac4211a85312e1a7834705d20d6416b8cbf195610843328c4b0bea17c410a8cc720d31d7481b4abd8bc61e2c55e8b231af52af60f28ccb0ba6172c2b2878b0f120d6c1ac834720d217cc2fd85f71ae208546c1866b16020a2c58380ff0d7a1afc4f58afb157a03540b350698f121e1c2ee85d90b960d641a38439226619943358d710bea17c410a8d8315da2bc457486bd0d7e03fc5738ab713ca035427c4cc385ae0792591d1270ca126b6100834f068e0ba42f1878b19862c8c327865107da01844d64cc38ba6172c2b28d5919660b5c1038c571a1641a45b04b238ba6172c2b2834f068e0ba43c585dd198645548c3820718ae2d8421c9069164632748c7c53d16e546362f3837696c31e1c5ae8b630e422d828c3c78b03b60b5c1038cbf193a17d42fd9069189632ac2108a9499870d3c1ac81e703fe45540f1878b0f120b5c1039071197e327466185f50bf21d0c8c38c4b1801455610089870bce31141038d1b004241a4652c00d11aa02525abc22916ae1c845aa4bb387e232924c3c9870f0e17942f18739059e2ecc8a8c20b03c9261e0238986a293082c89350378f0e00ac582872515a1261e0248986958b0a0484348c98cb2232403889ea94ff29fc32c8a7c930f178c3c591490ca20d3c1a382e906b22ecc0368219206e32cc8b68d591aa2082c4c382d720b2015c5625149976601b48a4804922d94526024834f068e) (q (ReplayFast.packedGroup 6 0x178c57d8a5117ca35b452484271aae0fac5258afc97cb1e942f985fb0bee04e4036834706b2086c56a820b15f634fc528c7890f0e344468b8a4917ca294257ecafb02721e942fd820b00da0d1c1ac821b0bee17cc4c385e70bc62bf469f8d6d148e0e4452484271aae306c1f54a498f161e245248aed0c062baa69fc1390f4a17ec1058ad5097601b41a3835904362b1455d4be58f161e2435e8659160d2e9e3c4878715e21af45764afd8f121e1c6888d171a361d74528c28b161e180c5284afb82721e942fd820b15aa12ec036834706b2086c2fb85f3071a291c6888d6d23422aea533c28b17a2180c5334ad58f4a17dc2ec85cb15aa468c27a4ad5827217ec105806d068e0d6410d8be5027201b42fd834706b2086c3c3820b15fe1e2457e878b15f617dc2f985e50bc645b41c68ad50c0234446b6875d1ae21cdc525c55d20891e9609c806d130e179c2f185dd0bb2172c1ac8347149617d42fc844109e208643d28bd504162e9c5df842b07ce351c55d81a1148e100c1e44ba78272292c2fc87a5041617d45ea8359068e01b410c85cb0bba11043c585d915d62b4c33583c9174e24c2678c7870bca178c39c90af04c11e9609c8a4b0b96177403684410bb217e42788359068e08643d28c5717c931fe2158d40948f1e245234c59836606525eacd411ada13246ae4a4f930e179c8474a4b8bb2172c5258a4e94f310ac6834a4f8272293c105806d068e0d6410d85cb0bba11043c487870dd60a041528be5033229e25a7c5cb0bba04e40368441130e179c2f1878707d62efc5788aef15d2410c3908d7e95b30d3c1a3904505d129e65a78d06949f04e403685e50bc61e1c2ee85cb06b20d1c5ea8d471a2e084c220842b149e26b439c4a4f82720814577878715e2360c39190aa948f29e456c8a4f0c02291a5eac5d90b9613c409c806d06b20d1c109820b15760a0462c908717a931ae3c58aeb0c762bba62cc5cb0bba04e4036844117cb1e2c3c38ae715f6196457f4bd59a0e13246874bc18bc61e2c1ac834f158607fa5dfc427085634f2302c75d005e1814688828919052e5e5cb915f19712e5e29d8537196529c63c4878705162ff43018a709727174c2e585650162157a595cb2b18d200bc595872316812e36635800f19f12dbe3c5828b17ee1c8c5b94b6b8a4a11ca5afc7430e592cee3c5878717192cd63c38b9717261c845ca4abf8f0e2afc6348b710e422dba598c75d0e5d2cbe65d8d4f165314f41ea4abf8f0e2f945b54aaf8a7611ca53cc78b0f122cba4a2c01f128928a650d8cf11a8d286e63f8a78925b2f44576865b17951e963c58787157e2b9a09cc7870bca178c09c87390f1217642e5892d0bf217dc173904518561e948348251015613cc375492d8f0e17942f181390e6e149439c87890bb2174c2e58a1b0bea17ec1738aaf16be13c45948251049a235405586b3096628a45df892d1a7e31ec6a28c59099a2cd2496c5fb0bb2172c27885d30ac217d42f385e30f16177463f892d08320f5c327837b07922cc459d866b20b6357a598c7890f0e0a2c5f88601172d24b601089870f1202540cf892d1676196459886bf17812cee3c5878917d21afc59d4b35892e1bd45ea4a298bb2174c259835b06aa03d42e584f11a8e35946358c8f1afa125c2658a29166a02fc49a4cf19a7e133463d4c7f8992134463f4c7589621ac25dfcd41234a35725b1c2a101c12d7e0598b298bce00846784aaf8f0e17942f187370a4a31046198aaf186e155c8d28c38955f1e1c2f285e3148b1cdc292906e94371e1c2f285e302721cdc39c89870bce174c2e58359068e286c10a8a4500460b9c557856108663292557c0b30bce008c6784a458bc61e1c2f287390e6e149417390451a2e341c8378d0b0aae46946874a1b8f0e17942f181390e7230ac4d6c2e720891e964c385e70f4904e609c80af148a17d42fd85f9135a0a840d09069143529e66b284cb191d286e2e585d909f2311461d8c411866307c3ae84d1125926b65228139015e261c2f387cf135918163c487870516286c53c8605174926b652285f90bf604e44d689870bce178c3c385dd0bb2172c1ac8347188a0864620844118661d741f58559187213c42648abb18ae2f12522c139135a0d641a38215148a17cc2fb8b5f188a30ec6158c411652081c3ae8281155d2d7e2fb80af130e179c2f184330046453c1f54b298bee17cc3c48787187630ac62082070eba2aec1458b0f071e180456d4a45827226b45228bbf16512d3e63a84cb1a1d2b66301860515b12cbe5838a4d0c0e2b5a594c9870bce178c2ee85cb1856110410383eb0ab246843c487870bb2172c3758a4ba34613ca522c359068e085409c80af135a261c2f38355148a0aac82789870bce178c3c385dd0bb2172c6228c2b1882110461982070eba0fac2ac8c3909e2132457f4a4586b20d1c10a8139015e26b43c587870bb2172c5228a4b09f22ca455d8d47191e2cbc6b284cb15fe2bec32c8388965f179c2f2855909112ca68c7916318ae081c63a8acd89a20e22525c0af232929164c385e70bc617742ec85cb18563104220820715762cbc1f5494581520554070492d8f121e1c1458bf10c0629b21c0c0a9209d04e64d6834f068e0ba409c892d0bf617e45258acd05ae0e043ae8a5b034225121c0c5f905ae31041c081e48d83) (ReplayFast.packedGroup 6 0x1a64891c0ab05420982890ceaf223f0a8489b5113836608040d6510b808e0d7c006510786be442233ac67503d21912882c43d16c208048c850fd84f2430a879c1e70319439e37a86a70c72182286ec41907a1430e34c82e7015e097a1c0c04b070142ce1e890b1873a427e1f68376a0830d8482050898762007401e50818d3202ac130507b8a4a429a834c00f1ca1410e29c8472a083009c59e4d3f88460e22601c00f1cb12ee640e880c81070d94041422d845a300a5dac1712245232632f88c88f631e043d84b8582e22ee257ec78122b525de2b8917290830d9487e483582e2430a414c50922f5207e8859104902f013c57e48158a122e123ddc7810f7520463c18bb4844b1e14112480f8f1225da3f5c78921b91c2e3c1870a8e131e0c384413182e204c23b5c77f0ed51c1e3c187068ea71e043a9409d82ea027233cc7850cf103b60b980ec81d305cc07440e782e6039a075c17301d51d563c087548eb31e043ac47518f021d423abc7810ead1f763f587dc8f731fac3dc47f3902a1fca3e0c8150f81005640f80148ff3207c3fc47ff90521ffa3f7c8290fdd1f5e41487d6900f20d440347f7906a1fda402c8411009170e40b85c2901b20442e1480b901e170a3f3c80d0b851f9640585c2867b1f9c19e47918fca0cf200ac791002934161af9046829f05bc0a7415182de054204dc1750135054e0b7815296971e1c5a54cf18f12439a415c36510550bd60bd82f4813305d404c4cbb8f0a457263fc027225531ee1af910697cb315c859437786be0dda1f3c36307cd05ae0bb816a82cf05dc0b346858f161a12341c78b0d051a063c5868086f70d7c1bd448586ca1212241c365090512061b2848086eb0d7c1ba439986c20e621cac36107290e5e1b08396890f0d94243448986ca12221f1c36307c50fae1b183ea81eb05ec07a43e586c60f921f4c36307d11c763c4871c8ef71e1c3bd471b8f121c6a38cc7890e311c5e3c4871682cb05dc0b2416982ee05a23bcc7870ef11dde3c387768eeb1e1c3ba47738f0e1dca412c35f10491eae0bd87aa978f160488947e383760cf43f187c590521f123f4c33d0b8643cc3f44bc583d607825e1c53907a91f7e3ef833c97830cf43f587e8974f05540464b91808a027c0334b639d523bcc5b0c0a902aa44c25adc09f0119110e04f808a887b012c8c9421d8886172421e4217842e0d0c10e4b4f8d1a17ba57dc3f11a452b666ab84c91a992b562158388957b132c1c440bb805a1e243c385d90b9602ea558c42b20b529f634b85ee94f300945b14a518f121e1c1458bd10c022e42527cbbf084230da523c78717862d6c3918bc4930f0094070460596c231a430247a58e8635aa302c787178d0e4600c8b3c86b7337c0098d22843700b484f41a3805a1e243c391a10dd102ee34a90410dd100b601687a5130e179c05980bb0346003205dc7a50166261c2f380bb0273007400640bb8f4a04e403689870bce178c2ee85cb088202ec5df8a7907d62bf456c8cf105022f9205dc1390416172c2ee806d08820d1c1ac821b0f4a02cc01689870bce178c1ad8afd072202ec8a18ad2872317942f1878705ce1ce21adc1390416172c2ee806d08820d1c1ac821b15de1e1c57885e30f160d3c1c882e9158e0d6c391865114fa31ac6bd435b8f4a02cc2f2834f068e04e4105839105d2097c2e585dd00da1104016835b0bfe02ec0c28bc087231e942f285e30f0e1cdc8408a51148d0d6e09c806d068e0d6410d87a5016600b44c385e706aa07648388185208600346b5803115a500b601687a50166293a016c02d06b20d1c09c806d04261e942f1835b0be617dc1058d111ada42048d0860486b700b43d2813900da261c2f385e50bc61e1c2ee85cb08820e4457e80bb0ab61cda05dc5cb0bba04e403684410f0e0d641a3821304162efc5788aef06b617c405d8ab086b70d6c6884ab19aae46746c140bb8b96177409c806d08821e2457687a50bca1df41aa83470d762bec56a8ba705562af457380bd048e033c3598b4f20862ac448d8475224202ec57243918272082c2e585dd00da11043d280b306b20d1c10985e5069e0e4452882e904c20a0455e8be58272082c0cc8a78957b1e1c5788aef158e1c8c0cc8d1a872304e43d285e50bc61e1c5df83910e6e4204523c52507aa342a1c8c13904162af2016c359068e04e403682130f4a261c2f380b3005a082c1c8402d8f4a0d641a3813900da084c4c385e70bc617742e5802d0882082c5f28a48805b17fc1ac8347027201b4109820b00590e461c88a46983719ac6a14a4f930e179c511c01b00191e3e37a86c886b704e45df87a50bc642046b8919b1a9d00b62e585dd027201b4220835b223e1e9405987890f0e17f40168a4718fe32ec511813d0f1e320a016c5cb0bba04e4036844106b6447c4c385e7149e00340168c1b1492279465d813d1905306e1ad813900da447c3c58787085623246558c7b027a27b2302c5f30f4a2aec1c784e5148e18146b84be5977e2bf62ac83ea95f72adc56ac7890f0e2bc435f8aec87230e440064a518f4a17942f187870aae1cda525c0131a091e9609c806d06b20d1c3d285fb0bee086c56a84bb0416292c0d98a511576065468b4a518f4a17dc2fd8355068e468c1554a4b82721e942fd820b15aa01b41a38359043617dc2f989870bce))) (q (ReplayFast.packedGroup 6 0xe641ce839b0832133401485fb03c2078c1ea820104160b3c2928539035a48ec0d99250976b3e446798cf50fe10a1e2fa8029075e0a1c1cb84bb23ed2c661e981e103c6149410082cf03622c6439d44458eb61b2a081c28303d607840f182cf2442040c1f88445176a0b3c25d84c9099a31348958ec8888b07ac0f0922107e2040c0f182cf088a2ed65da800f207a39825dac2010bf600a40d8828124a911160f581e124420fc410090bd246a12ec26484bf088a347490f8fe0888b17ec0148399035a0e740d99251001e4572081c1eb03c248841f6882503d6078491083ed238e07ac0f081e3059e48841f6801b0206178c2f2837b091611c4176c5250e7d040e0f581e303c208040d681b303060bb426684bf0992003c167921d06ce082485e923507da0fcc1f78edb176a495c29c8103088a0f5292bcf25194e1fc276dc1ad03660d7c1bb839d24a22cf476d521d840217ec01481b10502487425d92558d9611cc3ad92538a4a1cea928c66b0c19492e00d85f5039a06b2907c1c9035933460908179026e1782666c49708dd31362fa802924891f661e190fa874b14e423842878052481a141d251074a3334668871f040e4924925904307a60f440f081e50a4a07a40f682cf0e7a1e1432c86cb050e0a0c16c87d9241e1f7c0088c4ca497133425d8207249600741e983d103ca149429c8419084e0b3c1cd85f32475494666683a519a248e41f88cd519b212ec26484bf099a13147af87f11d4e3d9401385f3248b0ee41cc522f85120322668d211199b0e9438f9245199a33447a683f123fa109420e922f07a63a9429384cd08de1234249880b102643c441d924f0cd6196436586c5050a1c2a927c6450c8207b43aa5245874a07ac0f09245244149362649200a48b0fc43edc00f1c9d0e961d292110fb6491491c924b840e0f44210921316c549163ed8207099213349228b6387a20f4c0f284270a4a14e41678b631b894926335866307a607943ad92478a4a0b3c39d52458992337466d84c5097e0d9c1f687f1104a3dca921c48b11dd490615c87e8a47f0eac1cb47db8fb6081c82181e5059e48e41e883d30832109c292873d0cd619643658289243648ec91ec5f3075e0e5a39ec6630eb61cee39e85e90e7548ee77c8eaf16c2372a91cc20703c218f48ff86648fb71c7c3ed520b8d86198a3edc4cd0976081c0f081e503d207b490585f3075e481c1c9921b08321f6a905c4c5097e48e43c2866b0cda18f4676920b07a548e633186c3033148de1d79233872e1064918d09f07a148460f5908a874b0e949189211003a40f47a7523183d600740f09231041640f400b8dd4a4631324266820b1d72007c6ea51d7841607821d2d1d7074a3d3c2648421216648b2915c45906ed0e968eb923106fa0d9c1d28f550be648aa1d2d23519a2333433592292466487c3f881e903da0f441e9841d0a4e0e9291ac52b084a0f52919c6fb0c121414237523186fa33446668367097612fc26684c51d4a481c7aa87f1245d481e2f992068fe319ac90f922903d207b43f8522f87a20f4c20c84270a4a14e46e091051ddd1fc61f987f0a45308243b48662a43f19ac0f181e10c86191418782030aee0bcc3f8c3ef074b1fa440686fd0fe20e9430451d7a3ae487a913c1e109921334913521f83d60784100820b243e410c91083ed207a3754782804b013e2f4c682521f899241a28ebd1d70bc6487c914522d88420e0a8ebd1d7245148ae1d791f7072d48a60f581e1239248861e8865d0c89475e0f584c9099a48842f281e123ae488c913ceb904163754912c0ab1a09488e1f69144a3af07ac8eb5221899241a490fc4bb243b0ec41cc521b8046009c6cf520b8a4e482c0cc5219802238ea90bc0131f394856102921385120662908c4c9099a3d3c0138ea4a41f336466a87de8fb70f5429c87da8f831f0419e520d8d3243223edc07903320f5418a82890a560b640a787c10fb5482e14382830fd1482678a8de51d922d8483d843ca40f0ebc1cc520588de0db41c35203a34a4792900d1fd07123e728ffc3cd08e547f61f883d0a3ef10648fb51fba1f60ddc28885830bc147e628a8718a3ef0f441f691b906e947d68348f4ea3e714e478151f1873a47be24590faa3db3bc48f5c0111c4947a616791e7850209828f2d1b921f5475e8eb91e38a4a0f4a8f0cef923bf003c71851dd87420e1a8edc473079a0e228ecc2790319475e0f182cf0e7d475629c91d387a611c48e8c3ed09160dea8e7c3d1239b10648e5c3b1072d47261f691c7a3720dea8e1c1e7238647160d98188a3870fb431e8377073a1832873c3ed06f60ddc245839d21cd470637a86aaa37f108c1e851b1a34a0dda865c27923624394865818ca37b079c8a351bb8096055438251b9891611ba8dbc2dd04bd46d67f08f2523670fc48d7c53907a50b7e16f91aea36309ec0e0818aa35f0b941ae51ad88220dea8d4c32702d5469e2118acca34b0e741c351a3815e2c2a8d0c4c9099a3aa28cac6c9050206bc0d9860f0c160e7431e9193a1ba0e5a8c7c493092e38f2724cf69092a39228c3cf5f002238fa58cc75b163145ee14081b0a2e70a0489b4edb8992133476d516da086457e1ea84bb08320e6a853c539214e0e5a8aec3f11ccd456e345873e9d9f0e04767514f87da122c1ba514380223912898c2cf2257) (q (ReplayFast.packedGroup 6 0x41ee20c865f19d30e6c5dac4bb0d95072635d8b63184e17ec10081ad0362496c0d9820b06ce0df434b82ed0c6e07242ff866b24a2182c1ce850b0dea0e5c20c83d50cc214943b3848709522ed20e4c69719d20ebc903923d24b211d42fd8697090e038c25084a9071649ac67481c9220933a66828dca984f2d8c1768c2707a20f4c2928ce903ca0b3c39e865901661a5c07184bb23ce1b2a674c3d1084e1064100820720ce3702613cc2716c60d9417683f11e9a02cc10381e10c7a199421383f124e9309e1768ce903ca0b3c61383d12492106491e8f5503320a0414490811d5d309e67481e116c60bb431b83ed0c7a199420c8427079a339410b8c25184e41ec1d783ad07561a048e38b00a0f746341cb4ce996c60bb4103820b1b8233960598d0496c70bb40638b631ee210848fe90b31ec52d8e17680c720f63d4c2fd8b631ec60fc48fe8419072e44841ce91131f0d2d8e17680c720f63d4c2fd837d19ca33a41b38b63246e3e1c33592490cca106421283970fe20e7437d860896c70d9c17680c720f63d4c2fd837d19ca33a410081ad036206cc14091db09761b24365865f0ece0f4491b8b631f0d476e90383991f0e0e74928507b840e0bb4063907b1ec60fc48fe924908323e1c8a1c5f3224141ee17680c7040e07840f282cf20f6372402281e70762027c03383ed07a2492420c8f870be60e5a83dc06d210e476c92742ed818e07ac0f0820704160bb4001907b003a4a0c00d9068a0f741ec8a18021004a37cc9438da6a28741ec6ec8faf003e10845668ebca0f700a40118dd885db49e40599279244641ec34b836503d6078491083f10416078c16791430bc6480421082ed07a948068238de4a28749c483d81eb03c248841f882071f3a450c21080e30976480283dc0b303d6078491083f1040e41ec3ed5223a4f2488c0599284a513110c6c7528788422b32942c1eb03c2082c93d800f1a0a363a941c42107aa14940719281897640f292dc3b124b611dc1cc507b8bf633cc25d907b073549e60f581e124420fc4063927925024a0c7ef8421159a02ac766528383d6078491083f1018e081c9408fa1040217ec67981ad097606cc1cc839d077249447fa5281818e488c93d927f801e39c293ecfaf08422b340558ebca4f307ac0f0922107e2082c10381e3059e031c93c8fa11bd2011493e8fdf08422b348958ecca4fb0d84006527983d6078410580c7244649e493dc421216549e66828df2a4ef34146ec522383d607849119220876b139463f839908b60ed293ad0471b8549ce10081e4876b0e6407183b5238d49c60f581e10402078c1678697035a06cc0c1826324d149be39f873906522d2a936c1cd008149ae1608718a4af495c03252698166097a933cf6324cb004472151a7804200a40128dc91ee2469c7565263884642ca930c01324bf003c732525d85021b1a92dc3b1072e10641e883ed06e942ce8598384a4b3121c1ba852520e9495e18481fea4ab03fc03c525389760e1a927cdc9242a3ab283dd07b01c548ee252837aa35b12948d6521d801e362a8fbc2cb0e31450e0f581e1040214948a151db850242028e4c39d06ed471e2a1854f0bc1450e1ea90a10832419c6e944c5801e3952246c3af06ed0a1e34b8102850712a41bd410381661222071c6970911031e141801b01c6131406383d308de124c246852723fa108420c801102060a0c14385f51c7e44861dc8396850f47f420e842508421c7c1438cdb19ba3dcc3f3866b22ae493a143d1fd083217ec1cb839d2226450a142c39d072d038e063828702060a0c07180210052370c8df8f5e81c70a1c0818283018e0f4420c84211ebe17ec1cb839d22264482063c103050e0fc40638f5f098a476a063c4c520860a1c1f881030506131466c8cd5005217ec71e91c71d4e0fbc1f98cf303d207b431e9235245211bc239848f079a1f943f48665168e0a14071820b02a2031a8e3c28707e2040c7788361050600a459e5195805217ec1be83f119e648d48ca8b638df61fc2262c28702060a0c25d84c9099a13148e38f5f234247f45b18419084e08046e283d3087a14e477951c78bf600a48aed0dd0735131626284bf099212ec143810305060fc466c8cd51ebe17ec01483990fe244861dc8f64850f0a0c00d9121050e313621083d0850f471c8218283020631341438ef3015e45728e3d1210506040c6268287099246848d780251de602a48ae5121a24247228aec35f16163bca890c3ed0506040c626828706be13248d08025167a0dec779848b074944163128cf588ba1a0a626c283003645742f285e302060d9c6268cf52242410c1af83d107a6106421084270a4a44147798dc524922c2c0238201012a045c39f515d82060d9c6268cf52242410c141910507a2492432f820122f61b2a890c10306ce313467a91c8a20b0d7c7b98ef908422b3459e8eae99eb132425f84cd098a46847b98cdb19ba1fc45b1820b07a20f4c6e284190a4a14e48828ef2989b313467a9043050600a42fd810307a210641cb839d2242444e335924922261832890cef91db70d7c8d14cf5989a4722679c1e103c6080416781b105021b2c3ad865f24a60f52626c283005217ec25d839b08320f4414180290bf612ec1cc839d073610642668103189a18f41ea86610a721af430491211df1313601485fb0976) (ReplayFast.packedGroup 6 0x12fc9508cdb07e247f420c8c9f249200447424cdba5423fd47d08de9040e49240f083ed1947079c5c84c9f8402081c8338dd88a0f17ec83d820122f512fe08084bf0a0e4a8464f8ca307a20f4c2108539222646d489082012491328e65183f1246a10841e691b51a3a348466d4ca38a4e469a64fccf30bf6356c6138419073612ec8218c9f24923c6c0088e30993f0fc478d8c9f194646526adc5fb040206b40d881b3050241ec1e8863d07e20f5433085390efe3c6c64f910499e748d40f081e3217a488416783f119e6356c21083cd236a347490f84729ab7469c1ea8acd0a7244ac74a4cf383c248841f885fb19e612ec1cd839908320e741ea92a30a723c6a283c4bf0202031c28391bd01ee4a840f081e31ab6080491082cf0bc617942f383f11bd610841e692091d9f13342394deb87aa14943a0875b0cc219ac7f08deb159a3b3a6add2a103c2078c679820124420b3c26484cd07e24822283c4bf0202031c8de85fb06c24a840f08cf30402488425d84cd035a0fc41cc81b3073a49447678dea897f040428384bf040e079416781e103ce031c0c4818d0366064c14090cb07a6492429c8d5b21bd432e10381e10c7a482c91c44bfa19610848e792350a72410c1e984bf07e233fc68187f11f45432e8fe91f307a9141e0808507040e4962283d0cb0a0e47f49268f9ca1970d848d145078842141a7a0c0111c29336e23984bf0fe132d62d6843883db320c640835c83731a2c66a4101818e04040dc927103d9149e264903c83db07841008207244233741f6837b06ee122c1d7927d244e11ba0dcc1012542031c1af800d008e06e40f38189036607140f68ca7008a37620f6d1d5194e01146d841b986be003402392a103c20804103922119ba0fb41bb839d075e49dc91391d5245a3c12080c0c719b606e40f381e903da06340c481b3015e149c7a0866b2386182c92492290c820f441e987830dfa1bec0ed856f084a10743f4816f02e2040465a4f418366070c7e28ca7840e0652293c35f23aa48d495583d107a6108420e85271ab619ac928860b24520e743c186fd0df60de43f4848b19b2329a6adc0ab04f23a74718856b1e8106e666d80c702fe1c7c35d81e303c20b3c1008207040648841f683f306f60ddc1ce80af2556356c335925121ce182432186fd05e61d5441b87c50371356e7e28d5b1aba1a6486581250b8a31ec39f873b0bc61dec14d81b0a5570fb41bb839d06f6122c8ea846f08e213341e692a301563a7266dd2a1018e0d7c0068cdb03ce06340c481b3008e011495591d51c0619ac30582790dea3812955cdbb04f219ac30586f51b79336e1af800d008e01140f092212542031c9558e0321ce1a6466d82791c094aae1f68377073a0dec24592a123aa11bc2388dbb079a4a8a954c755254f455c88152a5899a11ba951c66b0c121af4330521f897e487a950c427253f082c94ecc2703c14a6e0ea83b905da06241cb823d19e94a66102925aa52f0d9491e9207075e169c1bc837708ee116458ccd05087d0a1e1e98525163212ec143529583ce063413183ed0c7e4a4e1bd929189161ab2678c69706ca12a41bc8cf10d614a3e0088d96a51b156c05880e2a38b079c8e250f3a1e6078a945c0451ba51eb61b287aca2530d948945285860a08c41ae528383320a0414490811d9949e60088e54996f32e465b835ca4eb1a0c313527183ce2062354c6f50d51496e62c924ea4b33164063924fa24e062291bc5d50bbe05e40be841700c948be2498e5aa36f1a6413a91b6a447147407a521b847a1a0a901c263031548060ea818aa3cf132490151db8096459a66ec5f519b9473e78180111c4d47366e991b38022362a8d3d1fd07aa14e478a516d8e9e15bc3f4515383ce078a890cf1523fa106483351139b6a46cc6f250b3899a48ba82bc4c9070d043e2f983b905da043c3418ced88ba0e5a66ec1c50359336e0c6825f03ce454a66cc3d108de106425d839499ab09e412e4b638a7245b23fac4bb073515ae2668ccc8a0f0e9c7ce427b84f6062a1d3c0111ca10bb60ea83b90c5107261ce84bb0731031e0e4800305da031c1d392830ad6078461384270a0e3714010801f1e9e484c75445078a0e484c90d456b840e082c2838dc500423d3a283c029004637021d3d1a71ea6081c0cc81e505020a2416790811d5907260e48b6305da141c2b581e103ca07a40f682cf19aa49241e883d3084210742928cdb19ba3d7c39e865901661a5c07184870976122c36586c506e20c34157850b17821fd41d34cd587e218f482b8f5e8ad707241768201041615ac1e884190842419c6e2456b8a0e07245b182ed07e202cc9418f5e8a0f07245b182ed0ad607842838c2787a218f4332456b96c602cc10581c916c60bb468292831b89141e210842719ca37120e4ccd50392309c2fd8b6305da07840f281e903da0b3c66c924907a20f4c20c8425083a14941cb839b0e7a0e7425d87850cb21b2c3628281061a0abc0d781cd1eca33b41b88bc10ad6141c2e14cd983c20d941f8863d01661994213927499ab309c2fd820103620a048598c270bf608040d681b303920bb41f88cd919aa44140e68f64a20b0fc41be866b24a2182c1ce850b072e1fc420c87670cc1072661385fb239e07240f08c270bf618f48e686648393309c2fd820103620a040e490b387a2))))) (q (q (q (ReplayFast.packedGroup 6 0xe41b0847f005a17bc317878b0a62360c37a8b0707a21b1c1f6865703ce078432d91c90c1114c63c58209182a113c62b8b07084a079438086ff05aa14c439186718cb22c22298c77d051600ac33986710e8a1d1c3f4444f8f160f441ea83ed18d2454c32b42098dea1d743634203805a1df46078d4f1ada35c43ae828b00561d143a386c70d961be437b84bb04061064213839b004630ea101c3d107aa465c22785310412080c3f446dd8dba2a0a56dc7890f0e2c3c145860107622b6a62ecac9180b1c8c581447f8072007423f4bd19aba124c6b54af7806e0e5a57ac02d185e1e2c3c4835906aa29dc0ec4ab395ea2bdc3508ab295c735943ae8d6691ab082c61f447f8f1617a432784070f1617a4328864f00720d8401685dd0bb2172c02f8059001a11fc34a88d50156022c27a8ae2971f338c0078c5c88ff0d84006802d0bba172c1a387ad08fe02b40b3839b011610fa56bcd710eba35b2541c5d90b961a6c27a4a7f88420e1246fc427084230ca1adc20b040e30aa01cc7890f1600b401c86270c4a2b0c2ee85cb087207541e188df06b5299e6028c4491bf086c83c8a4e91871e2c3c38a7e8fef1e243c5802d03aa189a08ed015161100e65618a83007234f46a7835f0bba172c21c878b0826193c1bb862f1ab241e461b8a4f04162924018811c88a70fb432b403995060d7c56185dd0b9610e401c842718ae10846198017194a2b0c2e985cb069e0d1c0258cab164644cc2b282e90a7a0b5c564403995061e2c5c78038844b070c59d40398072081c2ee85cb158610e45f2822515ae2a0c01687890f0e114c59d91651a36466c53344538416080c2ee85cb158610e45f283670c6e1e1c01b90bd23360a2c46f84570826026c114879d0aee0fde3fb83f6807317742e58ac30872089456b878b0f121e1c3be8af115d62bbc5768453149219c433980370072230c48d81750572464456382f306262b4e19e87f384da027208ecaef0f0e2bc41a783470e461c845638ae905d22e4c08e800c88a717742e58ac30872114a112cac30bba172c21c839d20ce10841128ad308a746745918d70844b419c2108a8306ce17742e58ac30872432c8b2822520f6439a112c6370f121e1c229865b044a2f44410850b0fe60ea2873cd7105161d748c28d6ca19717742e58ac308722f948338421073a2a0c528907b233642f61059079188941ee3c58b8f8c5e2e3a833c39d15060d7c2ee85cb158610e4016878b0f1235048338ad314a2458c32d8bcb20f618bc88385ef1a8a1a4437a8d46a0f735243ae91851a8d419e3c58c57160e18041458b091646352480ac72303c92c8e3c5862f16452c1e62b878b0f121e1c5838659161d2a0e2ee85cb158610e42ec83c915ae2a0c7424fdf8c5e4422742cd4f1a7a0e846934a838bba172c56184390f162a0c1f6865703ce41e474281e0950717642ee83c90b962b0c21c8ad70f162a0c701862f20f22c8c742c5d90bba0f242e58ac308722b5c2e9820b1fbe12fc1d08c3a9c07352469c83a11ae12a0e2ee85cb158610e45418e031fbe46742138e8495bf196456f4fdf8bba172c561843904163a1683c8c329c0717642ee83c90b962b0c21c8ad708420e848ce820b20f230ea541cc4d1a4529fe6f58a7f150537ae62b878b0f0e2a5432d8a989bd318c4024840707cd2cee00d81ac95af1e2c3c38b3b18ae2b5c32c8ada95871e2c3188ac29ab7458c0f04d2d80064122694c017007d348631883e69a3b0b0438d4cf38b9e171c28e8517221933c62be856499cb01340064c9f846e1a0a617c0290361309e10b8219005208cc0d7465d8cd6191225fcc2d185e1782087c10f0202031c950865d24b60d9425f465da5420d9410384bfa51641b2087c101018e12fc94e8421084e043c92d8c26821f04041e59297097e031c080869703c207940f382cf031206cc08790630325043e25f929d084e0404087924919ca376a25fc4bf0416081c080865d0842309e6728dd48cbb040425f865d07a20fb4412465d8416081c100810f07a2106421090671ba912fe1e580c702024a5c10582070402043c1e89221083219740f38189031a06cc16190670d76376c678860b0dea377a087c3ed050633946ef90e71bb5040606384bf021e040237dc39d0c51043e0e28cdd0402493a080c0c7097e4a8437d810123fa1084087873d840e496a087c6371bb2043c7d741018df604047d0820703ca0b3c94146fb818e12fc37d83f123fa00441e984210a4a309c0f282cf0e7a19a464f80c724b6394264fc5f305d9309e37d91fd0842004425f82071ca210648a146fb818e040437d81e1184e108464f925b1f39327e37d81e1184e106406384bf020217cc1cd84bb2086327c92d8f02993f078461381e5059e47fc1e985250e7a19648b986ca8df712fc08080c7040e1bec20c84211f3a17cc83d839b050212ec82191371e051bee37d905b1f391bee31b85078be64a6a25fc0c7097e4a8464f86fb07e247f421085072492078480a8e0303ce0d842fd8045038600340d78cdb8492061a283d1fd0842106495082010a0e419c6f946fb993e040425f80c71fea34b4694866b0df634a4696820119b63f7c2108acd03863b343f8c2a103511bee33292490832108421287f11fbe1bec2fd82850c11336e10085fb036206b414081b320f644141e84c9f8202) (ReplayFast.packedGroup 6 0x29c25d2c44f14ee2e0656184531a9d2d462278a771586353c55dc453158633da53bc03906b20d1c3f0821494c71e243c5802d14ed296e0cd8214889f303c22748cb8ba6172c23a855e889f296c2274453807208043c5845307a1113e5c0844f1b06174c561846b0b96157c465803904020d641a38a631afe1bd410c8abb03ca183c29c82cf0366332c5a88b610502324c266878e94c7113c5c088cb00720d641a382150432008456185d308d6172c2af8201005a1e2c2ec8abb03ca078429c82cf03ce332c32b8c7316c20fb469c84f507a2298c1cc91329703113c52d8d67170235fc5e78b9b9a7200446374b81889e296c6c188cb007208043c586f503c2183c30481e70366195c1f683d116a2196492e4a5b8072080459148cb9586296c22788cb1ab12cd624591c091972b0c693862f11962cd252dcac3089e41ec6ac4a59805a4252227c44f14b2296c1678b2ba4e600e252dcac316562e8c6ab86f50eba296a595cac3007208045d18d53224e298a537c6f51aa5298e3c5865706e6298a52dca5b0ba62b0c38f85cb1736157c363869b20c5296e5618ca494b3113c38f8ac3007229bc6558b9316a629640cd8b2b14b62b0c5c08cb917492e06561878918d21c845c08cb98d7e32965d18d5694b72b0c38f844f19562e4c5a98b9b1746329437a8d5694b3296452d4cab8bb217742ff83c9007244b41b08359068e0034538c045043129be856803894b7296c6348a7094b31e2c3c48a6f18d21c845be8b810c062962537cb6f174a180c537872314ad2e963c48bfb0e462dd25cdc7890f0e2ff46348b82973317642e580b3015613d25a9c34f068e44fa5a8c02d06b20d1c10c8215004206ba59ac01319c5232e3c588ca889f2b0c59a8ac3089e2e8c6a9444f889e2f3c652444f805a113c01c8361225a0e6438f8ac30bb2174c2e58359069e0d1c2af84f517322d445a982e897332b0c01c8359068e2e5c5a9c38104312b66634878715b12d463c38b4d17361c8c5cc4ad996a61c845a8444f889e2b645618b358f121e1c5d18d570dea1d745d24ad995861c7c2ec85d30b962e8c6a98bcf0abe13c459a8ad91a79113e2278ca5958600e41008ba31a4e354c8938c738f16195c53183ed09160dc25d1c03904021e2c0f081e503ce31a483a8656889f2b0c5d18d5720fa113a5d1c03904021e243c386f5174640545d24c0f807246148564bd5805a1e243c384bb21ea2f52602c6f50d892e3e09e807895b70e841c248d583ce2fcc01c4083883210cc46a91968073020c3188038957f124c2374ab3841a0652524c7891565273e249846c88ff00741cc411d884e2922041c0830c5e00e623f803906c200b42f74083823a020c69c89cf002633f24e7c039005a2afc01489ce957f00e408e836108fe00b42f7862f1ab21e2c68d820703c2079c32b83ed25320f44622841920f12aee3c583d507a6315c2294a8383ca29ce62b83d48f87027c031445388a6078208ec039125a04720e4c78b233d047608e871f0f160d3c1a382e90f860724634872116fa196c56741c996de196c0e48ac894870d848ed445383ce114a496c0af0c0b0d84101c0470271047638f8347069e04741748039003a02bc10180388a63455c3f3420386c22c2a08ec47f005a1e243c3811d0dd2098483080af0156181208ec03906c200b42ee85d90b96080c08e8029054214c427a839b087e476c302c5d30e3e172c2af85d909ea2afc3c38b9716f20b5c6638cb9099a31ca298c11d007200a41b085dd0b9602cc29887c3206e315c3029047087d14c601c80290f59133e65d84cf01310476101871f007200b42ee85d30b960d541a382ab004e047410390370aca157c63f9129087d047601c802d1a160474685871f0f0e174c2e5855f1a1e40dc29b835b16f22d8416b8c9c84071c7c01c85d30b962a1c151855f206e315c1038a828393196c602411d98fe1064227408380720d8423f802d0bde18bc23d87890f0e174c2e5835906aa0d3c1a38531185e1ba408e8d4f1ada35c468891650eba00bc14481ed0106157c6ae85371609047601c802d0a6230bc3c4878708fe1ba41b085ef0c5e1e2c0e48d571b06345c1038adb089e196408e41c9807200b42988c2f06c211fc2f7862f08f60d641aa81c904062b6c3ae8d7f1a3641c467e81d9036a29cc35f8a42840714c4016847f007230bc1b085ef0c5e315c1038b8e83931e24016878708fe1ba401c8c2f06c217bc31786f5160e080c37f8023181e1c04583802d185e072455d9197071648cc6ac41c9805a24b40c886c50392183a607c62f171f346c541c44f1a1524b63ae91988e032c1c3c587890f0e24b237fcb070f1217742e5843f06b62bb2298c03906c211fc01685ef0c5e1e243c38531150e1b9c15184bb05021bfc8d58d0a8dff1bfc8d58d1a8dff1be48d58d0e8df314dc2394531850200e41b0847f005a17bc317847b0f12174c2e582030a6235ac6a78d6d1ae21acc5e7875d048e157c2278c57206d14c6140820300720d8423f802d0bde18bc2988d7f0def41c467e8673801e31ba298c03908fe0d8401685ef0c5e0a04101853106ce1e242e985cb0ce635f45f386b3179e14dc22782470abe2dbc62b8659206d19ce3ae8039089e315c56d45319aa641c45c7420380720d8423f802d0bde18bc23d82030a62355c1048d588a63)) (q (ReplayFast.packedGroup 6 0xe46a8839d1a8622241f691bf187a005c04f87ab0079034601c80d11aa20e7408583d5083215b2085c0391a8641d444440d18c020a2c28580cf073a1e2c3be85dd0bb2174c2e5810b0c82190c1f6844d06ee11f423c81e901a20fc41f983d5083216642e1826f0ada348c850809d097e027c476456d805a0aba068c5ff073a0fb41bb878b17ee00b47428d2706d22f7400e8399097611d40688d4c8217033c1ce85ff005a17742e5810b07da18fc1bb84790ada1bbc3a48d27003a0e641cb84bb01a2353434b8a870bde297c37a843f1aa6303c826474994e60782377ce8507e241bc691456d8f0e17ac2f687cc88f335641f88d3882170f4c08542af803a0e5a085c0cf1ab218041ce80390bba174c085841721f6122c1578d53179e11c46a642af891600b43c487870dea1a846ab86910dd21b9c25d82af08da3532157c78b0f0e11d42b6873a8217033c6ac8601073a17fc016878b0f122ec41bb8e851a4e00741cc84bb01a2353434b8a8708ea1ac45378d5681a31e2423689cf091642646a940cf873a00e43c587890bba174c2e5871f01a20a2c52880cf0e461c843a4874b0e86042c15786ef082e2ec42af847907a62e846a944798f1617742e98039082e172c5d8855f051600b43c4878708f2232c3738baf0d7a0f4c6ab46efa1f61d7c377848b06ce2f3c3cb84bb08da0f4c6a64797851600b43c587890f0e2f8c35e839f08e22f9a3afc71f0ba6172c2af8bcf0ddf0f4c6a942af851600e43c587890bba174c2e58bf516f62edc5c98565022a046c20b80f7139628e488590fb0636167409888cb0f5e44e45f48b47128203040a7410b94a2033c3a180d1073a1e2c3c483ed0c7e042c554837700720d641a781ff20e22e02085c0cf01a20a2c390871f0ba6172c1a78347021603dc2b282e916dd042e1ce80d107da033c1bb828b02161664157828b2336349a157ca510bfe0e7406883ed019e0ddc145810b0ebe297c3a187890bb2174c1f88e851aa62a1c3448c74821729441ce83ed019e0ddc159847d0a1611343a4877d0fce042c86082ae88fb302c1f88c0c85672ecc65942af8ba61c7c2e5839d01a2294414580cf0e421d243a582af0abe1d0c2ff802d0f120acc1f88e851aa61a34358801d11960e62159c5d30b96157c145802d0f161e243c38d350d1a1ac409888cb0dce26f435e8a5e855f1e2c09889c28217294406787490a161df422687e5168e204c1f6874301a20a2c390871f073a1e2c2ec85d30b960abc159855f16de0ddc0858a5f14621d8435e814f17c602f427a42b3819e29441f680d105161c841ce878b0bb2172c1aa834706ca02c4159811102160454518831b029e0ddc05e8a5f0d7e1af459f8be30556434c27c42b387da2944067874301a20a2c39087230e3e0e743c5878916de0ddc52f86bd16da11f446586b116ce0da469a42af905a1c7c01c802d0ba6172c35d8707055e0acc3cb855f06ca1bba3cbc78b16de2cfc2b6c247163d033e52880d105161c7c1ce802d0f161e243c3877d0ba6172c60088850a1623542af8bf718d2163c5cb8b7d01ee190432183ed089a15b41bb80cf0fa627340858a3b0f2e1a5437347d382e20be487747978efa17742ec85cb02de0c6c3f28b4702a2053c03680bd087e13cc3e98be5225a4172067c78b0ba61c7c2e5855f17ee15b45cb80f70516163c3c48c010efa176452f87610d7e1af45a28beb09ea02f406780d5128628ec0b9814f0f2e170a46ac7890f1603446008885073a294401688d5165617bc346864107da0ddc52f86f51703354c1f88d34965717a43c580d1110a00b42f7871f160f00e431a4ac3802e44a246ac78b110a2352528c0d10e3e00e4016878b1aa229444428ac317ee14dc6af8b070dde35da583c75d05152b0e3c4878b01a22944600828b0e3e00e42e985cb0abe2b0c6bb86f50d7a35cc5f5868d11961ac2561c5d30b96157c1ce8039005a1e243c38a870d26350c37383a1119643ec6994a5180723544068828b089f1c843918a8281a303441ce8601089e19ac5284889873a00e41d0888894a300e438f85dd0b9618d456191550872466c5284ac3807200b41b08a7707aa14dc2f7869b1abd1b163ae86c488a700b4229870094ef00b420c8453160d113e300844f01a122261bb8d32889f1e244448787180e00e4335844f11aa1d746bb48d58e3e00e401686ef8d261bba227c71f00721e242e985cb1abe157c29b8bfa81a300e43358d5080732b0c227878b0072356431788d50ca100e601c82010f162f44561844f16560b5c65980af158629dc22780d10072104c0238e8506c244b40064b519a2a41146bf4b23836a0652227c44f005a03441ce8039225a0e645a88b230bba2b0c2e5843f010202141b0800d019a00f25a8c44f007203441ce912d1646177456185cb087e02042ec835501ea00f2591c0d1073a00e40168453a25a0e5a227c0390402113c5d18b231a91113e210845281a3113c068878b005a1e2455dc3c30c49113e561844f1a9e2aec5a88419089e2e025a8c039225a0344538c02d239503462278039005a0d641a38a771a622d441b0912d174a10641cd821914e201140684bd1a24e195a068c361001a00b41cd84bb0b960d1c04f808d01a2059c3d68d5d17a211ba538ca71001a1a3c607c7890bb2174c3588477096129c601c8359068e) (q (ReplayFast.packedGroup 6 0x7ac67c467180561e2c3388aee8ebf04ec10080948e9735b433586428dff0a2c31c802a8dfb0a2c015866b0f491bbe09e81068d7b03dc3c385d30b960d3c1a3871f0a760b5c2b182e916f22b2c5b7463d809e15641f4460f8e42284a2b6c049001912fe024840307cd11e60ff806288a700e43c585dd0b960d641a3843f043230f43358bcd15d633bc5d4863f08a50e7e88e837f841631aa092c4230709034602285d3069e0dec1bb8017013e01940929129222d02ee2ee85cb08720dfc06880bb00721e2c1ac834708f20fb41cf8c1b0ada30cc10c8427097d15b600b8045013e0234032847d8f2634121cfc78b073d11e61ac8347189a0f442138c3320f2085423e81e703d6451c66f439f8cd610845e6863f08a644021bfc0d101760e7c04285ff00721e2c2ee85d90ba6105c1e4837f1a6a0fc43358b8686ff17742e98039082e17642ff83c906fe15b43c387490a4a078c1678c690e7611e22b6c78b0c790dfe01c878b0f120d641a78b8717162e2437786a10c062a341bf8b1681770e7c04280391ae600b43c487870ada12ec05d869b01661b9c6bb86f5090a122c30786ab0366098c0c589fe817700e405d89308adb00e41c38d42873f034401c856d1a861af45e786fd0dfe00e401687890f0e12ec1cf89308dff00e45e78d5f0f1246c41b984730d6214dc3458d7a8dfb15b435e8bcf21f6122c01c8d5f017624c423746bd807215b4699801118c915b604285ff00721e2c2ee85d90ba615b435e8bcf082e0f24377863d8c7a18fc5cf46ef8f162e1c31d8b8a8d7b02ec2b6868f0f121ac424581eb20e2337c67c8ceb0ceb1324237460b8c7a2dba2b6c5dd0b9610e423ec1e108a700e40168359069e08046f581ff044a41e41ad437fa2c22972068cd3d01a2355c01c8d51010a19ac14586090d7a0e1a068cd3d010a1a5401687890f0e494c37340cf807235440168d590c6a1d743a185ef1aae1a246a9408581a20d641a380850bba172c21c8701042a08640108039019e0e742ff878b0f12114c6a88e851a7a19ac87d8bcb09160dfc2378be91a0a11dc6a644538e02080401c878b0f12114c8aa866b1802492431f81e088a711f438040cf81a2033c1ce8d5908a644cc1e840d1873a033c06884531ab243742b64453807235ec1f6837708f1043e0148398821700b43c487872305034608780d1021602141ce802d0bba172c229843f00460e6425d866b14ee44043058201036606b41038d0f208632748fe8edb2275043e2ee85cb073a0214229843f004629dc068866b005a44043058201040e06cc0d68d0a82170344042839d021600b42ee85cb0cd629dc229843f00460e64880860b097608040d986c9035a064468591fd021d042e068866b01a200b45438085073a17742e5860b036629dc2299101087e08041038023035a345a068c39d007200b46a880d100520e5c20c810b08fb08043c381e5248e0f52085c0391aa20344014839d005a0e5c20c839903620a0425d80390f121e1c8c286991aee312c39d82470d661e3c6b940d1810a00e4689904506c20d641a382150dfe012c89e4085819e00e43c380d10a4a02140858d7b1a2626b439d410b88fa021408580d1019e0e7433a8d59005a007428591928ceb14943c3873b0cea1bbc54382e7208a327429c8d0e8ddf1bbc8228d1720e21bd45a846ef805a17742ec85cb0dde15b400e843f073244a427a46ef86c200b42ee85cb004e0e5c1c0843e8ceb26b4685450b87da451423c447d82160e7401682af0c0202142ff835906aa0764303878b069e00e40ff8a4102160e742ee85d30b960d1c21f82150046293489a8a7514c2105c04f8b7e810b02141ce810b005200b41cb85dd0b9600f404f843e87471aec3b541e98d2213d2042c39d02160d84014802d07320e5c0f48c2f230a2e64042800c83d30e740858029005a1eac1cc40858bba172c042843e82170344292802d0f121e1c0f483a30e761a44374903907461e1c068852503d21a4401687890dce1ba439d82cf0bfe0e742ec85d30b96042c27982a908fa12cc87d447da2d20792085c789005a1e1c0f483a30d221ba437380d10a4a042c285847d0b3302cc243450b87461e1c0f48691005a1e2437384bb1aa640f46a2447d83d200b43c3878907461a44373847701a2149439b839d08fa34f4285859907a20ddc57d4599879a315c924450b9a7a0fb41e88bbf20bd11f62ee85cb07461e1c068852503d21a4439b84390c0e18043c58359068e11f48268c370432293c25fc20b15d511f601c878b06b20d3c23e84bf079a2f3453286a10c7e2c6c8b08a94897f1e2c2108ba888fb0fb4626444d802e34121d1c1e90bfe033c1ce802d0f121e1c6ac8e031a920d7c87d848b06ee0fb41d186930bde1b9c23b91bf209a31121d1cd491ace0f441bf846e83d3180414580cf073a17fc0f48e031b0643ec37a86bd091635fc5e7846f1acd07a601c81e90dea0e8c6a18d451a7a41c406343a383d20e8c1d0860105161af437e85dd0b9610e406885250f0e1cec167850b073a17fc2ec85d3089a11f469f81e506ee080483c84be88fb0e741bb8e84889b0a2c2c780390efa0fb46268d51181a190433a86450ed215bc17d87e883d317742e584390c020a2c068858f0a16033c3c5877d182a355c6a3907d07462f342b7866510260c64421876a8217) (ReplayFast.packedGroup 6 0xa1c017814d122223fc48b816f05fa15ec098805f0f6a1edc8608899169220ec117845701321d540a4814b067a1c0c3f3414d805e0a1c01c85dd0ba610a41148417051600ac31d821b0f0e1df40b982b90a1e053436e814902961e5c3d882fd0af604c43db90c1067a19dc3f347b192f2017c45747978296143c0b985dd0ba600e42148229082e0d9c015828b0f0e1df411784570f461d243a7c80d169202723a4c57b0ae626a41b989b88dbb0d9c4f0896700be0bf42bd88b902621e8c3db8a1710760dcc3aa869f145905360178287085208a4145802b0c761e1c0a689e112ce017c17e857b1172182e0988099089f2d243da414d8a1e0ae40b9842904520a2c015877d017e030423b805900be113c117845701321e7c5a490f1029a1b2c383414d8e9e1d343c8814d1019113e28782b9005602ec1b0819d0f0e239445782fd0af600340988b990f661aec54390f10e0e113c34f846e88ef174c2148229051600ac31d821b01760d840ce87870bb225e455082fd0af604c43da87b7169220ec04c875511821a7434f8053153a003402bc477096500be2ee85d3007210a4114841706ce0a2c015863b017a02ec0ce87890f0e015c030805d13c2245c46080bf01821e8c0178aa1151e1b741c583730d622a640468a9d00e21a7c61f42878ba60d3c07b911708520a2c305866b0e9202ec06780f70bba174c01c84290452105c23d828b005618ec37f821b033a00b46b89045050e34423a4c0bb150e17742e98039085208a420b847b051619ac6b6460b81ee00ac2e985cb0ac21d24305869f089e033c2ee85d3007210a41148417017606740168787214e14e41b98bda8e93033c05e80bb033a00b42ec85cb0d7613d41cd84191786113a305c5d301ee172c2b0802b0436033c3c3860b0a72113a305c9c9127e0ae428787b0889f02ec2ee85d3007210a4114841708f60a2c3358d5c8853033c10d80391af61e1c21485250e760b3c0f181e503ce315c10583d1187a0fb45c84429819e00e41e983ed07aa315c21381e1194630f2114c6ff04510f3e3c583cf15222a9431c8aa2879f079c3c5903f1111086e05d8a6304350ace30583ce8437086c21480850e3e02ec159844f07622b62159c5dd0ba600e420b84290a4a31a4067853d0a6e1c7c0ce844f16ae1d243d682b3197d1d2601c8d5f07e234ba227c0bb06c206741a7834711a910a638f819d0ba6172c21485650f5a157a214c0cf07a6033c01c8429089e357c06780bb033a00b41ea860b883242441cd444f86fe1d24167860a8853086c0ce871f089e2dbc3d687f70cd6033c01c879708511fde01c87870dfe2de43cbc2d7197d113e1a783470f5a0ba2214c44f0e590dfe0f1863f0e59086e10d84192302067453880ba8437033c0ce83d5165e14dc3d68d5c81770dfc416818f0176086c8b2437f81760dfc10d8d71105a063c06785dd0b960d641a38439042a33dc8ce421b84361fdc1a78359007207fc016878b0f1217742e984290c4a0f0c20b8b90885310a41a78359007207fc05d8cf7105a02ec01c8d69031e033c8b2905907a110a6416818f21590dfe10d8943105a4114025818f017606742ee85cb06b20d1c21c8215011e0dfc3cb842886ff00b43c587890c4e00dc312421b905a033c2ee85cb087626b446f818f06b20d1c10980390f160d6c10d8aef06fe350a46fc8df019d26b62ee85cb087602ec0678cf71399250e41690450fee012c05d819d0f0e250c00691290bd617b46ae8bd516d61cda4a1c82d015e4112416c5dd0b9610e405d819d019e20b46888943137a272c4d68007139a2fcc83249cd807235a41ac8347187608641058940939700e405d8d69019e47f469849ad937a250c01c80bb1ad2033c3c58359069e26b40ff8a97152a18e41e849bd817633da4d6c19d005a0d641a382251a0a08624a1c0bb03ce451c3cb482d8fc21e243c5802d0c4e07543c5802d0f12189466983c31495067600e801b06b20d1c10a801b033a079c214c82d019e02ec214802d0f161e242ee85cb087225048b2909d22c525063c5837f15dd20b606784211ab510a601c8d691a86455410d437f87a218e4575419d807217742e58429002e20b401480bb087625040c48b33033a30ec6b48bbf06fd1da601c8768905b20b44a0c429005a1e2c3c4801d01762eb43cb482d803a062400b8359068e084c06780390176075461d8d691a82459482c91be8853005c41640cf819e10a405d87e11a9d10a6067802d0bba172c01489411a4e0ec41cc8397087e027c6828429007925060098ce3019e00b4476c225228e217e1009126819f42b406746b980962e9a067c6b91a1600b43c58789019e02ec4a140cf80723544476867110be342c1b080231282353c335828b019e476c8224941805a342c3c58789128123b6685802d0f161e2447689439a9e250662c862691db106401c91011aa1217e4768d591a1630dc1028359068e084c01c8d51005a17742e5834f128210fc33887431aa641c43478ce303fe17bc0f5885e928323b458349318f160a2c5848721160123b661b8d0b208a2b1489b48dd96ee03e44e348d585d22d4c58548cb89ca1222444c78b11b9221615080d6905b17742e58359068e10fc10c88c29017067410a47d38cb20f423e6d0f110151e9601481ae8f2f00e48768d688f27444400647699aee)))) (q (q (ReplayFast.packedGroup 6 0x1d745c6808502261d7401783630f160d641a390711afa1d0c08c8bf7215e0f841ee8be50ce2052e10a87cf043104660178359068e19ac32d865915ae2ccc10a8aef07ba2c0a089c02f00721e1c1ac834f068e0a2c01582290c760f641ed8bc9154e315c0ff8b0520e2085459986fc82230e7424583ed06e60dc469b40d183920a2a05dc02f07b20f741e74085805a1e2c3c48b9b010a2aec6b84085973600e46bd835906aa0d3c1a3808506ee0e743398cfb017619ac067c60d238a191205dc35906aa0d3c1a3867319f600e46bd86f71afe2e6c042929501a2475c62240859736100c017405d8806209202ac43307d500be0678055043602ec2ee85d30072021420b83ed005e324c016904100ba0f42042c05508ed0176665841923aa31fc6b34055810a02ec1b0819d001a01140ce808501760d84006811900ba10a42ee85cb06b20d1c21f821902220154114865b0cb22b7431c86708223410405d405586b2046401c834f208a052c0ff8055068e172c0b483590432177421f84290452044440081128297174c05d802d00ba17742e5843f18fe15840ce839b09de10a408c80cf079e0e7c29c84c682330174042814b017617740678429033a00b42e5843f02320e6c63f84ef0202310208cc6dd019d0176042802f019e046402e81e902961b7460f405d805e10a405d80cf06b20d1c1f88c79008a11ec02e8c1f0432320c213866b100107a601780850232033c2ee85cb06b20d1c0228c1f087e0864213820b15b9021605580848213125c2384085805e033c214819d016602bc29584530202323a017c789017a00bc285847d010a2fbc0848119015e14aa084c0450e05021623e850b019e10a412a83f107da00bc05e80bb06c2067401c802d0f161e241ac834f0c7218fc5f48aa903d207fc2f782ed228a34c40428703173a011404f904d07160194295810901191bfe2ce831b222911f623e82548a170954214821b0176142c21486ff033a033c08080bb033a00b425d839b0bba172c34b843f005a02ec1b0914b0bdd1bfe25d825507da10a410d80bb0dfe13043a48a87228a297a3a4cd6708a6359237fc21b09761d2405d819d005a0e6c21482550dfe165406783f307de00bc3c4877d0bba172c409880d10862d243b5833306360c6421f806d01361e4c31c8b0d010223c23c9c78b0f1228e403f88ea8e93305c60a8453805a1e243c390f484ab0954067845307a114ae01687890f0e17642e985cb03d214ac2b084f50e760944374452b800e14aa0f4c5d90b961a5c0f44703805e17742e58359068e10fc10c87008dbb109c67744538bba174c01c8417017600bc1d88a7684ab00bc3c58789176e10a411487d3019d01760ce85dd0b962c62017c02f023202cc057805c8293257405f88fa8217254406088f680bb02f40a4805d005e095405d819d019e00b43c385d90ba6172c2b0873b04a2042c27a84c70dba0e6c22981b108320204677806484ab086c08c8b531726048c66580b30436359c08c802d0f121e1c381874909761b9c12a86ea8e93410c06747038436359c06780bb033a00b42ec85cb09ea0e6c377c41917851b7605d819d005a02f42e585d909ea0e6c20c80cf208a32745e18d0e8cef26ac50c80f916a911de10d847718dd14ae05d8361033a41b2263c0cf085206740808d64805f0174017410d9296277407e89da805f0114023810d005e114e08690450176067401685dd0b9610fc1cd80bd019e1e1c2ec85d308d6158427a873b059e461464e8c2b0a721bba086c5dd0b9610fc10d8a67019d00be05d819d005a177402285cb087e0e6c1ac83470432011c3c48787208a00bc34586b10d660434229873b20e2091c57a44538ba6172c08ec4750ac104361ac8347043217742e5843f033a033c016878b0f12189c0d68d1118560d6c08e402f808a0d641a382190bba172c21f8047029200bc21480cf0072043402c8a550222044c400865b1281044e067845318562ccc61d4111819e1e2c62b84270cb214ac61189eb13060f3407c8a82821b0d641a382190bba172c21f84290176033c01c85d31186043433b8427082e30e423d8a87098d04361ac8347043217742e5843f019e10a46358be50c7e0f4202ec5d3069e017408681110226445a33bcc5720b214aa088c7870ba60d3c39d8111222d14ae3c58c5715bd0e7e1ac8347043217742e5843f0852033c6118427073d043602e80bb06c206743c3852b0e7600342e9834f021a445a295c0bb06c206742e9834f0f2501762ec8355017a03d410d8c6f0176067401c85dd0ba611dc20b805d110d11f6214821b0a1602ea23bc21b017600448a28d38850f01c41e8414d813e00f20a5c19d007217742e98d05082d052605e85cb068e059c0b5804b01760d840ce9166823302ec1b0819d0019045e04f8064805f02f42e58347005645d4017816b02ce045c17e814a822f00e42ee85d3085208a4036841706ce0a2c015863b043602ec1b0819d019e1e1c3be814d00c223fc0a487b102e6143c08c81170162115c3d1809913921cec3a4826f1ace14ac2e1414d8f0e11f44bc414b885208a407b806d00560a2c10d80bb033a00b4095857b02621ed43db8b49107602643aa869d0d3e052c02f807f0fea11da0a5c7870bb2174c47087ad096505268a08978805f10a4114828b005618ec10d87870efa) (q (ReplayFast.packedGroup 6 0x11404f8b9106b701941acc309222d0d56026863307d10d3e36c926a868f145438d42ed860a0c0493484f485bf16dc2de85bf0e460c4c954428b85961faa12ac57b22ae43043ab82d70261094e2008d20849f1a3c13b825a845b148c07a40df81be17bc309868481bf192c34140db81b6000c06f422988260dda10dc57f0b06121a015c02b2509082601583b483d300ac8fd41df805633420d1c02b238d064e01582de829700ac4ca40d180561e8205dc02b21f1021601585e0810700ac1ae4039803e03c40a6402f89920e0a015c02f005618cc1b18a58805b017c01f402b81761a3c068802b010a00e405d85e9005e0d3c1a3814b059e0ba41298695009e020c3a18d77005a2cc48cb852508320faa016c039005a080489a820b0362008461e4083805e0d1c1a7814b05d2013c05d8695059e021406880390bd200b43c587891ae635f437e862516620e7429283eb0832020c1c28d4482970214068802b051600e40a58d730c761bf40f082070fc234520a5c08501a200ac0c98c69007202ec017836306b20d1c3a182d7197e1a540d1804f1aee07a40a5808501a200ac01c874303be11ac05d85e9005e00b43c587890f0e17642e98b0f0d3e1bd48cb8af91ad21064257862506e60f9a0f4c0d1005602143a1803901761a546bb81df08d600b43c385d90b96080489a820b187a00840d8824b054213d464384cd0d4a2c720c9c0d100560a2c04280390f0e0d641a78347032635cc31d86fd151607fc59982151a2a06761038ad083271e243c380d1170600ac0ef846b0bb2174c34f84b316d1034605d8695010a02ec3ae80d10d1e35f2068c039010a1d746bb81df08d600bc1b1878b06b20d1c3a186bd198e013c057819d059e064c0f4820915561da40ed80d1001a202c0c44209807235dc016878b0f120d641a781e703fe45bc3a541e9815e00e46bb80850e8617642e990ff0451064e042819d059e077c235875d0d7a331c05780391aee1d0c016878b0f120d641a7865b03d2189c0d9820904b20a040c98d171666066c0ff87691501082634e80391aee02143a1802f04c61ab424590932109067605d8039010a1d746bb87430f160d641a38209049e2df432d819d042a2b3a104c1df010a1d74017846b0d7a331c02780391aee1d0c104821b0f120d641a382290cb6067410a8ab514921a8c58642298f161e246008b210d462f7210dc78b005a1e24312869d007235dc23580bb0bd2021401785d90ba612bc1b983e90a4a2d7a104c039010a1d746bb80bb0f1607a43a58b7d03ce1da4127818c83bf02ec34d81de83d319ac56b41df83be02ec34a8ae283bf00ac04280390176077c6af87430d1e35820efc69b0175072646e8a34822303ec4d140bb817604440d1c085007202cc0578d5f0d7a32fa088c039017600bc1b18111226a082c85d8c3c8223044401c80bb010a30443c3877d06b20d1c0f282cf05aa0b4416b8261197e0a040d182151a261c0406881c90e462bc4224822d0325068e1408039010a00b48c282a11aee1d740d1802119d20a2c01c8c871aee30443c487870efa17642e58d4309f213445238bf115fe11240cd822d14d9068e01c878706b20d1c61e821915e210ac3028d4282332b3c56887211591044601c80bb022241c46b9802f06c600b42f783df0832021408c81a3166646146b48d770412465c1408201041606c46968c3c834700e489a8667202a021208cc039005a1e243c3802b0eba35dc37491850502344c89a8198822300e405d808506b20d3c0ff811100561d746bb9185215a44d408c8a80822300bc1b1802d0bde00e41a7835903fe0f740888119817600bc1b1802d0bde106401c80850232344c89a919703461da208cc039083246146bb91970416413461e4111810a078c3c38c690e462a9a05dc02f06c600b42f78085017631a408887430e420a2c31d802f04520f6408c803906b20d3c0f4907103bd07a6042803906b20d3c37e8b3303bf07fc6f581de8233021401c802d0f161e241ac834f068e085446181ff20e21bf468a86270227081c62c4111810a02ec634802f06b20d1c0898111042a07241ec8ae103ce077a088c113010a00ac3ae80bb18d21494017802d0f1617642e58359068e04640f49185033a24c45be8beb04322d4c27c84f5009a00842198397090e04441f241e98226021405d8c690a4a00b43c4878703d22eec0ce41e9810a00bc1b1878b06b20d1c4988b7d04320e043cc41198226021405d8c690a4a00bc016878b0f121e1c1ac834709761b9c0ce893116fa08643cc802102320a844a2411989761e2c5be8b53091200b43c387890dce04641cd8a28833b0214015875d0cd62b5c599876903bd046601687870f1212ec3738085005e1e2c1ac834712622df410c8b53086612245144113810a00ac3ae80bb18d21494017802d0f1617642e58201040e196c1058c5717ca2df45a98113230a310421980211a8e06c415084f917d6122450d4113805e00b43c487871a2e0d6c373843309760e2468340bb810a00bc1b1802d0f161e243c38359068e17bc08981190dd246141408215017641c40ce81c907ba2c0c32d8bf683932f94338419d810a1d0c8d58d1481770d641a38119230a08543c4802d0f0e1ba4140802f06c617bc01c834f03fe02ec46181eb2356334a08cc085005e0d8c01685ef0226) (ReplayFast.packedGroup 6 0x27a44fd819b105f0d5c1a282148e9b0a3c07c817d02ee22cc2ef83570e9a08bc415c68314611d3614780f90c0205f40bb88b305e21f042ed816d17820cf441e826d0e0e28543a68a3305161a7453687778eaa28d23a6c28f01f205dc0be88b302da1804178833d04da1c1c50a870914622f0441e828f05e203e43e0817702f20d341ab8a6d146a1eec3aa86a10c7627c48b0810c8e13177c1ab86210d0d1c1e22a809c8c0305dc3c2878314622994519428f82f2271c0bb817912be0c440be88a914ce177c179828f138a0ae428787770c0217fc53b873b0a1e0ae43c085cd02da0d145e0882f0e0d180615c850f0eee1cec3c0817902fa22a42e6816d0bbe0d5c1a28687138608bc5e0833d105e09b4300870790561c22300c83d02f20d5c2ef868713861cec3e081770baa18044d387070ea61d5c37a869f0aee35d44db86770d220dcc86c873e8e0f05e41ab85df0d0e270c417817d1152115c287878102ee257c0b687070b86051404c47078a1e17341a2874d0e0e20ae35d877a8eef05e40bb87c10b9a177c1ab83451af220ac3bb89a5150617fc3438a74950705dc0bc895f0b3a1e040be88a902da2a044e1822f08ae2f043f4882f0e9a1c2a540c5df06ae1a0a415c78102f205f4454816d0bbe1aec41585ff0e1220bc5e08a77844e08bc4ba921b138520ae3e08d7902f2177c1ab8a768fab1a5405982610dc620aa147c1790f82177c1ab828f0e7635e43ea8a778d0e35bc53ac66b13851f7e35789b68fab1f040bc817712be05f40bd87d50fbe188c01d47df82fa05ec01e47d5802e0064621813d19210a3e2e683450ef60bcc3c0817702f2257c188817d1152299c0b685df06ae1aec3698991017e0ab434189c3045e1f7c3ea828e8f8317341a2871f0ef21f02539c17d02ee22c41178a0c94e305dc0bc8a0f01f62682088c17702f2044247cc17702f205ec47c80fb120929be4e280f9146529b607c857b1469299e0bb817902f6243407c88fc8f9b1e0c15c850f0f9a1c22532c5df06ae187c34347c182ee05e44d28a6314c226745bb82fd1416167418d817d119e1dfc2ef83570d062dcc32d822f08ae04640bd892b02fa233c0bb8a0b02da0d5c1a28215043201b40a98b270336295c15a879181362d243c84153817e0ab43e0815294c705dc0bc87270e460722530c17702f21c84088c1111421297e20184bf07d20e2c05d837694bb0aec1554a598992333223cc357069a05e40be847894ab15fc8ad45818b02445a528d18f1c91293e2c0835885b702bc16d825e949b179c8c54a4b8b3e13ca524c20b0cc9035606a85ab02cd291e16386af0e39290625584ad010928e620083e8945b0e6422d839a94530fa422c83ea943718bc8ad4a1788ba1a1223fc3b108fd27fe2d887768efb124c8e044618afe43ec230877c93c309e434786b693bb17a424449db84be0aec13049cf88060f922dfc31d031a16fc0c543df88b21a5c10d869701c60f7c24349cd894243ea4e5c49508e126f6171829f20c126e612985a107d126b62f890c8935317cc1d78628932b02bc8974983a1360dda4bcc17d02f201924b3c2790315250e0bb817b1212030c50f4941873a06cc315493182fa05dc854491782fa05dc47fc023086602321ebc17d02ee05e4001806507ae023247bc17702f602b48ac48f18e1a1aca475c7430c8d23962ed85cd0bf217ec27c48df8d1e097246ac17d02f606cc02148c38e661de2460c69905ba1ce245cc2c3057606ba08ec1fb0319024e2be859f02390246048800101250abe1dc82ae9133362409e8e24911334241448c7c910f010401d851308ce0212442c42b15b513ee15c850f01d645f404d44f789f6171c27b482d86ca0d841b185a70876175c278480d8a2613c2383c2b90e0d14ae2d8816a82c702cc34d852b04c2058c190816909c22032295c69b01660c9c2958169101b1694244480b8a7611c2400c40323191fde2f485e30feb06c40d7825d04c20c7c11982c304ee020a3f5c5190a220e620fcc5c50ba210fa0fbc1f903e6020a0f8c1f103ee020a3b4c3290b521b8c3bd438b809a10cc1f3437986c20e2c3b483770b060de23f0c6bd19da1a123e7c23708ee1af422947b38bf2435a3d8c4cb08dd1e8e11d81888f4316842204799880e07ec03347978386006c2fa8cdd0f27062c8a381af064a0aec015478b838a0b1c0c547898b461cd43bb4787865a18323bec59f010a144c28883788ed303442d383790a2202123a5c37b07d20ddc28c85a10afa116c0424749872e0e6c0a5c59f02951c0e29887548e0314dc23846fd83a6062237bc1d303151b7628884f888a700a422946bd88ca1a12352c1c30d470624182818a8ce707140c4467180520e6a322c2ff031918fe37486f10a2a1c72309c5ad0ef118362d6877a8c0b0b2406b45e18036072c0d445dd8bf630ba2ecc53707a9174e2ab80e28297144c0a541158606045488b45cb87fe0eb404245bf857a142a295c32701aa16ac0b5450b84720c0404144c7838a17d4315447d82fa05ec00d847c895f05dc0bd888488fb070c01d447b8d36121223bc45d046e1a12229c5fb072d11262f186550ca210a6231868487c3178c00e83b1228a43ec1cc8397082211641efc51107b7169c04243cf8aae0fa21dac69904bd0e7e19085a50236059a1c1c27904b50dc634c825c86bb))) (q (ReplayFast.packedGroup 6 0x5f40bb88b5037627ac097c091025d06ee3ad82010cc5051e0bb81790bbe0d5c0a3868312c1051e0bb817912be254c091812d197a17341a289650e4a18e431d8cc912ae252c39d877b0d221cfc3198caf00b20f4420c842712623082097c073184104b60bb8179025a04bc07f80fd15022584427817b11ea17341a281bb0bc6051c0f6877b0dbe45e437080db12ba25440618c850cd632020f6c1470d3a06ec0bc812d025e03fc0be817701fa226c5408961045e1e140bd88f50f8205b44d2873b062635e44b2866b0ade0bcc3aa8d6f107a17d45e08d19056a0ab40cb4147837617942f1814702f204b409780ff02fa05dc07e889b1502258422b822f0f0a05ec47a87c10bb60d4c0f689650e7e26942b782f31af20c4c335828f1ade143c2f8871912c506ee0a38179025a04bc07f817d02ee03f444d8a8112c2115c1178785109e05ec47a87c10bb60d4c2ef85d5037625942b782f303da269439d83131af218e432c895712b20a3c28485030a1a143c4ad895d12aa258c1b987190d9a105c1ec85ee851f05dc0bd817911ea176c0b687e50fd220fc15682b90ed625444b186bb24d507b60bc812d025e03fc0bb80fd12ca15bc0a3817d11362a044b08457045e1e140b6874f02f205dc0bd88f50a06143c4ae860112c506ee0a38179025a04bc07f817d02ee03f444d8a8112c2115c117878502f623d43e0816d0d3a25942b782f30eaa20ec40985090a06143c4ad895d12c61abc300894f134a0ac416f4147825a04bc07f817902ee03f442785cd068a162c2c785330a5e16344ae89a503762562097c17d02ee177c1ab812f1162051c22b86831419051e2ef83570d0604b447c814714e2143c0b6817702f204bc4a9857103da0a3c4d2858f06190a3e09688f9028e29c428781ed02ee05e409789530ae205f4458816d0bbe0d5c14785c30d060bda186c5c302fa22c417bca73056f09bc04e428f825a05dc097858b0a6614bc2c68a09140a05dc42a85cd068a06ee3bd87790dbe1b6c0dd86330bdd06ee2e685df0872138c6a5414783da05dc097812d02f20a3c0dd81470b16163c5048601134907b60bb812f0f0228420ddc177025e05e44a9812d11f2176c1a985090a0614345038a09140218044d281ed14e606ec38d8a470db227bc4f9811105ee02dc1588317106906ee0f68a7302ee2834147817d11620d5c1a285ff0c46275415a809d0f3e1f140dd818f0cb608544f141ed8bbe0d5c0f6428f82ee05f445885df06ae115c22a8a0d140207b630e8686828f04b40bb8179025e254c2b8817d116205b42ef83570b8609bc0a38a0d0d0e299430e89d5140208ac383414782ee04bc0be88b1045e05dc0be809d116104be0bc812d01f62a044cf8177025e2b2c4d2412f82f204b407d85df06ae04bc341899e825f04bc09680fb0b9a05e41a2877b0d76051c53881ed0ade268a0f6c12d11f2143c15c817d02f203ec4508457045e1e14097859102da0d341ab87cd0fd2180c4b4811105de0bdc8b08988828f17341a2877b02fa05e407d88a108ae08bc3c2859111f20d4c0bb816d069a0d5c0bd89c50c02263406d899b017e0ab464285030cd607b43868c8922da0442097c17d02f204b407d88a111f205dc199831b028604fc18a89a5131a2a044e2899f14e2115c27d412d851e177c1ab830d02f60a3c49582b716ea143c15c882b02f226740be88cf02ee282c0b6822f08ae04bc04c812d22fd04be0bd892b02fa233c0bb8a0b01d3050c09f84fa8133051c22b822f0fd20cf4097826d22d6026409e80e8828f08bc0a34703845e0ae417e8703028f051c0a2833d04da0262381c2fd0af6115c117850f05721fa42e1814304de026215bc82b051e05ec4958179133a05f4467817714161f042ed835302da1c2415b82b5055a0ac452b8b27162a29944e28b73134a115c2ce87030e320a2c46e86bb169a15ec28686fe8e0705ec4958179133a05dc505816d0d3a1abc5b288dd0aea1424381482b851e177c1ab8785061b1a0c5b942b7851e1ddc38482b702f226740be88cf02ee282c3e085db06a605b419e910304da16f48ab8b4d061a1c7430e909716e51dde0bb8a0b02f20c6c18a89a5138a2c9a384c179051e26740bb8a0b05fa23722dec26d0e0d0c3634e88dd0af61d5215bc17d119e08ac1178a5714ca2dca147c7c102fa05dc0b6817914ce0a3c07c82f111660adc2da85bd0b6e1424281850d0a1e28ac5178a1514660c3430089a50e161d345e0822b045e27643848a308e9b176c0bb82b5056227644f886af05151c2e2ed835302ee211441e876b0d761c6434e87768c0317341a286d10ef50c360bb8179061a0c4c4fd89c513490ade0bb828f01f205f445982f114ce0d4c0b68179069a18044ec822b056a1d344d28a8114621e1422b882b061a27ec4e28a330c0645fc04e80b70f3e27c487887c50e160adc34e883290570ad41158ad28e9b299c15a817d02ee03e4459822b05e205b42ef83570efe0c4c19e826d013a115c415460182ee0a3c07c817d1166299c3e0816d02f218043a68331055a0ae44fd8a3314ca28c422b89c5134a1d9c35d86d9145e16543b5884314da204a3b3c17702f203e44e289a502fa22cc22b82f10bb605b49358a6d146a1cec34e8d810eaa20ec3b38812938b17341a289a78da61dea3a6c28f01f205dc3a6830f061a) (q (ReplayFast.packedGroup 6 0x41840cd8a7b04561f8a146c01502ee05e40918695051a2ffc41782a320c20b62146c69502ee0d5c1a28725051e06741518214833b05ec49f817702f2048c1308b43015602fc63841518d2a0a8c1308147801617ba098c6bb02ee05e40918cc906ae0d140bd875b025a04c416a8723127a28d42ce81510f7e1f5c10a818f05462d04156828c826305dc0bc81231982282c4ce8b77063616742bd874702a21ef48608130825b1a3c09680e502ee05e40918cc9028e0c540bb8179024617342ef819d00da2ef41058b0515d21d7422085f71989067634e819d079b05f40bb81790246308404883f3079a2c121f9c5cd0bbe081c2c68c6319350f360bb817902461c8c3ae8cc50bf20fcc64d431582ee05e40918cc901ca1a740968147033a0b4416a83ef062a14a403683cd0b6616744e4860b17f114a61ab834504310c560bb81790246332418a8a36879b0f341f7c5df06ae0d1434285f504290f360bb8179024630240b68357068a05ec1e6893f17f208bc0a98b43034e08521e6c17702f2048c664831586ae0d143ae82150bf233120cec179133a005431b8b770af60bf41e64147825a005418a886d033a17bc324864b028e2a2218ac12d02ee05e40918cc905a205dc0bc812307de1c8c2ef8357068a1d7418a8cc50d0a1c3437482a3193608541f9c20716050fbe00a869d02f218dc4e48bff0af60f363ac883b0f6e04c218ac19d0b9a177c39183150bde0d8c1b088830872196443d431582ee05e409180150c6232bc1ea865917ed067600a817702f2048c5bc8b7310da17bc3189055195d04b60bb8179024633241ab8345025a326c18a819d0e4208541038ace833b326c1ab8345042a067218ac17702f2048c66487250e4e04b464d8357068a08543c6412d82ee05e40918cc902f604b439387251892251c05a89d085b330242ed85cd06a605b41a685df06ae0d140bd8cb70a5214dc2968caf06c618c42f785f90bea17ec662871b0d0a32a427884c917da2fc449d822f08ae143c920412d8d1e00540bb817902460d4c1a68357068a0b643188caf0a6e32dc096926885b305dc0bc81230bb617341a9834d06ae0d1416c8cb70a6e32bc1b185ef0bf217ec6628ca909e21d742648b7085b30d9405990610bde122415088e4850f1d74365414f8c62012420383e8828f079c0be817900d503960bb8179024633240be860f01c904b613c82de81cb05dc0bc8123199205f446788e90e46239a00ac0e502f200540f3817d02ee048c0968063009232bc677806a81cb05dc0bc8123025a00540f3817d00c601146108049084e32ba00ac28702ee05e4091812d197a05f416c83ed12f201240228caf18420fc4650801501ca236c211914519510056096817702f2048c1a68357062a07fc16c83ed12f2012465783cd197a0fc41f983ef02fe0a1c0a38c0902fa05ec07288a3112a005446640e585b20fb44bc8049008a17342ef843e802b0c442c882f1026225dc3d787b5168e053c072801485b30d341ab831503fe0a1c096817702f2048c0be82d9199214bc299860f8c1e1c9439088d28c1f234439388f28a6717341a287788a5f04b40bb8179024633241438cbd02fa233c47387230e8623a4660868f04f20e0c4e286b285b31cec16c85cd068a18cc27dc2f70ef50b6616c817702f2048c09683d3195d0b660f181470b221c7c143812d02f205f40bd831105b222342b882f109f604c216cc1470b221c7c143812d02ee05e4091852f05b215c417881310a7e20143d742d98622164438f860f05b232f42b786468a5f0a1c0bc817d0a66183c297856f1159183e0be817905e622b2297c533028e16440a38311050e04b40bb8179024632f460485cd02fa05b42ef8357068a14bc5a3868311560ccc3e9866d0cde054c45787e5113e1dec28186e3114d14be096852f028d14ce0a383110b2204b42b882f102621ebc5a3852f8666054218ac287025a05dc0bc8123028e05f403588bb117a22741f683110b220c542b882f102621c7c27dc7af168e20140a883330a7d0b6629f88090fba0b6218ac17d19921c9445f4287825a05dc0bc8123028e0a1c1f6817d02f201ac0f38065008a14bc610428782ee05e4091812d028e05f414381e7062a018a143c12d02ee05e409181470a6632bc14384fa8c0705e40be88270bb6177c0bd8917002e053401d81d50791113e227809c837705f40bc81ba8a6705dc0bc8123025a14cc61081e10b1b01340be81770402022c0108207193514ce0a3852f80de078218ac045009230841438cae861b1c3431242df992e003c62441ed8a6e0f4a0ddc04900c5051e0a3830d05e20b7c0f681bb02ee05e4091812d197a17341a2877b0d221cfc3198caf062a18e419984fb9842011486e89308667109c1e843158b9a05f40bb85df146a22dc2b8860b00da109c21f8a24861b051c0bb8a0b0ae205f445882df03da06ec0bc8123025a32f42e683450ef60bdc3198caf14220bf431c83d1084e182a17bc6910e7d0b7e39d81ed825a05dc0bc81230b9a0d1466481ed0ef20a3e14787250e4628da147c60f141507b60bb8179024604b466485cd068a28d450887270ef228fa097c20102fa05dc20c812e837704b40bb81790246177c1ab81bb19921a0c5068a310e4a28ea0ddc73b03761d6c33041bb825a05dc0bc81230e76177c1ab86830832) (ReplayFast.packedGroup 6 0x4cc0748099039215cc4db85770cee257c0be88a9002a176c2e685df0baa01b409e8071192226c4220843f004e23dc20084b0826305e404c85cd068a054c4d8860d0ef21a44098415382f202640e4813302ee16cc4ce82f30f0203e44af831102f623f40be88a902da01c40a98991138a0b4415c87908267072409980e98e3e17341a2817702f203940e4809901d22672099c17901322674179878101f205dc4af831102f623f407280150c6e176c1a9816d0eae20c441d883d107e2f0415682b905622644168898b138a26942ce876b10261aec28487df0e3103e60bc8099133a05dc4af831102f623f40be88a901ca005431b816d06ae17042dc845108ae112c33b8529136219340e482ef01f21d5c41e8bc1056a0ae44b782d10c3e285a07cc0e50b9a05dc0bc83450e3e03a639180df8ef2269204cc0e5013203a407c82d301bd03e60bb80e5013203e43c08a3481d305f40bb80e5013203e445980150b9a05e41a28227045e0434294864b01d205f40bb80e5013203e4459822f0a5200540bc8227021a29b40e4864b044627a442d8a670c6e0d4c1a6828f0f7620ec0fd87b707de21d42f789f10d1e09fa06fc17701ca026407c82f114ce05b40bc80df0b6a16dc28185090a1e14345178a2b05a22854300874d134a2f04531870a81bf05dc072809901f2299c00a863702f2037c15682b913f60b444e289a5039229b453187bb107620c441f81330b2a28bc36c83cd0ece14a2099c17d02ee039404c80f9116605b440984570ed614a435d83cc81d313ec3bc40df82da0264178910301320bc400a863704aa072204cc17b125607bc168850f0f0604cc305817d119e05dc50580e502da037c5b9822f08ae03a404c43398d22314a06fc17b125607bc168850f0266037c00a85df06ae0ce41f9c5ff0d090ce631b8afd16ed07be09980df0c1605f4467817b01ca005431b85db06a605b43bb81ef18261c742ff858d16e6203c16c41ef81ca1ddc09980df0c1605f4467817b125605dc50580150c6e05b40bc8a1b0a6626943bf83f316e608bc04c8bc10b6e20f43ac8b768267037c305817b1256005431b833905720ac41688b1502661abc0e48b6501722e12099c17b12560ae416882b514ae0cdc2ed8353101e2dcc31d81c881bf2ddc1fa82d10d3e2d943508b15026605f446780df1512089c34e860b002a18dc2ed8353069a175413f84b902fe0dcc0f78b4d0b7a1f421fac69d02fa233c06f8a89044e18ec5b987810c1605ec49580e50bb60d4c0b6871d0eee203c30e8a57169a0ad42de833c82671a740be88cf01be2a24113863b16e6176c1a98b5502660b4438e880f0c3a235452b413382fa233c22880df1512089c34e85db06a60d342ea86a10d3e2c545b2827f097205fc1b387fa81bf1a740be88cf0bb60d4c1a681c901be08ac1178a5716e6203c16886a1229a2c5206fc1c90af605f446781771416005431b85cd0bbe18ec5b9864d16aa114406f8b490ff2026c1fa806d00e2183a06fc17d119e00540e4863b16e619345aa860b02f624ac43685db0bbe17541ab87b5026602e45b284b909660ddc34d80de8c771e040be88cf02f624ac0bb8a0b01ca005431b85db06a605b4381845705a21c742ff863999761fcc410460f879610fc5ae460b85fa2dda2cdc75908a214c22c6c22f08ae2f7a297c457177232ea18ac0e50a5a005450d869d0c6e05dc0bc8533134a05dc0bc8953063616440be88a10bb60d4c0bd811114c215bc3a88831107220fc40e876b0d761c6c2ff8cbb062a267a296c01514361a7407286370bb60d4c0be817702f205ec07e80ff113614cc4d287270b1e0c4c4b282f30ea620c441c883f103a1dac35d871b0bfe32ec18a89608a5305dc0bc89c301f228c21f9c2d5079b176c1a9871b02fa05ec18ac61f05b3187402142d58bbe0d5c386868485a303941688b74839303940bb817903910b460bb817914dd0676072817702f22c9c4f980fb1319054602483e881cb039434c8131802a04be317873e825b17e42f7412383ce422a08cc17d02ee288446d806f15d10396098817702f2048c66485cd068a1de4072812d025e054416881190e4e0672168c5cd06a605f40bb834d0bbe0d5c1a2820b040e308464d80910b1a00846578439011614dc0038cb7051b1a4c271848882a305dc0bc8123198a1d740a8819d82321c94588415182ee05e40918cc50eba0d4c0be834d06ae0d1410582071842326c048858d00420fcc65781b1011614dc1408007196e1a6c5da8488825f05dc0bc812302a233143ae8b05025e082c1ea8c210b1a32ba0a8c17702f2048c660817702f2048c34a8151160a28dc103819d0546326a0a8c151041631720a8c17702f2048c3b18765181205b40bd81510232282c4958b770446081c3a3815319360a8c593415182ee05e40918015079a1c8c58181db0cb6081c6308bf71936192c0a8413182ee05e40918cc906ae0d1429980e5025a49cc146872704321d74036813119890a3616882d502ee05e40918cc10bb60d4c0bd828d198a1c6416c87250e8a0a3c49f8bfd0a1e0804604816d06ae0d1410c919700da166c2258baa85b305dc0bc8123198a00542ed85cd06a605f41a68357068a05ec5ff8947180e1bd415c82d90d3632dc29b8caf0432013447f918919510b661ab8345042a30240b6818f05b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dc0bd817901fe23d415c850f02fa226c3c180150c6e05b4393858f062625942b782f30eae20ec41e88131782114422b822712ae2584326810c81370264072809b01f605dc0bc8015013a286c29989a50b1e15c434e80b711f20ae428787830c6e177c1ab80df02220fcc57e40df82ee05f4458816d141a29cc097409b82ee05e40728015013a286c29989a50132254c2c8817d11421a7405b88f90572143c3c1863702da037c073899f01360cd411389710c9a26642cd8110813705e40b688f902fa22840bb89530b22039c4cf831b013629840a040e7845e115c04d40df81ca051404c409d816e039404c88f90572143c3c1817d02da05e4074859101f6228404e899f045e115c0a2809a813b05e404c80e501d203ec2c880b711f2143c3c1801502da051406f896901ce170c409826f107604cc04e8970826705140bc863706a60d340888811229a262204ec17d02f22284113809c81cf026407280e901f605e406f896902fa228422a89970c42039a06fc01501ca02640bc80b711f20ae428787830b9a05dc1a2811102661c7c39080de826703ec0bc817d114205b447c8591028a050c228899902221934177822b0c6e05043ab813f026620da0a2c56f0221050e115809b828a170c137809a828305f40bc88a10c6e05b42dc8451133219341778111178220f43ab40e9816e039404c88f9057200542ed817d02ee05e42ea88b112a603a40e4845108ae280c506864d021a0be441484130972281a074c17701d227540be88b1016e026407280150b9a0d140a0845108ae280c506877b0ef2192417b414191f205dc0be88b1045605e44a985710a1e1e0c31b816d056e20f42e18535037903a60bb885502fa22c4072801502f2177c1ab80e914e6089c086864d140611440e481430d0903a604c817702f2254c2b8817d116202dc07288f90572143c3c180150c6e05b407489a50b1e0504500819d14c2072422884570896280c5068a050c9a11dc086811113c60be43ab8319254d0726072809902ee05e44d28a610b1e254c2b880b711f2143c3c180150c6e05b4409883b037b1eec088419d82ee05f4458816d0bfe18840ce414188aa1d3a074c09902ee05e44a9857110aa05f445880b701ca23e42878783002a18dc0b680e9028217fc0a1819d8a5e28320a1c5cd068a18543bd83390ef105060bb817d1162177c1ab81410d0a28320a0c16d025f115c3a740e982ee026400a85cd068a162c504877b0ef21b6c09740e78bbe0d5c34240b78132039400a86370bb60d4c0be817701ce03ec07e88b1141e02dc074828b0e3a203c50085ff141a29cc65d85bd104103a605b809901ca039c07d817701fa283c2ef835701d229cc07cc61f0d0903a634e80e701ca026407e80fb02ee283c08882fd0ae2005431b875910722074418883f02f2286c29989a514c2163c05b817d1162176c1a980f906621dac35d871b0bfe187c0748679141903e634e80e701ca026407e80fb02ee044417e8571002a18dc3ac883d02f2286c29989a50efe02dc0b68bc101f20c5c0ce40f98efe05dc0b68357068a2f0418c8a5b13c502de04c80e501ce03ec0bb80fd141e05ec4828571002a18dc0bc89d501f21a7450d8533134a044453082fd0eb220dc3d48815140e1abc4f780b718d903e6072809901ce03f40bb80fb02fa22c41158a0f002a18dc2ed83530e3a03a404e817702fa22c41a985db0e3a03a42ff817b120a08ac2ea879f04da1ea43f78821102a19e45038a0d0c3a2804286886881d3115c22a8a0d0c3a2802073c09901ca005431b85db06a605f40bc80f9062a1c74074814111f22284073814308ae11544cf861d132d050e0be8179114225a411581c90135039e0be8179114225a411582b502ee254c1a985db0e3a17fc31b816d069a04f40a181ef133e1e1465d858d1042208c8b587cb01ce06f40bf826704fe26220f7c17d02f60b620e4c17d02f222844b4822b06a6176c38e85ff02f609b4410867905b2267a0a0c3530bb6026418a871d0bfe03940be817702f205ec07f894902820b644b0414182ee05e4072809901fe05f444d822b002a18dc0a040e981ca026407c83530bb60c5438e85ff002a18dc07481ef02fa05e445081c9133d07be1a985db01320c5438e85ff01ca005431b817d02ee05e407f889b12c20726117814188ae18e207cc17702f229c407f896281d302642ed835302f203a44d08315101d03a604c80e50bb60d4c0bb817901fe258c296880e813303942ed835302fa05e404c899d115203e4115822f12de14a407482d1101e187c16a871a81d3005404c80f901ca05e44ce817d115208bc29481c9044e25d432689ab0aee1144325822b12de088c4c08337067605dc4af817b11fa214c31b835302da0d1428780e901d602f405f80c1028226444dd8813033620ec15588111316092c37285ee81d3026407c81c902f205f4454822712ea0054072899d045e14a432689ab0aee0cd431b87a722ae03a43ab4145827a05145ac80ea82a7143c15c8aac82671ea407541318d9e17ba07cc0f902f202644ce80e502ee257c188817d115204cc2d980e9026226940a9809b0f3607bc41f83a283df03a40bc8099133a0724179878102ee257c188817b11fa005431b85db06a605b43ce826d22ae0cf43a982b90d3a1c64168415382621cec0bb817901ca) (ReplayFast.packedGroup 6 0x17ec2fb873d1cba141c952848b09260a12283c0ab1c290f6605780ab1d410e2e0578e36850b278472d40cf87160a140679218850b0044067850707b203dc3f982850f82203c726889905ae14ec08345078fe6033c14283d90866001c13687910c66000c1cd84bb155e39321ecc79d019f1fcc1c580cf05090ace31983ea819f00443f180cf0c6e000c2838e56819f001c001866b019e10642198a491b15033e1cb839b073a12ec06783d908e50a1615987e307160acc14280ab1e810a16001801110421fec05e880507e2000c72b866b23fa106414280ce90431f8c40e47fb88fa1fea40ec0111ca520460558810902f02ac71143d98a4a0fb41f2438b8e7a0f621c1c26d08660e0c1c5481580221f2a408c0af1d4516f60558e1a88631a5471b43d980221f0400883d90f390f762de839a87b31fcc1598011101e03dc05e800b00060d9c726853b10162abc52884bb06de1a3c1cd85ef086210cc1ee83d902ca226450c480f8016201a404c49325490ace008879d00221fcc0018e4107e20aca402c1d5077220142dc47df800607143ef4549874602142a483e4900f18cc84a4805839218aa3fdc6a5044a070c8a381af031608c419288b901051e4e66e81c50f251fe645c802a8fe70044059861f0fe617ec3f1c1c30fc51fce39e8e548fdf1cdc3f2c3230ef51f8e00187df831609240d7427d84fa06323eec6b70d620d1e16383468faf081c90947d38c6629f23e8c1c312cd1f3605580af1d2d1f2e05580af1c211f1613591c08f8302ac7094783815602bc74841538f06054a3dfc4270f5d172e2139100886f10342e5442f886e10bc04247bd89d210dc1cd47bb8aba053a3dbc5ab01191ed62ae83e88e93000c00387488f5f0834880479b87e21e6a3d3c46b02011e7e0578e2a8f3b02bc712479b88de12ec8ae42b38a720aca29fc53f100e32b465887e68f3313641db83988e930e2c219826d0e91184e37683290c251e5e26c83988e931d241f54791871610cc229838304cd1e360558ed08f1302ac70b478581663a1a3bbc0b31cf51d2e059874a8ecf003c708476585821c723b1c00f1c2d1a7e055869e8eb702cc0578f2e8eb312ec69f475788de125c7204095883202523aac39d229d1d4e24983a48e9f0044716474d802239023a5c0ab1d591d1e2d781668e4302cc37f460d80261832343c49509261a1a385c4930f611c2624a84931d191c0e24b87b08dff02bc71746d981661b62371cef10dbf003c714414d8a3214740a646db8026486236cd25f1ec51b362ae83ea8d97003c73446b59c8a00447b246a183d628f234fc0af1d2910162028abc8d0f02ac70f4679a4fe3dc233bc00f1cdd19c60078e7a8cdf004c7314661813e000c330466d893640c2330c14d0287050c01f465b8b8a174421c45218a4200ea32cc09f0c3a1694046463b846a020a30ec003000e187231cc2a30dd9187e00890c48c3b027c30ad079011a0cac0b3460f8a4a0422306c0111c25182e26590428c0b05046e1433d867a370c0078d8c8a4303d4290803e8c0317142e784f28b0f018c0338587222d172e20a80848b87168467845c18976099a2dec3eb07ce167c2bf85628b73000c1dc80408b6f0b1c38e45b582f205f403145b385fe06722cdc511097116563a186ac8b230a9489b458f80223642034cbc700d11636274843e8aef175c27c4571865a1ba21fec31d01050e8e1fe83a28ad3006c93643b3876600f22b3c31d063e177229ac3f118990f6e1f58a2907b50a5e01282970c0a06ba299c5c50b8e12e2297c5d10bae12e2296c01b035d14ae00d81cb035d14a600d87ac8a1b37ec37a8df4857f0afc07a450380ca0c2403344fb890a12242be84b886030c0403544b7865a1de20fec1fd03ea020a25ac0b305460972257c2a1021911ee1038b2288ef02cc12e446185ae40ea1adc35b00cd0d3e2be858307d10cde1a783371c090d3e249834e88af135c24244518712101620c8b6b07d50fd61d0905687e7155c15b83df07d50fbe29282ee87af007492243cf896e173c25a43cd899647721d1c40501090e0e0a583ea869f126c6c9433d8026050219dc00f1b1d0cde24984951b2d04be012812e82a705cc0a9416f82de1bfa104c5f30411077e02381de8663012452f431586be1182189c3ab0b950c463a583e685fb0bf45c2411188b20442186c40113710bde00383d685e717c418642f18c6228e2177c69b02050b661df89cc85ab02b446542d38092273a168c0490f310ae634989bc856f18cc1e742b1815612ba157c365102d0ab600e8c8a851f15ec3dd40e7804a039a072c0ab01c90266191809881ab0c9c06a428b8a36291a137c02711ed09b6026891684cf17ec33842558be60aba117c32f13fd08b6197852a821f17ec087422b88fa1e5a111c515069d07be059847a83930b3411641bd86461e220cec69b20c105b634d9268828b1a3c13c8383059e43ca0a1c2c901e905060088d88827f0d84867413388024512097c2a1025e22e4086412f854202ac086826105fe09fa088c45b06ed0436055825c81fb15a42e2856681d313441c340e78bf20aa40d840e58d2a0a9412e40df8d1e1ad205bc231042502760fd81888137178c1fc837708b60f9a04cc7350b461de200ac5cd02ee05e41a2801501ca02644d287790ef618bc17b4099816e039404c809b01fa)) (q (ReplayFast.packedGroup 6 0x8544de808b0122008c21c49bd802626ee1998c249373004c67049b78d2a09724d8c01719c926ae19182e8934b1a3c66a42f585920bd24d1c583096526860e082710315037e13c80de933f262407a45b3854616cc25a499d8b460bba4cdc5f90546265a4ccc4f909f5265e0d78233036126460e3820f167526363bd8b4b0b520bba4c5c2c508ed262628b851d0909260628e82be8b6f14542db4951804a25424bcc37b079125de192831f06820cfc13f868f04c1059619380dd02c925d63a3816702d2007c06e49718032035a1acc58506b125be16e83b48e5325a47908729201125a64b1901b0a7a3c8a4b1c5390a6e3cb24b0c36322e125762f1864e8c770c9431d495b863a0aaa4acc1cf031116fe34782790b7d255e18388d4894f129c46843fd85760ff23fac68f0bce002c00287f492ab18bc50d87390b4615f42b04953855200940d74951895e0a842f281ae929f17cc2f7494b877618a24a4c949129614e429d8ff292973fec29e8fea92933c7c78c85371e2d251e4a38f011dee14dc77a4947a1d214f429d8f7c927f1a6c05984890b361662415c82b1f9a3c2429e8fb8905720ac29d85371e0d20ae4158f128b331a6c2cc43db869e0f6a49ec271052a11da498c279030d0a5e059829691e30a94378429789ce0a94445410d852202ac012829711e20432495c3f90a5d1936326921a922f1a5415185f90de124160558a7891ff067452e816c91fb3bec3a18efc91f31d7477f48f791e63e847d384971c9d23ce479922f1ca923ce24d84951f9123c614982c501ad239e27b84f50a260e5a3a3c0af0156059a047c08b0e8e023a23bc69b08ed237634a8260821b179408648db8d2a1a643ba48d58b0a445a3f8c0250fe116fe2df825e91a71a34001814b090923463468486919f1a2c35b86b10a3e0b1c38d48cd8d1a12a424248cb8bca178c1f484870912160c1edc51107b522fe2be85110b3e02120a5d0fb06f6052c24348bd8b42021245dc40306ed021e04381288a93011c2a4416f8efe05ba104c02704111f4e1b187d2900f0d8c40340cd8be603323efc5f50fbd0ece00e83b287e718cc1f946038092180a18ac31506f50bf63c082fc911b17e444647bd80461ef23ccc5f70f3112d634984b4861b18c418647b5809e1ed2366c04f0d990f5e2f983d68563009415848b7813e34a245ac36300463392422c029108922ce1b0906a9163119490d48ad8c664422296c5f5039a14b23c9c0050f25229e0088c4e870701342198023070522863a18ddc902b0d8c85d48058d1223c237dc8050df5033e45380cf1029208e055882286df02ac0578e9c866f02ac75540cf8022033a083c0ab1db1033e1b78011019e002c08383370c661ecc45388a10f210cde00888a70a0e1cf419b436f914e0dbc2de4069800e01a2067c8a7019e004445543378022229c19b48ab8156386237dc3850df60652453c011019e229c1b6879e8f6b18cc3da46cd8c661b32454c0af1e55229e1b68011020e229c31980cf06de39ba453c36d020e033c0058013114e22a424a84931c7e39d4884896703420512454c00b020e229c3d980cf00224a9473b48a7914e033c1d348a78022004c067873d1c7d228e2f890d691431324902489f831606340e081f0911b0a9c10881b090d307ec8a347fb88c61fea429c1b30c5120be1ce90c6902f18ac3fdc2410d051e4e2fa87928f9717e43fd46878d121c34358412d8d1204b2083c011020e033c3cf87cb06db132c1b6846e820f041c343881706db0db486348178d0e1ec408347c183aa0272343c0110156205c623853b05ae11c4841848b0d0e04140f1872d13c21f040f582fc820f004405580cf1cf2386416b853b019e000c0038107198604ec09e820125112026265903c8e9310845e147298a76404a067c46b019d10c63ae872887bb1334446433780261f02067c869066e17dc2fd801107ba033c00984310e9220248418525029d2026404873d0fae392a404ce3b10aa396a3a4ce590e7a391a218ce530e7a39021eec36f002202bc71387d71c6d0cde4348809002210c4057800b105e17bc34a868f04ae1a64429874907ba106419b889d84162e3a19bcd99066e4a92429c367079e03f4429482f886202bc1b38013105e18c431780fd1c8204741268279079e214a417c0cf0006391c3fd873d1cb110c60678011015e002c7198e2d0c6217bc34784309013000c5b180af10d2002c41785ef0d1e0044218c809086120be00880af019e38cc317882f1c71214e73f8e830926214a404c8091c6901a60a7840703f601a408e48998b521dca446c289050d220e34785ee90d3004443485fb0a0e004c39e87c090eb179450d8739089221b61a18b4a90d3000c00987c10e7a1fec283485584f20472429c53b05ae2d9237dc1b30df5213e197877a900b19a433247ef83ce194a2dcc7ef1435033640283d703aa03342dc436f8a7246bc1b78470908b17ec3fd4843800e07ec04e8835806e019a417c0030a6e20ba419c09703ce446a417d15f0df10ce60058338905714e47e148298ef61cda411c0af1d25033e00980ce904316a43bc480f815e3c223f9c53b0fc70b5c598479d815e38c21eec003000e0f721c1c39707060e6a309c6130dcd0a1664f8626819f004414280cf0bee17ec3e08e4b0fae38ea3c8c0ab1c410a1600887f3019e) (q (ReplayFast.packedGroup 6 0x6142ed85cd02f611e412b8001000e01140dd82a311b2422401e84f906e612144dd84f50abe06e20ddc119002a05e40be88271236104c23c800703ba0114000825703b207fc0c285db0b9a177c0bd81bb11b2422401e843b06e6121c27989bb1285077608c801502f205f4413891b0826011c23c41d982ee00540bc817d104e246c1af81850bb617342ea8357068a05ec2b0869b01664224825801b007a0dcc24284f911ca0a8c13741bb82320b7a0bbc119002a05e40be88271236104c23c8001023200541a9817d06ae05ec01d834d03b1046600a817902fa209c48d83ed02f604642da804502ee30d484481dc82ef00540bc817d104e04642da804521ee17342ef8357068a06ec23e8213087e07fc0bb8d091936109c09e820b13c906ee00a817902fa209c08c818903662aca0dcc01502f205f4413891b07da0f4469d405987ee1f9a00ac1b90f92005402c81ba8373177c2ed817d0baa1f240bd8015137a000401e8047000e095c02c8705082e077c317861b07921734453885518a612e41c78841008e005400881b91892319c3a98c5e802b005408c85b5126e01141368c2c802b09442928015059e1f24024840708f211f43018d01215630b2128c2511a5605f40bc894d185a243465089c705ed253602285b502323154007860319ad24360ff813d04db3154036817702f20d5c1a2817b001e335c23e82131a0208144a680b512050946128890d04da046449bc1ff02fa05e487b85b5194201144e6490d8baa094423585cd0ac205f40bc82f7823243da136c46b04d9094612889cf185909b60bc817712be05ec48685db0baa315425880b91455094617b801506c611ac0ff81850bb617340bb817b04da347c27984cb126e28bc05f8b3904a2412a17bc363139e30b417b904a939f01242da81e70f92101c23c847d216a34023e4c7c9123705f40bc891a8f9305f40bc87c8939b04f461646558c6219524e3c0b1138d1c1600485b483ff05f40bc87050092046403583ed008a06140ff4705830a05f40bc89bd0b6a1c1463b49c782ee05e42ac804f02411c1641381188c3705f40bd803d0c3600ea1a6c17d02f60f0c01e42b1884e2f0a0c2c2b1138e0d4c1a68357068a0614667800f18a106164e38705030a005402288d913930b3c85547058e0a04642da49c78e0a04640c680ab030a00540bb817b0032091c06b4705938e00040c28015068a0d340bb8179015604841748633004e177c38283eb0b9a11024e3c04901560d8c006470582fa05dc1ab8345009a1c141588214830b06144e2c36300922cda0c2c0ab056205dc0bd89c51a12271c00f8184938f05dc15889c51a1202ac0bd8c3500322b1406b49c5823214940be817921a20f4a4e1c281059e06724dec17d02f216d402c80649237046403548d99832003c61248c988020dda463c5f52191222625d91a4830b25c414081848d7f0ebc87d418582fa05ec0c2803a8c97082c8cb455f899613446b144f58b9a177c21d817d02ee0d5c1a282191376287c46c806f15cd07fe4e28c7c835707142fa81aa823307fc23e811884df08640d841858366065a08cc11903ce475c0be81770b9a177c21c8357068a0854048818483bb313461841b99a4a004462d4119837201140f38119030906e60f38119003a0d5c1a2821502fa05dc0458185a11630a208cc357068a08541b081ff0bb617342ef85d500da10fc0dc85f70d2a077413784f5002a046417388c9050206142f7862f246e0ec41cb90fb00063354259418583fe05f40bd8001000e061227ac5cd02ee05e42ea88c70ac202bc861811f00021afa137c5f704dd07760dc85f70b9a177c036843f03ba09be271801d073507762e6820b03ce17542af8015059e07720c2c18504b906e62e685df00da10fc1b0835704de06e4342921b0be6192c2f785db0b9a05dc0bc834d0baa0d1434d869909ea157c1cd80150002000c09082e884df17342ef806d087e0d5c1a2821502ee05ec013826f0156035c14086bf1112231c08c88c905ce421c6848d0d0a6e3462464c20b0332342468685391935231e2e685d50ac20b9c2af48898b9a175400a83b50abd1afe0ff817d02f606160c2803a83730d142e6877b0416177c036843f06ae08540ff85db06a605dc0bd82ab1112246c4f28af1156e02fc63e89c5191a0fb435f875d15da324446381b90e3107fe1a6835703fe26f44e188a691130d4c1a282ab02fa05dc21388c91aaa22245604943827a05dc4a189f6938705f40bc806506be011c0ef862f04ae17bc11485df06ae0f0c342895c937710ac4dd8d3a918f05f40bc800700c904660be8177118e04624ddc421084e30c2453c8a71375077e2e685d50aca077a4dec05906ae0d340ff84131377335c0078c54914f004c45349b98bee42da4d8c363136101660f38059137207ec4dd8367246e180c00889bc83bf00542ed85cd02ee0d342ef834503bd26f61a9834d06ae0d1460c90b518a126ee23e89b883bf0ba405781de937326ec1a6835703fe101c4dc49bb86ce0fb42ef85d50796105c0fd8059137a270c00989bb0b9a05f40bb85df004210e404649c58666307212bc5db0b9a05dc1a685df0baa0d1434c869b0abe005412b81df05d1270e1b08029001a033c059801319cd26f62ea85df06ce0f2c02c841703f60fb41e585cd02fa05dc2ef8357068a) (ReplayFast.packedGroup 6 0x8a445d83ed0822122c7608ebb05a2206c76285f70f3242fc02b847e9037206c74987ad1d7a04040f68ec6903702cc1d28ebc85a323bc8a283b1003a00348a080530dfa488c01e406980920274034881b05a127e61af87db9e823ada36dc6db0fb63d32190c51b0641274e00b8045013e023a233c46706ed24a601485fb03591afe2f983af0c4a146c35f4911875e274a0efc6310802077a136c37721c609b432747278e4e199a452c00709e91db649480c51221124e2498e1f1da6125477644938926387424d8ecc8927125c2498e168ac7030406189f882eb0f8c1f3804f0ac505c60ba8171114901fe1b0836300fe10ea334c76d0cd21c6a505c2410d090b3629182cd0e35282602190a50391238632f88e08ed70904121804286370c6c3b5446988d2090c3414a07815e0002502c0ad004a1a6c1508a0391a20972500c5c90bae13ca4ffc0d106ed0fe61fc808486e718cc25f88bb2126116c1b949fb8d161ada4f9c51b0516347412e46eb833a026437549978d1618bc39b48d18f920672129c4a911a107660ec804d071a10b412948b984c611da410c6ed0dd20c8c41047c9932e06c445c87c893e301341d149ef8912121c4f5c4dd089f12940424227844e113a4f4c065149e019a4f1c2a3226d27664c687368c7717dc31d49d7a1f60bcc231838c93ab10b41f349d387320e5c2b488d2939f118c0f449cda18e0e748f787b09393007c68249c78b0602124dec9c904bd06962f281af031606b40d28188911b17e4010888d132e020a4ddc0211119263e20386549303108c94f495f885644024a7c1f1010606fc0c4494d816600024a1c08303e224de0e881889237011c09448db855606fc041419b926e066c0cf8188833724dc19688db1342066c3bc88210eea171c31c867323b21c720cdc19b065a246c49b894283370cb44d088db126e066c13a8083128708cc0c4419b84b6097c0cd8cda926f0cb44d081f092370b7404189a10429032e0e680ca80ab013402a49138bee138c244890d890a24061cd8a2d0b4215f43f58084918717a42fb839b0de216b419188c291cb07dc2244345863e0d121fec2ff07f923762d084590109236628f871891a7169c0f448cb87ae1f648a282550a22160c2d3856901090f7e1d785f309c61a4c1cc839300061afc1ef8488882f105c86a48bf86c2253a45ec04907450c7618e818d03160af41a2435986b222ec01b8826914f100c8a243738c660e341b9855307d1032e00d835f07861f6441280cb007e014c511489f841e06a2443c99f0a3a0afc4c547a588262092109c33f0696084a236c45f01090d4e0a78de90b42101c464811106f6146463d80848497091c125926e834b06940d3846c82d717ec3d2410f88a6043c22c8352824304840b581268b870b4c201841913050f6e17783db0b310a5e05585c302c60a5a420c2a10bb9059e1978166889f113c24c40f9848203e22a3c6330a8d1fe61718741065209823fbc33f0696086235ec5a1087d15ee0078f4e800300044d2453182e215ec298828e8c43090431086bc86430efc87d43098e2a02120b5c32102d5059e2d88166860701145c8830900c90c0618183008feb1fd43fb8915018a244a3fbc0bf0182294a3fac9d71202030c4e94317862e1daa3f7c69309be12223f3c20b1bb11f2617f831f01051e4e01485fb035a1e940c5818908db0c94236475f84a60bc405d88c88e4b128404247098e4a078a382c0bb07d110de25484368cdb116c042466986a21a1231dc4e90735186e1a883410429180e75c8ec509923af22efc45900cd05a6231862482cb05940b445db94a23d8c7c5849b1c8517560078e388a8f151c1f445cd8baa1734384866c8bab3fdc80084971cd1173673487091d0d099e2fd8267145a168404243df8b4215f425083df010a02ec91545c3852e139c0ff811b05dd16fe2d285ab05dd16d633586628397071c0e580828ad311642afc3bb06ed152624285c3091113d634684a90295033600e8361103207540668a9309e9142e1bb840b03d113d61dc801d007d0de61ef837915ee02321c1c6330705052e0a5848488fb0bfc0414001800216fa23cc0010fe9052e000814a88db00043fc4445800218ea1edc00107b510de00088d2885f000446543fd80020ff220bc0010f250fde000889e87e7000421b43e1800215221efc001085d0e8e00083f2871f00041d141fd800207f21c6c00114810cc6000833083e300040f841f7800207da1bcc001110d0c56000831486af00043fb435380020de21a6c00107bd0d16000850a862700041f0431180020c4a186c001062100ae000802a8413000410441e9800207a20d1c0010345064e000819281a3000406840bb800202ea17bc0012249021600080848107000404142df87560fe41bb426f8002008c0268395117e0faa136c23d0d79095e859875f2425032e296856901962602128d1370d320b9c14084450e8107fe15288dc83e707cc120818883bf10ac1058a4903c2077633487ee83b3013418641bb800217dc2be84b109c628b445e839a82f7000405683b109ca0e541cc85e502f643ec16a821b08b2128445e41b98bf242da0c2c62f0f6505f62f990b882f70e341bb41498292263a0bcc697090105de8f8846c823310845944015880218c4327400182ee046400a817902fa209c48d841303fe)))) (q (q (ReplayFast.packedGroup 6 0x19ec38d407386121a1201fc68b0d6218bc871865108c601cc1b18365017203142d8832f007e1cfc52a80850e1e2d2a01fc0b921c601cc1b18365018a0cbc31786510d161ac42318361000a0d7c4fd82c705fe020c33e82410486030c01f40c58c5e1a2c39c89970afe169408d856081731a2c35890e30c5e1944231807306c20d940608005001627ec06280b9048e1cfc39c85a30652269a062c62f0d1603844af83290da6255c3bd40c18a2a03044cb86d1164903062bf859f010902e634586b100e602e41b2836109ee145452586d1132d02e6871862f0ca2118c34586b10172030434387150b7215fc04240c1818a1a2c35890e30c5e1944231807306c20d7c061800501810316871862f0ca2118c50540c38a3e0f22060c0410a460fca05cc0730bce438c317865108c61a2c35889fb058e02e433e80750b461ce417188c88173171c09686f10e3501d64cb8a1b0ee211f2039c62f0ca21a2c35880730c223f7a039d0e301b6265c2bf852513f618bc345873905fe030432884630d620b1c31b869d0e3e3f7c098871b11ba021435d868501f217dc36b86d50b1215542d28553043e08dc121809113c2093408a83191116064406180c500ea01cc0b9848f092202e40de87810ea220c441b883b107e1ea440980eb11360c6c45740eb889603ac15a896a80e7042c0398a1d00de2b92039c07100e6279a085c8d711c2231203ac81f112a223c03a8890818b36948378da2818705c42478491018602e4062893b127224cc44b877f021503163b6877f029203140b78893089624820a4c88f121e2424085c44b0a61030e0a4810b018a030c47a419188c602142c482c70e361aec38f828f02e2089c0a484cb098238fc0098190844f0b1c38d86bb08c61c7c2ba82f90b7613fc282850905fa089a17cc0850b120be41b3819082e305c42b1890b018a248a17cc3c900850a3e70c906f1c3506f64d989d10cbe26120c8c19110ea15d42b98965018a264a0c8c49f0ffa200c3ca883f0f7220ec3a88191037a12644e88317132506f654280c513bd064654f8499137d04c634586b10a3e148c06d862f0e7219444fd82e30ed6232206dd0e30c5e1944231868b0d6227ec098857f0b46021438a870f01b504c6871862f0ca2118c163868b14360bfc19180830cfa04b409885b8818318bc34580c10bdd04b62e3866881b721b434240c18c5e194434586b10c22030439f87390d9e06f2060c9fb05fe0b3c34586b10c5e1944308828f0976438c23182c70c6e1c7c471857f0e6a04540f78247049a0b9c1718083048208dc12183191086036c223809105f203048a88da6818312ec3fa80c1018a030c38d8903025a064217cc4bb108607bc292868b0d6227ec16386370e3e0bec08580c1010a1c6c2c485530bee0be424e876d1246224c49089270efe112c27f8530893b02e42b140c189fa147c06044478afe168487543198a46072444585a501090bee0f788430122036c6d38e1d0416246455c80b912f5030606080c50186242448388f505f6243a060c10b0632165c060876d123e2484493877f088e14c218cc9f713ea27f417dc593088e1e04298428fa1c618bc32884630d161ac44fd82c70c6e238c292857f051e23740d180850b4616942cf85530e7204547ef86110e3604b434280f90bee1b5c10f82370486024438f824d111603d40b882f905f602e44e0897f0cbe26ba17dc91d124a24540c8c1910fcd0be6738906f1cf50a3e4fd868b0d6218bc32888e30bde1a2c358870f0a2a147c291871509fa438c2bf862f0ca2118c31b869d0e3e06f439c81150d0a087c1208237048605c443a828f153e24e453589bf056a0be405c8b2c851f1e043a88837107220f43ff8b49093a0a3c47d897312da25fc0b982fb056a2f0418c89c0851f02e44978707112d05c65eb817117b22a6c5348af3126a26d43c082fb056a0c64953828e91c70b1c317868b132e286c19182ff010619f42f786cf0e36171c2dc4227972a2a7c49c9117006a26fc11388e290eb15d42b989be837b18bc0de887492af18bc34589570b46257e123873892af091c50d464b8856192a468c9ef0aa2021228ec3c121f6147401e48c381660a940ff84e70517026414546eb896a0a8c2fc88d0851711dc34d82ef03de1bac37885f1051515962cf84f90b9e1592153c02706c20a9434a81ff0bee230c2f74299854e0a6404148c984e609dc04147d58ab60b9c89b873b06521f544c648438b4a25d240dc6330aae0f8a326c401119214641bd4641884e4954839461388c61932304c66b0c810c4e349848880d708a4209811d03f602741de83c112f200dc4ab806a861b20943ec83c3103248040ea805f00860b46162922280af27e4168904b1b423d0475b830d1d76015c75c831307da46fa189c9f905a23d0475b80571d72412c6d0830d1d76108c4c1430d93f20b448258da11e823adc02b8eb900921d7c2018ec1104a3afc105895e85a31f6c02b8eb905a243ec1ce909314fe3aea168c48b06263b04001881b1d7e3ae400382d11d7602cc20188bb1d7a0c341ce866b0bc617a4319846f08e212ec30185250c120b4c379861285a30c4c76080b305a23af240dc825078620640ea802c862708a4209884285a3000c003842125420f4494e8da123aa0fb4100809f17a63a4a02bc9f9003a0ec48a288ef0626) (q (ReplayFast.packedGroup 6 0x1284225448189521a3424044838912120c346853286430c843ca47b780320102227c511089d1c1e26e84d307f21c1c1d583768e0f137426983f913d60dea1dec0b10e0d028e00b83bd014600f23d4c68d0fb9104626984e509ba0ec42088085014e0bd4844479d88160dda208c4a508211e661d590fa8f2f0b1c8fc473f8e6e03ac39f47958be60ebc24c466d87f2129440d866d06ed0fe61ff83f88f0b0afc4c580f487c7167c2d383e28f0301344ea477f873a08a23b8c3bd0109103e207923a8edf0b643b5876d8812157a24dc49b0d591dae34b8085034613842444751a3821cee245814a8e6b02cc0a5472f88560e1236bc2d70dad099e2fd848504ce122238dc5e50c751c1e0278559085d1c160d990528daf14ec397454d84c20bfc12e444b8a9a112a326c93701050c0e0df81c101050bc604f830283b30134200864d05e20dec63d81d909651b5687d89a306ed1b4e7d585371f41060e0f581828da31d742da451b8a3607ba2a0c5b70dd1099e014826688eb15342a0872503dd026623a8099122d1b3e389827e8d8f0b1c13f46b1931213ea345c8c906e119f634c82610ed21cea334c33f05ba263439d463ba15647a4843463989922aba31bc1c705c9188e01087c8882b105412e462186c2443a161c03312e10af615e82c308ed13ce28984f2811f0d0c047461783962cea032d07500c9184637a86c68b9f10ac566437192de0dc4198c2910105095e19885b10c22185c7af8f650b9e17c47b5905b0006001c20c842b1b86095c30cc0ab1d4d185e2f18007013622ec20184bf0c061c1230ac13d21651846059874b0b62178c0038f631f0e026c2f885f51f1a3d4c90a8dc90c07001c84988bb097e0d3e1a785190c0310d404245cf9eca17d47a645bb8022392a2d8c0cf0c3d16a626a848086630cc42d480b30c3e3d8a2d5c6310bdd16a60b7833101663e1a198c5a902de0cc40578ef88623000c2b98007072e18ec188808518f60f922d4c331019e02bc7784331819e0cc42d48f691eca17cc2d58f6d0b6210cc6e185b985ae45422d8c0cf0be616ac7b68003073612ec55745a9a4860cc406785a91ed23d942f985b10b57002c45645a982de16a40b78331062e3e42198c0cf0b56178c2f983311ec916ae2d58497231e05bc72245ab8b56033c40385b190163db22d5c16f100e16a64058f928b4b0eb426983988b3b0b5c5af4597a54a3e0a2c9cef70f4e3bd211fd2a51151023e11f808e8b0f08145e2457f801e394a2bac00f1cb515ce1d687968adb06d45594563801e1e122b0c00f1d15155637a86c48a97003c3ce4531801e3a02208c41106e9148e20187b48a3f003c7394509801e3d7a282c1eb23ad13fe29c810889fb003c73544d987da46ba260c00f1cd9127e001800707361edc30a449d8c561fec3124499902e189223ec20b040e374a225c5410109111e35986b70a36347220ac7c904c10ff611882350b0d0fce107829911190f26154898684cf15f43f5826686e7097c18e89b6868f00a42fd832388fe0ec418d88d3072d0c6e088923e8633255401f431780920dca035c7a500d50c2615e88da860b1a6c443426f886609ba153c0ab054d0bf634a88f085f71a643fc42678052099a17cc5f90c7101a61b1806880ff16bc03f42f38b3a0c6a172c021113d05ee00e817a859b006c3e54209815a0822147c57f11b907fe05581fe849b16c442742478bee1ef211dc01d0f31089e37685a90dd106f620981fb0379087e11c925683eb1f3c49441bd83120ddc3108656832302ac01282a101b905ce34c87f9105105c61b1856c82df000c2f9891082930ddc2f889d705e61c342e4881682631bc43748601140216ac28a8084825b169c04284d90871035e28a85170dd2035c473411f8a2600f208ac0131c9d042e1de837681f316041a4922281c7004c7fc40db8c06036c7da84cb1f95036e26684d11f5d02e60098ecc80e70ef4204837680c3068c071403f8d1627ec01f83050d620b1c039823d0106018405c862f0d161ce43b780db0c2217ba06dc6850bae1c6a039c68b0c5e1ac403980610bde193c01f805f0c2e036c50440eb8b521f92070c73f0b461ce206dc6191fbd030e22c88dd05ee265a060c31f005501ce4fd868b0d620b1c06080730e36171c3f2862f0c9e27ec34586b100e60d1c163871b0b8e173c39f840703de18bc2b0824b226d030634586b100e6233c166803f018208e411d8042818318bc345873913f600fc18286b1058e0b8c041407393f61a2c358803f060a0b1c03980830ede27ec34586b1058e18bc060873880e707d401f4061807e1a2c1b1836500c201cc061862f0e7e1ce42d185610ba215fc32780c5847a1a12061c68b13f61ac416380c1807e02e617181fc80e71a2c4fd86b1058e00fc1828073047a020c171868b0d0e002c3178075a4de0982039c68b0d6200fc4fd82c703fa1a2c358862f0c9e0d941b089fb058e00fc38a85e700e618a41e280c1000a002c1a1841500be0fcc01d80750ee21ce41fe831880e700fc317864f0d161ac438a8365000a002c1b089fb058e188c11c8415081a017c1f980c1007a01d44ab831880c31a2c35889fb058e00fc182862f00e6193c05c81fd00160024191832f00c2047a05cc62f0d161ce417281fc80e718bc345823d0326020c39f87390ee21dbc2a580730bae) (ReplayFast.packedGroup 6 0xa942a082fc8663139c198484f8cfa0bba421c28110e91cc600986e282ef05dc323ceef075b003c71341778b161c241d687310c0e01ac19186470a6e05da1c3c1ed23a21c020bbc83d099205dc1c3474f8e9e1f62323d1e71e590eb639886070e120eb432386630f5241fc8ef483d801e38aa3d4c0b30d360a0423b86ad0339191e30387090e620eb4331862581661ea21d6c06b0baa0eb43318625104a0fb432388288c933c9c7158f290e8609ac94887d88c4b1a6c86483c3104a0b6432486290c4a0af438c43ad8baa01ac1af888310860f0c41283ed075a3cec323c64707a50eb6653864910a50e4e864816f075e192433d83ad07260dd2398c7090c0e01ac780883d06461cc477946bf9352423435f91f68f5312a43d488cc907b3bdc345c68b10630a048d547098e1220c42b748378646181a418c7090c0e01ac34c87b710610c8e00e83229063031c414c00f1c651c263848606902f20c414147b786be314a384ceff00d6483431784f28c0f181c371464783d61c243234797840e10848cb475b9396389a3a7c48b0e011cc626486f88e27108410381e50e4e0f52367c5990aca07ba356c54d05d20d0413f4663801e38ba0eec75d040e422c0ee86628d17081c344d19103391a1e29285c08c27412c6da4607802647aa2e0c4bb05dd162e77f856f801e38da29fc02709ca0b54056890c89e7031c77d423d84c6060a049c48b007d01ae0358817059a3cdc2798f210126479c11e410f821e0dda279c817108a01aa113c9a103ee24c20f4c70d0d121bb425d846f09161a1a073c5f90dd21bb411384b701ce280427981e88a034384345441f8d2a0a8c20a412388321702035c06b194e3c1a035c23d0246205c1cc81b30316062413181e7083e3ce43678f350a3a01ac799441f847a205c0d9818b04c60624049812307323c84716871f0c263cc43678f35092e042423786ab0b16140430386ad070a15bc20f853e8d9f205c0d989668c2720941e185f10c2618a22d1c8b10c551476475874307da4a4a1ccc5f7076200741cc44e98f6e03c436a439987320c6c27481e889df26b42f887330e1a1b3a153c4ef054d048e40b8f37047a3c1c04981231d321334144830d1e6220dc3828966824708f440b80931e6e0d7c23580ab00322cdc00084811e4213241c3839d02460dda240c01907624514091c6d500a61472051c5a30e6233c2049c81701263cbc0f782ef014624f41458099053e3c1c18e82750106073c091818881473cdc40b8f2f129a3cd40518f3101261202051c8171e5e024c3ad80a3061a08f671680111e2d028e0ea8819129a0d9400c80a322822092051c2ef0d3608f405146a38d3609e422389a485170bbc145819c8663230c1774099854602640ce423d8d36144c27d40a380320d940208cf309f5024e0498817059a1d3c79a80a30e263cc2051c8170e9e024c2fa81c50ce6062c35187970c4e08f404980a305360cc23a7c817129a3cba389c4bb0e261e3c79b471381260a0440b81c30036451c42f81a88147024c7978477033a028c1abc9a1051f070c00d9147018206a20d5c1ab018219ca051cf2f08ee1a6c059854d012620a478b80a3021709fc1a083510bc2200c10c40a381661a6c21b84a906ae1bac46387a88127028c0498f311e0e12ec797869b01660a3c79b84df0e9e3c5c0a5844f0816042a147cf2f20fe3bd44a6883681473cbc140875b0d360674167874f1e2e052c250828f1e6e139c26f8785089e028c8a88db688c71a6c1b2883d0bdd0a3e0498f311e5e1d6c1408817134a3cd434d84770e9e3c5c0b4c28f0295024e783874f1e2e024c8d58f068127213c79782810eb61a6c23b854d0126137c4d685f1107a1c4c13f814b089e0eec1bb846303aa252a049c2811e5e11dc131869b0eb6213c79a8f370f2e0a2474c84e102d2178c0a5848b0126113c1dd837708123ccc39f85951e7105a6797869b0296113c1dd816906ed21d61c38941032d213e797874f109d21b61b2906c909f3c5c421c4a90fb120f6059854d033a1cce3748733135520ee1b288a5086e41b241cc2810f1d12060f7831d051f122c13191c0850710dc24082830b4a0a3c1cd48378f1e3cd2418c4e309521ea2414c0131de9207e34d8a02903714cc67848179dea003c716431d88ee0c740b640ef81de333471240ef8996205c25d83cb1d221a7423580191c4a04244a387830d2203942a680dd01de09fa40bc2a51d211dc6264878e87830f043b843159de20c542cc410b8216113a409c2a3033a0b3c375802122a236ba401c0211a0906460c8808322a218dc6df4191858a09cc0c88e371e8e1ffe25d8ccc8f931f2412e47fd88b2271a3fdc0a50036071c01d4143828600f23fcc0131cd51fd60aa808a81eb175c07a46d38da63e7a3f5c5ad0ee505960b280d88a13142473047e585461a542fc8025095e1f2484047658cba42c492846e78dce1d9437846018162277431e4467809212943f286010f72119c4f44601894a18023f2c5590c030bbc4ff82d2885b10b430047dd8c063412133c69b0166099a28cc0ad2145144e28c851303dd1f3e024875e896717142e384b28e4b1294225808507d20f8c0038488872712944f5806111a215241c943ad89420eb41ba46b98b061c920bcc1a302f1007e00f86b88f970bbc0f785510e491ef600e83948f73))) (q (ReplayFast.packedGroup 6 0xbdc05185e304d3104c13641b7814617dc77f85e3036d077605185f71dfe065c77b85e3019e06de10387d703ca3a44167908104960ed20cbc1b7014617e432481dd075a17dc03581b5032e0a0414584bb001e40f471541dd836e0ab403580a30bee17e47808eef0e263bca0dbc1dd016619240db82f7014601ac00986e30c4a0bf441e41dd83ba06dc27980a283bb06dc32482ad05ee077431287a920fd099600986de83bb1b8c00981b7855a3c0477f806b0c920bdc05185e50166077477981b71dde23e421081e91de2189477e8611232e0a0410084770a9a178413f41b783ba3bcc05982ad1e023bfc0358c99192a192417b80a30bce17942da8ef10c4a389477e86f5062a122c25284a123821a9c131826504d223f43a2847700e60a040428611032e1e3c2c48761233606dc261841b0fd116d656d8423209636ba0eec2ad1e02028c47c85fb1dde3bfc03586490bca178c10385b51df61f5c0ee8e9107da478c16a464985ee4782303c5f90bee3c122b7c0ad0ed513ce2fd83ac855b13cc17b80a3055a17e48ef847b07590ab615684f305ee028c035856f23be181c32480b30d860bf62f285e70296498c24582fd2096361c3e28dbc8d8702cc2f38f031e3a4a1c74a912b059e454444746498bce17940da8ab3036a02cc0cb8281111e11dc131800f029638d459a8e368c0f003c41d8e288b4b179c38d88748adf004c27942ad89e6028c15685f710790ab605984f305ee028c2f282ad1e563c940098f151c5620ec2b78f28855b02cc27982f7014617942fd82ad1e223c2c0098f031c4e20ec787856f84d61d42156c4f305ee02cc009856f055a11ec7a142ad816605ec47783050ece1c14156456f9e3615b44598db289e7028c2f285e300d602cc2798eef0bf617e48708ef3131a2912279c06b05ee3be405184f31de629fc210839d074248c477844f38bee081c2f181e5059e0674125816c876740f425d8c4b09110bde05185f30be217d403585a505ee0ecc27985f30be2192430385f31e5a1d3c79143b385ee01ac05185f30be217d41d984f39e223c142938f08876701ac05185f10be60bdc1d9856f09e6181c03544f380d6028c2d280c70be61e9479342f78b4a028c2f985f10bea01ac17b84f31e2219267a587131e5513ce03580a30bea17c42f985a505ee13cc1d6806b0146169417b85f50be217cc279806b0be6181c796883b0f4a1922279ceef1e023bfc3cb8ef285ef17d42f885f305ee13cc1d64607840e10848d586670d8640f2279c5f50be217cc17b8195840e422c0c0819485ef3bbc77982071dfe0bdc2798199094a02cc144876f1d21169603580a30be617c42d291ed00263c7478a85271e31169605185a50c0e02cc2fa8f030e3636ca303c013016617d4777871b1b5d169605980a30bce412a17bd28103dd07e637381f905ed0ece77f8ef30a4e3bda051c75b0e12169430380a300d60e1c37d40a38eb601ac1d986070146150493d8f228eb7181c1a380a28e13181c1d9870901461a443db82a3003606c41008bc510511c262d283b30c0e028c0358e9110263bdc1a388091de516961d980a30b170094055841e876720dc1d9858b00d61694293883c8b4b01ac2938ef28b27258c76743b38b1620dc30380a30766164c3318a050166032c00d881f05021d9c0078e2b09a21d522c9c3b3106e181c0518ef71de63bf450280b31d22134400d80cb103e20e477c43b3906e1c2430380a3110e12a41d94041940a0102208c5931df5010601480b3103e099c2d283b1057e104402047559c6e38c43c78e348a7f1a5c29f4727883e00140dc46f98042083c90746cf8a6e3b3a091c5d902461be2323c69918a5150600d86ea88c702ac34c802505421f2489543b3940a1b3a17fc20b22a241cc2138726814f029c1d942fda09636fa152c5370eb507a62108ada8147028c3234177891641d41bd40ef88d601ac7798f01128e1c041e9875514fd039621085d88147028c0f4860702ee01ac41b82a508c603bc07288430ece1be4265883c81cb1a5407281ff0a820bfc4d540ef9de603bc77e42a5906e181c0bb80a303d201ac23182a505f9208687d84ab0cc11bee79688091d450a96152806a85fb11ac779894708e612ec2658e9101ca07fc17e82771355118e34a87b708c611ec2dbcef31df6081c210929c88c73be49088f3e862b0c5424240a383d2181c0bb80a30df6198c0f4817723be06d40cb8281051611dc2db8462902f0a040cb46fb9076198a051c06b1dee3be40518ef30df61c4c78046fb8d2a02cc03587b71df610843d7844d1b5d028e059869506be138c146881703de42dc05184a10dcd0a961c385d483d32084303817700d61bec0f488cb054a210c29b86f91106132c79481091c55220e74f81091c21210e7968e391d461c0c7a441e980d605dc30388210df61c3446582a511061c3441e87670996210c0f4488380d6220c77948938e221b5237dc8930d2a1edc77d820725424a7437d8daf08323bcc011923c91230f0c274482182ee224430344ef8d2a208413042a58d2a03940ff82a505fe13ba448c06b1122224e465800f0df638aa448cef707be1bec77948838d2a220c4048e90911f412c6d948878cc63bda441c1ff054a208243ad04b1b75217e2718693051a121400e890090a708044e946fb840e108437d454181ca) (q (ReplayFast.packedGroup 6 0x6441b7837502223bc21bac36301920dbe3198231036a47b40c8c63306de04440c840bb817622ea0c8c19106df06d43984087815e1574366804d06c60b9c04391da81a7013c2ae86cd0c6602bc06980af0d320b9c1b785ad0e810dbe89b82e7235204a2069c55d06c644dc173800d01a604a21a7c5f30c8d06d62358038832318cc118406784ae391a01cc06700f618cc0da803903223d8a01cc0f700ce00e40da863302220d8c03d804d0c66414475383198996101217ec4c908a106d6033807b06c606d430f904a836b033c4d880668073019c0da807b01ee0a4c01c86331ebe06460c88806843f04247b441b580f603dc149814100723dc20a0c3630193033c825406780f618cc033836f00f60502033c31900f618cc064806705fa3d8a033c69900f618cc03380ab028e06d4753820589962b52033c205009201ec07b842b03320e1403b839d012e0394753875f00ce170a064c0c9063201ec10f88851f0d087e03d80cf110a06640728eae819301ec31982310c0a18cc11885ff063201ec38f80c9043e3d8a064c31900f64994319807b0bfe1a6406483630856066482d80e511463aca18cc07b0c660c646e28dc9069e0dbe17e8dc2869f033c077431980f60c647b8834f114e3d8a1a7c011218a03ba18cc07b069e0dbc18c80ee86df18cc17e8f5e869f033c00880ef00f638fa18cc6330156201c0da8f5f1d4e17dc90a8f6a85fb06d440342f3840e46ac8f481e484af122c01f85da843f0814215905b07120e1403b8079097a11541d487ed107e0bcc33340c984ae051a03dc0c90526175c03d80490c66087c1d1860302f10a96103910085270124319829307ce0fac2a9838e8527012421a842d071e151a10fc07b009218cc009800f043e3992064c29300f6004c31980c90db10a4e03d8013009222f40078d931cca08143af8bc51d0d0666102842b171d04460248403097e04440a882930fb903e631980c9880605442a980490a8e03e203dc0490c6603dc0648403097e04440a889e9033201ec3ee41998c6608c4064c00f0192004c17e40c9869e0a9418c800f0c660d8c00980c9114639aa064c4cb00920a2406481990276080400b8442869f0d3c00780131b1a15b47334319801e0c621a7c00f0c660d3c1b188a30ff10d3e007831900260a248438d8c8633004c3c480e51c2d0c5621587ae85ef1a64319855701660bec4ec4165803a136c0788164854b0a94009800f05ee229c17ec47b1ccd0bde2f98806807310cc2e380ef076e00e20c0cca7030242d2152c00f00260a94319836320963984156c4030f02180a152c013001e0a9210fc40302a2151c2a980f9878222ea033c40306ea0124413806701f2087c02142a58c6608c4730429380f627a2118c403097e054405d837683bb203402141b59002100c25f80bb02a106460248801212612fc04d834e82f3004c36c4039807218720bbc7fd09f205e207ec55705de1664288863308020f8c33640ef803a05c2072c01902e100ae015831900d6030407780e50ba903be17b802b06fa01ac210831901823be456d80ef1de100ae18c806b0182065c17b80a30bca00ac18a86bb01fa3cb44b485fd0b262cc474b82cf224503f60358319014600ac06081970bf63c4c41585fb07a60a941f6914503b900ae18c806b032e030407e82f7014608c401586bb0bee0bf479689690322033c38081771e2900ae0c785fd00563d2c29b81b5019e1c049218f1c836b41cc4598dbe8057179401581b520a60a4c0678811070e1a7a149c00f1c7214dc59882cf036a179440b826080573d1429b83dd1d3a3d143ae818f040e079483982cf06de098412f8293053a1dd45828215005608d411b8aa711d22fe40f584ce84630c640cb80c101fa0bdc05185e50bc6251c77982ad0bee081c0f282cf1c4a042477e823124261e0a118cf011df21b4477d875d04c2097c14082bb04ee0a1c2668e91053a1dd40418b05046208dc3284319832e221a18ac6071e5617ec78842fd9e4a17dc7a142ad9de617dc77f41dd9e2a17ec78141b787da19720c8c1b51566179c30940c1832e028c03581b703ba0bf406081910bf20e2a0c8cf091e0a202441140c180d6028c0cb81b703ba179c06085f91e123c144048e9303fe0b3c8a8904b1b61030603580a305ee065c0ee85e70bca17f487082ad01823cac4048ea122560a8425782cf05ba0642060c06b0146179c0cb81dd05ee17f406082ad0a4e3ca418a8e970ad638aa18ac5e7062a44aa156cf3d1e464a1c74d912b059e454415640c185ee077405185fd21c201ac2f2850106960d4406083191e562024750912b054212bc1678190863301ac0638527014607740cb85e70bca3c9c18c8315859e454430940c180d60bdc0ee80a30bfa065c2f28f3d1e46031c9438c4d1e763a6c1f68319095e072c87180c10fe10bf603580a3036e3bbc2fc8eff03ba3bcc210819720b63bda0eec1b7014617ec2fb8f1100d6031c78682f71dde178c00982691e0506de0cb806b036e077417e847b06290e2e009800f0dc61e7c1c591e70dfd0c5677b8ef310121e0a17ec1dd05ee152c77c42ada09636e20eec1dd08f60bdc2d280a283bb06dc77982f71df201ac0f48ef100d60bdc0518ef30842178c2db83d107da09b20dbc1b708f60bdc8ef81b7814617dc0cb8eff03ba3bc40db80030822) (ReplayFast.packedGroup 6 0x29413482bf00823d4215fc209057e09a616f870708ea0bba0bec26902f90afe052857f041201062fd804084130824144c0b301dd099e31888be848b22644ce8772844b156402783da8437003c741420d91b2189a104c0a5037602940c941bb8e9a3d82053c17b014e052a0c3ce23001e3ad20b2c6ad04b903661d5879c814b02cc052817b11de029e1828052814b00743d6816301661a6c1e580a5014e139416a832101b224140f785490a4a000436d857d0f7a0cf401a90b5137a0f4c0f3911921a1029e052801d0f5a02cc254837d014e033400081650796073c25d81870375073e177881b03dd06ee3ed81bb1b5a11846ce41bb837600441068e20837702cc34d8ed707de06ea0c3c187041200440e78db2841336642a282891b15073e2288dd2830f061c8e781cf002238dc1448754839f3c7c1f78f1c830f41cc29e8173242a3a3c008900682e7397c0088faa82cb0074059869b0bf6099c20a89a10386089414d87ab03e2061c01d82750889029e00e80b30506029c36d84e30679029e00e80b309521a6c2fd8267082a134c26e829b05220afc3fd808305da029c34d80b304ce13742698085043600742fd8415053602941e5821924961f8432b838e814b00743d680b30952136c0b28405236e00040668217097a1664177852f0a6605cc33e862f05c60c743408271010607c40e780a5048905960b180b3003a12a434d86db032a181427182830a7e08240b285190bc60e4a271c4a9242a0f7a25ec01d079612f42eb84d30a261af41ca44bd8f0a12f226dc0b3003a12a434d85fb04ce105423190e109a60a4415f87fb010619a425ec0a7034511462308dee8823362c0078dc08507183414143df8822004c2dd42838ec63a9a0fcc69309c617dc1ef828310be000c2288a2d03f20e6a25ccdc108bb004c6e944479eda0044726441189fa3daa202c20902c602cc34b84e5004e05ec16a80d903de150c26d898909710e4e125844680a70d8400e91452112014c006420d841a388a190c0b30d36139401386b101b105f625e839302f90836213820d232d05f620884bd064205f422e84048a8b0a1c6cd430384960dc208ec09d023a09d418144f38d36156c94682e7226e1da43a043f9818e3732090c1210b350fbe1fc84bb07de41ca26dc0b30d4513662f48732872717cc1c944cf89421c92208c70708210c862eb8320811f08cc04743118bee0c421fec34b07f90dce34a837282f305fc0bc44c38bf21c9a25ec5f30d7d0dc68708370860b02cc18244a98d26244a20fc5f9083d129e2ac8600891b100432a447b87fe0dea22ac365169d11462fb857281a718bc3284087810e034a221c5f90b1501fe22f807e883717e44a9437980460de206bc5c701ad09b6317826c88230f7c2f982690d7e13742084269886e09a2208c3af139e1232202c5f30d7e1e5467a83510e310fe614389c322a10e3e31a813e867302c42a284a684d3481c91e84a909ba1e6421f4121808e02c42e281370a8a0482101c19504063e3419c8dc9041a09a41b0803924263ab40138b3d0182190481d4203832a0ce46e48427041a09a41b0818f00720a9c7568b8f0406030219cc269031e22ca134c19524ce06547b8819504d2498c6e4426986be08a6825818f832a00e40c782291ede00e40ca8f7d019e3d8419b80af01560304477839907623e0c1d186151b8d08a60c78039032a3df419b81950072033c4e68f60831f063c0ca82290f061d2c06781770c3108a60c7822900720e3c0678339071609a21f1cbc3084e370a134c0bd0bfe06547b588ef076209a41d18f950f7e373a19cc0f7019e02f40ca85f707320ce47b382070cd61efc6e182470c3a10643324229817a063c0ca90c500223d8c47783b104520e8c7c487bf1b91063e0ca83f9031e0f8c3a4878287c70fe4404818f800617fc0ca818f07d6461c05e80af04d23dd43df8dc5013e329c0d9852106820d441f143f9832a43147b8801124f63d8a1d1c00307450fae0558ea887c708544e943dd808a4142134c62f04d10f1e04f8520876f22cc7ee43b380960ada1d6c5250a7203041738b608753098c3be43a3829a19821c7c0af01810e2e266904286eb003c455436f80263faa1a7c8b31ce10d3621083b2856f0d7c82442a58992132c76a4293889a398a049c0931fc905261e18148851b20c489b426586be423a126c00f1b21059634b82d509ca153c0b284fa83773b2476a81bb0463138c2fb847e83af42842928759091106ee00e828d09c608ec0dd84848393169c3104193801e19ba0c8c01d16c505de26c914481e70d8409c407b8d2217dc3db405586c20d3a01cc039007b155c319804907b500e602a803d032200e40438ef680ab064401e86330462499a01ec19104ca015436687b50aba10641a684030f7600f40098ff7054a3fd201ec3630aba1ed41c087bb05261b340268633002e027c1e3803d116e228c0e480f303ae12740c985e50e8209343c3808a80ab0994026807b0c660d8c0c7836f0aae1a5c4f882b707d628a402a84350fa6004c1ba80ad114605dc16c86e286eb17f436f86b90b520fe21b7c26500f60644319801302223c62132c36f117a01ec0588049056e100c132436f832201ec1b787b5080649821b7c633002608c478c434d81620d320c8c191010e034c0c841b586c60e420c8c1b50c66))))) (q (q (q (ReplayFast.packedGroup 6 0x9967b587f31de1077e1b2826483331a3425184568133026422281de8133044c0dd82e503be044c45e89b106ca0cf4105836d0506066456a84bb09a20bbc0f78cc31dfe026434d863b1ddd066678080490332288c7ae446789762b52228c5990dba0bba1c0c2a1066e06721b6cad50ab21702139c3650701077e089926704e6044c0ef836d0505077e75384cb03be40f47b041df9d4e132c56a81de8753412c6e042898a5a0b042fa81cd0c5509ce139811324cd09ce17283cb071a044c172827305120ea41f8428988421142139c3cb071a09cc008828884e7447c221827287e3149c1ef42e5822603940dd4273854214b47b283f111be1a3c139827704c20b3c17091510396020c1728dc288a30f542928b61059e0b9c0f282071ea614dc7ae4265809a413a0b4c3bb089d051e29287ee8227044c0598113028e1a6c1a6410b90761a6c25782a10a9a042a0a3c1130d36051c1af81691ea2412c132416990763e0400d80cb0dd63dfc7c181691d561344566878f180a0a0432f868882d31a6c0b484ae888b108481e84bb18960bba21bc4e7062510b626f8084879b1bac25a85b30bf20a8c21b86c709dd044e93d8112875307fc2c882cf20de454429b8dd0871b1d2401543898bea191a19bc2cf22a10a2622185271c95044e0a38f7d0226390419b80af00d60e246e3870305123e021c4c42b11390a26055882f1041044e7be837d02263aac14481170fb2122c3d842898036107c1c4411386fa0e347a8811707860a2408984e8851302f43478288871b3df42218f8309920e343ab8f80871b0a843478261059e45444018dc68713479c7c14317895612b41c6842d0aa60aca169c403212612b41ae425381621564129416582ca09820a3c2d30196051a169c37d0796017408b41498be20f0c4128149112612720a3c37d0796051c08b4151885629220a3c3ab028e05448f382d2862b001c0ec875e85a703e47c74151828e0ea41d5815101560b4c3ae86d708890b4e77b874b05ae134459883890a4a1064169415182a213243ae86d715aa0c520a8c64b100637220a3c3a907560f340a88695088617e415183db000e000c0a381b1100e18c41008f931f2e440420c842b1ba2196416941519f363e343198e4b08060c5c0a8860f1f310f361d483ab079a110c2fc82a307b6000c0d8820108a2330c222445199863bda1fac71d0c7e171c25b43db8036107a1e6ceff1f1a0ee629d83b908e10ea61b1804f015e288a18ac9b11b5d0bce250806085133aac19b89c904cb18ec6e341df86c6412c6e1411783be045c1328f6f0512081c0358f7f08d60bcc0c7831485e7081c1d4869905e50ea6035831599863e12144cf7f015e0c547b083a120ae3e0c34a863b1b8e47741e691ab09760a247554315815e0c541d98dc6862b0d7c2158abd07223aaa132c1df0072099418a8ef908c23e4a18ac26503be00e418a8ef308c23dea18ac26503be00e408b83150752111c1b183db08c247aa1d4c3f5019e0ea218ac03906c60c540269051088a11844e68eb4888b2734748431580920c52202c4611b5d0c561b18b3706290f6e7788aaf0996186482543a99b8610ac55e84050c320392132c1df022e0ea47b986b5015e013c4d882651b96081475743a9815e0f6c2228f5f075226c46e243a9a10e18ec85582810d2a1a3c16782591ef20ea47bb4445815e013c01c8f7b040e26c43af8dc51eea1b447bc86950c750fc67b68f6b07e23da21edc20907b602bc1fa440595b62af475343f580720bcc34a84051b860fd46e7440588562b6c7b6864b1ed50f6e10483da87e313242aa43db815e013c13283158ebe0c546cf83d7899611bc1dcc48b21250c562158315157a3ac208bc1df022e0ee434d80b105e50ee67b88f7d1f0e08246e4842b07722b6c7b143b99b92013c1dc4209815e26c208bc1df022e1a2c7be411783be045c7b883d7041237121ebc0b313610eae20184672125045e0ef83ab24ce3e1c08b80491b920ee63af83151f11045e026840321260d742c2811687571a2c0ef439b8c62100403984cf06f5077e7a881df002e077c7a7839b1ea60eac7a9804d06c62cdc4e68ea4875701341b18f4d019e00321cdc04d10d9077e6e08f4f1eaa10ac56d8f4d03be082c8808f56871f14dc59840c380e6030a190c3b1003a11fc1cb831b09d610fa182c3b1003a0ddc87d848b07da3362033c49500cd0bee94e8f6685db125472542d5892a1c02168c53720e5030e2c184ab01860e341ca859f0e7d0afe2bf8f5085330ec484f833280870f5c1dc8255008614b20c8c5fb03210a26140894484d30a640e5816a8083010401180b306c2411a118c1a305f502560f283d504020252047c023041e023c4944043839a492c3d5804283f322643f5839a82f70ff410a40f787e21972040c0f70bf6027c24f84191651010e040804280830a2402040a7814e465c7fe91012005029e7ff91012009029639f85d280831a6c05980a7014a01042c78de6808301040fc817b0d3602cc18e814b05a2014a0fcc1f904131a6c059863a83f30294020884502fb20747cf4041841209a40528041049a371a020c20904d205f410480a5008208c47c14041808205f410480a5242a05ec755417d841209a4104817d03f20294298417d841207e434d817d014a0824020817b242a15b477240418412) (ReplayFast.packedGroup 6 0x3dbc10e842701863aa409e89e50036086411a8351038e1482061d12b0fca118c48280eb0bc6030c83940c981660f6c17b40c38a4a1a6c39b4079806e010404c869b00da371406180b300f1030e01b8041013201b46e28f7b01660f6c7bc83ef08ea3dba03cc63b1e9d01b601b806781660d948254037806e030c9334037806e07e40618067037603240368079067901b6088806d0192019c103803703f2030c0dd86991b86044c09d406d8192044401b81f90186019c0dd801d06c201b406780791b1212542388539161600aa03cc0cf00f101b60648111006e07e4061806703761a646e1806d0227063c03c40c980ce081c088803703f2030c0dd869906c208a408980c9027717dc1b08f6504aa314c20c82fa8227030c0888361006e1a640fc8067037608a4064806d86c23dac7b280c70be6314c7b34067822200dc0fc80c300da044c03386db003a107c4f180cf07c600aa033c111006e07e4061811300da0d840338dc1084e2f0c1b683910055019e088803703f2030c089801d0d3217ec2318067019e438420a813b05220d2c0e38617046a1482033c111006e030c2fd84631ed63a9c952825700cd01b6089806d0db617dc00e89910546107c4dd89e3019e09a40158e3d05ba093c29c821e80db044c036836103223d3406783a8832300742fd8991027605de0578b63005504ee2fd84630d321054280830314a218bc12c92a505d9044e00e8f511c823d842fd8495019e118c20f85971d55019e0618037018e4a940338f66818707e401b81110322232c089811103f205dc09d819104ca0a3406182991b3e1f5c6e740c3851a044401b869903f205dc09d83b1064202ac2f1914511de014c1f680f10daa030c19983f91b9d030e1d8801d01850a3608880370d3207e40c8817704ca232c6e38f7f031e18ea132c3051ea104ee1d8801d0bee11fc18d858d072d01e6213820707aa149429c8079005604ec173891a82ef04441cc819103f200dc08888cb022607e4088802306c2476c015819104ca05dc7a88eab0fae3e0a132c1110046489212cceab1d661e9c75841f9806e00e412c86db022200dc319813f8d3204fa0c8c347022105261b081b8806f00dc933803704ca3bdc7c78111068e11847a9403784ca00dc0a48217032207e2137c427165107e622386db040e09bc71e80cf03f109be0088cc31de106461328037029209bc0c883cb0056251c146907308090a361588dd08323064408880370292099413788a7071506460c8811084df3d7477785b91b8107e60888d890c76179434785db079e1a541038e4b0eba1f5c709802703f22be212cc8a70221052601b8111029209641e5802b04de111c2308323101509be1e58177005509660a4803702220964137828d048e06ec05e8023086618740b8428d84de0a9c3eb83de84df0644137838b1ea109660888259054e111c14680ab11650a9e7ae832310163bba12cc11104b20a9c1378eaa84b304440c8825904de0e2e230802a851b118474842599eb61fcc7774191914e3e120a4c1110046290a01bc111006e0f2c1468191015e00a420f81491b9e0b447cd4149815e052401485fb071613341f5838f050e0b3c14082590bba25dc61343eb9c9a442c205438b9b3e0b4475a428d806e0f2c088828d03230644015428d822e044201bc03704ca0a346e38f850b7200aa146c265006e044414680cf068e370c7b685b91de10a36088802902e109964968110829317ec1508841184e159c4bb8258806f044408b8149019e00dc1a38f60806f02ac2fd8433093e09942198453054600dc0b54265819e09bc1328f6c829300a420f88b51f0a3e0c01589470fc5045e0148a42822302642518f4f02223dbc08b8f71051a3bcc29c848301323dc40888f6f022e128c7a7828d1de6113400580cf031e0fac7af8f7307163de4451862f0291113604c844d230d128e04c81111ede045c7b884a31b8a12ac1588ef2895702644f184a91ef2031c7ba44a3813204447b781171ee238fc01084a31ebe033c24a841f1ef2031c7ba84a9074a3bca254c62f0d3244dc173926e8947026440180af1de602647b8811123aa3dba088c099022e00e47a78f711c7e04446e284a31ebe033c24a83db1ef2082c01c8f4f08de079489891a0894703e408b4475803605c2088c099230e045c04386330221045e04c8f711ef60b4c7a7811708ea11847794475813211d471f449d815e0eca23ac0af0a6e120c1d989cb1ebd045e04c918701320b4c08b805d1edd0b4e04c918701323dc47bd82d31ede14dc23a8483a0e6371223acf711ef63dbc010853706be476c77982d716623de415185f90362080466142d381323dec1698dc50416006c22b8cc31de5115e057896085a70d7c7bd8f710042476c0ec8ef305a63dd416b853b16be3dda120c0ad086d07d601485fb03ea09043f04095808a0252176cf95018e3dac176879a881700447b6436d86463a949528f5a864738ec24a8f4c85db0bb47b5426f87620c8c47782df0bc609ba172c40b0abd05a626f81690a150abe0588559055e18f451484410b4e100c24142038be218a2089cf7d1f0e080c7a94099813202cc089809905ca16c40058f630c32132c81e8f6108ae3dac003836c88af00e431987b31e990db631982fc85cb026405980990b62044c04c8f631eda02bc30c86c11de1)) (q (ReplayFast.packedGroup 6 0x1e4017804b019e02bc01b8043004202041ba84cd254a11cc2458525011e00ac0359043201a3f740f580c4811f001c319835505660fb421a808f013603ac7f1409ba1f60ffc1e0408f855a3f82040c02f0096033c065850880d740743d3900a809700bc01b804b008604ec3178021083e205403e806b0102004c0974081899a11cc2928251005614e48078abf10060eda035c021083e1a6476c8edf00ea200c1738ec90ea600aa025c02f0042107c01b8043102a012c047802b00fa020433b9043099a01ac097408f808600bc010841f102a447c04080370042107c03c8021099a11cc292815481033b6477080c71db9012e40a802f0042010c01b80c30a02012c0158117201a408427f8e728097010c01080f70bd6476a017c04b006e00bc021800b030a033c05780ab011e030404d80fb01023b5207dc60b0325026e05780c100160e240c280ab23ce03ea047c0cf062a13f4317800705f90206040867480db17e401082a3036206bc16e84d905960fca017c06d0096033c057803700860084017808f0182026c27e89bb0bf20a8c0d781b10396080416e8bc5049e17343d8878c813702ac01080ff01360a8c0d88201178a27348ea8ee681ff17e404dc9cd23aa3ba2047c00b000e18cc0dc8319011d00be05780ab0086132401780c108de122c04d90430325026e4e6837b23aa0fb477280eb1dcd00be26480ab000e010c319880701360c642378493099211bc24590fb08e60e74017409b8c66001c04d83190505026e35d800701360c5c46790fa80db012c2fa80ab004201b40e683c681bb010c03ed0e10d3244ac25782dd0542008420f86370396020c0d482c5021a03740ae807d03b9012e01b804301fe2054010841f0c5e03dc0258149030e030407dc18f0996431c3d8860b073a122c87d80fa831f1d2477441878042107c2544149a1c244ac16782dd03ca08040e587f08097008420f862f01ee04ec0a484c921c21a6400990570cea11cc1ce848b0a4a43ec0aa80c12086012c14089d3116e067c20a41498026003c0a4413b8c5e03dc010841f0d32140401f89f30d66092c31b40ff8042107c01b8043102a04ec00980ff022f07ac20f8699022e0b3c0f090df076a08041318183036606b42f1926e82ab476c2f582508293132423983ad23ce398a09dc013001e149c14940ff9006400a07bc021083e1a642fa80c306061052075c1eb0cb903160db837a811f003c3c84081891600fc249402f805e149420c82b280d7408c80f81eb01ed012e7f78fed0ee23fc200ac48d018a0052021c04b0086498401b404b868e010c04a806b009602bc015856124fe003c08c877680d7012c02181d9012a158403586a10ac501ae0258043015e198c04a404380d617ec025800701fe04ec055808f0102091c4dd814905461a543bc863502d61ba437882cb01d6010c31f40eb93760a8c0b582cb0106145405582f50bba091c3a386950bf6001c38688c9049e07d41a286570d6e160c1bc40818096033c03580eb027603fc01589490156055404080cf0fc63fc20aad0071d9e3b5a09dc0ff00d617ec02584330156027c24f40ff815e012a075c34700d7012c067806b0a12012c07f806b0042033c05780ab05a600ac07585f9054606c41008cc3098103ae06780eb054a2aba035c04b015e03fc035813b0e52474a09dc0ff00d6012c0578729202600ac00587e3202217e40dc869502aa18d2035c13b070e04ec02580af01fe01ac0c386c10b79061e00782d282ab104c0aa413b809603fc09d80af029f4754015413b84363e1207fc04b05a604ec07f80af000e061c0c7814f080e027c4f4418f819e0b5c08b86ca830f033c371413b809604ec0c382ad0806424c2f185e902aa122c405823f0f99061e025813b055a100c84988bb0bc617a41ce81550916431c405867507b104ee16981110276012a0aac0210546039c0d782cb05e2223209dc8bb073a02ac8638186822f07ac0f14113819e1b2a07fc0cf098103ae7f487491fe5025604c8f708097012c04a80eb06fa0d3a04ac04b116a025401580eb0042107c2fd8b631d021fcc74140eb801e00da04ac117009703fc0258679102a012c04a80eb00561ca416b8113166239da089c2d702260b5c16a8b31025f200c7f3411396624042075c095102a012c07581131cee39bc3678e188227044c29b812f1d9e0b541d98fe6825f0b544018ec88227404476c92a5092a200c7ee4095902a012c01090131cf2409c0898729021240943478ecf1dc60a84130854d059e0ba40ad80948227409c0758ee3254a12541d98fe88223003c73c404b809603fe010841e8097205402580ff0056026433881190ac103fe40a804b01320e3403585310c72086a025c099009603fc15b926081ff205404c804b01fe044415b819310120a0a088c9bb009600840aa82a908360f240e582c309da023421c84590a0503fe40a809900960adc1f8819281f740ac8ee8ff081d7008415091db149a17b423c812e818717d437c4097841a18a203cc00f1ced01b629681cd24960a2416083c5050900e62eb8711077e126201bc099006e010403c87d51de6030c7a7820700723dbc0368dc502c6085c10e842713ca01dc839833301f603fc04b852507da25f45638301019323542cc40c3813200dc02080790faa3bcc05990e100da37140b1820b0192) (q (ReplayFast.packedGroup 6 0x3c27a8d9680cb01940958104836f18c411241b1832a1cf401b418584c606120d6c049080620d445d419f815a03920cbc3250ae1064e0c381f104fa044a0c8c1f112b208520c7c0ad0699061e0e9827a830b122c2ca402d8786075440c8825003200b201cc039075e1b520c1c307008a1f0a0bcd28f1bd905de1b2830d1032209400c80ad228104f606c80ab02ba46dc09e416b81b204f40fb82dd04ea0c2a062c0c50619058e124829f03e206320aec2e3053a42020aac3630b5505361ac909281b309c437b409381b200741d888ef0daa12cc0498511087e0e520a4c0d107c904fe13a82da80c30c7413882750d3602cc0a584a1094a0ae404181f703e6436c204806081c718bc18e827104ea1a6c059814b09421db411880e2827b020c0fb895882770b8c4274135863e044a097c31d04e2250a064c5810191049609180410aca073a091c5990a6602e2090c0411331046e8d6854f03460f043ce41178a7a0b5c1bf83d28227020c0f8895882231434355410d85c2098204dc433013622d2054c0a912c1042e2ab8240820f0d94349917680c310b403040ffa09637fa07dc42307a20dac09240f783e20622075c1f70311039e2d1862681c707dc32640dd84ba256c12f40c583aa2242060c18b0312098c0f3851c8177005c1e340398be200e205cc04108a1028e01484b881370b7c188404b855a012a04ac0a903bd024e00b814c811f00bc7a94081894a11ea017c02f005300dc0148081067900a6014869b0102023c0598093069a0932049c0410675020604080290136024c23380a2812700a404d87d5012a020405983db01261a6c059834d1dd2192c77540a385420674177811b1209026e01480b307b600a404a8081017600ac04d8381002602e400780c08137020405d8029012a026c009869b0166003c05180c1a4c6386a05dc029012a020417b8381002602ec750864b1d4502ee1d580b98b723b5a052c6330149028e1a68eca812b00a42a08013012a020401480a30976134417785250856082c8398bc5070a40bc3bf8ff081472b540404095812600a2040c013010200a404a80a301720bfc0209027052e3b8a05cc0a3012a020401480b30172042c02083ef1dc5028e04083cb0052025405180bb0a52065a05dc26f016601041ed9026814700a429480a2817301041f78fe8814700a404a86bb048a010404083cb043a058c0cb813d0082109c513875d022102560148081016643841ed898d041641cc92381e48103004c04080290166010405180951db1028e01480b30082023c7648095940a0a84036408f875600a2040c02901660104040808f012a3f741e69010812b00a405983db00820eac7f3408f805202040208093202614a435d824502c6065c09e808e812702cc23a408f85ae082c3ae89ed14261fdc8664081816602041ed804105ee4042040c0410d760bdc33b407d808e04d44ca822d118100a6009802880db179419b8260805301b4930806d067a01b4014807d08860814141407d80da00a455883de80db00a4007806d00fa364c014806d00fa006c00780810bf2110c15183db1c3a06c43bb87210402108c5c74081805201b4040407d801e01f405184431b0a20246c8407d811e032c00d835f06fa02042fc86950546266c0c2852b0362039c10c83f5063e096c357841306f501b6014800f00fa364c03683db062a024a036c475015601b203ec029001e0254051844300f9028e8f38d98812b0254014409b84164644895409588560e1403bc39d117500a600780291cc2003c7388095001e01dc6c78e7905a239ba03bc00f1b1e003c04a8e6f0416109c83983d10a72475c1f680771066030204ac00f1b1e003c3e785051ce500a61a3833d24c200a404a809b001e064c0918e6c8137115c00786e30b7239b204ac5fb100e00a41b0800f1cc62d8c8d180a28103003c04040938a0a3a1a047c00f24c6141473e4081a4c639ec5588e8080fb27346c2401580e6005203cc04f0ebd01b60368e8880eb10dc1898121090d01b62e78e1c80d711041f0404b800e12fc20180bb07d1010e2fa8454805f010c025862f027e00ba025c021009601ac036803702f2107a036c04b006e01b4089807480db010c017806b006e0d843d9869113c60a8c036816b04b606cc11e40758042107c035c04b00d600dc03a80131fed01d601b806b0096010c01785fb070600841b7801302023fe2035c043005e17ec1c1802100d605dc459802e80d700dc021802f0bf60e0c0c9804b868e00be017809500d6012c93f807902f1012e021804b0c5e1a6401090e1083e01f403a82cf05ce214c0f2406b805e012c04a806b02f22052035c04306c60e2431784010f020052025c02f0cf2012c017809502f2012c017809500d601e6007927b0eed01ae02181790c660ab2025c02f0096405c40a802f00864024010841f018e4062025c021083e00bc04a804b1006038a025c02f012a012c40a84d1207a19c2025c02f012a200c06e80b8805f010c017804b001601ac0c28389019e01e44548fe703b2404429c907504d901e60578079099a02040ec802b011e410c737856b201d023e8dc803e8103033c730856b01264a9203cc0cf01561f3476481d923aa041a035c04b015e002c017803700861a64010806b0bf20a8c0dc806d035e096c0d982630306147a035c037005e) (ReplayFast.packedGroup 6 0x1ba038c07f000a01c4078811e80e320b4099873d06ca03b401c800b0bda0d8400485eb06c62c94278859f00e2059c09a806f833e218c423806f10ad059e3a08129105501c643d885b00e221220adc00b013e056c09f888b02ce145c4b8412d826607c40898183031901fe0e5801f011a0d8c1b081cb003e196c04f836501da002c100807f032204fc445812d08b2449c5c8419182660d940768190839704cc39e836501da0d841b18039043a085c0dcc19f0416218a0a1c13303e21914089413582660d940768213026902de19480b7111603c459240b7865e0ca44b8408986c200241b1843b0ba2117c22c835a80ff0d840048363065601fc04485af016e177c21d408d86c20d8c10e809f0cb60014004808b0b5e10e42eb845908b60d743fa8142803f0d9407680050012027c83c808d065608541fe801f039506be01b80130335067e21584271f59066e10b836106c6087401c835f1f3e11f4213886282f30d941af836103e904ce0d8813282cf0d94002800b06c20024046888b0b4e13c2098c365000a17b41b080090bce027c4e9808b027e059c098413386ca03b4099413f800a00241928327011504ce1af86da822f132c7ce410d81b204fc08940ed8bce07aa063c2b5165a03b419a87c680ef175c38c84c6807f043405e80c7007e00a44d0801b0386259c0d28077162609d42908111051e06bc0d482610bc608040cd80af0e7206e438589cd0e063632088c9a105361e8c041410d818e00fc01481c3059a043c6d38dab099204340c5410f8036070c0d289a101560a844a8828f04c1043613c8077199a3612063c8450051028e3ef8000807f37cc01f8dfd1b1e031c6f880a300ee125c27f8db513c6447c6fd92a51b45031e05180770d3200a43198417018e098c6c78497199a1aac08884bb0de60be2063c02921ca0fda051c7d1005100fe051803f1bee00a40e781c307b600046fa8dfb00ee1d0c90186a8814737cc0148d8f015e36d429d81c312ce042403b407b934a070c14d822680ab2fcc0d4403f90d200a201cd1cd003200fc6ea835f0072375c0518dd910121d246d083911b61006601c8077003237540518dd9060a375a01cd1cd018e01546f1810d00ee04cc6ee8743014637646c5849700f6378401c8ddb0cd618242ca864304d64a5401b410d807e031e0518dd900aa378c6ea89cd1b4206d41dc8db080f701ec0518dd9007e479c6ea407b8146376402a8de30d7601dc0868d8b1bb6296424b86f51baa1a9c09988a080ab03e48e640199b16028c6ec8dd709fe1c0c6d88da100320d7c59e403f807e031c6ee403f8d1e015401f8dd680ab099c00a403f8146376401f810f1bc500fe34780a31bb2015401f807b0c5e122c1c9913708e214e46d840c7818e229c6eb40c7814637640638037140e47546d840c782fe045c6f18399018e378208bc0a31bb2043e9218700821b37840518dd91b16125c46586751ba9042e8fc851b0e31041608281b101450416014831d04ea2684082829b129d0416014831d06ae0672056c94d005102a66c68d9503d2364203bc0a91c0a01dc086873d1bbe21144768df90bf2149c70640a981521cf46ef8179037e383c03b81bd1c1614a408b8dbc815302cc0bc8105006d01de700810d0152381439e8ddf00ee02b4012817080ef1cf46ef80a91c0a01046fc8da900ee03a41668e0c80ef01dc0bc40a98152383c07c81788153042c6d48179021a1cf46ef802501520ee46de410b8216043601b800f1b2d042e0858df9139a05e2085c73d1bbe05e43c9810f02660ebc0d9839d1c16494470440b1815e0432051c1bf008237546f1810b1bc2083405180370162377410c8dd3129a377c3a1819f1b4213448ee8ddb2402098c24d8d8a843302c46ee869b0166028c01b81bf1bc613d40a5831d030a377a058c20d014601a401b40a3837e378c0518ddd01621a846d840b1841a02c46ef825308b902c610685590162086424484bb037e378c0858de1014637741438281090e122c45c85948433083402780410bd20aba051c69b02fe028c1cd820d88221a6c8d98dd3037a37741068263063908360df8de30432377c8d98dd3041a36c4058873b0b2908668d9820d1b6202c427a8dd2841b06fc6f18dd7008204646ea4147859e05b40ce826305021aa43918610821702cc8e684f51bbe1a4c90e80370296122c0a3810b1bb9051e0df8de3063a098c2ca410b8d2601046ea835300e6375c0a584a1094a41bc0a38084814b02b434b8557021602920e7c22b005106fe0e781bf016643820e7c1bf0052070c0df8029134203da0dfc0b3036201046ea8697117a073a075c9a1071206fc0754207891600fc47b4205815a15bc26b81e283f30b14164818a83ef003c7a841f5879e13dc47b80db10f906660568198837f06fc47241eb91da00ba0f1c69705e612120f0c0871e1d077e0088e5e82570654095410182023f320eec4c5011d07660098036838f003c02b8ea4837710ac1058665037619ac0e341cf869a375a0e4c3e90f420f9a0cbc5ed0bce0d04192832b065a065c046863f0de21c3c0e441cb86a208cc05d41c79d7e2af47e241bb9d822af47e34095801e397a032c17f0db5011604f80450a7a0b5c032406b8ab20bbc2cc812309ae1384297809500d501d62ac80b100e906e66dc8cc31c0d04ae39e8098820b)))) (q (q (ReplayFast.packedGroup 6 0x7403340458006033c0d880ab008a3adc41188a723aa016a022c003036202ac05780450732229c1d888ef00b60e8c04784cd23c9023e78885390125011600180cf0362393c0328f4d01b203340228fa90476058c0a285f70d2a06c400180cf1c9e008c38e87ff0dd901162668ccd08de008c245814501be0a0437986c88007027405981b11caa02d404e80b30362023c7e580ab1d7a000c02d88bb114e0e740748fae8007027405981b1013e3f1c04780ab000600e4022816f1f8a1f9c2e540459f5e036c69f400381663f2c4078003008a040204fc09d016606c40ee80b31caa06f405a408f8362027404780b31caa02bc0088fa107323ebc93d805b029a06b2047c0b31caa027c007808e813f062c13881890156079c04f40b580223e8204fd1d7017600e204ec0b300ab00bc0e180b3005e000c0c4818b03ce092402a4007815602bc001800716b6187483c816102f5011e0238129024e08bc09b893f11ee0f3c5f04067a086016a00ec0490d820c643198faa8013002400086da801301ac04e8f031f4223dc0048b0b00ce007475b87b11f390276011806b1f42393c47b83a5199a016c07280ef022e3ada035c06b0db624f404e82cf02da067413a829f022502760059151007101ae0208f9d0d36008c005803903ae016c07288bd00d6048c7d58f030a4a167203ec09f1f3a01f47288f05000a0b547db407d813e3e7403e8855013a3d3a058c48b08e1029678280051f6d027e0de91f4813b027402d801323aa3e7204ec0691e9e0d4c90b409b811e01047a74087804200a203ed083004501c60d8807100b500d62f288ec800b44dc31782e70d32430c39c8329049618bc00283611371001617381ff218644dc15d81fd0c5e13cc01a802f010e1a6405780050106002c03e4005806e065415d862f069609fc87180d30e72026c2068237048632d485f800520ee06ba01ac035027a027402390fd015e46dc39e8699226e0c24870817918a603cc3e085fc8137092c3708738811b0b8c06c82dd0225006604d805b0842023472f869b0d3a02ac0eb801916522b0c713409b811a397c1988e5d0d3a0d4c72c87430eba192c395801904e60b5c713408d811a029402d408d8d36063a038c83b00e101fe3c5862680e3498c00c406f8362016a031c6230051017e20184a68047017c03181bd011a3c3c037807f1f66008c453805a80473f540208fc90a72024c01187a700e1024e8398038811b01bc03f8fb30082021c049407f80de01fc7e4808b8d3202cc0a584a1236e036408d813b022501fe037807f1e1e0784057805b07660226931803880ff01fc3a4805a80ff03e4037cfd900de00e403f8fc900c60eac02d80411f662b0c08c8f0e80ff01bc01c8fd900fe016c0448fa7019e176421088b31f65022603f805b070e3f6203fc07f00de00e40448ec30116026c4e68fb2811705047d3408980de00e4026836320a101fe7eb8fd900de00e43f982091e1d01be0378fc900fe016c1d5806280ff01047d9807f24c63e9a03fc0111cb501be7ec807f00de3e9c067846b0112475c0f3881901de03940dd8fb2811311ac8a486311032256432884290d0a285c2e885c902e901be7ec846b018a01bc03fc2d100b501c61cc8fd680df3f4410580151faa440421588a71f65018e72d80111f4d017e2ba8f5880b720747cf8e5303ee016c0318fb880b720747cf8e530afe3d4402d805f1d763efc24b89cd1f5a11bc26683991f81007e0be805f037a3ef400f80c480bf15fc02f8f5080cf00241c8405b815605f40008e5300b6018e00f806280b73efc0628fbb00b6018e0de8fbc80b73ee424b835f00b647047e083991f5a27343358ebb02a20f7401c405b84c606340c581e700b5017e0de8fbd04f248047dd818d03ce259c02dc1b30ec900d634a810d0d2a0a7c058401f803e3f0c05982bf00023efc019c69b063a06140a5401f803e019c01c401f81661a5c0208fad0296128408d84670911002e825800986be00141b280ed026605fc39e800903a607e437e81870dee00ec02d805f079e23dc1638851109621cc42e887f0af2143c05a80c6801304cc39e836501da0d841b1803300c613dc06d8009007208741b08363033e21e2004c36100660d9407681330e7a018c06d84f7006a002c2f680090bd60d8c037832d06560c7c00f80710b42059c440407186c200cc1b280ed02661cf403180db09ee015c04f8035027e219c037832b10b202fc426801f06c603d421c406f811a41e2031c0350066001400481cb013e018c04581590261018e0e5809f006a04fc0198133000a17b41b0800906c6179c1968197003e1bc40ea865b01a222da01ac1330e7a0d94076835f032607c40898143025a084c1e788f710ca21ac0ed8860806704cc39e836501da0d7c00480bd00fe00d40c980f703e2044c0a1812d03aa06341758213060e1c5c1e788f700c62194435886110fe00cc187822102a6212a01ac07f02661cf41b280ed06c20d8c0ad8039006a055c0af832b011206e201ac07f06ca002c1b080b700e201bc099873d06ca03b403f815b00720014005835f0bda0d841b185e7053a222c161897101ae062401a84f100be1714258819b033e21bc438836910ed01c603f815b001620b414e888a80df04cc39e836501da01fc0ad803900160d841b1807111160c9410e836106c6) (q (ReplayFast.packedGroup 6 0x6c40208007003a41a4070401d81b6006e00d869b0016041401489a122a20b3c0b6819d016609d4150808301a21fea00dc007023e002c025804103623ec408281d90002008c950915100de0b3c01e806702da1d0c131849b1ca1001e00d800b005200d400d800b0052007400d800b00520b3400580070042012c082820b0856029a010c01b001600a40258365020a26841d5820b0c6a07942f782cf00da02cc0d080f68037001c00d812b0042012c7d2869d00d50086010812b24f600ea010c12b000e006c34e80390856082c0258ad50cca12ec1c2839d00423e9493190fb06ee0bbc02d892b0f7100864c0866b00b622ec7d1401b800e012c0d88023107600260048fa4800f006c01081b1000e1a6c00980990002009429a805a804b0d9c01e8067001600e432585b91fa601d47854007800e043c294800106ce150400e80fd024900764d080b5016e253a00dc007003a002c00d8025015e0044028401b80360076005873d07420072010c021110a045a010c69b000e1cf402583651f9e00842a081052066192c0799035007a40a2028c0a915b5012e0258051001602b2028c04b1076000408c404b83621a6c02580510a8201cc02d81b700d201c4086829f03fa263a038c34106920ba404e4051810a17fc34d804100a217f40aa807080a321a40284085810a021c0498071836201c434d809b81ea016a043c6310082012420380ab00160722042c085010e01a40284087810a06c40388fd31bd210644e28acd1d7d0216039902b009640b403883650c9603fa03dc69b0c5a080c160926b0206046c06e4073888a01c60d880710a5201c4028808500e2150403d8069037a01cc05085e31409021603885410d360f2c043807b023a06f40fd80850ce6028404d8a04810f0d940388087017e00a2050c04b0249026e2f1844903e61942046c5bf073e02e2042c2e1016501ce020900f0d36012c809841701d2402c80886f50d8a051c3438b3080e30104728846b00e2003c04d4071808239440de80618022047a025c061011a103c34b87b71076038c06480a100960a5414584df09aa01cc042404b80c200dc34b808d0f6e20ec03080e30192028406a835101ae012c005807081c311ac0d8809a81ab038406a8697011a1edc41d806101c6032405082c7057a01042fe83c30c590386046806101b7037c01440d58d2e02343db883b00c2038c06480a10576027416782bd01b649cc06a40db8d2e02343db840f0c5e01042fe867b040a0424077854f0e7d035604381a88097065402540c98c5e0b7406d80e10e721b843bd40a1811a20ec03080e3000a1a5c3db827f010611dc07586e501aa032401484af034e03bc2d380a1012103be02080ef089e1cd2077c5c90aed03ae34b808d0f6e0424204867f12b90326046883b00c209fc0718083081e18bc34b810b01ba0814204867f0ca608e406483bb0c590326064808c81c71a5c19f8341016a057415c80c784fe0372030c06101c60232030c061011a031c064c6970f6e01042fe406180c20232063c697011a1edc1b280ea811b001406380b7019218bc34b808d02d603bc194873881d702d407540c7806e065402881d9007a016c0208f9d0d2e002c07981be80a3002c014403b819a016a00dc1c3003606941b280c7228e014401d81f901a104a610782110105049e8a880cd00710486834809a8043008405f410386721a340cc843d237611b427085510205047e02081b11f39046e02087150d5e07bc2cc855109f104660d886da822f002c08240b3853602ca080c5c90bae0402054c367085602a203fc4650d0501de03f81c50bea025c4588077243501fe03f878b1162131a089c70100b5014e4e68e14804f23bc02980d9244500361b08027001a0004240402d805a0c32023c00b0071000e00180468013000c004406b800601aa06ec00301b900ce001803280f7000c03d410d80060592084c00303c50406001812081ff000c07f406d800601b207ec00308e903d6001834c81e7000c0eb40538006014a078c00301e503be00190de81db000c07740e98006130a072c0031391037e001880281b7000c2a640d780060dc2069c00306e50006001800081a3000c4cf40cf800610ba066c0031361031e0018a22817f000c82340bd8006205205dc00309f502de00191b6816b000c870400d80060032059c00304c102ae1fd867b0c9d01fe0e085f500fd023e033805b02e602540478f5c80cf02ac7e6800303be3eac2018377073a019c00e80ef1f6d02be00181708017000c00540ab875605ca038c0fd00e1015e39e8056813f1cf402d403f820a00fa04ec00313b5024e001800b039d023e001835f011e3edc020813911de0e647e6800109163f6c24092a51d8d023e0019263001600e2033c003116627247db89cd1d8d015601791f48097010483440458212008a00ec72f0071001e0098098800702cc02a80ab036202bc0038e93003a011400180670096016a033c3d71e09012e05780450362001c78280ab00ce3a4a003c1b1011e007400180070a72012c02d40078362023c00e80030096001c02d408f800606c4047805b0a72001e04986ef000d023e0d88045011e0074001863307723eda047c1b1013a023c283409d836202ac0e3808f803a273400140679012000a00ec0450006033c0d880ab015e3c0c75b8f9d0996) (ReplayFast.packedGroup 5 0x1404a40158032065400a80368033000c02a8015800e000c39e8faf002a016c00d807d0a6e14e40524015879606c40018019002a016c00ec02f000f070c0c481e7000e475c01f401581fa000c8348f4f074e3e7400e8f050002008c7d780151f6203e403387430a760b5c396401d9ca215ec1d38f9d0002033403c8fb108ae008c45d852300ce00c40604019803200740498f9d01260e9a00ec01d0e7a00dc00c80130e7a00dc0c08de4803b024c00e40198196006400ec0cd00dd0066016803701961e9402e805b1be2161c80640178002008a003c003005e036400b81c3021e1a942908129022206a2001c0070032067423b80030bea0072001c69b0006007c095809a803f06c400c819d059e049a00cc01f0032008408c40199076007c010869b004a06c400c4025867e0d0414e829f018d0066001801f013220ec0108023003200840038025011e20ec025869b05ca1cd4084816905b2068c39f82230556178c1a882bd24e90096003804b0e3e009408383ab0c690096012871f000e1a6c01088ff055602341a882bd0582186c038802901020ef4201804f00be15640a4862a8053000c010869b00b603cc01c80070d36008402582d90e6a129401483bb0ad201ec23480908053000c003804b0d061f2c444862c804b20ec01080230006007c04c8019801e006200fc00702ee001c39e8021004a007c4a6831d04ea04bc14e829f024614948378002804b253400381d50052001c0ea802501b2042c019869b0042012c1b28b37019e0aac0808343006900a6026818922920412012c0070be20a5414f8029004a00cc0e8808304ea034a019c0070096039c40c402984f22012012c69304461c4405d4021800e012c2a080210052030c01d80d7004a00cc0214035806a112a01dc54105220a6c00380210052030c0418277004b1504148810b000e008401480c30bea012c0e680248007001c0498002806b1a0c289862c806702f431a4025812e01fc3154021800e012c0e280a300ee062200ec06304e206aa001c68b0006016c025804100373ec495080468007010400d804b007a06c47d8808f1f6a1d7400e80230e8610c43958525059e0b5c1d580031e090076020883b1f3a00040ec401b836201042358121009601040d880070d260d948bb831d1ca209d409782b90c6a0eac030400780960104003801b107606c400e80211f62008c019808b011d00860038021020a006c41d804b00820eac01a802520424a8480740358036010400383ab00420414025901d2542402a012c01b003a0104003831d04c6150434d873509160eac01081050096470481192a12021008606f801a803b))) (q (ReplayFast.packedGroup 4 0x264001873d06fa001c000800b018a00e42fe80091f96498c04f88070c96023a004c73d000e002c01c92630052027a003c0030039001601b8007000600dc39e8011001201a40008e4f002e3c0c00286d30025005e001873d0002393c034805b1f4214e4009c003008a3e82004c011006e1cf40044011806e00640088013013e1cf40478633009203b44e280150632015a008c0370032000c009873d011e005c17390fd004623dc008892d00290046008908301f61ec4292803916c2385200bc73d002e00443a98e26803300dc00980370036027c39e8019101601240088e27036a03c40108e148033000c01b873d0031006e001873d00261c0400cc00111e5004e001873d24f1003e0bf86db001e016c00c80150112003c02d801b02fe12740a7400f8026003c7278025003d0066012817f0032003c08c801f86a6396200cc019003e045200cc02b0036006400d80b111dd00ae0128c02803f016c00f80950036009416a8cff1a06044c248848f0bb207b420e842500b1006602d817f0a7214dc00c802a803f007c01280031f4a3e840028f030a72081c238402580ca006c016805b004a0c1400a402d819a141401c4025804a039401c9263138a016a014c5c3212614940584025801e014c00d40218f62005200fc17f03b1006e00184c48033) (q (ReplayFast.packedGroup 1 0xe0028037000e000c93d809e80030e640004003806e1cf40028007019a00e405788bb006245240c44001806e000400a8005000600340134001800a) (ReplayFast.packedGroup 0 0xd88007001e001400180010029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38689 : (runProg 6 (evenMask 217) (s38689,get4 s38689 0) p38689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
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
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h70 h74 h85 h89 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s38689 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3713,Z7760,(R u65 Z24 65)⟩,⟨Z1148,Z5258,Z1148,Z1148⟩,⟨Z1956,(R Z5869 u126 126),Z1956,Z1956⟩,⟨Z2645,Z7149,Z2645,Z2645⟩⟩,⟨⟨Z336,Z4676,Z336,Z336⟩,⟨Z1360,(R Z5429 u126 126),Z1360,Z1360⟩,⟨Z2130,Z6270,Z2130,Z2130⟩,⟨(R Z2887 u119 119),(R Z7270 u74 74),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4921,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1547 96),Z5577,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z6410,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3067,Z7410,Z3067,Z3067⟩⟩,⟨⟨(R u2 Z895 2),Z5110,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z5750 u126 126),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2378 112),Z6710,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7543,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,Z7788,(R u65 Z126 65)⟩,⟨(R u32 Z1203 32),Z5287,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1989 55),Z6110,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2673,(R Z7186 u74 74),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z385 68),Z4757,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u89 Z1400 89),Z5498,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2164,Z6310,Z2164,Z2164⟩,⟨Z2959,Z7305,Z2959,Z2959⟩⟩,⟨⟨Z666,Z4994,Z666,Z666⟩,⟨(R u96 Z1601 96),(R Z5648 u126 126),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z6535,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3108,Z7453,Z3108,Z3108⟩⟩,⟨⟨Z971,Z5145,Z971,Z971⟩,⟨Z1821,Z5785,Z1821,Z1821⟩,⟨(R u112 Z2429 112),Z7055,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,Z7590,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3881,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u96 Z1245 96),Z5323,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2028 u119 119),Z6164,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7207 u74 74),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z519,Z4812,Z519,Z519⟩,⟨(R u96 Z1446 96),Z5531,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2193,Z6338,Z2193,Z2193⟩,⟨Z3009,Z7327,Z3009,Z3009⟩⟩,⟨⟨Z737,Z5051,Z737,Z737⟩,⟨(R u96 Z1644 96),(R Z5700 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2326,Z6580,Z2326,Z2326⟩,⟨Z3157,Z7476,Z3157,Z3157⟩⟩,⟨⟨Z1017,Z5182,Z1017,Z1017⟩,⟨(R u68 Z1859 68),Z5825,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u48 Z2468 48),Z7082,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3465,Z7610,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4344,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5386,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u112 Z2067 112),(R Z6208 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R Z7248 u74 74),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z564,Z4888,Z564,Z564⟩,⟨(R u89 Z1504 89),(R Z5557 u126 126),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2228,Z6370,Z2228,Z2228⟩,⟨Z3043,Z7368,Z3043,Z3043⟩⟩,⟨⟨Z770,Z5069,Z770,Z770⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5730 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2343,Z6644,Z2343,Z2343⟩,⟨Z3224,Z7523,Z3224,Z3224⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5221,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1917,(R Z5852 u126 126),Z1917,Z1917⟩,⟨(R u112 Z2487 112),Z7105,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,Z7735,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3741,Z7769,(R u65 Z30 65)⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5262,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z1962,Z5895,Z1962,Z1962⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7160,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z346,(R Z4724 u126 126),Z346,Z346⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨Z2135,Z6282,Z2135,Z2135⟩,⟨(R u113 Z2921 113),(R Z7276 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z645,Z4929,Z645,Z645⟩,⟨(R u96 Z1559 96),(R Z5582 u126 126),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),Z6418,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3077,Z7416,Z3077,Z3077⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5116,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5758,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2401,(R Z7039 u74 74),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7547,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,Z7803,(R u65 Z130 65)⟩,⟨(R u32 Z1216 32),Z5292,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1994 55),Z6118,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R Z2677 u114 114),(R Z7192 u74 74),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R u65 Z443 65),Z4763,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1406,Z5503,Z1406,Z1406⟩,⟨Z2170,Z6314,Z2170,Z2170⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7311,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z670,Z5001,Z670,Z670⟩,⟨(R u96 Z1605 96),Z5659,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2301,Z6541,Z2301,Z2301⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7458,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z983 u81 81),Z5156,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1844 u4 4),Z5792,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2433 112),Z7065,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,Z7595,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4032,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u89 Z1283 89),Z5332,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2038 48),(R Z6174 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2763,(R Z7212 u74 74),Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4822,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1456 96),Z5537,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,Z6346,Z2203,Z2203⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7353,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z741,Z5057,Z741,Z741⟩,⟨(R u96 Z1648 96),Z5706,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2330,Z6600,Z2330,Z2330⟩,⟨Z3166,Z7487,Z3166,Z3166⟩⟩,⟨⟨Z1022,Z5186,Z1022,Z1022⟩,⟨Z1865,Z5831,Z1865,Z1865⟩,⟨(R u112 Z2474 112),Z7088,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3514,Z7615,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4512,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1326,Z5397,Z1326,Z1326⟩,⟨(R u112 Z2076 112),(R Z6224 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,(R Z7252 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z588,Z4897,Z588,Z588⟩,⟨(R Z1516 u85 85),Z5561,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2232,Z6375,Z2232,Z2232⟩,⟨Z3047,Z7375,Z3047,Z3047⟩⟩,⟨⟨Z774,Z5077,Z774,Z774⟩,⟨Z1723,Z5737,Z1723,Z1723⟩,⟨Z2347,Z6656,Z2347,Z2347⟩,⟨(R u55 Z3229 55),Z7528,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u21 Z1099 21),Z5230,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1922,Z5857,Z1922,Z1922⟩,⟨(R u113 Z2515 113),Z7130,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,Z7740,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3761,Z7774,(R u2 (R u1 Z44 1) 2)⟩,⟨Z1191,(R Z5266 u126 126),Z1191,Z1191⟩,⟨(R u70 Z1968 70),Z5934,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2659,(R Z7173 u74 74),Z2659,Z2659⟩⟩,⟨⟨Z350,Z4737,Z350,Z350⟩,⟨(R u89 Z1388 89),Z5476,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2143,Z6290,Z2143,Z2143⟩,⟨(R u113 Z2930 113),Z7293,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z652,Z4936,Z652,Z652⟩,⟨(R u32 Z1575 32),(R Z5586 u126 126),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),Z6428,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3086,Z7421,Z3086,Z3086⟩⟩,⟨⟨Z941,Z5133,Z941,Z941⟩,⟨Z1801,Z5767,Z1801,Z1801⟩,⟨(R u48 Z2405 48),(R Z7045 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3334,Z7554,Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3873,Z7824,(R u68 Z177 68)⟩,⟨(R u96 Z1229 96),Z5303,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2014,Z6134,Z2014,Z2014⟩,⟨(R u113 Z2713 113),(R Z7196 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4773,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1425 32),Z5513,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2184 u74 74),Z6319,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z2993 u114 114) u126 126),Z7315,(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨(R Z695 u6 6),Z5028,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1628 32),Z5681,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2309,Z6548,Z2309,Z2309⟩,⟨Z3145,Z7462,Z3145,Z3145⟩⟩,⟨⟨(R Z988 u81 81),Z5167,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u68 Z1848 68),Z5807,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2437 112),Z7069,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3452,Z7600,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4164,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u89 Z1292 89),Z5339,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u48 Z2045 48),(R Z6182 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2782 u114 114) u126 126),(R Z7218 u74 74),(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩⟩,⟨⟨Z551,(R Z4857 u126 126),Z551,Z551⟩,⟨(R u21 Z1475 21),Z5541,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2209,Z6351,Z2209,Z2209⟩,⟨Z3031,Z7357,Z3031,Z3031⟩⟩,⟨⟨Z748,Z5061,Z748,Z748⟩,⟨(R u96 Z1652 96),(R Z5715 u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2334,Z6612,Z2334,Z2334⟩,⟨Z3179,Z7493,Z3179,Z3179⟩⟩,⟨⟨Z1028,(R Z5192 u126 126),Z1028,Z1028⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5836,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2478 112),Z7094,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3533,Z7620,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z309,Z4592,Z309,Z309⟩,⟨(R u89 Z1335 89),Z5411,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6234,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u55 Z2846 55),(R Z7258 u74 74),(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨(R u68 Z600 68),(R Z4901 u126 126),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u32 Z1522 32),Z5565,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,Z6384,Z2236,Z2236⟩,⟨Z3051,Z7401,Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5091,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5742,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2352 48),Z6672,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3253,Z7532,Z3253,Z3253⟩⟩,⟨⟨(R u70 Z1133 70),Z5242,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1930,Z5861,Z1930,Z1930⟩,⟨(R u113 Z2603 113),Z7137,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3656,Z7746,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,Z7780,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5280,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1977,(R Z6102 u74 74),Z1977,Z1977⟩,⟨Z2663,(R Z7179 u74 74),Z2663,Z2663⟩⟩,⟨⟨(R Z377 u6 6),Z4750,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1395,Z5487,Z1395,Z1395⟩,⟨Z2154,Z6295,Z2154,Z2154⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7299,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z657,Z4967,Z657,Z657⟩,⟨(R u32 Z1581 32),Z5624,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),Z6446,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3101,Z7446,Z3101,Z3101⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5139,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1815,(R Z5781 u126 126),Z1815,Z1815⟩,⟨(R u48 Z2409 48),(R Z7051 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,Z7564,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3877,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1238 96),Z5307,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2024 u119 119),Z6144,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2748,(R Z7201 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z472,Z4783,Z472,Z472⟩,⟨(R u32 Z1432 32),Z5525,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2188 u74 74),Z6324,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z2998 u114 114) u126 126),Z7323,(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨(R Z720 u74 74),(R Z5045 u126 126),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1638 32),Z5693,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2313,Z6568,Z2313,Z2313⟩,⟨(R Z3153 u126 126),Z7467,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z1010 u4 4),Z5177,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1854 68),Z5813,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u48 Z2462 48),Z7075,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3458,Z7605,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4232,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z5371 u126 126),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2058 112),(R Z6200 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 Z2795 55),(R Z7222 u74 74),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z560,Z4877,Z560,Z560⟩,⟨(R Z1489 u25 25),Z5548,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2223,Z6363,Z2223,Z2223⟩,⟨Z3035,Z7362,Z3035,Z3035⟩⟩,⟨⟨Z764,Z5065,Z764,Z764⟩,⟨(R u96 Z1656 96),Z5724,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2339,Z6628,Z2339,Z2339⟩,⟨Z3184,Z7498,Z3184,Z3184⟩⟩,⟨⟨Z1037,Z5203,Z1037,Z1037⟩,⟨Z1900,Z5842,Z1900,Z1900⟩,⟨(R u112 Z2482 112),Z7100,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,Z7631,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4628,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u89 Z1342 89),Z5416,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2115,Z6256,Z2115,Z2115⟩,⟨Z2866,(R Z7264 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z621,Z4910,Z621,Z621⟩,⟨(R u32 Z1533 32),Z5571,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2240,Z6396,Z2240,Z2240⟩,⟨Z3056,Z7405,Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5101,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5746,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2363 48),Z6686,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3261 u119 119),Z7537,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1139,Z5251,Z1139,Z1139⟩,⟨Z1951,Z5865,Z1951,Z1951⟩,⟨(R u113 Z2616 113),Z7142,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3675,Z7752,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3715,Z7761,(R u65 Z25 65)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z5259,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u70 Z1957 70),Z5870,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2646,Z7152,Z2646,Z2646⟩⟩,⟨⟨Z341,Z4696,Z341,Z341⟩,⟨Z1369,Z5430,Z1369,Z1369⟩,⟨Z2131,Z6272,Z2131,Z2131⟩,⟨(R Z2890 u119 119),(R Z7271 u74 74),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4923,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1548 96),(R Z5579 u126 126),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),Z6411,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3068,Z7413,Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5111,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5751,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2385 112),Z6712,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7544,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,Z7789,(R u65 Z127 65)⟩,⟨(R u32 Z1209 32),Z5288,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z6112,Z1990,Z1990⟩,⟨Z2674,(R Z7187 u74 74),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z386 68),Z4760,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u89 Z1401 89),Z5499,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2165,Z6311,Z2165,Z2165⟩,⟨Z2962,Z7306,Z2962,Z2962⟩⟩,⟨⟨Z667,Z4995,Z667,Z667⟩,⟨(R u96 Z1602 96),Z5649,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z6536,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3109,Z7454,Z3109,Z3109⟩⟩,⟨⟨Z972,(R Z5146 u126 126),Z972,Z972⟩,⟨Z1824,(R Z5786 u126 126),Z1824,Z1824⟩,⟨(R u112 Z2430 112),Z7059,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,Z7591,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3885,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1247 96),Z5328,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2029 u119 119),Z6166,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7208 u74 74),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z522,Z4818,Z522,Z522⟩,⟨(R u96 Z1450 96),Z5532,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2197,Z6340,Z2197,Z2197⟩,⟨Z3018,Z7329,Z3018,Z3018⟩⟩,⟨⟨Z738,(R Z5052 u126 126),Z738,Z738⟩,⟨(R u96 Z1645 96),Z5701,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2327,Z6584,Z2327,Z2327⟩,⟨Z3163,Z7477,Z3163,Z3163⟩⟩,⟨⟨(R u68 Z1018 68),Z5183,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1860 68),(R Z5826 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2471 48),Z7085,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4392,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1307,Z5389,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R Z6212 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R Z7249 u74 74),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z568,(R Z4892 u126 126),Z568,Z568⟩,⟨(R u89 Z1505 89),Z5558,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2229,Z6372,Z2229,Z2229⟩,⟨Z3044,Z7369,Z3044,Z3044⟩⟩,⟨⟨Z771,Z5070,Z771,Z771⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5731,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2344,Z6646,Z2344,Z2344⟩,⟨(R u55 Z3225 55),Z7524,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5224,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1918,Z5853,Z1918,Z1918⟩,⟨(R u113 Z2511 113),Z7106,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,Z7736,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,Z7770,(R u65 Z32 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5263,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u70 Z1963 70),Z5914,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7164,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z347,(R Z4732 u126 126),Z347,Z347⟩,⟨(R Z1381 u25 25),Z5463,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2136,Z6284,Z2136,Z2136⟩,⟨(R u113 Z2924 113),(R Z7277 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z647,Z4930,Z647,Z647⟩,⟨(R Z1570 u126 126),Z5583,(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨(R u48 Z2259 48),Z6420,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3078,Z7417,Z3078,Z3078⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5122,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1796,(R Z5759 u126 126),Z1796,Z1796⟩,⟨(R u48 Z2402 48),(R Z7040 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7549,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3862,Z7806,(R u68 Z173 68)⟩,⟨(R u32 Z1218 32),Z5293,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u55 Z1996 55),Z6120,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R Z2678 u114 114),(R Z7193 u74 74),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4764,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1411,(R Z5504 u126 126),Z1411,Z1411⟩,⟨Z2176,Z6316,Z2176,Z2176⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7312,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R u96 Z1606 96),(R Z5661 u126 126),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2306,Z6542,Z2306,Z2306⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7459,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z984 u81 81),Z5160,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1845,Z5795,Z1845,Z1845⟩,⟨(R u112 Z2434 112),Z7066,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,Z7596,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4096,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1284 89),Z5334,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2039 48),(R Z6176 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2764,(R Z7213 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z541,Z4848,Z541,Z541⟩,⟨(R u96 Z1457 96),Z5538,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z6348,Z2204,Z2204⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7354,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z742,Z5058,Z742,Z742⟩,⟨(R u96 Z1649 96),(R Z5707 u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2331,Z6602,Z2331,Z2331⟩,⟨Z3167,Z7488,Z3167,Z3167⟩⟩,⟨⟨(R u68 Z1023 68),Z5187,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1871,Z5832,Z1871,Z1871⟩,⟨(R u112 Z2475 112),Z7089,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,Z7616,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4528,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1327,(R Z5406 u126 126),Z1327,Z1327⟩,⟨Z2083,(R Z6228 u74 74),Z2083,Z2083⟩,⟨(R u55 Z2841 55),(R Z7255 u74 74),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨(R Z590 u4 4),Z4898,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1519,Z5562,Z1519,Z1519⟩,⟨Z2233,Z6376,Z2233,Z2233⟩,⟨Z3048,Z7376,Z3048,Z3048⟩⟩,⟨⟨Z775,Z5080,Z775,Z775⟩,⟨(R u2 Z1725 2),Z5738,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2349 48),Z6664,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,Z7529,Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1102 21),Z5231,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1923,(R Z5858 u126 126),Z1923,Z1923⟩,⟨(R u113 Z2516 113),Z7131,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,Z7741,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3762,Z7775,(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1195 u85 85),Z5267,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u70 Z1969 70),Z5943,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2660,(R Z7174 u74 74),Z2660,Z2660⟩⟩,⟨⟨Z351,Z4739,Z351,Z351⟩,⟨(R u89 Z1389 89),Z5480,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2144,Z6292,Z2144,Z2144⟩,⟨(R u113 Z2933 113),Z7294,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z653,Z4940,Z653,Z653⟩,⟨(R u32 Z1576 32),Z5597,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),Z6432,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3087,Z7422,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z5136 u126 126),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1812,Z5774,Z1812,Z1812⟩,⟨(R u48 Z2406 48),(R Z7046 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3335,Z7556,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3874,Z7835,(R u68 Z184 68)⟩,⟨(R u96 Z1232 96),Z5304,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z6136,Z2016,Z2016⟩,⟨(R u113 Z2724 113),(R Z7197 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4779,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1426 32),Z5514,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2185 u74 74),Z6320,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z2994 u114 114) u126 126),Z7318,(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨(R Z697 u6 6),Z5030,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1629 32),Z5686,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2310,Z6552,Z2310,Z2310⟩,⟨Z3146,Z7463,Z3146,Z3146⟩⟩,⟨⟨Z989,(R Z5170 u126 126),Z989,Z989⟩,⟨(R u68 Z1851 68),(R Z5809 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u48 Z2456 48),Z7072,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3454,Z7602,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4172,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u89 Z1293 89),Z5357,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2047 48),(R Z6184 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2783 u114 114),(R Z7219 u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z555,Z4858,Z555,Z555⟩,⟨(R u21 Z1480 21),Z5543,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2217,Z6352,Z2217,Z2217⟩,⟨Z3032,Z7359,Z3032,Z3032⟩⟩,⟨⟨Z749,Z5062,Z749,Z749⟩,⟨(R u96 Z1653 96),Z5716,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2335,Z6620,Z2335,Z2335⟩,⟨Z3180,Z7494,Z3180,Z3180⟩⟩,⟨⟨(R u68 Z1029 68),Z5196,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z5837 u126 126),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2479 112),Z7097,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3564,Z7621,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z310,Z4596,Z310,Z310⟩,⟨(R u89 Z1337 89),Z5412,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6236,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u55 Z2847 55),(R Z7260 u74 74),(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R u68 Z611 68),(R Z4903 u126 126),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1523 32),Z5566,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2237,Z6389,Z2237,Z2237⟩,⟨Z3052,Z7402,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5096,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z5743,Z1749,Z1749⟩,⟨(R u48 Z2360 48),Z6680,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3258 u119 119),Z7533,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z1134,Z5247,Z1134,Z1134⟩,⟨Z1932,(R Z5862 u126 126),Z1932,Z1932⟩,⟨(R u113 Z2604 113),Z7138,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3658,Z7747,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,Z7781,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1199 u119 119),Z5284,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1978,(R Z6104 u74 74),Z1978,Z1978⟩,⟨Z2664,(R Z7180 u74 74),Z2664,Z2664⟩⟩,⟨⟨(R Z378 u4 4),Z4751,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u89 Z1397 89),Z5488,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2156,Z6298,Z2156,Z2156⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7300,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z660,Z4971,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5628,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),Z6448,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3103,Z7447,Z3103,Z3103⟩⟩,⟨⟨Z967,Z5142,Z967,Z967⟩,⟨Z1817,Z5782,Z1817,Z1817⟩,⟨(R u48 Z2410 48),(R Z7052 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3392,Z7566,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3878,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u96 Z1241 96),(R Z5308 u126 126),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z6148,Z2025,Z2025⟩,⟨Z2749,(R Z7202 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z475,Z4802,Z475,Z475⟩,⟨(R u96 Z1440 96),Z5526,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z6328,Z2189,Z2189⟩,⟨Z2999,Z7324,Z2999,Z2999⟩⟩,⟨⟨Z724,Z5046,Z724,Z724⟩,⟨(R u32 Z1640 32),Z5694,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2314,Z6570,Z2314,Z2314⟩,⟨(R Z3154 u126 126),Z7469,(R Z3154 u126 126),(R Z3154 u126 126)⟩⟩,⟨⟨(R Z1014 u4 4),Z5178,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1856,Z5815,Z1856,Z1856⟩,⟨(R u48 Z2465 48),Z7076,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3460,Z7606,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4236,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5372,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2061 112),(R Z6202 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u55 Z2796 55),(R Z7224 u74 74),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z561,Z4878,Z561,Z561⟩,⟨(R u89 Z1498 89),Z5550,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2224,Z6365,Z2224,Z2224⟩,⟨Z3037,Z7364,Z3037,Z3037⟩⟩,⟨⟨Z767,Z5066,Z767,Z767⟩,⟨(R u96 Z1657 96),Z5726,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2340,Z6630,Z2340,Z2340⟩,⟨Z3211,Z7499,Z3211,Z3211⟩⟩,⟨⟨(R u21 Z1044 21),Z5211,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1905,Z5846,Z1905,Z1905⟩,⟨(R u112 Z2483 112),Z7101,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3595,Z7632,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z333,Z4632,Z333,Z333⟩,⟨Z1348,(R Z5417 u126 126),Z1348,Z1348⟩,⟨Z2116,Z6260,Z2116,Z2116⟩,⟨Z2878,(R Z7265 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z622,Z4915,Z622,Z622⟩,⟨(R u32 Z1534 32),Z5573,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2241,Z6398,Z2241,Z2241⟩,⟨Z3060,Z7406,Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5103,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5747,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2364 48),Z6688,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3262 u119 119),Z7538,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u70 Z1140 70),Z5253,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1953,(R Z5866 u126 126),Z1953,Z1953⟩,⟨(R u113 Z2617 113),Z7143,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3677,Z7753,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3733,Z7762,(R u65 Z27 65)⟩,⟨(R u21 Z1160 21),Z5260,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u70 Z1959 70),(R Z5871 u126 126),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2647,Z7155,Z2647,Z2647⟩⟩,⟨⟨Z342,(R Z4716 u126 126),Z342,Z342⟩,⟨Z1370,(R Z5452 u126 126),Z1370,Z1370⟩,⟨Z2133,Z6274,Z2133,Z2133⟩,⟨(R Z2891 u119 119),(R Z7272 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4926,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1556 96),Z5580,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2253 48),Z6412,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3074,Z7414,Z3074,Z3074⟩⟩,⟨⟨Z920,(R Z5113 u126 126),Z920,Z920⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z5752 u126 126),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2387 112),(R Z7037 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7545,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,Z7795,(R u65 Z128 65)⟩,⟨(R u32 Z1210 32),(R Z5290 u126 126),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1991 55),Z6114,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R Z2675 u114 114),(R Z7188 u74 74),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R u70 (R u68 Z391 68) 70),Z4761,(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,⟨(R u89 Z1402 89),(R Z5501 u126 126),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2167,Z6312,Z2167,Z2167⟩,⟨Z2965,Z7307,Z2965,Z2965⟩⟩,⟨⟨Z668,Z4996,Z668,Z668⟩,⟨(R u96 Z1603 96),(R Z5652 u126 126),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,Z6538,Z2295,Z2295⟩,⟨Z3115,Z7455,Z3115,Z3115⟩⟩,⟨⟨Z979,Z5147,Z979,Z979⟩,⟨(R Z1840 u4 4),Z5787,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u112 Z2431 112),Z7060,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,Z7592,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3886,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1250,Z5329,Z1250,Z1250⟩,⟨(R u48 Z2032 48),Z6168,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7209 u74 74),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z531,Z4819,Z531,Z531⟩,⟨(R u96 Z1451 96),Z5533,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2201,Z6342,Z2201,Z2201⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7330,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z739,Z5053,Z739,Z739⟩,⟨(R u96 Z1646 96),(R Z5703 u126 126),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2328,Z6592,Z2328,Z2328⟩,⟨Z3164,Z7478,Z3164,Z3164⟩⟩,⟨⟨Z1019,Z5184,Z1019,Z1019⟩,⟨(R u68 Z1863 68),Z5827,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2472 112),Z7086,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,Z7612,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4396,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1323,Z5393,Z1323,Z1323⟩,⟨(R u112 Z2073 112),(R Z6216 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R Z7250 u74 74),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z569,Z4893,Z569,Z569⟩,⟨Z1508,Z5559,Z1508,Z1508⟩,⟨Z2230,Z6373,Z2230,Z2230⟩,⟨Z3045,Z7371,Z3045,Z3045⟩⟩,⟨⟨Z772,(R Z5071 u126 126),Z772,Z772⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5733,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2345,Z6648,Z2345,Z2345⟩,⟨(R u55 Z3226 55),Z7525,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5227,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1919,(R Z5855 u126 126),Z1919,Z1919⟩,⟨(R u113 Z2512 113),Z7128,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,Z7738,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3759,Z7771,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u55 Z1167 55),Z5264,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u70 Z1966 70),Z5922,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7170,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z348,Z4733,Z348,Z348⟩,⟨(R Z1382 u25 25),Z5464,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2138,Z6286,Z2138,Z2138⟩,⟨(R u113 Z2927 113),(R Z7284 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z650,Z4932,Z650,Z650⟩,⟨(R u32 Z1573 32),(R Z5584 u126 126),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z6422,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3080,Z7418,Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5127,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1797,Z5760,Z1797,Z1797⟩,⟨(R u48 Z2403 48),(R Z7043 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,Z7550,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3863,Z7807,(R u68 Z174 68)⟩,⟨(R u32 Z1219 32),Z5297,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,Z6130,Z2007,Z2007⟩,⟨(R Z2680 u114 114),(R Z7194 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4766 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1419 32),Z5505,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2179,Z6317,Z2179,Z2179⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7313,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z677,Z5008,Z677,Z677⟩,⟨(R u96 Z1607 96),Z5671,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2307,Z6543,Z2307,Z2307⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7460,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z985 u81 81),Z5164,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1846,Z5801,Z1846,Z1846⟩,⟨(R u112 Z2435 112),Z7067,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,Z7597,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1286 89),Z5336,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u48 Z2041 48),(R Z6177 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2776,(R Z7214 u74 74),Z2776,Z2776⟩⟩,⟨⟨Z542,Z4851,Z542,Z542⟩,⟨(R u96 Z1458 96),Z5539,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,Z6349,Z2205,Z2205⟩,⟨Z3028,Z7355,Z3028,Z3028⟩⟩,⟨⟨Z743,Z5059,Z743,Z743⟩,⟨(R u96 Z1650 96),Z5712,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2332,Z6604,Z2332,Z2332⟩,⟨Z3175,Z7491,Z3175,Z3175⟩⟩,⟨⟨(R u68 Z1025 68),(R Z5188 u126 126),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1873,(R Z5833 u126 126),Z1873,Z1873⟩,⟨(R u112 Z2476 112),Z7090,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,Z7617,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z300,Z4536,Z300,Z300⟩,⟨(R Z1329 u25 25),Z5407,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6230 u74 74),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u55 Z2843 55),(R Z7256 u74 74),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R Z591 u4 4),(R Z4899 u126 126),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1520 32),Z5563,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2234,Z6377,Z2234,Z2234⟩,⟨Z3049,Z7380,Z3049,Z3049⟩⟩,⟨⟨Z777,Z5082,Z777,Z777⟩,⟨(R u2 Z1727 2),Z5739,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2350 48),Z6668,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3249,Z7530,Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1104 21),Z5234,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨(R u113 Z2518 113),Z7134,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3652,Z7742,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u2 Z61 2) u4 4) u6 6),Z3763,Z7776,(R (R (R u2 Z61 2) u4 4) u6 6)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5272,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u70 Z1970 70),Z5946,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2661,(R Z7175 u74 74),Z2661,Z2661⟩⟩,⟨⟨Z352,Z4743,Z352,Z352⟩,⟨(R u89 Z1390 89),Z5484,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2145,Z6293,Z2145,Z2145⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7297,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z654,Z4946,Z654,Z654⟩,⟨(R u32 Z1578 32),Z5603,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2274 112),Z6440,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3092,Z7444,Z3092,Z3092⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5137,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1813,(R Z5777 u126 126),Z1813,Z1813⟩,⟨(R u48 Z2407 48),(R Z7047 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3337,Z7559,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3875,Z7836,(R u68 Z185 68)⟩,⟨(R u96 Z1235 96),(R Z5305 u126 126),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,Z6138,Z2018,Z2018⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7199 u74 74),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R u2 Z470 2),Z4780,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1430 32),(R Z5519 u126 126),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2186 u74 74),Z6321,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z2996 u114 114),Z7319,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u70 Z705 70),Z5036,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1633 32),Z5687,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2311,Z6560,Z2311,Z2311⟩,⟨Z3147,Z7465,Z3147,Z3147⟩⟩,⟨⟨Z993,Z5172,Z993,Z993⟩,⟨Z1852,Z5810,Z1852,Z1852⟩,⟨(R u48 Z2457 48),Z7073,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3455,Z7603,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4212,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u89 Z1296 89),Z5362,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u48 Z2048 48),(R Z6194 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2785 u114 114) u126 126),(R Z7220 u74 74),(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩⟩,⟨⟨Z557,Z4875,Z557,Z557⟩,⟨(R u21 Z1481 21),Z5545,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2218,Z6361,Z2218,Z2218⟩,⟨Z3033,Z7360,Z3033,Z3033⟩⟩,⟨⟨Z761,Z5063,Z761,Z761⟩,⟨(R u96 Z1654 96),Z5720,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2337,Z6622,Z2337,Z2337⟩,⟨Z3181,Z7495,Z3181,Z3181⟩⟩,⟨⟨(R u68 Z1031 68),Z5197,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5840,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2480 112),Z7098,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3572,Z7624,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z320,Z4620,Z320,Z320⟩,⟨(R u89 Z1338 89),(R Z5413 u126 126),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2110,Z6244,Z2110,Z2110⟩,⟨Z2853,(R Z7262 u74 74),Z2853,Z2853⟩⟩,⟨⟨(R Z614 u74 74),Z4904,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z5569,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2238,Z6391,Z2238,Z2238⟩,⟨Z3054,Z7403,Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5097,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u114 114),Z5744,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2361 48),Z6682,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3259 u119 119),Z7534,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u70 Z1137 70),Z5248,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1948 u6 6),Z5863,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2605 113),Z7139,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3660,Z7748,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,Z7782,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5285,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u55 Z1980 55),Z6106,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2671,(R Z7181 u74 74),Z2671,Z2671⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4753,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u89 Z1398 89),Z5493,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2159,Z6300,Z2159,Z2159⟩,⟨Z2946,Z7301,Z2946,Z2946⟩⟩,⟨⟨Z664,Z4973,Z664,Z664⟩,⟨(R u96 Z1599 96),Z5642,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),Z6533,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3104,Z7451,Z3104,Z3104⟩⟩,⟨⟨Z968,Z5143,Z968,Z968⟩,⟨Z1818,Z5783,Z1818,Z1818⟩,⟨(R u48 Z2411 48),Z7053,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,Z7588,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3879,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u96 Z1242 96),Z5309,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2026 u119 119),Z6152,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2750,(R Z7205 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z512,Z4808,Z512,Z512⟩,⟨(R u96 Z1444 96),Z5528,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,Z6330,Z2191,Z2191⟩,⟨Z3005,Z7325,Z3005,Z3005⟩⟩,⟨⟨Z735,(R Z5049 u126 126),Z735,Z735⟩,⟨(R u32 Z1642 32),Z5697,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2315,Z6572,Z2315,Z2315⟩,⟨(R Z3155 u126 126),Z7472,(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨(R Z1015 u4 4),Z5179,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1857 68),(R Z5816 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2466 48),Z7079,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3462,Z7607,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4288,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5373,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2064 112),(R Z6204 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 Z2797 55),(R Z7225 u74 74),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z562,Z4879,Z562,Z562⟩,⟨(R u89 Z1499 89),Z5551,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2226,Z6367,Z2226,Z2226⟩,⟨Z3041,Z7365,Z3041,Z3041⟩⟩,⟨⟨Z768,Z5067,Z768,Z768⟩,⟨(R u96 Z1658 96),Z5727,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2341,Z6632,Z2341,Z2341⟩,⟨(R u55 Z3222 55),Z7500,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z5217,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨Z1911,(R Z5848 u126 126),Z1911,Z1911⟩,⟨(R u112 Z2484 112),Z7102,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3596,Z7733,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z334,Z4652,Z334,Z334⟩,⟨Z1351,Z5423,Z1351,Z1351⟩,⟨Z2121,Z6262,Z2121,Z2121⟩,⟨Z2879,(R Z7267 u74 74),Z2879,Z2879⟩⟩,⟨⟨Z628,Z4916,Z628,Z628⟩,⟨(R u32 Z1535 32),Z5574,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2242,Z6400,Z2242,Z2242⟩,⟨Z3061,Z7408,Z3061,Z3061⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5107,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,(R Z5748 u126 126),Z1765,Z1765⟩,⟨(R u112 Z2375 112),Z6704,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,Z7539,Z3264,Z3264⟩⟩,⟨⟨(R u70 Z1141 70),(R Z5256 u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1954 70),Z5867,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R Z2626 u119 119),Z7144,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3707,Z7757,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z7768,(R u65 Z28 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5261,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u70 Z1960 70),(R Z5872 u126 126),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2648,Z7157,Z2648,Z2648⟩⟩,⟨⟨Z344,Z4720,Z344,Z344⟩,⟨Z1378,Z5453,Z1378,Z1378⟩,⟨Z2134,Z6276,Z2134,Z2134⟩,⟨Z2892,(R Z7273 u74 74),Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4927,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1557 96),Z5581,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),Z6416,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3075,Z7415,Z3075,Z3075⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5114,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5757,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2389 112),(R Z7038 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7546,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,Z7796,(R u65 Z129 65)⟩,⟨(R u32 Z1215 32),Z5291,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1993 55),Z6116,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R Z2676 u114 114),(R Z7189 u74 74),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z4762,(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,⟨Z1404,Z5502,Z1404,Z1404⟩,⟨Z2168,Z6313,Z2168,Z2168⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7310,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z669,(R Z5000 u126 126),Z669,Z669⟩,⟨(R u96 Z1604 96),Z5658,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2300,Z6540,Z2300,Z2300⟩,⟨Z3121,Z7456,Z3121,Z3121⟩⟩,⟨⟨Z980,Z5152,Z980,Z980⟩,⟨(R Z1843 u4 4),(R Z5788 u126 126),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2432 112),Z7061,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,Z7594,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4020,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u89 Z1281 89),Z5330,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2035 48),(R Z6171 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7210 u74 74),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z4821,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨(R u96 Z1452 96),Z5534,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,Z6344,Z2202,Z2202⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7331,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z740,(R Z5056 u126 126),Z740,Z740⟩,⟨(R u96 Z1647 96),Z5704,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2329,Z6596,Z2329,Z2329⟩,⟨Z3165,Z7486,Z3165,Z3165⟩⟩,⟨⟨(R u68 Z1021 68),(R Z5185 u126 126),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1864 68),(R Z5830 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2473 112),Z7087,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,Z7613,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4492,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1324,Z5396,Z1324,Z1324⟩,⟨(R u112 Z2074 112),(R Z6222 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R Z7251 u74 74),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4896 u126 126),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u89 Z1511 89),Z5560,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2231,Z6374,Z2231,Z2231⟩,⟨Z3046,Z7372,Z3046,Z3046⟩⟩,⟨⟨Z773,Z5072,Z773,Z773⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨Z2346,Z6652,Z2346,Z2346⟩,⟨(R u55 Z3228 55),Z7526,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z1095,Z5228,Z1095,Z1095⟩,⟨Z1920,Z5856,Z1920,Z1920⟩,⟨(R u113 Z2513 113),Z7129,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,Z7739,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3760,Z7773,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1180,Z5265,Z1180,Z1180⟩,⟨Z1967,Z5930,Z1967,Z1967⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7171,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z349,Z4734,Z349,Z349⟩,⟨(R Z1383 u25 25),Z5472,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2140,Z6288,Z2140,Z2140⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7292 u74 74),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z651,(R Z4935 u126 126),Z651,Z651⟩,⟨(R u32 Z1574 32),Z5585,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),Z6424,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3081,Z7420,Z3081,Z3081⟩⟩,⟨⟨Z936,Z5132,Z936,Z936⟩,⟨Z1799,Z5764,Z1799,Z1799⟩,⟨(R u48 Z2404 48),(R Z7044 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,Z7551,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3864,Z7810,(R u68 Z175 68)⟩,⟨(R u32 Z1221 32),Z5298,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,Z6132,Z2010,Z2010⟩,⟨(R u113 Z2712 113),(R Z7195 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4767,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1420 32),(R Z5508 u126 126),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,Z6318,Z2183,Z2183⟩,⟨Z2988,Z7314,Z2988,Z2988⟩⟩,⟨⟨Z678,Z5015,Z678,Z678⟩,⟨(R u96 Z1608 96),Z5679,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,Z6544,Z2308,Z2308⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7461,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z986 u81 81),Z5166,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1847,Z5803,Z1847,Z1847⟩,⟨(R u112 Z2436 112),Z7068,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3451,Z7598,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4124,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1287 89),Z5337,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2044 48),(R Z6178 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2781 u114 114) u126 126),(R Z7217 u74 74),(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩⟩,⟨⟨Z548,Z4854,Z548,Z548⟩,⟨Z1466,(R Z5540 u126 126),Z1466,Z1466⟩,⟨Z2208,Z6350,Z2208,Z2208⟩,⟨Z3030,Z7356,Z3030,Z3030⟩⟩,⟨⟨Z747,Z5060,Z747,Z747⟩,⟨(R u96 Z1651 96),Z5713,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2333,Z6608,Z2333,Z2333⟩,⟨Z3176,Z7492,Z3176,Z3176⟩⟩,⟨⟨(R u68 Z1027 68),Z5189,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5834,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2477 112),Z7093,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3531,Z7618,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z308,Z4560,Z308,Z308⟩,⟨Z1333,(R Z5410 u126 126),Z1333,Z1333⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6232 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u55 Z2844 55),(R Z7257 u74 74),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨(R u68 Z599 68),Z4900,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u32 Z1521 32),(R Z5564 u126 126),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2235,Z6380,Z2235,Z2235⟩,⟨Z3050,Z7398,Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5083,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u2 Z1730 2),(R Z5741 u126 126),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2351 48),Z6670,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3250,Z7531,Z3250,Z3250⟩⟩,⟨⟨(R Z1121 u6 6),Z5236,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1927,(R Z5860 u126 126),Z1927,Z1927⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z7136,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3654,Z7745,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3764,Z7777,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5276,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1971,Z5950,Z1971,Z1971⟩,⟨Z2662,(R Z7178 u74 74),Z2662,Z2662⟩⟩,⟨⟨Z353,Z4745,Z353,Z353⟩,⟨Z1394,(R Z5486 u126 126),Z1394,Z1394⟩,⟨Z2146,Z6294,Z2146,Z2146⟩,⟨(R u113 Z2936 113),Z7298,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z656,Z4965,Z656,Z656⟩,⟨(R u32 Z1579 32),Z5608,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2275 112),Z6444,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3100,Z7445,Z3100,Z3100⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5138,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1814,Z5778,Z1814,Z1814⟩,⟨(R u48 Z2408 48),(R Z7050 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,Z7560,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3876,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1236 96),Z5306,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z6140,Z2021,Z2021⟩,⟨Z2734,(R Z7200 u74 74),Z2734,Z2734⟩⟩,⟨⟨Z471,(R Z4782 u126 126),Z471,Z471⟩,⟨(R u32 Z1431 32),Z5524,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2187 u74 74),Z6322,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z2997 u114 114) u126 126),Z7322,(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨(R u70 Z706 70),Z5042,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1636 32),Z5692,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2312,Z6564,Z2312,Z2312⟩,⟨(R Z3152 u126 126),Z7466,(R Z3152 u126 126),(R Z3152 u126 126)⟩⟩,⟨⟨Z996,Z5173,Z996,Z996⟩,⟨(R u68 Z1853 68),Z5811,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u48 Z2461 48),Z7074,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3456,Z7604,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4224,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u89 Z1299 89),Z5368,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u48 Z2050 48),(R Z6196 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2786 u114 114) u126 126),(R Z7221 u74 74),(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩⟩,⟨⟨Z559,Z4876,Z559,Z559⟩,⟨(R u21 Z1486 21),Z5547,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2219,Z6362,Z2219,Z2219⟩,⟨Z3034,Z7361,Z3034,Z3034⟩⟩,⟨⟨Z762,Z5064,Z762,Z762⟩,⟨(R u96 Z1655 96),(R Z5723 u126 126),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2338,Z6624,Z2338,Z2338⟩,⟨Z3182,Z7496,Z3182,Z3182⟩⟩,⟨⟨(R u68 Z1034 68),Z5202,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1899,(R Z5841 u126 126),Z1899,Z1899⟩,⟨(R u112 Z2481 112),Z7099,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3575,Z7630,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4624,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u89 Z1340 89),Z5414,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2113,Z6254,Z2113,Z2113⟩,⟨Z2856,(R Z7263 u74 74),Z2856,Z2856⟩⟩,⟨⟨Z618,Z4909,Z618,Z618⟩,⟨(R u32 Z1532 32),(R Z5570 u126 126),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2239,Z6392,Z2239,Z2239⟩,⟨Z3055,Z7404,Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5100 u126 126),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5745 u126 126),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2362 48),Z6684,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3260,Z7536,Z3260,Z3260⟩⟩,⟨⟨(R u70 Z1138 70),Z5250,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z1950 u6 6),(R Z5864 u126 126),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2615 113),Z7140,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3672,Z7749,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3830,Z7785,(R u65 Z125 65)⟩,⟨Z1201,Z5286,Z1201,Z1201⟩,⟨(R u55 Z1983 55),Z6108,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨Z2672,(R Z7185 u74 74),Z2672,Z2672⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z4756,(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R u89 Z1399 89),(R Z5497 u126 126),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2162,Z6309,Z2162,Z2162⟩,⟨Z2958,Z7304,Z2958,Z2958⟩⟩,⟨⟨Z665,Z4992,Z665,Z665⟩,⟨(R u96 Z1600 96),Z5643,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z6534,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,Z7452,Z3105,Z3105⟩⟩,⟨⟨Z969,Z5144,Z969,Z969⟩,⟨Z1820,(R Z5784 u126 126),Z1820,Z1820⟩,⟨(R u112 Z2428 112),Z7054,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,Z7589,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3880,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u96 Z1244 96),(R Z5312 u126 126),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2027 u119 119),Z6160,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2754,(R Z7206 u74 74),Z2754,Z2754⟩⟩,⟨⟨Z518,(R Z4811 u126 126),Z518,Z518⟩,⟨(R u96 Z1445 96),Z5529,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2192,Z6332,Z2192,Z2192⟩,⟨Z3006,Z7326,Z3006,Z3006⟩⟩,⟨⟨Z736,Z5050,Z736,Z736⟩,⟨(R u96 Z1643 96),Z5698,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2319,Z6576,Z2319,Z2319⟩,⟨(R Z3156 u126 126),Z7474,(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z1016,(R Z5181 u126 126),Z1016,Z1016⟩,⟨Z1858,Z5824,Z1858,Z1858⟩,⟨(R u48 Z2467 48),Z7080,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3463,Z7609,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4316,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5381,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u112 Z2065 112),(R Z6206 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 Z2807 55),(R Z7226 u74 74),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z563,Z4882,Z563,Z563⟩,⟨Z1502,Z5555,Z1502,Z1502⟩,⟨Z2227,Z6368,Z2227,Z2227⟩,⟨Z3042,Z7367,Z3042,Z3042⟩⟩,⟨⟨Z769,Z5068,Z769,Z769⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5728,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2342,Z6636,Z2342,Z2342⟩,⟨Z3223,Z7522,Z3223,Z3223⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R Z5220 u126 126),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1913,Z5849,Z1913,Z1913⟩,⟨(R u112 Z2485 112),Z7104,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,Z7734,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z335,Z4664,Z335,Z335⟩,⟨(R Z1359 u74 74),Z5427,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2125,Z6268,Z2125,Z2125⟩,⟨Z2882,(R Z7269 u74 74),Z2882,Z2882⟩⟩,⟨⟨Z634,Z4920,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5576,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),Z6409,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3066,Z7409,Z3066,Z3066⟩⟩,⟨⟨Z883,Z5109,Z883,Z883⟩,⟨Z1770,Z5749,Z1770,Z1770⟩,⟨(R u112 Z2376 112),Z6708,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7540,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1143 u85 85),Z5257,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1955,(R Z5868 u126 126),Z1955,Z1955⟩,⟨Z2628,Z7146,Z2628,Z2628⟩,⟨Z3710,Z7758,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38689 ok38689)
