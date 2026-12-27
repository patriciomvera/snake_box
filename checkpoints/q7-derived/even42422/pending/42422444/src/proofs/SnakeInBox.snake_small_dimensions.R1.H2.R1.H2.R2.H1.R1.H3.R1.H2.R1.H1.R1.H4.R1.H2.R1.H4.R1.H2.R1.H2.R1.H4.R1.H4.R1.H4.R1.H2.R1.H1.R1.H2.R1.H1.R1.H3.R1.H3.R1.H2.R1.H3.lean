import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s38797 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440927) (lf 9076707901557701165092) (lf 90119)) (node (lf 270365) (lf 8043618171436002656284) (lf 270365) (lf 270365)) (node (lf 1026937276964864197) (lf 1157516373765963798) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587343) (lf 7453223273088327909388) (lf 17114587343) (lf 17114587343))) (node (node (lf 13624270987) (lf 3539285) (lf 135247849947186) (lf 13624270987)) (node (lf 59926672416805) (lf 9371765736944066543656) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 141298385125414) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868428) (lf 7453223274187839537166) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 26939175837705) (lf 7526956208386795044880) (lf 26939175837705) (lf 26939175837705)) (node (lf 134152768102564) (lf 9297996782744185028662) (lf 134152768102564) (lf 134152768102564)) (node (lf 16174948497) (lf 1157560360539963508) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371822294) (lf 738672809508896790) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1269787) (lf 7600869289869380583448) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 891801246032773128) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 74774038855688) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118423230) (lf 9076545766473557393434) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 4764803079) (lf 3391789) (lf 1107976775717503014) (lf 4764803079)) (node (lf 99517413499013) (lf 9372080982320913285148) (lf 99517413499013) (lf 99517413499013)) (node (lf 14362935495) (lf 1125988427595989014) (lf 14362935495) (lf 14362935495)) (node (lf 1810649) (lf 76973062111244) (lf 1810649) (lf 1810649))) (node (node (lf 112709673787531) (lf 3195245) (lf 1126007667170312260) (lf 112709673787531)) (node (lf 61027123585063) (lf 9150395803058917769260) (lf 61027123585063) (lf 61027123585063)) (node (lf 8117504253868195217548) (lf 10805428274) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174948529) (lf 891790796242960398) (lf 16174948529) (lf 16174948529))) (node (node (lf 3557007385) (lf 6715371526736136437776) (lf 3557007385) (lf 3557007385)) (node (lf 105015642742935) (lf 9150566947541339553850) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 7231763262812585050120) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 82470620250134) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 9371864807339775852568) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 1157509776025010188) (lf 4228309023) (lf 4228309023)) (node (lf 14967070923) (lf 9076689871766028861448) (lf 14967070923) (lf 14967070923)) (node (lf 3318163) (lf 9224254827052323602458) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098951421958) (lf 3350935) (lf 9002920926362240368678) (lf 9740061028098951421958)) (node (lf 12215238823) (lf 7896017198347805163550) (lf 12215238823) (lf 12215238823)) (node (lf 14564270279) (lf 141297579835418) (lf 14564270279) (lf 14564270279)) (node (lf 1876133) (lf 909804097791148044) (lf 1876133) (lf 1876133))) (node (node (lf 7527046280383705464964) (lf 3309941) (lf 1098987168515080262) (lf 7527046280383705464964)) (node (lf 3288670225) (lf 8855355985369596788782) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 909835987185123398) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664576213) (lf 891790798927478798) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47830836371463) (lf 9150485859658302554128) (lf 47830836371463) (lf 47830836371463)) (node (lf 8120639529) (lf 9298276018015710412876) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822150) (lf 675614718278418440) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9372081034555501134010) (lf 9076689879462610255894) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 4093878299) (lf 7822131141761518780444) (lf 4093878299) (lf 4093878299)) (node (lf 499761) (lf 1157559254048997388) (lf 499761) (lf 499761)) (node (lf 8389369933) (lf 7231763265011608305676) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 1125984577426145306) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900812294115631236) (lf 3342663) (lf 1098986069003108402) (lf 900812294115631236)) (node (lf 11342749833) (lf 8043681222930297585694) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 141298250924068) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081577) (lf 9076473702282449567758) (lf 16712081577) (lf 16712081577))) (node (node (lf 96217938927759) (lf 3391869) (lf 137447141654636) (lf 96217938927759)) (node (lf 168229171789875) (lf 8855355988668131672116) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 1107996569813041226) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040562678857908) (lf 9224480000436622770190) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 963870386419859607) (lf 7379409281792660979736) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67623924949019) (lf 9372081028500401651824) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116066455) (lf 7305649318299359805448) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975676) (lf 6125057707475405668378) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664234464075638292494) (lf 6862999529118679597084) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105521) (lf 909815644944941070) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 9002686724887965515788) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 1098968476816916516) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1107975676206350372) (lf 1204363)) (node (lf 1319069) (lf 9371783744745506291740) (lf 1319069) (lf 1319069)) (node (lf 1026937276964839556) (lf 891801246972297238) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 778329) (lf 747674507313201164) (lf 778329) (lf 778329))) (node (node (lf 1155085) (lf 3391835) (lf 1108019656671526962) (lf 1155085)) (node (lf 11068532865974057410572) (lf 9372026945722454507560) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59929625468997) (lf 1098969579348983846) (lf 59929625468997) (lf 59929625468997)) (node (lf 8523751535) (lf 9076536752677232869390) (lf 8523751535) (lf 8523751535))) (node (node (lf 82209907429036952849072136) (lf 6862891436130552741904) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772796967) (lf 9371900852629469298742) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309248213) (lf 1157562559697469558) (lf 16309248213) (lf 16309248213)) (node (lf 2039929) (lf 747680004871340054) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397643) (lf 9297969744653746339864) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091067) (lf 88519813742600) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 1125974681821003784) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 909811792090644506) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2617434119) (lf 3162419) (lf 882796793812254758) (lf 2617434119)) (node (lf 1026915284316102788) (lf 8043537107742221467678) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 40136939708425) (lf 88521021210650) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 1125976880844259340) (lf 1777873) (lf 1777873))) (node (node (lf 86321394720901) (lf 3342701) (lf 9076897070334237114436) (lf 86321394720901)) (node (lf 97318524477583) (lf 8043618180232095678508) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989720716) (lf 141303753916466) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007283) (lf 1098956382189010958) (lf 2007283) (lf 2007283))) (node (node (lf 151736094523416) (lf 6715425569931664982032) (lf 151736094523416) (lf 151736094523416)) (node (lf 1107989974287311014) (lf 9372026955618059157562) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 7852433477) (lf 639585921259388936) (lf 7852433477) (lf 7852433477)) (node (lf 69827243499579) (lf 1125982378402398230) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008776331) (lf 9372026936926361485336) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325111) (lf 1157516373094875148) (lf 12819325111) (lf 12819325111)) (node (lf 16846119115) (lf 9076707886164538376200) (lf 16846119115) (lf 16846119115)) (node (lf 3449251) (lf 9002902905366661087258) (lf 3449251) (lf 3449251)))) (node (node (node (lf 84122371432581) (lf 3473729) (lf 1098969576329019430) (lf 84122371432581)) (node (lf 31338833158153) (lf 9297978755151535980574) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270277) (lf 1157560354500165658) (lf 14564270277) (lf 14564270277)) (node (lf 974959) (lf 1107962482066817036) (lf 974959) (lf 974959))) (node (node (lf 1171471) (lf 3408249) (lf 9224471024023693590598) (lf 1171471)) (node (lf 11879702697) (lf 7379517383576880857140) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 141300532625478) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028021) (lf 909805197302775822) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256777044238889312262) (lf 9371864802941729341456) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416639129) (lf 9372026966613175435342) (lf 12416639129) (lf 12416639129)) (node (lf 16577667287) (lf 6051225685288554807304) (lf 16577667287) (lf 16577667287)) (node (lf 9372076526007534436538) (lf 9002920917566147346454) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 121506572230797) (lf 9150296715071022415900) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564857) (lf 725162012908371982) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 639588120282644492) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 7231871364596804927524) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006739467) (lf 3539273) (lf 108858899480626) (lf 1006739467)) (node (lf 15772016813) (lf 8043744273325080887326) (lf 15772016813) (lf 15772016813)) (node (lf 120410282221707) (lf 1157560355171254308) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355549839528) (lf 693632411296284686) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 113811198697611) (lf 3539325) (lf 1126034055449444462) (lf 113811198697611)) (node (lf 33538661834789) (lf 9298086853637220974644) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965257) (lf 1157562556744679498) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 7231817313704694988822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3825410071) (lf 6715371531134182948888) (lf 3825410071) (lf 3825410071)) (node (lf 16845873339) (lf 17247862817) (lf 16845873339) (lf 16845873339)) (node (lf 5973401673) (lf 747672308289945608) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 7453223280784909303834) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 7822230220953321111580) (lf 87421577519247) (lf 87421577519247)) (node (lf 46734412161093) (lf 141296774529038) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 693631311784656908) (lf 8523604055) (lf 8523604055)) (node (lf 3244315) (lf 9002893903664964468772) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 13221568645) (lf 3309861) (lf 1125990074984284196) (lf 13221568645)) (node (lf 29140078370853) (lf 9298077833243826683932) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839069255) (lf 88520753250326) (lf 5839069255) (lf 5839069255)) (node (lf 1056857) (lf 747674511205515276) (lf 1056857) (lf 1056857))) (node (node (lf 42333143965709) (lf 3375457) (lf 891820485741428804) (lf 42333143965709)) (node (lf 12684992677) (lf 6862999537914772619308) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 1157560355305472038) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 7305658328797149446158) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059469) (lf 8043483056850111528976) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 9372062982216054931510) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698602643) (lf 7231754255613330292744) (lf 14698602643) (lf 14698602643)) (node (lf 13872528070710125068344) (lf 747680008763654166) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 50029859659787) (lf 7379535382582227583000) (lf 50029859659787) (lf 50029859659787)) (node (lf 12684992669) (lf 1107974028146950152) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 882780301137838088) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 1107970178647736346) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13745036271623) (lf 3309875) (lf 7453376409769309945894) (lf 13745036271623)) (node (lf 3691323431) (lf 8043555122140730982430) (lf 3691323431) (lf 3691323431)) (node (lf 12101460469257547055112) (lf 891801247240732698) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1712289) (lf 882782500161093644) (lf 1712289) (lf 1712289))) (node (node (lf 112710479126669) (lf 3441009) (lf 909835983762571334) (lf 112710479126669)) (node (lf 105015105872015) (lf 9371864818334892130348) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 141300398391364) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 7453367389375915655182) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 7896017190651223769104) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 9372081006510169096264) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832804037) (lf 5682272789415183171592) (lf 14832804037) (lf 14832804037)) (node (lf 140204713140459) (lf 882787997719232534) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 6862900449933387776138) (lf 6346391615862070296604) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 1157532865769537548) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029609626) (lf 1098953083654619144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 909811794506760218) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187370117) (lf 3178821) (lf 1107976775717994534) (lf 110511187370117)) (node (lf 101716168335525) (lf 7600896314765679738910) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270217) (lf 90170758414372) (lf 14564270217) (lf 14564270217)) (node (lf 974887) (lf 6124994650483552600078) (lf 974887) (lf 974887))) (node (node (lf 25840603766799) (lf 3506553) (lf 1107996566927278154) (lf 25840603766799)) (node (lf 11879686289) (lf 8043600170231632674868) (lf 11879686289) (lf 11879686289)) (node (lf 936862535504150670) (lf 1157560357452955718) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104664461493) (lf 78072708431886) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879251) (lf 6198808653873847435288) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 9298239994716249522262) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415255) (lf 7305604282303086018568) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329366077) (lf 1107967979624955926) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939724) (lf 7379454319987958022172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548473) (lf 738678859104550926) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 5682272791614206427148) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 747687705479266340) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033287691) (lf 3260747) (lf 1126008766681628722) (lf 5033287691)) (node (lf 15772115119) (lf 9371927861033094037534) (lf 15772115119) (lf 15772115119)) (node (lf 1053962173398221003) (lf 882796790993436705) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1117024664285675688) (lf 693632415188598798) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 927837190414786698) (lf 3441023) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 7852171315) (lf 9150539922645040398388) (lf 7852171315) (lf 7852171315)) (node (lf 14027448521) (lf 137449758998636) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 693636813369327638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5973155865) (lf 7379472332187444281368) (lf 5973155865) (lf 5973155865)) (node (lf 1126004373065261210) (lf 725157614459142152) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901717) (lf 747672312182259720) (lf 8120901717) (lf 8120901717)) (node (lf 69826975227999) (lf 9076536759274302636058) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 122606218043535) (lf 6863008536317934354460) (lf 122606218043535) (lf 122606218043535)) (node (lf 178126521466949) (lf 1157560353694859278) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523603999) (lf 693631315676971020) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 891802893421166628) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 882795696314450053) (lf 3424553) (lf 909818389160411174) (lf 882795696314450053)) (node (lf 99517413531813) (lf 9150566931048665137180) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664488512367419398) (lf 1098966829831716886) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827033) (lf 9224119711366920847372) (lf 1827033) (lf 1827033))) (node (node (lf 9887797112474236461066) (lf 3490145) (lf 909834884116725828) (lf 9887797112474236461066)) (node (lf 103915460010125) (lf 7822230229749414133804) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 141300532297778) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 9002758783581515202574) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 7379409277394614468624) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407855654) (lf 9298077849736501100602) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119861130461330) (lf 5682236760618164142088) (lf 119861130461330) (lf 119861130461330)) (node (lf 16712130777) (lf 9224119716864478986262) (lf 16712130777) (lf 16712130777))) (node (node (lf 10404369013426366930954) (lf 7896107267041817853976) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341815) (lf 725157614727577612) (lf 4228341815) (lf 4228341815)) (node (lf 14832853195) (lf 7453376393276635529224) (lf 14832853195) (lf 14832853195)) (node (lf 3195139) (lf 882790196608270362) (lf 3195139) (lf 3195139)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 9076689888258703278118) (lf 22541666230281)) (node (lf 100617059377319) (lf 7379508364282998194206) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125765) (lf 1157536165243994138) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 891789699415851020) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3539313) (lf 108859034009670) (lf 112711552835717)) (node (lf 7583703087) (lf 7379508373079091216430) (lf 7583703087) (lf 7583703087)) (node (lf 61028197523471) (lf 1107993271278157892) (lf 61028197523471) (lf 61028197523471)) (node (lf 1675407239156768852) (lf 9076680867865308987406) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 30238247673863) (lf 8043618164838932889616) (lf 30238247673863) (lf 30238247673863)) (node (lf 8120639543) (lf 9371927886321861476428) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 7231799291609604079624) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204578857147) (lf 7453376400973216923670) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 8043618171440365453450) (lf 6862900449926877265948) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 88520082161676) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 5682236762817187397644) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 1098962979259252762) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261177481) (lf 3293509) (lf 891820483057057842) (lf 110512261177481)) (node (lf 12416524455) (lf 8855274911780210950174) (lf 12416524455) (lf 12416524455)) (node (lf 1486237360290627659) (lf 909817295487451172) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16711983305) (lf 7453160223793056235534) (lf 16711983305) (lf 16711983305))) (node (node (lf 81605370651179753903570950) (lf 3244411) (lf 9076897073632771997770) (lf 81605370651179753903570950)) (node (lf 16174686353) (lf 9297996781644673400884) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 111061479833674) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513076) (lf 1107963581578461198) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118209782210711) (lf 7526974227183351070744) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 9372026973210245202010) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 9002704737087451774984) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792886373586534460) (lf 1125982378402889750) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870927) (lf 8043555121041219354652) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 882794047180668942) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 7231799293808627335180) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 891802890870865956) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155211) (lf 3457357) (lf 1107996566926999602) (lf 1155211)) (node (lf 128654538801290) (lf 6641602578033813061672) (lf 128654538801290) (lf 128654538801290)) (node (lf 1053962173398212746) (lf 891803996489564198) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 68727060930637) (lf 6125057700878335901710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 5756068777307456864272) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460773) (lf 9298239976024551850036) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948557) (lf 135250735710318) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 738672805616582678) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972865490711134344) (lf 7527055291976643887128) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074909) (lf 738678858701897736) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 9224119709167897591816) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889951) (lf 7453232287984164061210) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 8191210140627843104910) (lf 7379535384781250838556) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377247941) (lf 1157509776696098838) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 9224065668171392303116) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 9224263839749136498724) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 17314168838) (lf 3473695) (lf 9224281854147646013476) (lf 17314168838)) (node (lf 270361) (lf 8855274910680699322396) (lf 270361) (lf 270361)) (node (lf 954875284611965060) (lf 88520752775190) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14966972575) (lf 738667311950757900) (lf 14966972575) (lf 14966972575))) (node (node (lf 1269899) (lf 3359063) (lf 134148204118066) (lf 1269899)) (node (lf 59927477723173) (lf 8043618178033072422952) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 91270270533670) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441600868396) (lf 738668411462385678) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 82208726765350394861289480) (lf 7822104113566684741648) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134153036538020) (lf 9371846809433940754486) (lf 134153036538020) (lf 134153036538020)) (node (lf 14698602709) (lf 1126034058066739316) (lf 14698602709) (lf 14698602709)) (node (lf 1144050661371822262) (lf 738672809643114518) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 17044376608779) (lf 7822230218754297856024) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107381) (lf 909815644542287880) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 74774173073416) (lf 14564368585) (lf 14564368585)) (node (lf 1153061708849987774) (lf 9224119719063502241818) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1543626759) (lf 3440941) (lf 7305793449980110340134) (lf 1543626759)) (node (lf 125906229502117) (lf 6715371534432717832222) (lf 125906229502117) (lf 125906229502117)) (node (lf 14362984647) (lf 1157562553255018518) (lf 14362984647) (lf 14362984647)) (node (lf 1810641) (lf 76973196328972) (lf 1810641) (lf 1810641))) (node (node (lf 95118293049483) (lf 3244397) (lf 1098986069003452484) (lf 95118293049483)) (node (lf 61026049777679) (lf 9371756731943835041836) (lf 61026049777679) (lf 61026049777679)) (node (lf 936861435992506508) (lf 17247879218) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140753663295664) (lf 909805195020877838) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 5704491033) (lf 7527028265980833103888) (lf 5704491033) (lf 5704491033)) (node (lf 135802505322663) (lf 9298140900131284402234) (lf 135802505322663) (lf 135802505322663)) (node (lf 7852466261) (lf 7305550239107557474312) (lf 7852466261) (lf 7852466261)) (node (lf 69827377979483) (lf 82470754467862) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 102814874558611) (lf 7822347312344609701912) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 738678858970333196) (lf 4228243487) (lf 4228243487)) (node (lf 16846151899) (lf 9224263824355973709832) (lf 16846151899) (lf 16846151899)) (node (lf 3326211) (lf 7453376403172240179226) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205143287027277830) (lf 3375425) (lf 9076707902657212792870) (lf 9740205143287027277830)) (node (lf 1384489) (lf 8043591150937750011934) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 1098966830100152346) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 909804097925365772) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980976582794) (lf 3342709) (lf 1107994367904038982) (lf 7527046286980976582794)) (node (lf 7583703081) (lf 8855419035764380090414) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1157536168196784198) (lf 114912858267791) (lf 114912858267791)) (node (lf 134706483601589) (lf 9002902898769591320590) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47832447049751) (lf 9298059812248247402512) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 9372062994310682837068) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656798742) (lf 9002686722688942260232) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 9372081034555501002938) (lf 9224263832052555104278) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 6241361947) (lf 7895918118056491204636) (lf 6241361947) (lf 6241361947)) (node (lf 1056817) (lf 1107974028415385612) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 7305550241306580729868) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 9076897047244492931098) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900812294652502148) (lf 3424585) (lf 1107993268392067122) (lf 900812294652502148)) (node (lf 6789194545579406164104) (lf 8043699237328807100446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129206509478091) (lf 1098968479837356068) (lf 129206509478091) (lf 129206509478091)) (node (lf 16174882985) (lf 9224047654872394416142) (lf 16174882985) (lf 16174882985))) (node (node (lf 113810124972175) (lf 3416479) (lf 1108019656671527020) (lf 113810124972175)) (node (lf 168229171806259) (lf 9298077846437966217268) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448841) (lf 1107996567665557578) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 6051225692985136201750) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851410) (lf 7526983234382605828120) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558541550665754) (lf 9372081032898448162936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061472918) (lf 7453223270889304653832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345000124) (lf 738675004639838234) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798358) (lf 7379508363183486566428) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 88520216379406) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 9076473701182937939980) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 7305793448880598712356) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 9799024772) (lf 3195173) (lf 1125990074984267812) (lf 9799024772)) (node (lf 1319065) (lf 8043681221830785957916) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1157533965952270358) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 7231871351402665394188) (lf 761945) (lf 761945))) (node (node (lf 15944059559947) (lf 3490139) (lf 1126035154961088562) (lf 15944059559947)) (node (lf 90673421238059478307602444) (lf 9372080988917983051816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 1098969577201500198) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 9224110705267177717774) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907429036952849055752) (lf 7379400270195359711248) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339772796951) (lf 9371909859828724056118) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698586259) (lf 5239505895649074839560) (lf 14698586259) (lf 14698586259)) (node (lf 13872528070710259515480) (lf 7231871356900223533078) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 50029725442059) (lf 7379517368183718068248) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058221) (lf 141296371875848) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 7305793433487435923464) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 84669643505690) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4764917767) (lf 3195187) (lf 9002893904764476096550) (lf 4764917767)) (node (lf 1026919682362613892) (lf 6641602572536254922782) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933166964745) (lf 882794047985975322) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105561) (lf 7305793435686459179020) (lf 2105561) (lf 2105561))) (node (node (lf 95117487743109) (lf 3285391) (lf 9224471022924181962820) (lf 95117487743109)) (node (lf 12819226791) (lf 8043699245025388494892) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 891820489163980868) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 1107963581577969678) (lf 16846348531) (lf 16846348531))) (node (node (lf 151738242007064) (lf 7379508356586416799760) (lf 151738242007064) (lf 151738242007064)) (node (lf 1107989974287310998) (lf 9372080998813587701818) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12544308438262711230532) (lf 9002650693891923230728) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1702428837122097210) (lf 7305793441184017317910) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 120407194820747) (lf 9298275989428408090648) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325103) (lf 88520081686540) (lf 12819325103) (lf 12819325103)) (node (lf 14698504347) (lf 74774173548552) (lf 14698504347) (lf 14698504347)) (node (lf 3482023) (lf 9076689881661633511450) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 1107976775717978150) (lf 92918464454789)) (node (lf 10920724719606218145800) (lf 9371765731446508404766) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119310502109321) (lf 1125988427864424474) (lf 119310502109321) (lf 119310502109321)) (node (lf 909383) (lf 1107962482066833420) (lf 909383) (lf 909383))) (node (node (lf 17043571204107) (lf 3424633) (lf 9224480031222948347974) (lf 17043571204107)) (node (lf 11879702673) (lf 7527091336166825705524) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 1098987171535028294) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641205973) (lf 909805197436993550) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10256777044239291965446) (lf 9372026932528314974224) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 9372081009808703979598) (lf 16711622839) (lf 16711622839)) (node (lf 14564384919) (lf 6125012661583527231496) (lf 14564384919) (lf 14564384919)) (node (lf 2072701) (lf 9076707893861119770646) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413228684) (lf 9297870667660967264284) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564849) (lf 1157507577135939598) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 9002650696090946486284) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 7305658340891777351716) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1812045835) (lf 3162443) (lf 108859033698354) (lf 1812045835)) (node (lf 12550774923) (lf 8855419026968287068190) (lf 12550774923) (lf 12550774923)) (node (lf 129207314800843) (lf 1125990077601628196) (lf 129207314800843) (lf 129207314800843)) (node (lf 131956697792680) (lf 7231817309306648477710) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 113811198828687) (lf 3359103) (lf 1126035154961088622) (lf 113811198828687)) (node (lf 4094074931) (lf 7896161325630509187124) (lf 4094074931) (lf 4094074931)) (node (lf 5436416017) (lf 17247879276) (lf 5436416017) (lf 5436416017)) (node (lf 8121147479) (lf 7305604289999667413014) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 7379454317788934766616) (lf 5972893719) (lf 5972893719)) (node (lf 12819325083) (lf 137449759055994) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 7231871349203642138632) (lf 8120901719) (lf 8120901719)) (node (lf 69827243729007) (lf 738675008532152346) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 122606218076311) (lf 8043591149838238384156) (lf 122606218076311) (lf 122606218076311)) (node (lf 1459212463857270853) (lf 1098966829294845966) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 7231817308207136849932) (lf 6376054815) (lf 6376054815)) (node (lf 3277083) (lf 9076680879959936892964) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 11074117765) (lf 3326245) (lf 9224480012531250675748) (lf 11074117765)) (node (lf 160531650773029) (lf 9371864809538799108124) (lf 160531650773029) (lf 160531650773029)) (node (lf 4899528711) (lf 141297311383574) (lf 4899528711) (lf 4899528711)) (node (lf 729121) (lf 747674511339733004) (lf 729121) (lf 729121))) (node (node (lf 42334217707533) (lf 3408225) (lf 9002902928456405270596) (lf 42334217707533)) (node (lf 11611185293) (lf 7379508371979579588652) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 1157562554328760358) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 7453232281387094294542) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697043081) (lf 9371648630159615164432) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258023) (lf 9372080996614564446262) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309215379) (lf 7305541231908302716936) (lf 16309215379) (lf 16309215379)) (node (lf 16712130805) (lf 747680008897871894) (lf 16712130805) (lf 16712130805))) (node (node (lf 50031738740763) (lf 8043618169236979400728) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 1157560353292206088) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 9002893888271801679880) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105593) (lf 1125984577425653786) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541129293831) (lf 3326259) (lf 891803992932794406) (lf 22541129293831)) (node (lf 2751782919) (lf 8855220868584682405918) (lf 2751782919) (lf 2751782919)) (node (lf 12101460473106039095304) (lf 891797397272313882) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9445732885817342951584) (lf 9224254819355742208012) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552868493) (lf 3457393) (lf 9002920943954426413126) (lf 112711552868493)) (node (lf 855780697969049742) (lf 9298140892434703007788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 107762944950340) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867093) (lf 882783599538503694) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 17044108140551) (lf 7379517363785671557136) (lf 17044108140551) (lf 17044108140551)) (node (lf 1515577) (lf 8855365009061525962828) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 6051207670890045292552) (lf 16443482325) (lf 16443482325)) (node (lf 140204713140443) (lf 9002893895968383074326) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 8043492070650799079562) (lf 6420178592157042720796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 891801246301208588) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1107960283043577864) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 9002920919765170602010) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261111941) (lf 3195205) (lf 1125991174495911974) (lf 110512261111941)) (node (lf 92919941079177) (lf 7822257243650597011486) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 882795697723179044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 581671) (lf 675618012786769934) (lf 581671) (lf 581671))) (node (node (lf 43432789811215) (lf 3539321) (lf 1098989367538335818) (lf 43432789811215)) (node (lf 16174686381) (lf 9371765743541136310324) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728590) (lf 1157562556476244038) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664330421) (lf 1098956382189486094) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985504407) (lf 6641530511643681980440) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 9372026971011221946454) (lf 12416524441) (lf 12416524441)) (node (lf 14967038151) (lf 7453178234893030866952) (lf 14967038151) (lf 14967038151)) (node (lf 114852675792889672658419804) (lf 1125982378402873366) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990895282853224588) (lf 8043537106642709839900) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 1157515273717448718) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 6051207673089068548108) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 9002758795676143108132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033385995) (lf 3293515) (lf 111057922768946) (lf 5033385995)) (node (lf 15772115083) (lf 9298239963929923944478) (lf 15772115083) (lf 15772115083)) (node (lf 981897982156300426) (lf 882796797234806822) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16846250187) (lf 693632415322816526) (lf 16846250187) (lf 16846250187))) (node (node (lf 927837191354318991) (lf 3473791) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 7852171301) (lf 9298113875234985246772) (lf 7852171301) (lf 7852171301)) (node (lf 16174948559) (lf 141304022384748) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672243) (lf 9002704744784033169430) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 84628054252200188107210760) (lf 7527046284777389129752) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 725162012505718792) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 747672312316477448) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 747682203894595610) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7010483411371519295630) (lf 7379517370382741323804) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747322053) (lf 1125988427059118094) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 693631315811188748) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 891802893555384356) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1006706695) (lf 3506473) (lf 91266713272358) (lf 1006706695)) (node (lf 95119098552453) (lf 9298140883638609985564) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393167559) (lf 1157559254720086038) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 882782497342373900) (lf 1827025) (lf 1827025))) (node (node (lf 9887797121270329483274) (lf 3514795) (lf 909834884250943556) (lf 9887797121270329483274)) (node (lf 846773498580074636) (lf 7896017206044386557996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 111061479538738) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946257) (lf 9076545759876487626766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403111059) (lf 7526983229984559317008) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 9371864826031473524794) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133055269994642) (lf 6051171642093026263048) (lf 133055269994642) (lf 133055269994642)) (node (lf 16712130745) (lf 882787994900512790) (lf 16712130745) (lf 16712130745))) (node (node (lf 10404369013426501148682) (lf 8043681219631762702360) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 725162012774154252) (lf 4228341791) (lf 4228341791)) (node (lf 16846135515) (lf 891787500258377736) (lf 16846135515) (lf 16846135515)) (node (lf 3227907) (lf 882790196742488090) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3522871) (lf 9224263840848648126502) (lf 40133852274697)) (node (lf 100067236446375) (lf 7527082316872943042590) (lf 100067236446375) (lf 100067236446375)) (node (lf 13490512069) (lf 88521021685786) (lf 13490512069) (lf 13490512069)) (node (lf 16242262244) (lf 9002902897670079692812) (lf 16242262244) (lf 16242262244))) (node (node (lf 112711552966797) (lf 3178869) (lf 1098987168515063878) (lf 112711552966797)) (node (lf 3288703017) (lf 7527082325669036064814) (lf 3288703017) (lf 3288703017)) (node (lf 61029271330831) (lf 1157560357318737988) (lf 61029271330831) (lf 61029271330831)) (node (lf 1675407239156768820) (lf 9224254820455253835790) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 47830433718279) (lf 7822320286348798918672) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825639449) (lf 9150666036628746534988) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716100) (lf 7305586267904576503816) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204578791643) (lf 891795196839772182) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 8043618172539877081226) (lf 7379409283991684235292) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 141296640294924) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 6051171644292049518604) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 1107970178648211482) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 909834881834975282) (lf 110512261243017)) (node (lf 11342766217) (lf 9150422816960100646942) (lf 11342766217) (lf 11342766217)) (node (lf 1486230763086635018) (lf 90170758889508) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16711983273) (lf 675618016679084046) (lf 16711983273) (lf 16711983273))) (node (node (lf 81605370723237347941498886) (lf 3277179) (lf 9224480033421971603530) (lf 81605370723237347941498886)) (node (lf 32439284441139) (lf 9298059832039456702516) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 141300801060938) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618382004) (lf 1125977980356378638) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 819742003801809042) (lf 8043483061248158040088) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 67624059232307) (lf 9372081016405773746266) (lf 67624059232307) (lf 67624059232307)) (node (lf 14430036119) (lf 9076491713382424199176) (lf 14430036119) (lf 14430036119)) (node (lf 139105067245789) (lf 9076897045045469675542) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 52228882915343) (lf 9371720694350722990108) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 1157532865903755278) (lf 1515681) (lf 1515681)) (node (lf 9298154428528259072156) (lf 7305586270103599759372) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3211543) (lf 909817289648783396) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13624254603) (lf 3490125) (lf 1126010965704917042) (lf 13624254603)) (node (lf 128655344107658) (lf 7379508369780556333096) (lf 128655344107658) (lf 128655344107658)) (node (lf 1679437) (lf 1157533967026012198) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 738668407570071566) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854093) (lf 5829855753602429288464) (lf 26939175854093) (lf 26939175854093)) (node (lf 103366442524836) (lf 9372026952319524274228) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027432081) (lf 141303753916526) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 7231862349700968775702) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454294) (lf 6715425574329711493144) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107765) (lf 747686057956655112) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 882780298319118344) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889919) (lf 747682207786909722) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191210140627843072142) (lf 7527109337371195686940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 738678859641421846) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 6125057699778824273932) (lf 14967038159) (lf 14967038159)) (node (lf 3522845) (lf 909817291930681380) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 1138821) (lf 3490079) (lf 90167336337444) (lf 1138821)) (node (lf 270353) (lf 9150422815860589019164) (lf 270353) (lf 270353)) (node (lf 1026932878649892996) (lf 882794047717539862) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17114587295) (lf 738667312084975628) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624369291) (lf 3424599) (lf 135247849963570) (lf 13624369291)) (node (lf 59926403915789) (lf 7822320299542938452008) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 141298385141798) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639371844329504812) (lf 738668411596603406) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 82209907356971112272592904) (lf 5829873768000938803216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 9371864823832450269238) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16309215445) (lf 1157562559563251828) (lf 16309215445) (lf 16309215445)) (node (lf 1117028513516011702) (lf 9002749780780306956310) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 32437673631771) (lf 7896017195049270280216) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 88519813726216) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 1098953083654127624) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 882790193923768346) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 7453367402570055188518) (lf 2617368583)) (node (lf 810742502202318980) (lf 6862945487022662680606) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 738678859909857306) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 1098955282677383180) (lf 2105565) (lf 2105565))) (node (node (lf 112710479093899) (lf 3260781) (lf 1107993268392411204) (lf 112710479093899)) (node (lf 11879702695) (lf 9371765739143089799212) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989769868) (lf 141303619682354) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577896691) (lf 78072573739022) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687641) (lf 6641602564839673528336) (lf 5704687641) (lf 5704687641)) (node (lf 135801968320663) (lf 9371927876426256826426) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820741) (lf 7453124191697502322696) (lf 6241820741) (lf 6241820741)) (node (lf 69827377979451) (lf 1098960780235522070) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120407060603027) (lf 9298086838244058185752) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341855) (lf 1157515273583230988) (lf 8523341855) (lf 8523341855)) (node (lf 14967070875) (lf 909801898767892488) (lf 14967070875) (lf 14967070875)) (node (lf 3350935) (lf 891797395863027738) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083120300038) (lf 3408193) (lf 9224281855247157641254) (lf 9740205152083120300038)) (node (lf 22542605918217) (lf 7527091324072197799966) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 1157559254988521498) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 9076707888363561631756) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 1126008766681956422) (lf 7527046286980775231620)) (node (lf 7583703057) (lf 9372026949020989390894) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 141300532609094) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104933028069) (lf 9076689875064563744782) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10256632915856673923078) (lf 8043699229632225706000) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416639157) (lf 9372081008709192351820) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 9076473698983914684424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372081034554964132026) (lf 909809595349286934) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 85837127663781805736280076) (lf 8043492070646436053020) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 1125988426924900364) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 7453124193896525578252) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 9224480007033692536858) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900812294652559497) (lf 3457353) (lf 1126007667169984562) (lf 900812294652559497)) (node (lf 12550791341) (lf 9371864810638310735902) (lf 12550791341) (lf 12550791341)) (node (lf 113813212455051) (lf 1157559255659610148) (lf 113813212455051) (lf 113813212455051)) (node (lf 16711753897) (lf 6051225688587089690638) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198713999) (lf 3473789) (lf 1126035154961088620) (lf 113811198713999)) (node (lf 1482805) (lf 9371864822732938641460) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 1157560357721391178) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 6125012669280108625942) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 8043492068447412797464) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 88520753422358) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1777753) (lf 738665113061720072) (lf 1777753) (lf 1777753)) (node (lf 1153060609606779068) (lf 7231862351899992031258) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614550798350) (lf 7527082315773431414812) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 141296774512654) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 6051225687487578062860) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 7453367401470543560740) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 9463472261) (lf 3227941) (lf 1098968476817408036) (lf 9463472261)) (node (lf 1319057) (lf 7822338307344378200092) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 909815645481811990) (lf 47834058006599) (lf 47834058006599)) (node (lf 761937) (lf 7305658327697637818380) (lf 761937) (lf 761937))) (node (node (lf 42333143932939) (lf 3539291) (lf 7453376426261984362564) (lf 42333143932939)) (node (lf 11879686309) (lf 6641611587432091074604) (lf 11879686309) (lf 11879686309)) (node (lf 100344237589254090412032012) (lf 1157559255793827878) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 747675606824828942) (lf 7584210991) (lf 7584210991))) (node (node (lf 79724190736521) (lf 7526974222785304559632) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638307680295) (lf 9298140897932261146678) (lf 34638307680295) (lf 34638307680295)) (node (lf 16309198995) (lf 6124949611188743929864) (lf 16309198995) (lf 16309198995)) (node (lf 113643749955258445950812216) (lf 7305658333195195957270) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 7527091320773662916632) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 1098966828892192776) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 7453367386077380771848) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 84669777723418) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 9076680881059448520742) (lf 4765048839)) (node (lf 1026919682631049348) (lf 6862963501421172195358) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120437257) (lf 882790198017556506) (lf 44535120437257) (lf 44535120437257)) (node (lf 1777825) (lf 7453367388276404027404) (lf 1777825) (lf 1777825))) (node (node (lf 112709673787525) (lf 3375473) (lf 9224480030123436720196) (lf 112709673787525)) (node (lf 11745419407) (lf 9150503889449974857772) (lf 11745419407) (lf 11745419407)) (node (lf 61028331806735) (lf 1157533969039278148) (lf 61028331806735) (lf 61028331806735)) (node (lf 2023667) (lf 1125977980355887118) (lf 2023667) (lf 2023667))) (node (node (lf 151738242203672) (lf 7600869285471334072336) (lf 151738242203672) (lf 151738242203672)) (node (lf 1107986675685179542) (lf 9371864833728054919240) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564368581) (lf 9076437670186895654920) (lf 14564368581) (lf 14564368581)) (node (lf 1702429936633724986) (lf 7453367393773962166294) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 120409073901723) (lf 9372080980121890029592) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 882794047046451212) (lf 12819325087) (lf 12819325087)) (node (lf 16846119067) (lf 1098953083654602760) (lf 16846119067) (lf 16846119067)) (node (lf 3514795) (lf 9224263834251578359834) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110510650499205) (lf 3522881) (lf 1125991174495895590) (lf 110510650499205)) (node (lf 10920724719606218129416) (lf 7379535385880762466334) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 747687708901818404) (lf 13490495625) (lf 13490495625)) (node (lf 909351) (lf 5682272792713718054926) (lf 909351) (lf 909351))) (node (node (lf 17043571204103) (lf 3449251) (lf 111058057265226) (lf 17043571204103)) (node (lf 16174686383) (lf 7822239241346715402292) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728646) (lf 1157559257941311558) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136905641074869) (lf 9002920913168100835342) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87421443301523) (lf 9372080975723843518480) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622761) (lf 9372026969911710318676) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 693629112761401352) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 82470754942998) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990879889489084556) (lf 9371657643955939688476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564833) (lf 725164211931660302) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 9076437672385918910476) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 7453232293481722200100) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3195211) (lf 1098987168514752562) (lf 5033271307)) (node (lf 15772115117) (lf 9150566932148176764958) (lf 15772115117) (lf 15772115117)) (node (lf 120410416439435) (lf 1157562554194542628) (lf 120410416439435) (lf 120410416439435)) (node (lf 136354744303784) (lf 7305604285601620901902) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 783713206245908618) (lf 3383707) (lf 9224480056511715786868) (lf 783713206245908618)) (node (lf 3557187621) (lf 8043735278220454035508) (lf 3557187621) (lf 3557187621)) (node (lf 7583965201) (lf 141303619682412) (lf 7583965201) (lf 7583965201)) (node (lf 8121147447) (lf 7453178242589612261398) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410057) (lf 7527028270378879615000) (lf 3825410057) (lf 3825410057)) (node (lf 16845889723) (lf 725156514947497992) (lf 16845889723) (lf 16845889723)) (node (lf 5973401625) (lf 7305658325498614562824) (lf 5973401625) (lf 5973401625)) (node (lf 69827243663455) (lf 738675008666370074) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 122606218076303) (lf 9297969746852769595420) (lf 122606218076303) (lf 122606218076303)) (node (lf 178125984563269) (lf 1157559254183215118) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604047) (lf 7305604284502109274124) (lf 8523604047) (lf 8523604047)) (node (lf 3293467) (lf 9224254832549881741348) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 13221601413) (lf 3162407) (lf 882796790993535014) (lf 13221601413)) (node (lf 160532187643941) (lf 7822347314543632957468) (lf 160532187643941) (lf 160532187643941)) (node (lf 5839118407) (lf 88520753266710) (lf 5839118407) (lf 5839118407)) (node (lf 106390194915959185433296928) (lf 9002758782482003574796) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 42334217805837) (lf 3440993) (lf 9076689904751377694788) (lf 42334217805837)) (node (lf 12684992653) (lf 7527082324569524437036) (lf 12684992653) (lf 12684992653)) (node (lf 121509793849541) (lf 107762944606258) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735119) (lf 747675610717143054) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674638256168252850316) (lf 6346391609265000529936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258007) (lf 8043681238323460374586) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309248147) (lf 630578721870413832) (lf 16309248147) (lf 16309248147)) (node (lf 136905775554777) (lf 9002758787979561713686) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10404224882845128286218) (lf 7527172385566955733016) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091037) (lf 1125988426656464904) (lf 16980091037) (lf 16980091037)) (node (lf 12765696389844770185242) (lf 9076680864566774104072) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2105585) (lf 7305793443383040573466) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541666164743) (lf 3391797) (lf 891803993067012134) (lf 22541666164743)) (node (lf 3691307015) (lf 6715425577628246376478) (lf 3691307015) (lf 3691307015)) (node (lf 12101460473106039078920) (lf 1157533966220705818) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1925349) (lf 7453376395475658784780) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3482023) (lf 9076707920249398837318) (lf 95118293049477)) (node (lf 3288719401) (lf 9372026947921477763116) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330891) (lf 141300398407748) (lf 61029271330891) (lf 61029271330891)) (node (lf 68727597867061) (lf 882783599672721422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650343447) (lf 9371765723749927010320) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 8855401037858544992332) (lf 3825655861) (lf 3825655861)) (node (lf 16443416773) (lf 6124994647185017716744) (lf 16443416773) (lf 16443416773)) (node (lf 140204713140411) (lf 9076680872263355498518) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 8043618172539944263826) (lf 6641539521041959993372) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325175) (lf 909815644810723340) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 9224479997138087886856) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 9076707896060143026202) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92919001391241) (lf 3227973) (lf 9076897053841562697766) (lf 92919001391241)) (node (lf 11342766245) (lf 7896044219945569435678) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 891802896977936420) (lf 1663051) (lf 1663051)) (node (lf 16712081637) (lf 7231799294908138962958) (lf 16712081637) (lf 16712081637))) (node (node (lf 43433863553039) (lf 3187075) (lf 1107996566927294538) (lf 43433863553039)) (node (lf 11879653521) (lf 7822257255745224917044) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378695822) (lf 111061479817290) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 134705544077493) (lf 1107963581578444814) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171548823) (lf 6862891440528599253016) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 9372081014206750490710) (lf 16711622825) (lf 16711622825)) (node (lf 16577716439) (lf 693629116653715464) (lf 16577716439) (lf 16577716439)) (node (lf 114852675792889672658288700) (lf 1098960780236013590) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 6641602571436743295004) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 747686058359308302) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 6124994649384040972300) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 9076545771971115532324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3342667) (lf 111058056986674) (lf 9597722763)) (node (lf 102266259734666) (lf 9372026940224896368670) (lf 102266259734666) (lf 102266259734666)) (node (lf 1053955576194228362) (lf 882796795087323174) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2056427) (lf 9002704740385986658318) (lf 2056427) (lf 2056427))) (node (node (lf 927837191354310794) (lf 3506559) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93091568025198314593337380) (lf 9371900851529957670964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448465) (lf 134151224066158) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538391) (lf 9076491721079005593622) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 119307280507017) (lf 7822194189957278826520) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 1157507576733286408) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 9002758780282980319240) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186097745982) (lf 7231871359099246788634) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191075032088930599054) (lf 8043600157037493141532) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 1157562552718147598) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 9002704739286475030540) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 9002902910864219226148) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1543577607) (lf 3522857) (lf 91266847490086) (lf 1543577607)) (node (lf 125905692598437) (lf 9371927859933582409756) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661570236615) (lf 1107974029086474262) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105567) (lf 891789696731332620) (lf 2105567) (lf 2105567))) (node (node (lf 9887797121271134789642) (lf 3539297) (lf 9076707919149887209540) (lf 9887797121271134789642)) (node (lf 1433647) (lf 8043591158634331406380) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 10805411890) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577380161132323012656) (lf 9224119712466432475150) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1237139) (lf 8043492064049366286352) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 8043735281518988918842) (lf 101717107859607) (lf 101717107859607)) (node (lf 133055538430098) (lf 6124958618387998687240) (lf 133055538430098) (lf 133055538430098)) (node (lf 16712114361) (lf 891795194289471510) (lf 16712114361) (lf 16712114361))) (node (node (lf 87421711769747) (lf 7600977376260437671960) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341883) (lf 1157507577001721868) (lf 8523341883) (lf 8523341883)) (node (lf 14832853147) (lf 891787500392595464) (lf 14832853147) (lf 14832853147)) (node (lf 3260675) (lf 9002893898167406329882) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40134926016521) (lf 3522875) (lf 909818391442309158) (lf 40134926016521)) (node (lf 11678318759) (lf 7600869293167915466782) (lf 11678318759) (lf 11678318759)) (node (lf 110514274869385) (lf 141297579819034) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 9076689873965052117004) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 3228021) (lf 1107994367904022598) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 8855274920576303972398) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 1126007669787672644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675405039931916340) (lf 7453376396575170412558) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 47832447000599) (lf 7896107262643771342864) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639541) (lf 9298239989218691383372) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 7453160220494521352200) (lf 1761367) (lf 1761367)) (node (lf 140204578791611) (lf 891795196973989910) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 88520082178060) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 6124958620587021942796) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 1098962979259269146) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756688309946753156) (lf 3162439) (lf 107759387836466) (lf 756688309946753156)) (node (lf 11879653541) (lf 9297996769550045495326) (lf 11879653541) (lf 11879653541)) (node (lf 1486237360156401674) (lf 141298250907684) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15369576617) (lf 675618016813301774) (lf 15369576617) (lf 15369576617))) (node (node (lf 81605370723245044522893318) (lf 3309947) (lf 134148204118124) (lf 81605370723245044522893318)) (node (lf 1378133375436881971) (lf 7600977391653600460852) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 1098989370558283850) (lf 5436465225) (lf 5436465225)) (node (lf 9150688575524852891828) (lf 9076897040647423164430) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 963857191877664914) (lf 6641539518842936737816) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 34638576115739) (lf 9298276037806919712880) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577650839) (lf 738665109035188232) (lf 16577650839) (lf 16577650839)) (node (lf 139105067049149) (lf 9224470997635414523926) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52231030431771) (lf 7379481341585722294300) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 891801246435426318) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 675616917167456268) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 90167201644580) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10403045515) (lf 3539277) (lf 7382859826) (lf 10403045515)) (node (lf 128655344124042) (lf 7379517376979811090472) (lf 128655344124042) (lf 128655344124042)) (node (lf 44535388921925) (lf 909818394999078950) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 7231862345302922264590) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898509) (lf 6641512492847125954576) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675520925860) (lf 9372080995515052818484) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948553) (lf 137449758998638) (lf 16174948553) (lf 16174948553)) (node (lf 140204310421719) (lf 7305649325995941199894) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7969822190145161576584) (lf 6862999526919656341528) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 88519813251080) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 891787497708077064) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118619870) (lf 747682207921127450) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1318945) (lf 7822257242551085383708) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1157515274254319638) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587351) (lf 738667308058443788) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 909817292064899108) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1204357) (lf 3522847) (lf 1098968476817391652) (lf 1204357)) (node (lf 1319071) (lf 9297996768450533867548) (lf 1319071) (lf 1319071)) (node (lf 1026937276696404100) (lf 1157532866440626198) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 778333) (lf 9002749775282748817420) (lf 778333) (lf 778333))) (node (node (lf 1663115) (lf 3359067) (lf 137447141654578) (lf 1663115)) (node (lf 11068316686594672459788) (lf 8855355982071061905448) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 59928820162629) (lf 1098969576328445985) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441399271468) (lf 9002749776382260445198) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 82209907429036952849072140) (lf 6641530507245635469328) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 9371873831031705026614) (lf 1499191) (lf 1499191)) (node (lf 14430150803) (lf 1126035157578367094) (lf 14430150803) (lf 14430150803)) (node (lf 1144050111280234678) (lf 9076536757075279380502) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 50029859676187) (lf 9150395792063801491480) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 141296371859464) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 1107960283043086344) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 891797393312727066) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4764852231) (lf 3506477) (lf 882796793678037030) (lf 4764852231)) (node (lf 1026919682631073957) (lf 7379454321087469649950) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 48933166964805) (lf 747686059164614682) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810593) (lf 1107962482066341900) (lf 1810593) (lf 1810593))) (node (node (lf 112711552835723) (lf 3309933) (lf 1126007667170328644) (lf 112711552835723)) (node (lf 11879702671) (lf 7527109346167288709164) (lf 11879702671) (lf 11879702671)) (node (lf 990904631520952460) (lf 135250735710258) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846332147) (lf 78072707956750) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704687645) (lf 9371720687753653223440) (lf 5704687645) (lf 5704687645)) (node (lf 855785096552431766) (lf 9298239979323086733370) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 7852499029) (lf 639585921125171208) (lf 7852499029) (lf 7852499029)) (node (lf 68727731871803) (lf 1107967979624480790) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102814874558603) (lf 9150666008041444212760) (lf 102814874558603) (lf 102814874558603)) (node (lf 96114251522628260181950494) (lf 747686058225090572) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245001371) (lf 909801898902110216) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 891797395997245466) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205152083657170950) (lf 3440961) (lf 91266847965222) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 8043600158137004769310) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399365) (lf 1107974029354909722) (lf 14027399365) (lf 14027399365)) (node (lf 15369543845) (lf 1098955282677858316) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582788) (lf 3375481) (lf 9076897071433748742214) (lf 7527046286980976582788)) (node (lf 11879702701) (lf 9372080992216517935150) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 108862456578118) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 9224263827654508593166) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10256777031044749778950) (lf 9298077826646756917264) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416639145) (lf 9298239990318203011150) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 9224047651573859532808) (lf 14564384967) (lf 14564384967)) (node (lf 9298289549712696230074) (lf 909809595483504662) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186381) (lf 8855148809891132719132) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564861) (lf 1157562552583929868) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 639588120148426764) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 747687701452734500) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1138699) (lf 3490121) (lf 909835981346619442) (lf 1138699)) (node (lf 11745468555) (lf 8043735266125826129950) (lf 11745468555) (lf 11745468555)) (node (lf 129207314784459) (lf 1107975679092113444) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549839560) (lf 6125012664882062114830) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 96217938911371) (lf 3506557) (lf 1108019656671527022) (lf 96217938911371)) (node (lf 3825639475) (lf 7822347327737772490804) (lf 3825639475) (lf 3825639475)) (node (lf 5436448785) (lf 1126010968322555978) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 693636809342795798) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1677910025) (lf 6641584554839210524696) (lf 1677910025) (lf 1677910025)) (node (lf 12685107355) (lf 111061479989322) (lf 12685107355) (lf 12685107355)) (node (lf 5973401685) (lf 9076536749378697986056) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609204125884) (lf 7305649328194964455450) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 86441664369572614550765582) (lf 7600869292068403839004) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 88520216395790) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 6125012663782550487052) (lf 6376054863) (lf 6376054863)) (node (lf 3195163) (lf 882795694300626980) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 11074084997) (lf 3260709) (lf 1107975676206366756) (lf 11074084997)) (node (lf 1351717) (lf 8043699236229295472668) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 1157536164975558678) (lf 5302198343) (lf 5302198343)) (node (lf 1056861) (lf 7453232280287582666764) (lf 1056861) (lf 1056861))) (node (node (lf 24740957921293) (lf 3318163) (lf 891820485607211076) (lf 24740957921293)) (node (lf 11879686285) (lf 6715425585324827770924) (lf 11879686285) (lf 11879686285)) (node (lf 100344827939109294114897932) (lf 1107976778603741222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574799) (lf 7231871352502177021966) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015053) (lf 7822122127965194256400) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638307680279) (lf 9372026953419035902006) (lf 34638307680279) (lf 34638307680279)) (node (lf 16309248215) (lf 630578717978099720) (lf 16309248215) (lf 16309248215)) (node (lf 13872528070710259286072) (lf 7453232285785140805654) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 32437673615371) (lf 9371765728147973521432) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091061) (lf 1157559253780561928) (lf 16980091061) (lf 16980091061)) (node (lf 9150562459341049888920) (lf 882780301003620360) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105599) (lf 1098962979258777626) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1122313) (lf 3277107) (lf 9224254833649393369126) (lf 1122313)) (node (lf 1368103) (lf 7527046288075924013086) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 891797393312587802) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105553) (lf 882782500026875916) (lf 2105553) (lf 2105553))) (node (node (lf 95118293082253) (lf 3408241) (lf 909835983628353606) (lf 95118293082253)) (node (lf 12819226767) (lf 9298077842039919706156) (lf 12819226767) (lf 12819226767)) (node (lf 52232104534087) (lf 909834887673495620) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056435) (lf 7305793436785970806798) (lf 2056435) (lf 2056435))) (node (node (lf 151738242203676) (lf 7822230214356251344912) (lf 151738242203676) (lf 151738242203676)) (node (lf 9076653869361651826838) (lf 9372026963314640552008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449557) (lf 9224011622776840503304) (lf 16443449557) (lf 16443449557)) (node (lf 140204713140467) (lf 882787997585014806) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120409073868947) (lf 6198817663272125448220) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 882782501436162060) (lf 17114325179) (lf 17114325179)) (node (lf 138003407790235) (lf 1107960283043561480) (lf 138003407790235) (lf 138003407790235)) (node (lf 3547567) (lf 909811794372542490) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325701) (lf 3547567) (lf 1098969576329035814) (lf 92919001325701)) (node (lf 97318121824421) (lf 7527109338470707314718) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 1157516374705487908) (lf 14027399305) (lf 14027399305)) (node (lf 974919) (lf 6051207674188580175886) (lf 974919) (lf 974919))) (node (node (lf 43431850270727) (lf 3473785) (lf 1098989367538319434) (lf 43431850270727)) (node (lf 11879686313) (lf 7896026217641687826484) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 1107994370789785670) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664461525) (lf 9076707889463073259534) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615582834835) (lf 5829873772398985314328) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 9372081013107238862932) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 7231817306008113594376) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 1098960780235997206) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224602) (lf 6862945485923151052828) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105535) (lf 1157509776159227918) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 9224011624975863758860) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 747687705345048612) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1812062219) (lf 3244363) (lf 1107994367903711282) (lf 1812062219)) (node (lf 12550791307) (lf 9298140884738121613342) (lf 12550791307) (lf 12550791307)) (node (lf 129207314768011) (lf 91270270042150) (lf 129207314768011) (lf 129207314768011)) (node (lf 136355549610152) (lf 7453178238191565750286) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 927828394321764490) (lf 3408255) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987412517) (lf 8855392017465150701620) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 141303753916524) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 693636813235109910) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5972893705) (lf 6641602569237720039448) (lf 5972893705) (lf 5972893705)) (node (lf 16845856923) (lf 1157502079175065608) (lf 16845856923) (lf 16845856923)) (node (lf 5973385289) (lf 7453232278088559411208) (lf 5973385289) (lf 5973385289)) (node (lf 69827243663423) (lf 9002749782979330211866) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 105014031999119) (lf 9371756723147742019612) (lf 105014031999119) (lf 105014031999119)) (node (lf 178126521434181) (lf 1107974028549603342) (lf 178126521434181) (lf 178126521434181)) (node (lf 6375989279) (lf 7453178237092054122508) (lf 6375989279) (lf 6375989279)) (node (lf 3326235) (lf 7453376408669798318116) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 13221798021) (lf 3309863) (lf 891803990382493734) (lf 13221798021)) (node (lf 160532187676709) (lf 8855419025868775440412) (lf 160532187676709) (lf 160532187676709)) (node (lf 5302181895) (lf 141297311399958) (lf 5302181895) (lf 5302181895)) (node (lf 1827037) (lf 9076545758776975998988) (lf 1827037) (lf 1827037))) (node (node (lf 9887652997286160605194) (lf 3473761) (lf 9224263857341322543172) (lf 9887652997286160605194)) (node (lf 97318390243469) (lf 7600869300864496861228) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 108862456250418) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 747675610851360782) (lf 8523735087) (lf 8523735087))) (node (node (lf 7674638256168252850312) (lf 6862900443329807499280) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 8043699252721969889338) (lf 65424633159703) (lf 65424633159703)) (node (lf 133055538446548) (lf 5534662808028219293704) (lf 133055538446548) (lf 133055538446548)) (node (lf 136905775554745) (lf 9076545764274534137878) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10404368998033204142090) (lf 7822320290746845429784) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564735) (lf 1157562552315494408) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 9224254817156718952456) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 7453367395972985421850) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852209159) (lf 3359031) (lf 9002902911963730853926) (lf 40133852209159)) (node (lf 10846928735012546469894) (lf 6862999530218191224862) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912455614661) (lf 909815645750247450) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990885) (lf 891789699281633292) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093893) (lf 3506545) (lf 9224281872839343685702) (lf 112710479093893)) (node (lf 3288719377) (lf 9372080991117006307372) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556239) (lf 1157559257807093828) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305913909) (lf 9002893891570336563214) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836387863) (lf 7527109330774125920272) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 9298140910026889052236) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771141) (lf 675614714251886600) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067163867) (lf 9224254824853300346902) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 8043618172539944263818) (lf 6715326497336932417564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 1157536164304470028) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 5534662810227242549260) (lf 6241869901) (lf 6241869901)) (node (lf 3260681) (lf 84669778198554) (lf 3260681) (lf 3260681)))) (node (node (node (lf 110511187435657) (lf 3260741) (lf 9224480013630762303526) (lf 110511187435657)) (node (lf 11879653543) (lf 8043618172535514284062) (lf 11879653543) (lf 11879653543)) (node (lf 50033081294923) (lf 1157533966891794468) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175112393) (lf 7305586271203111387150) (lf 16175112393) (lf 16175112393))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 1126010965705211978) (lf 81604190059559036492267526)) (node (lf 16174686377) (lf 8043618184630142189620) (lf 16174686377) (lf 16174686377)) (node (lf 999912930287337614) (lf 141300801044554) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298276040563618513108) (lf 1098956382189502478) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118209782161559) (lf 7379400274593406222360) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 9298239996915272777818) (lf 16711622809) (lf 16711622809)) (node (lf 14967038103) (lf 693629116787933192) (lf 14967038103) (lf 14967038103)) (node (lf 114852675792889672121417788) (lf 1107967979624972310) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 17044242358287) (lf 6862963500321660567580) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105533) (lf 88520215904270) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 675616913275142156) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 882795691481907236) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3391821) (lf 1098989367538040882) (lf 10403029131)) (node (lf 128655344124076) (lf 9372080983420424912926) (lf 128655344124076) (lf 128655344124076)) (node (lf 1053962173263995018) (lf 1157532867514368038) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1925323) (lf 9076491716680959082510) (lf 1925323) (lf 1925323))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 9298122882434240004148) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 141303619682414) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 6125057705276382412822) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 828750302635278472) (lf 7379481339386699038744) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 725164211529007112) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 9076545756577952743432) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711701987074490430) (lf 7305658335394219212826) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191210140627843104918) (lf 9371765730346996776988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 725164212468531222) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587355) (lf 9076491715581447454732) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 9076689887159191650340) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 2617319431) (lf 3375405) (lf 1098969576328544294) (lf 2617319431)) (node (lf 99517145063557) (lf 9372026939125384740892) (lf 99517145063557) (lf 99517145063557)) (node (lf 13826064583) (lf 1157560354231730198) (lf 13826064583) (lf 13826064583)) (node (lf 1826977) (lf 909804095509250060) (lf 1826977) (lf 1826977))) (node (node (lf 95117487743115) (lf 3178861) (lf 1098986069003436100) (lf 95117487743115)) (node (lf 61026184060967) (lf 8855247897879028072492) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280989769924) (lf 17247862834) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13577380161132188794928) (lf 882783596854001678) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1269907) (lf 6641584550441164013584) (lf 1269907) (lf 1269907)) (node (lf 135802102669479) (lf 8855419042361449857082) (lf 135802102669479) (lf 135802102669479)) (node (lf 133055538446482) (lf 639585917232857096) (lf 133055538446482) (lf 133055538446482)) (node (lf 9445854497302812229816) (lf 909809593067388950) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 7822338305145354944536) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 725164211797442572) (lf 4228309039) (lf 4228309039)) (node (lf 121510733373595) (lf 9002902895471056437256) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 9076680874462378754074) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926082057) (lf 3211583) (lf 909818391576526886) (lf 40134926082057)) (node (lf 12215189671) (lf 7822230222052832739358) (lf 12215189671) (lf 12215189671)) (node (lf 14027399367) (lf 88521021702170) (lf 14027399367) (lf 14027399367)) (node (lf 1876165) (lf 9224263826554996965388) (lf 1876165) (lf 1876165))) (node (node (lf 7526974222789667537028) (lf 3277173) (lf 1126008766681940038) (lf 7526974222789667537028)) (node (lf 7583703085) (lf 9371783754641110941742) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 1157562556342026308) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407238955171892) (lf 891790798793261070) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 30238650327047) (lf 8043681215233716191248) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825541145) (lf 9372026965513663807564) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254295) (lf 675614718144200712) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372081034555501134042) (lf 9002902903167637831702) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1946378253) (lf 7600770212876601507868) (lf 1946378253) (lf 1946378253)) (node (lf 516145) (lf 1098966829160628236) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 639588116256112652) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1107970178648227866) (lf 3293453) (lf 3293453)))) (node (node (node (lf 900803498022609028) (lf 3211591) (lf 107759522054194) (lf 900803498022609028)) (node (lf 12416524453) (lf 9371783745845017919518) (lf 12416524453) (lf 12416524453)) (node (lf 1486237360290619402) (lf 90170758905892) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16712081609) (lf 9002686725987477143566) (lf 16712081609) (lf 16712081609))) (node (node (lf 96216999387275) (lf 3342715) (lf 135247849963628) (lf 96216999387275)) (node (lf 168228903354419) (lf 7822338320538517733428) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 1107996566926999585) (lf 7583965263) (lf 7583965263)) (node (lf 9298262528114529304756) (lf 9224470993237368012814) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963870386017198226) (lf 6862900447727854010392) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 67624193450035) (lf 9372063014101892137072) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068487) (lf 7231862342004387381256) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609606975708) (lf 9224480004834669281302) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52228882882575) (lf 6715425576528734748700) (lf 52228882882575) (lf 52228882882575)) (node (lf 1450145) (lf 1157533965415399438) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 675616917301673996) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 90167335862308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1171595) (lf 3359055) (lf 134148204101682) (lf 1171595)) (node (lf 1417261) (lf 7896026211044618059816) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 91270270517286) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 7305649321597894688782) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854089) (lf 7379382255796850196496) (lf 26939175854089) (lf 26939175854089)) (node (lf 134153036562613) (lf 8043618185729653817398) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027399313) (lf 141304022384750) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 7453223278585886048278) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878685320454280) (lf 7379508360984463310872) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 882794046778015752) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 909801896485994504) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099733975230) (lf 9002758790178584969242) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270367) (lf 7896044218846057807900) (lf 270367) (lf 270367)) (node (lf 125908377182341) (lf 747686058896179222) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967038111) (lf 7305649320498383061004) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 9002920925262728740900) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p38797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f449a91c50952022405d89f723962c248e791d71495473e583802f0f1e1e4c588862b07c60f742bc91da94971e443c78b13070217143ca8b0f09da0b14102879316221e141f18a4aa3971e443c78b13070217143ca8b0f09da0b14102879316221e141f186b30ae2292e38888c911961e9c3d487f30f9622540e281070c2a06040ed80c92316292a8e2c78f0f2a2c3c3c88b130cf62a94583802f0c5618941f183dd07ae0fcc584817f131e048c8e24b0b8f1e1e545878791162619e45dd8091223a27da583c78f0f262c443ca8b0f0f222c4c3178625160e19ec33c8aa5160a47748ea91d1093e12a403d8089016602ec49a89f7040a0b142e2838123961f243d387f3038a473c2b585791616263c283913b23a547763c78793162218ac1f183dd068647748edc17f131d47563c7879316222c242b8879116261acc3ca8b0f160e19e4582867b154a1e141f083d70e22232c3d487cb23aa46f45c789350c7a0b1437091cb235b46b414d51d58f1e1e4c5888b090ae21e4458986b30f0a1c4446587a90f961e545878b070cf22c1433d8aa50c5e18948ea91cb089a12a28e5c089016624d410291ca960f1e3c3c98b110f2a2c3c3c88b130f0a2e1c222844d23aa2c1c45887a9119647748ed8b090d6615c438851db8f1e1e4c5888b8723ba11142268795161e475458388b10f52206466291db0af2263c02d8a810ca6092a8eec34106862a0402d898ea3b72e1c222844d0f1e1e5458791d5160e22c43d488cb0f262c443c2862b0c4a476638891d78d6214ea583c78f0f2a2c3c3c2862f0c4a187434f84e509be13b45828b07126a12a408684d4a3ab0b0c1628a8100b224d28e9c62b07c60f740bf51d18f1e1e54587879116260fcc5828679089a2e1a8e7c1810f1e1e4c5888795161e1e4458987850c5e18ac31283e307ae14ec0e786b113ee1c448e181bf119619ec33c87a9154a2c143e584a9016624d48e6c2c5239713b408551c9858a13b434f51c786f61d628e2c9f70176074a8e1c3810b8a1c443ac91c1919246fe47188e0a37b18bc1f183e1016604628dcd1b907e146ee3c987950cd10fae1f591b990b646de3d28216a36b204442cc88f10b146ce354863aa3631ebc3f251af87ae0f7417f51ad843219a28d5c7930f2a199a8d3c6b5234e31928d4d1431191447631283e307ae074a5e0d11d188a2f043c7862507ae0f8c0e881bf13ed44763c7862507c60f741eb81d313ee020c005911d18ca0c1456991a785da329288ec78f0c560f8c1ee911d001e2c240bf8123131d46961eb83cf221e0dc28d1c07108b5468603e81baa33f07a40d9519d82ce466e00180470f661e5a8ccc8150f6723543d951978ab6108a8cac11f00fa002a8c9c2f3042d46461218668a31f1e3c300863283530eb40d481f8a31b1e2c2b585df0c2945ee27b917aa3170f3c30e81f8834f08240e741a3834e068c00551898c8208a28bfc61522fe22528c2c615230a1dca8c3c615228a46164758890a3070e3410481a5039d06de10485cd036d46061e2884722ff1ea4465870ea24b0ec4892517d8c8208aa8bdc3f308a545e603b800a836f17d431941b5836e00240da516d89e217d48bc916d0c6611842c1840897632eb45d883e4a2f3171c2e48408a2ef11842675175908a0f128b6c4f122da18ca8b9c5190a361abc2d8517188c212928b7c6a50e0545b621c84cea2d701dc05e487b8ad621ea8b4c7af1139449611c83268fb744943ed48998f52232a43dc6150fe6238c4494287878a0a1c42288e310411eb63d688990c29209e2e0867f0516123c413889b10f5459e1e29145108623ae47688eaa2cb235c3ed51638482098a3f4c8c50fd1458603c800aa2bf18fc2034ba5859e0e2c10c8ba3974a2e8c1f24c6b98d631b41f2515d841605f431583e4a2b7199436b51598d5618ea8abc21907160bf20bbc20b02ed07ce10381f2a2ab1fe41e287ad1095454e231863aa2a311ec22d417d841605f2436c207075a07ca3e1c7c311ae21b28a7c6750c75453633b863aa29723143e251498cee11e28a3c45709191dde3c385ed0eed45163c38776a287238c3f948498f1a1a741e288b3116a21228a0c8e3115d236646288d8a27f01e414980bc915b191431d488391da220a43fc8ad11da21fa44fc8d5113d44f62ac87048fbb22ac3ee513b8c5e1894005801122730034254513787c20f5c00b8015053544863569120a26b445422f479b8f36000a899d1130fd144c603a91228f4307540cd479f80061e843cf47e783ae066c06e87e7225f235c3e1512d8022002a437c8c510dd214642888d51051204e31e8cf68f4b1e94409512b802a125c20450ff800643fc10b47d391aa1f4a894c06b037e0662893c43b0ccd443e357910ea24b235c4155123802a002a890c7930f1e0f741e787010e061574193511f837e04ba88ec62b0c4a005c29d511b9052202646a8808a2330bbc17047bb91aa1eea417c8ab105d445e22e9115800621bc889c8c50f35444688683ec90e7223c439510f8c9a194c87891091991217e42f886ca21b21ac885c8d510a144263c9878f0ab21c02883c075021a03c2882c3f3093d440e10a9101800643fe40488d50f2d43f60398285090a43ee0df809ca1f3003487bc0750015217e46b885ea1eb18e4879c55b0a3d43c6328864d19f543be329864d1991) (ReplayFast.packedGroup 6 0xf5c1ee8a6585f60bd2509c37104f926863c78791168a06843c98b4307ba0f5c17e91a715c925261ee83d705f520d62268404904b0fc4410d1b50429207e3ca879304b619a23d8c311014d0dee156823c83c31e3c3ca8b3f0f222d141eb83e103420a6c558867b18ba0f740f08c9e84471ebc3e841e185f60bb457241a1954a004c0d0918903c206843c98795044507860d08aa5002645f20d0caa50112083c3c787930f222d143ca8b3f0f0a068459684e903c22ac410e866685eb1e4c3c8828b8d521b620f0c2bf0cf60dfc145869f228220820d0caa50112083c3c78791168a1e5459f81e1005e01644a48205058a13b408587c90f4e20840d08ae504322ac433d837f051506863c781e100b6268402c89490f262d0c3c88b450d6a06820f0c78f0f262d0c3c88b4507ba0f5c0f086b10d6a0bfc57242db8c5e0f8c1f080c7018a01d408b41e1954a004c3c7862f0c560f8c1f083dd05b6252408b807503c2284c062821915ca04845e041e18c5e0f841f1811701922a94044820f0f1e1e445a28795167e1e14315862507ba0f5c0578ab1057e19ec1bf8b69170e0a2c40f88250f621eac3fe88e502fe073c3ac89a102ce06043038c1303c207a453242db954a004c31283e307ae03dc16d8219018e030403b81ce85b71e3c31583e307ba2b945e081a18f261e3c5a1833d0f222d141bd8795167e0b141028aa50026083c3c2862507c60f741eb83cf0af2048450981cf00ee470c3d3883511c20bd40d083c5108e1ea4465870d0dc6068c0058b1b02360b6c19580a683431e3c3c88b450f0a2c3c532819f03422c6c59c835f0b721d52587c78f07362c3a8e1c7930f1e2d0c19e8791168a0dec3ca8b3f058a08143c28845078a068c0058b1b033a0e6c53251bd8c5e0f8c1f0805902312a963c786410f261e5431283e307ae074c5098aa50cd12f060bf89a0954b1e3c5e08ae50f222d143ca8b3f0c5e0f8c1f08219043e09845588119154a2522640c6410f2a1e4c12a866898cb31946404bc18f261e3c5a1833d0f222d141bd82e50c821e5459f862f07c60f841ee83cf17821b64352866904c2095408c83291292029c10282c509da1bb46548c910c9a0c344244bc18f1e1e445a2879316861ad45e04c6586520c4c0534bc18c821e543c9866904aa32343268cf68447088c3344b1187da46d41094b0f83462c6a585c7ab11652c2658d87271671027e1f083d7013e0884582c00d0535027e31783e307c2002c581821900c2027c03f811496070f841eb807905352a960de827f0cf6023c0638bba931f1e543c9866900b6199a49ac7950f263194130866e90f3047c00546e18e2210d436dc8cf0ce322d4432448f8dc218dc36d43c1801a002a053c7950f261e443c787850c5618945898b0f16220f0458184e90aea123c43c8671154a0afc33d869f11621ea443180a7160a10d2053cb0901121e3c053898f07822c0c31783e307c200bc01d811912692c263c78795161e0f0458184e90f262c443c88b130ce22a9433d8785057e1a7c45787a7104221e467686b515a60dfc1ee83d7051627de10783048ce31e3c43c879316220f043c88b1307ba0f5c4fb86b515a60c143ca8793044608643384b0587ce14ea540c7af103927de3c787931622029c4c7834310f21e5458783c1160615d4274879116261e14317862519da1c4433c88cf160a1eac4328a81086a27dc1f384a895031e3c053898f07822c0c017803b237a24d2053c78f0f2a2c3c3c88b1310f22c246768679160a2a04247862b0c4a0f8c1ee853b02f644dc08e800b014e2f02584c8790f1e1e4c588879116260f741eb86b505fe2b4a540c879091e1e3c3ca8b0f0f262c443c88b130c5618941f183dd07ae2a9433d8ced0d6a2b4c29d830502fe18fc0088a4b84c208a243cc7950f260f0443c49f781121e3c3ca8b0f0f262c441e08b030aea13a43c283430e22232c3d48a4b04061f2c4fb80af126a0b140854a4b81121e3c3ca8b0f0f262c441e08b030aea1e4458987852386292c33c893501662c12247c78f0f262c441e0879116262c24359848f22be001c00a8b071781123e3c8878f16261e4c5888b090d661e5458783c1160618bc31283dd07ae123c58284a901122c1c676867b154a02cc05d893513ee472c1a0833d16162a02583c7950f2621e631e8666891f19e41f48cb08783474c1f3878f0f2a2c3c8e28b0509ca1e4458986790b821e4c588878507ba0f5c5838089091e21dc43c87a70f5622bc472869f07820afc1618759154a2a0435886b516172b4c10c8304960f1e3c8e28b05160e00bc31783e307c204645858934a3a72c1c017862b0c5e114c3c78795161e1e4458991c5160a19e41f183dd02fe263c0b38c13023a156c0af51c58f2a1e4c3158625238a474c1f986690c7a14ea8e9c78f0f2a2c3c8e28a81160e00bc3c88b130c560f8c1ee91d30cf62a948de89350072476a8ebc0b90015474e3c8878f16261e4c5888b090d6633b431e91d6a3a3046c00551c5a38a4744676865d23a6475e3c9879123ab1aa436b51d3a38a19748e88ced160e00bc3c7862f0c5618941f183dd07e645ec24f817f131e1aa40b3863b1826118c8cb51d18f1e1e4c5888791162618ac31286b10d662c241f9853aa39f01ec00551c5960e00bc3c78795161e1e44589862f0c56189433d91dd154a)) (q (ReplayFast.packedGroup 6 0xefc08e811f037e2fe2234c46901d2068400781af07c20f741eb83cf173a2ec45dd8481176e0474246c08700150efe0d787950f1e18bc1f183e101220efa234c0e9089a0a1a1dfc94b022a0e8e03f800a873f191c204433d8c8e101a19cc3e307ba18ac08e817a856f01f48e8428781d2098458740e98f2a1e3c0d48b4d01d21e3c3ca83e307ba18ac0bf89a902422bec31783e1035e04644a58b2f161e06ac10c808f156906a63ca878f0c560f8c1ee8123035106ae3c787950c5e0f841f181af0232252c31583dd16de00ec0d4c17f135103a6640878f0f2a18bc1f083e3035e04644a580e70f4e21dc3f9879116c20e042e282010c4a187407483e707e6068404884e7038a2ea42468181221e11545e385b1238503a6640878f0f2a18bc1f083e3035e04644a5862b0c4a114c074809109520782074c62b0c4a0f8c1ee8b9d02fe14ec08e855b1636057a073c7910f1e1e545b08381040206bc3c98b5f0f0a18bc315862507c60f843ef88c9067a2bec07389a90af20d0c0b9802f024604645a6894b007200ec5448b2f01d2083c10c8ab5011e476415e83e707e60684273882681d31e141ee83d701d1039e31583e307ba05ec0d7878f0f261e5431783e307c2039c4a5811900aa015c33740e78f1e1e4c3ca8b5f056e2d4c19e8afb0672039c1a081ab1511039e3c78795067a2bec15b8b53108a08043c8878f0f2a2d841c0878511921e4c5af856b06720f14449862b07c60f741eb817f0356039c00780e9860a1ac438840e787c60f74315817f01ee1e3c3c9879516be15ac3c283d700c2039c005828705fe1ac438640e78f1e1e4c3ca8b5f0ad61e445b085c5040206bc3c2862f0c3a039c53a85eb0746185456284e709c207845a4846901d2119421e84ce81cf1e543c7861d07c6054c0538399073e2ca456280e7035106ae1f183dd0c5605fc017878f0f261e545af856b11261f243c88b610b8a08043c2805b009e2cbc2758615231a04242f58b59019229d40a681ab23150ce63ca878f07ba0f5c16082bd15122ad410c82fa856f1e3c3ca88450f222d841c082010f262d7c3c2815502a2055c53a80a706720e841e2878f0f2a1e4c31583e307ba05fc1df82b71296015433742b78f2a1e3c16082bd056e2a2455a8ac5009e099c00543bf8f2a1e3c02b805b12960b04544433d908a1ffc3c8878f0f2a2d841c08201035e1e4c5af87850c5e0f8c1f0833d024226a48bc86090ad615d45a98b2f179e05540ab8a75014e0e841e281e7019204544a591890f2a1e3c31583dd077e0b0407d8a8903ce016c53a815502f946263c787950f262d7c8bc8575165e15ac5a98609024226a419e88450ffe1e445b08381040206bc3c28b9d02aa055c53a80a707420f140f382c101fe2a2402d8b6ea2f31e3c3ca879316be0cf43c88b610d6a23248b7c7850e210a1e3c787930f2a2d7c0a8814f16a61bbc05341af8f1e1e540d78afb050e46244d48121143e304e6098cb780ee21e2609c62507c60f5c0e741af835e0f741eb8c8105f5303e3c9878f22dd301e3c987910a6a4752600c11b22f129961e28173108e1f8646687e0850f1e3c3ca918913520f741eb8013002a0a1c31e8a64850f1e3c3ca862b0c4a0f741eb8286979732dc6664b69908e0f12150c3e300ea2da20cec62507c60f5c0ce81ce835f06bc150894980f20a2e08e800a835f0a843c78795231226a41ee83d7035e01e4005894905160bfc3d8c7950f261e443c783dd079e191435483270dae029c09e850716a50a2e3ca87930f221e3c57d87b10c8a0a2a3d8c7910f1e1e545b0879316be1ad43d849498f1e1e543c88b610f262d7c4a48afb0d6a1ec45c3c94916eb1e4c3c886a9170d1ea61ee83d706090a863c78795231226a43c9862b0c4a0f841ee83d70026003400a82630cd218f4143c53b060a2d340928afa835f0f841e78287035e0aca14fc63f0ccd06be8e29189035e0034086844500bd06be8e2807918021e543c98b7500260a4c005829f04f61904333843b180e469426381af22910a7e3ca87930c6a19dc8938c06850f30043c787930f2a2d7c8c489a90686080c044879116c21e145628c1705460a8414f8bcb0f522dd41078293156a0dfc1434c07981e304c3178625180e127c24081a0a38b30043298c0a8f5303243c787930f2a2d7c8c489a9068615e41018089005e04340b9894b0fc20adc3d487cb02052dd65ba8c010f2a1e3c1f083dd04c62ff41228a88a387164c5ac51a78c82199a8c4cbcf023a462241dc8d306361ebc41d5189a2fa458241bc8ed106d45f631583e307ba00340bf4bcf87c60f74315817a88d31e543c7862f0c4a0f8c1f083d7094211a4040808508ca2d6408a81d123162d244a58a1f14ea034c0c38bce996f2e3c2148cb6a28302040054c9f8d6a471a632c33d0e211ec66528c8d07ba0f3c60d83270f611f3662e88908f571eac3e64c5d91da1ff20d5c1ab00152f063ca87910f1e29dc33c8a74970f18f436c4b6980ee462a581cb0300152c6e3c9878f07ba0f3c19383290d4a15843804ab18f2a1e443c78ab116362d825a1cc9f19de0f741e78c64967f19141154b39997612046724b2d8f261e443c78b630dde2d5258dc67d156d2ac63ca878f15612c3e3ca87930cdd2ac633c867f156926863ca87930c5e18ac22986668343268431e81a1154b) (q (ReplayFast.packedGroup 6 0x77c0ff87910f1e1e4c5b1857501ce13a402887850c56189430e8343026e2d542b186e30e1e232c46788cd116a22544328615086a149c1f386938a762d3a19cc4d505661e443c78b4b01ce2b1c34987910f1e2d2c56380d517d10a8645b81a991361f3a04fc2c509da041a028c63d0d621e443c7879316c61e543c283e30c4a0f5c0d48051160e027c0e98a21067226b41a185790e22232c46687cb054246f433442a1840200bc07387910f1e0f841eb894d00ba0b14276826105410ce60d4863d131d027e0d4863d0f221e3c04f898f1359027e04481a9005e1ac43c8878f0f262d8c073878504060d0c2bc8711119623343e5809f239a253204fc79303522c1c31e879500b219a2028c1a9005e18f435887910f1e1e4c5b180e70f2a1e141f1862507ae001c00682f503a628841008051166219bc2748575009e012c4d6894d06860b1438888cb119a1f2c085808f013e2ada028c7910f1e0f5c31283e3001a074c5108201001e00bc358879316c6039c3c283e100a201344d6894d068615e416284ed0e22232c46687cb0543042c047829b156d06a631e83e30c5e18ac1ee83d702fe2c1c3a9833905ea114c0d482a100260bea150c11d0ab6002c150815c8ea72c1c3c8878f0f262d8c35883e307ba18ac0bf89ad06861e142bc871111962334458863d0f6210ec8dd875308362d2c07384df0c7a0bd43c8878f0f0a18bc31283dd07ae0bec10c8ab7057e1a7c3548ab10c762d1433b849e8ea71e3c3c883e307ba18ac0bf89ad0f261d4a3d8cb070c5618bc19c84528f5f1e4c3c787008ea709b4352870084db1e443c783dd079e09b2386c5b7228d1b8624584a9168917061a083431516016c4d6446989d215d4370426d865609b458941e18d4a074631e863a835f0ab407a41a983c207440d4878f0c5e18941f183e107ae074c2e0811b08d206840d581af022a04640f4800b0f1e06bc024848f8ab60572234c48f08d106ae0d581a0891f1e4c3c883dd07ae002c1fd801705f6123a2e0c62507ae0f8c0e985c0887b004421e84048b8307840e881a90c3a0f8c1e7811f067211a40d08ab1177632c42418cd70b5606cc38681fa88d318bc31284a88673190c603426d8f221e3c596826d16a90a1e44d87f884431a9431d41e18fe607440d481e110f2088417a426d827a307a0e8c3d7079e11a41b884690d4e1ebc35387210d6209b407381a109ca18941eb83e303a21e443c7878515620ce451089db0b821d4c15f82868f5f18bc31284a5095219dc3d3c6430c7509b63f9826d0c7517ae2f58a1d1412064c4e6446983521ec43d787a70c7211a413e827b0c5e18941f083d7079e129414d870d19020aca2f5c5eb14be061c59244698c4a0f5c1f181d101ce1e443c781a108ee209c19c8679100e11a2413c0e70f221e3c5108a1d14121c9c33c8cf28f4f1ec43d7862507ae0f8c0e8878f0c5e1e9c33b84a50342209c5588c3d067233cc66b85931439209e3d387930f2218d436c83d70f2a0f848d647a783521e9a403cb5b031a2caa3f9c3e107ae191414d47b18f221e3c35386750e811ebe0d486250c3a16c433b86a90f4f1e9c13d47a98cee46ca3d3c8ad03c11c363c987910c5e1894263847308f218d431c841f0dae1b0e1f984a8835301fc0d4426b8f5e201a0d4c08304d6021c31783e107c6045431283d703a21e3c25281a115620ce45dd81a912250ce661e81bf17750a1e47087a7115e1a7a135c08307c6462c043826b050e0ce22f5c18d030a29c219cc62f0c4a2c6c25281a10672303c5a143398c4a0f5c1f181d101ce1e443c7867908d22f04510818516550a1e133823d03c2087410c82f483c30f841eb829a835f06a44898095124d06a6048809313b5039e3ca878f0c4a0f8c1eb81af01ce074c50f40e9887a017a073c1af0f1e1e5431783e307c20f741eb83cf01ce04c4074811922ba252c4d481a9034202440b38b6e83572ac45dd41a98c5e06bc19c8625094903a619c878f0f2a06bc317862503562d342f580e903c214d425040e98bd608043c8878f0f2a2d842e2838103562d340748287038a06a44d4812115f6039c09881af0c5e0f8c1f083d7012202544a58ab5022a0a6c03f800f0432002c1bd87b08bd71e3c3ca81a9135204848d78afa850f1e3c3ca81a91352048457d83dd07ae0a1c3f987a711921e3c3ca81a913521e4c5af8579068645ba234cc39090a2e82074c0e702621e543c7862b0c3a0f8c1ee83cf030207dc53a818701d22d620d5c78f0f2a06aa1dfc0d317c90ce633b80e702621e543c7862b07c60f741eb817b135204840918afb169a0bec17f86450d8618ea0d5c1a9024626a20d4c0e702622f3a074c0e902f626a2074c78f0f2a0f3c30e80e702620f8c0fb8a75026e140c5a940e7867206bc3ca878f0c5e189425484a501ce021c074913b035206ac5a683f3165d03a60d7811d1739039e073878f0f2a06bc1eb83e101d20a6c55a86250c5e0ce425283e3011e0a144a58bfd022a046433b8087227609e413d811b055a469462740e78f1e1e5407480e70f4e23843c88b61070217143c98b5f0f0a327c3ac8afb0d621ea219cc0e9035e1e543c783e107ae068414d8ab5156202545dd42878d620bfa074c28701d21e3c3ca81af0c5e18941df84a9094a0fcc5a6812313520ce4043913a877f03a400781a108d2) (ReplayFast.packedGroup 6 0x244a49acaf90d1e2ba2493ccc90c9a31ea489ccc90c923342470c64b0c9e33ea0d7c07f035d028e03f80a291b743bc3258c849197020c15687e48f3b1e7400148b5855a090234fc7910f1e1a7a459c07f01e922c607c80da8f8b01bc3e248af8b5611e243cc7910f1e16a439f48779156236a432c3e30c3a0f3c0fc811b03f520d667d8ca3062a305a40ec835103a3322422c3e30c560f74007817f02b920d625b84b91985209e3a68ccc903b12cc66d47e381560a6a053c7e30fa21e4405387e30e4a2c3240dc67903411ff6039859308bd1fe60df80968fe7046c0f481628fcb07a407a47e38f22029c57f872316011f46394872700a11f3e554872515651f365e3848519e51f160eb802301ba000c88987c48b8317043f246c18d821b3c31d47c78722074a3d8c2d102291ebe2fb87828f0b06ec28f85ff03f51d5e1ca87648ea713bc8bb46e189ee1724319469d8f1a1a7235bc20b02aa07ea349c79106a21b2438f41d38412074a286c3810ead11a6008863f1069055e0ab8349012509b630b861b0949079e2be85fb09e218ca0e7c6150f9a079a0cec00322660652049c58102f501463708469012601d406487910f1e039c1f1862507ae0144017810d001625343498205058a13b40848a210f8e073c0d1819d034a23b40c08b2b14ee2d6c3fe839b0bca0792028c05107ba0f5c3c787910c5609b4312853b169e1e4c5b187530d6e14323a9c78f0f220f8c1ee862b02fe26b4028826d0c4a14ec5a7846907ae2e3c09181671442306c60081ce88d309b4006801308d11b863c8878f223a1a4c510469f8d561d02349c26d00a21e443c7862b0c4a0f741eb853b169e049c286c2ff15f909b6049850d00fe09b2286c0510f221e3c1f1862b0c4a0f741eb8011002a005c0e9830502fe288457e8121135909b600587910f1e0f8c315862507ba0f5c349844d02fe26b41368b4f0246288460981d284db1434283811d0f5e09b2349c63f23550a7e252840281470ab413e40938126028c0d5c7950f2610ec14f40a380a206ac5f680a30ea506ae05180930356111421d846980a21e443c783e30c5618941ee83d7060a05fc29d8afd135a04945a741ab8356039c3c8878f166213a43c98b630aea024c205843310ce226c46880a300a21e543c283dd07ae199c31f83050ea6319457e41ab8f221e3c59883e30c5e0f840178117129a03e40d543bf8d5a1eba0efc3410499028e04987910f1e1e4c3ca83e30c5e0f84051894d022e11148d340a38126028c22280a3001e03dc13080608147028c00981de86731ab488441df8f221e3c04481ab16620f8c1ee862b02fe26b404980510c4a304c5108123169e10ec29d41ab8f1e1e441f183dd0c5605fc4d680510f262d8c073803b0d261ec45c740a38f1e1e441f183dd0c5605fc4d6820f00a218941eb81d31442048c0908b4f15fa14ec32380a3011e2adc10c91ba81470f9c3c8878f0f262d8c07383dd079e2dbc349803916622a2c1f98ba50355024e3c8878f07c618bc31583e107ba024c08b894d014605fc4d681df19020ce2052c49700f602fa051c0930f1e1e4431783e107c6045c4a680a314420efc31580e70f262d8c04483dd02fe26b41f38693166218fc052879508d219a2349c57909da0b14102803b021610d43e885c1909e21a21dfc78f0f220f8c1ee862b02fe26b402886250d25029602887910f1e18bc31580150026114c3a98bcb1661028e3c8878f014a170453b80a3077e002a2e0c7910f1e0f8c30e83cf03f607e460083bf802a02dc05a8845156d02961f1862507ae047c0e740a38f1e1e4431783e107c6024c08b894d01ce187403d80a3014a133c55b8b45169619f41df446980a21e443c783dd07ae28840918121169e2bf41f983050432031a0efc0510f221e3c1f1862507ba0f5c0e983051442048457e40938f221e3c3c98b6303be17040ef87e3089a1fe43c787910fe62534102802f1036226c3e78109021611a445c884f103a22cc45a88cf0f262d8c3c280931516016c13089ad0af21d4c38844698112039c3c8878f0f0a18bc312869d0d3e11a43708cac812702243c8878f0c5e18941f083d7049a083c254829b168a024c55b481b8f1e1e443f9894d03be1f8c017879316c6206c19c822f04b62a2c1a0824a8fe7077c22687910f1e0f8c31783e1022a015c4d687f3104e2d3c4228ab7015e048c51048458f1e1e445a2805101ce19f467687b11961209e02888078c56189429d47f38f221e3c028862b0c4a02c43f947f980a21e443c780e707c618bc315862507c213b4272894d168a045402b80b1135a1fce510869382461a4a3f1c0e70f221e3c16182c5151601644a644698f221e3c317861d097211a23d8c0510f221e3c315862507ce14a434941df8f1e1e440ef89ad0f261e54337825b00aa253419cc62f0c3a0f841e7833883bf077c09887910f1e1e4c5b18b310aea039c274802f0f2a1e14101834302e61f8c3f2889b109e23444348711086a0f9c33782610ea701443c8878f0f262d8c315862507ba0f5c182853b15fa1adc5a7446989aa2d2a0efc78f0f222f3c4d68b31005e1e543c9866f04c2077c3c8878f0f262d8c1a1805101ce1e14315862507ba0f5c1828afd05e611a41f381250d25077e3c78791179e26b430e83cf07c607ec53b8b31005e014449a8bfd17a6)))) (q (q (ReplayFast.packedGroup 6 0x14061511d853a1f1288dc6af0a3a146c2a38c9ea22717f43c147af8e8e1d041da87aea21f1d2439f83890ecd442611c866ea1eb003403150ef871e1d9a676c34b0e3d335e21f841e86630c54171432d86620f241964cd38d5e10fc2208c9f189e14742a985330c6533462c8851d0a4233365a183f09993190c29a8408998721644398cb187da263e4c7845a96b319445ac4cad98ae147264fc59b0b4618ca64cc7470ece0f1c3c14c7b8a6a319628d8c57800e1022627c6af0a3d30f608780bc9873096411e4c3596860fb218ec259063a08fa609c01d0f39302e00d8e7e980f13e43514bfd89e61a8a5fcc82f05c52f7e12b823c97a706cc10481c90c652f3e35381d097970bb441782e09783197411f4bbb802201825dbc31516912ea63e0885a974b108c21084ab084a444422d4ba1886e107a3a2c43b083d1d0e3a286390e852e7627a84cc971f09141094b6f8c923c4a5b1c01122bd2d7e3248fd096b3193c324903496ab10ec2104b538c7e00548af84050af6173c3194b4f8cd6199c1aa8b4d8afe1c7a5a5c63f0c752d2617782de9687442c0014b318b221172597c10d00c12cb61838b2b848608fa594c25304492c960b3801d162705243ee879c961f1e7c41882de961b1d2c3434b07868e0caa580c2f704a22cfa57ec84b0ce210ca57dc2f105bd2be632388ac95c713ec08b424f849e08f2563c2df0d7a2b164488828893b12742044ab790660b7a55ac48107d92ace07c809a95630b941704aa5860e0902545c53d151312ac2114a75803a1e7a50fc42507d928761c9876693430bb446b498f884a12ac20f48ed803603e43cd87bd0135238e17788d785be235688d8216919b21544498686918b01dc89147a78d4e1e9a45fc7ad11e922ee3a586990d0122be3238017081122b600b822c91571a9c45648a385be1f6e3ed8148913b121422d489b85c6225e4198874911f004c6004785823e1e12445c3472249213e04288ae8a1b1e2428647758f16327a388c78b0e211c3e3c5870e8e171e2c38541c5840207123b9c7870ee508163c38774820708140814105840a0412085c2050215041e102810682e7080c0b947558f121d523acc7890eb120f6427883c8ff7213c3fd48679136222a420c89b10cd201644d88048f4721043d14833908220ca3f7c8410fdd1f6642087d88f8321043e047b990821ee23f6c88f0fd91f5e44787d68f7f223c3df4885919a2212431c8cd10c522264718888910f23b44434895915622fa3f5c8ab0fd51f5645587d49127231445147bd918a1ef21d3c8d7074d1ed646b87b49123235445d4615913a1852425c8970c2920fe44a86148f8f224c30a4797912218521e2c84b07890e9e41f83a680071e5c00147a38f46000a3ccc7990005078e0ff81e283cb07fc0f24109840a042235bc5ff0d6d02d605a87c68ea717d43a947af8f1e1eba3abc7910ead1ec610687b0814b005405240938416024a19ec0170679027e102809e929b1e348e4494b8b0645ea49ac013227d249e1a691568233083408c4117841a045a08ac20d0229073610481cc839708240e541fb840e07ea0fbc20703ed1a8e3ca86a282ff082c0bf4179841605e20bdc20b02f51d9e3c887668f071e3c3c1471f8f261c7a470c11d21e907d610381f483f3081c0fc47818f1e1e023bfc78f0efd1df63c7877c8ecb1e443b247638f221d8a3b0c7910ec11d7e3c8875e82af082c0ab48db8b9a460a426c0872291211e12583c5108e2066466881890870f1430a91691099209e2eb849e903f210c1e2481d878a213c42647e580ea0434060469f823607a48d044d780fa1f92268c4d70c3613421dfc7910f1e0f8c317861d07ba0f5c1e788e10d5a0efc2ae881f0cea1a7c39f81e10c7644841b785a90c8207dc26682fd035e209c6058c99199a30d462b8bdf03ae0bbc40e8a3c904f192c317861d103e1e3c47086ad0cea1e4439f85a9099a44841e783bf0aba0f8c34f836f03ee06bc31d86250c7e127c1eb81e107ba190417e8ca319b62fa46308ceb196a33dc177881d1295207e47086ad0f2a1e44317861d07ba0f5c46d8cc919a6207c33b81e10c763334320863f104e315c028864d18f6326417e8a1d05de135449a481f91b6334c47083bf0aba1e4c3c786ad0e061e543c8862f0c3a0f741eb84cd124e320462b8c99131e18d4334881f129a2a946628239199a0bf44d082ef0e9a2f7c40e8ae8931f236c47089271932320462b8cc319a61ab43c8862f0c4a0f741eb81e10c76333417e863f104e0bbc662849f195a12045714927924e236e47086ad077e18bc312861d07ae0f3c4c780870cee078431d863f11b6287426a88af08ea11e41b884a90a22475c13d4a1d8cee18ac31283d7079e028c1b8811f0b5614ec28e4a0989721f124edc79119fe31846758cb519ee1d3429482f315e5263e3c988e10f1e1ab438183bf0aba1e54317861d099a236c640898f0c6a19a440f894d154a08e44d0864b07ae0f7417e862f0c3a13343c88cff19462fa46308ceb19ee0bbc40e89a98e9a2ba24d0c3e30c5e18741f083cf00fe06bc07881f70232047c898498f91c2236c64086ad03c218ec31f864b0c4a18bc24f83d707ba0bf43c88cff1946336c6308ceb196a33dc17784810e9a2b8a4a6c81f1341252e2408adc9227020c0d848278c7a209c66248e191c2) (q (ReplayFast.packedGroup 6 0x189424f8ceb19022c6c3ca87930f2233dc65a8b8b190a1d34240801f156a2cf45a088530f6a011c0228651068615e427682c50e1e1a7458588ce963732041df8b1b181e47fa599c01704512c0e00e919c9583003465b4a878dca2d02539c31105bd206e42c83ee8fcb1584194478f9646061450d474199d233ca0a8c67b1531039e073865d02a1068e03c80c082a3068c0a883f999b60fe41df446d801a1f921fcc649067233920a8c3fd0c7e068c31a862f0c3a0efc20f84d300fe054413c82ad08da31dc31e8c8d0c5e068c312863f093e12040d0868907f111b69018c8482a318bc0d1861d0c82039c1df841f09a612ac21083fd0c7e18f412186370c6a1e443c783e107ba09fc0a8826308da33dc6308cb504261204408880d10e6224c22c86870b221d348fc415187ae0f8414d862b07ba04340068b0300be05440bd446d877e068c913863f0c5e068c312849f08da0ce45f843f98c5e068c312863f093e190431e83dd07ae0c141fc446d83421e54907868915810ff667583ff077d0fe63ca87930f222cf459d86b515c1039e3a080e700a21a2407383fd077e18dc3ca87930f221e3c5a383f914e61c021fcc7910f2a039c1fe8b47077e11b43ca879107f22cf431f87910f261e545ae805103462ce433786e708362d421fcc1a30c5e18941fc40e787fa0efc23686410e82068c3ca87930c5e189431f849f0cde11145f680e706722fc459d8a871666106c59a86e718d22e4c122881b19212fc60d1864916712fb631781a30c4a127c33c868903412f96039845e9037489c11e43fd8c7e18bc0d18625093e11b43a08be510360ff25f2c69500a1206e347881a87fb1a5407343f9893e0ff41fa83f922bd11b63a0846d0e820ffe19c83fe955b20bc16f47418e820efc371922a8e8318dc31f87950f2618bc0d18625093e336c6758cb50902068431e8cf70c6a1e443c78cfb21e21b946428b41167608f43a6867b19fe2ab4132874094e7106c3374813810e09ec23b83590b221caa3e8c8930d090f8e073867900a1068e1f1863510f20efc19c9205077e0f8c19c81a307ff192467741a3a4620efc26381a30c6a21e41f1833910260ffc30e83cf03f61e3c539876b01ce014433c874d0c7a068460d8c4508c2075c53887d1246e297a539d231077e131c0d1863510f20f8c19c881307fe18741e781fb0f2a1e4460f8c4903ae18f4680874d00a21a2453941a38c6a068c232481397ca2fd45f8876b00a21d3431e8bec87c748c491e8ca32472164431a83e308ca0ffc43c8ceb182e33fc620806f03ae066c3f688dd0e561d344094ca38c6a0f8c232887919fe31041b08ca28fcf01bc01187e6a47b0efc2638be8a47318d41f18785810e11da232c0850b5611da1f1d2312472068c26383be834718bc31286372462118408f851d07f212a423283ff07c618741e781fb0f0a06cc05b81a2a47348e41df523b8e46297a91cc6352462131c5f48c4110f20ffc60b84ab246e18d488e922ea46f0f5c1e78370a46318d443c83d7079e213c1b89230a46b01bc61a5233810e09ea918c63507c20f5c1df8641010e213413d8475053602e40058511084548be043827c87ff0ffc662d197077d201e03d849708e90ffe1ff855b077d11b63258cc487ff047431b851f0a3611b400583ff0c7a047431b88070a3548b602e865d00bd48ae19c8cfaa4530a4c0098228887b11ec21e8ce8a44f18bc30e82ad09a548961bf8842a443003c9104ce999d2120465f522383c609ac30a4c93992633fa910c2530451487e1798214a343090c8d0521da2160fba90dc47b07d921e63578878a43314ec28d52178846143c426521584fe084a646c64d1919484e195823ea42301bc3cf4c938c9a3204649404d809a04624a6d1bf0f8d0a864a682a1013d483e34b868d01cd48360d583bea41719346484c778c9a31da904c1ab197d2ace0348ab2a40f109433348ed80d223b2902c6491a11480e19c865119f548061778824a3ff33ec3288c84a3fb2c2c47951fb84a608f28fcc73f19fd47de2e385b0a3eb005c20251f384b208fa8f8c2cd0d4547be1db81f880b7016c1a9817ea3db160c2bd841c97b72f645ed8632a3d71abc2d6811f0a3947a61658118a3cf007c0148d3a954b0a7455251e58962116a8f1c16500c5478612a916f047e08ac1a283b10655477e437845aa3bb180426651db8f8221d28ecc755237e45d28eac48107e2117429085910a39474e183823ea3a3095411f51cd837e45e604e87bd0f350b4e3208261088a45e4114841f05a62ff28e5c11d1e45472629086bea38f190431d51c58a42145a8e1c5ad023e313a8dec023131d46ee3ce87eb032d46ce0fb80f4a35f0e2c16383e490ff006c4c744bd897a21fc34e51ad890a120470d51ab890a120470551a78b0e05ea8d2c2d30d454686172822aa31b0984115518b91321c428c4c7510b72210a59fc4f3083d0bde437845c84bf097c17b8b3e8f6313ec3d85183802643da8bdc529226545e63208261088a19aa8bbc53d084145be12a823ca2d313bc269515d8652056a8abd16304752d8e2268b62a29319ac1668bfca28f008c3d151258ab6465c21084f1224944fe42c83f0a27700743cd4c0b8042302a899c48107e144962108c4f0882327a4c7c79b186a21bc4c7485190a20b82891c2e3224320bc3ce40c7818e) (ReplayFast.packedGroup 6 0xc02662c5d703a532fe42983ee99771f640974cb5845a0d341144ca98526004c914834d04591fbe3f78874994b003c1298c9e9947173c1814c9f84520e2c11544a7810e11d2251c4a70c46128a649c291126a004c1c6822c9653003c5944225926a004c062822509f6094c08b4c918c021e02646c38701791ee63dc885a81870a540e380c2990b10a41f64c818c021e0a63bc167008d306e60d80a298db16a4627438584fa0e1413c4c6997e21342630c25b047931262be83ce988b12dc22f436986d209ea620c86f23450d1e11e834704f9308e24a84390605307e0438677245e306e11e834784f20ea41a38bec982f09f45f68278981f0ecc0ac8c018bfe07ea5fac3b30c06134426981fb09e2056421047c388be1f0c06e4bf18cee48ca5f6c2cf070a0c025f4c5930e592f4e29483ee978f09543364b9797f62dcc5c5c20d0416003c129805c970f08341038b53855a03b25a1cb4316a62f5a5bac11f03612d4e0378c29023e08240388c9b00de30a410385ab03652d1e3298c9696872ce41568c6f167719346504b39841a081c0764ad9992e194c6374a8b8bfe07d2543c57b149317ec18149ed8b5211da4edc3ad0bf206b40fb47e385a21f8a236c075021a003423680bf13570e440d349a7810219cc23b48798df633b2309c60b0c22184c392839d23b1219608e855d0d5a146a0a9c15302f521160008031013120861c98764902716341ab817e8f9b16340bd47958cba18ea3c9cbcf0ecd1b860bd817f08d214ec08e855d0d5a171c28f46838ac2108a319c641044d18be03c8279075609ea315c5c90b9e1472312c0c5017e0b4408b461d804644bc8b280dd1516052a1ffc259063e08fa022c045235d0ff60228cd287ef011489243e5808a2d4a1f0c04517a50f76022911a87af011464f43cf808a1b820f3c04503cd0efe022916c836f01140db4303808a18ca180c04507c9014618183d10601011602280510ce621e20d5cb4307dd06863d2821282fb14f420c40e78d061a0413f847b102501461df804500a2131c90b87cc80a3014402280870f9a18e41f083d7079e0acc13c827d06e2047c23288210015014602887cd008a021c31c827d01ce002c1e783d7023e0dc2073c045010e1f3431c805104fa0f3c1eb837104f2208423240518f9a1ab402883fd07ba0f3c1fb832b047e21141df8045010e1f3400581ab02fa039c3ca87930c5618941ee83d7079e485c17f853b0c3a004c4ed8667083614642d5846106e206843b58d0119520ffc624461d877e06ac3e68639008a18bc31283e107ae0f3c254846506e248cc10d829a87ef0efc02280870f9a014400582ad0c7218ac31283d7079e187413d8371108a16ac2ad8465084214641fb853a908b32045c3461d808a021c3e6800b0c72208423b84650f9a18741f083d7079e07e4287884502ba45f414d48358f1e29ba3c8caf31312048c4f64051855a0ff43e686ad00a10ffe1b083fe814f061c50340518f9a05f43c883dd07ae0f3c02886a9023e0bfc6808ca906e231243a682f106c22b62028c86502fa1e441ee83cf00a22fa408e811f014e305c41a832b18821d340eb8a4880a305f43b580510e9a029e3e6817d07ba0f5c1e786a90a2a047408f8ca518360cac1b88315014d208689b862f0c4a02e425447cd808a039c8a6474190b223021ffc74d00a21e543c88689164d0fe6233863a867320cc17042f590420fba16dc253047d05f61df8cff0c920ce468440458c5e18941df83ff077e2dd40228b4702fa01145ba83bf01ce1e543c983e107ba19a433384451926098a0bec9a716ea01149068cbf05ea05f461183bf01ce1e543c9862507ae199c2228c8107f209fc5c58c01034e0b6a1fccb75008a039c3ca87930cd232041218b1118d90bd65ba8045077e48241fc8b75008a0bd45e3806d0e82039c3ca87930f9a12ac22d886b22162ce23e6c17d008a2dd46628c2285eb1d045ba804501ce00540098cbf18da1f344d383ed10b61e9490f82151a0a0b9417a49a781ce1e543c992068f9b039c3ca879323211d065ba804507f21d0400a87cc887b129400a849e87c717c41d2918482fb2cec543813107c601141df80e70f2a1e4c3c8862b07ba2dd421e817d172e059c4d3867913552cee5ba8a8707c601143ca87930c5e1894906849f03422cec3448cfe9727304c3ee814497170f8c0228bc7050a31b259cd20707d92a1e5438045077e0ce459c8b7581ce2d76357914e96a31aac8a74b4783561d02531ca0f14c6061458b4a31823e16b40d94a2d936228c40c68a2c9683043402f4b3d8cea0dbc13d4b398dca34224cfc121133d05460a88aee966b071404f8b1b8f561fda543c3bf0c5e18941f181a107ff06ac24f43e387c633bc3248cea87c7011467986ab01ce453a022c3bf07c60ffc02243e387c601143178625077e06ac24f81a10ed60ce490543e3808a18bc31283bf0356127c0d0876b19022a1c19c8c6883430f8c0d04a87877e06ac07387950f26199c212866904860ce459c8cbb07da216c3d28215243e0b945ba8d00808b0efc91583bf035632d43c983bf19d618bc31281ab093e0fe43c8848103422a1c3178625077e06ac24f83f919d612040d087930f2a039c3348667008a10941218c61162219ec3728b3a808b0fe41df81ab01ce1e543c98667088a19a412184250c5e))) (q (ReplayFast.packedGroup 6 0x27740688bd7102b0bec17689e2843f0f6c106820704120f7c1058b7902ce00e45fd815b043e26ec4e88263047203b440a89dc843f082c1038b7902ce2fec0ad803907b608341ef8121043e29ec51c8263047203b455c881581a22f4210fc3db07aa0bea0c7cbb107b60834103820907aa0f7c1e68bad1626063c48c89bb17f2289c09092471472087c5d14237847203b20c7c0071626063c0998b9b0412083440a890b1756082c103815b060e08dc171883110b22ec45d6812307dd2056003820b040e2c4c0c781331736056c002820d019a00c45cc8b6d01da019411c832f974e19345de4237800e082c1038b13031e04cc5cd815b02ba08341048cbf121648e45fc89d10472490c5d3418f96262ec45d68007000a0f6c106820704120f541ef83cd046e0d6465f81b1121648fc5cf8bf916da063c0079245000508de5898bb1175a0834104823712162cac0918bab2332206c418423796262ec45d683db07aa0f7c1e6881717f249245d3832f247a48fc1838b6d046e003c40a9245a48a2e8a924cb1317f22ec45d683db041a0f541ef83cd041649245b68b8b00ca2e8c9239239047248f2924cb13247e2cac92592491061492e8cc8baaa48b442c40483ef024a08528ccc12105b92fe6106820b048600e40328b6c96272ec45d68007041a081c104820b11fe255c4b0832f1656205c5d5898b12ee08e4032896b16da00cc65f9199064a2e6c589853d0d5a146c2908bf890bb487442e4bf997f2215c1f74b13a48a2c4a8ccc20b0412255c1038b2b1316001c1ed83cd17860cac0ae855b0c9e2eca65fc007000a081c1048359030a06c45cf4b2b865e001c103820b060e056c5cd9199165632fa8ccc207041604fc09c8960997f001c1058207060e056c5cd9199065e2ec45d6924b04a6087c5b68167008e25fc3da8127197d492e003820b040e0c1c0ad8b9b065e2ec45d683db041a0f541ef83cd1746491c47f89612496050c4cc8503132e049c10a881124931e7c922c0cb248a2e62923c12302420bd2922c005170d4666103820b144e04d44b54817800a08341039198865f0834105881700ca2db45d38bb1175a18b41ed8627079a0064922893324921904926832f0cda1c4c923524da492492c40b820d041601945b68ba7248a24cc00383db040e0f340ae850310ca0ca2925c20b040e25840038005041206cc4cd8187173d492640b820d041601945b68ba7248a24cc003820702ce2e6c0ae83db079a29f62ae8328926708341058a7d131600e44995245800e081c1059244a48f14ec5df8529132d205e5d38007040e082c40b9245860e056c5cd83111755205e1218005041a081c105924511fe258440b9199853a03440768b98902f2ec45d683db07aa0f7c1e6919916da003c5d18817046e194c0148bb30ca22e6c21085611785205e40b881510b220241f781270429466600f8047233208da922c24317622eb400383db040e0f541ef83cd0416048c09082f51746003c5b6816717360574921c55b2483194c5d9523f805e2ec45d683db041a08241ef820b1216255c018803913a248e414e923d060e08e41318ba7043e08dc4f18817024a206a91ec20b0412255c10389bb000e056c4f98135173548e6104820713760834485800524712ec6003800507b60834103820907be082c00b8011002a2db45d8890b1376255c0b38039173627440ad8263047248e6076923d13b92ec6008801516da48e41218bb0a473004400a8b6d002e001c00283db041a081c1ea83df041648e40b381211736056c17d892b147229ec131823901da2ae491ec0d1173148e600a801724792ec600a8017176248e491ec3cd07be0f6c1ea8ba304160bec5d582ed12fd48e61ed820d07aa048401c82fb12552ec61ed83d504162ec2542c3db04120f541ef83cd04162a1400b80151746098c5b68ba7048a27445d8c96b02420bec53d4a85800e019c1ed820704120f541ef83cd04162ec46398b7f0026314c131824513a2289c4b5818302ce048c6158c05150a06cc91bc50302b943c627a90f0a4670d341a2823e806f1f5c42c879f025a00dc1f75231836217340e9522b888a107a620c027096631043cd5227858a13b434e447f88fa11fc41f5217804a006c6b6520f8b0615ec210520d8b6217d4905c55308450a6630b862309a50a5e14b829906011bfe37f8782a41301d415880ed07660902903c081098e11d2190c3210481481629483ef025a480e3ec885aa3ff08fc1d88345008947e61a4823ea3b301e48d7c29304f5467631a8269044d45b68b69191a32212dc25c9066a32341d4259906aa30b172c3b2517d876a1e02594c21f04790b6e594834505b50a3613d827d05220a341558300a2db3a9c75084b11d45099e12a8641000a08a4133916ea26f09541a5823ea24b09948b74cd38526334a88dc64116a1334e13c827b0c5e334a878c2cb01ca0452684c2930951341633b83b1075248ba640c3b9190134063a187490d4e1d9a66dc0170c8e021c33b8cb5045a08a413d838319b533fe0438677073f129c00b8647073e11dc8fa85830bea171c278830299f719dc253884d19ef107c2118c498be63122679c48307d933be2ff91ee99a7004c14992291952334c1164ceb8e9a1afa4a6c94d0ea933a614e827899cb003c1694cd38706334a66dc67717e209e41d58cd38592) (q (ReplayFast.packedGroup 6 0x21641f6842500bd1b2e3a6852905e61afa292c93d0a4a0cbc12385a90d9601bc33b861f079a2f9c3c0864917de1ab42ac863b0842196438046cb848e16ac2d4893d0a4a19dc36584610846156449fcc470c9230fa365c20d04120294316861f0c4e0f3403380bf000e30fc3c08649188e1ab42ac863b0a361c04365853a927b0cbc123820d04120294316861f0c62189c5ed806f0b5630aa292c32f127a18b4123820d04120294318845300ce24d404485a90a4a01bc5e88be316e22fcc2148033017e02f423d827f07da2c4442a824311261a1434386990e9a19ac31e8bea8a4b16ac2d4862d041a0824052863108a602246128c3b1896149401980bf017a11ec13f83ed1622215412188930d0a1a1c34c874d0cd618f4621493d848e2f74037893b8b5630c2197c24700ce083433b820716720ab4197820d04120294044862d0c62019c05f9207001a114c019893b1956192c659493b924610a4495ccc70c9a31e2491c9f316f524661228b10885b08341038209000e10b23b7c653184d1db62d58b9e8a4b16ac284cc3108522dda216c0bf065f11840774247865e0834103820900ce16442848be119b201a40378bb5186e24d4518811f18b2339c0d8835919362d9c0fe892308f624640068015170632bc17682e111fe20c4414882d10b2202446c83f107da0854396872b0ade14942168249048e1dbc3b69224923308341048067123202f2491c20d0412031c48cc27f12170bb447fc8d505c11426197862d0c3e0f6c106820704120f54318862707be0f34033806d00e601c45e68b9917ce28c408f89350f0206c45e88bd717c61a8c28480c7017e099400a82fb17b60bb42408ae515761a44570450980da01c45cc8073179a18c431388c5093d123e3258bdc865f1424106820700ce03b45c3848f00da01cc19783db041a081c10483df041624d406380bf04fe0994003800d002a06c45bb82631856309c6128c3b048a1204491896d00762c4240bc429006514261068067040e03bc255847b0b222e1c24780730a121164438882f102e309c3268c3e902f08341048935040e019c08f81b106b2205c3268c4d102a31ba40bcc5f1942205617682e08dab2dcc1228bfa8a1301b4197448f98fa193466c423785da259a10fc2070416047424742118e261b620d5d241174d063e63e8b83171e3162083cc310c9e311a019c62d041a081c10486270416001c5d8818f002600cc48588ff1232048c090893b125614ec36686d30daa1ac44a08943068615e41c085c5020e140c49f8187038a462c3fa4107841a081c48c820b11fe0824485815d127a04dc5fd8c05248e090c33641038be20e940f2404787021d52019c18f001a2ec4002862d0c3e083410386310c4e082c08189610066032c0238a8516a62f6a023c20b040e040c4b0820912ae2ec40c780330306032c0098007000a0f6c1ea8047184a2f440d98a2713ba2fec10382090366082c4b083db079a140c4cc814313162e1c19340478206063c0068013008e041c1f7885b0fb204b41768b7c820f082c10481ab12ad011e10582070206258410489571762063c01981830196000400983db07aa25fc1f7885310b61ed43ec8047025a0b041bc821112e202e44ca85c309ce071458d810683570f6c1ea897e8067082c10389610412255c0068013000e0014106821f035606c44c8818516ee30942848033003e0074066896b184e2fdc5e6823702b506ae00280070026003410f820b040e25841048957035606cc4cd818716ee30942848005041a081c00f80cd184e2d4c5e64509902a000c093921c8357087c105820712c208244ab862d0c4e289c40b8127132e14ec2818509133225dc4b581ab028200cc5b949778416081c4b083db041a0f7c12182630c7a18ec51c823901da25dc0688b71179200748cd4a3987b60f7c1389162902f0f6c1ea820b102d20560018809041a082461a821708f609fc063421f96fe314c10f881506b2289c6028a75003a20c400187b3008e090c1228c73047e0c1c64a82ed05b9289e105820912ae0f6c10383d502ba140c4eec99712ff049c40bc2fb12fd2056105820712c208244ab81b113220614615421f8416081c4b0820912ae06cc4cd81871855040e0c7800d00262ec40038005043e040c5bf803102ce301440a881705da325240bc20b040e056c1838b0f19292056003820b040e040c5d8818f001a2dfc0b38c0502b600e40028013043e18b430f83db041a0f543188627150a325417d82ed147229ec065823901da2f6a081c005000e063c009800d043e081c1058817007220540908b1316e6057408189dd15722dec3298651170215845c84103840e063c00983db07aa040c0668a26820700e4160833f02061f2c40c823304952c4e0c78005000e004c006821f102a048440b803907b6081c1ea8b1316f62ae44ee8133144d2ae6106820715722d4c5b84ab987b6081c1ea8ab896270014003818f0026003440b803913e52ae60658a2785f628e24f9c64d1711278e31e87130cd920560028007031e004c00688170072087c1ed820907aa20545be49dd841a08243d18003186a216c404847b07de031c09289d184fe085a40bc21f07b6081c10483d507be082c92389bb13a2098c40b823902b627cc09a82fb0412278c1768c02902f082410389bb043e0f6c10683d501da) (ReplayFast.packedGroup 6 0x28041038a5707aa189c1bc838115ae1dc43c746118416264c1048a01041a24e40fe83c50c12199458a4609835227d21dec6b10d8e1e3c2e2875486eb083449c82c1058a2a0c3308b1e83bf1f3c106820703fa082441b8749030a0dd448e81df0c12184430585730ada15dc2bc8a6714d2298453683bd0d2617ac35a86d3103a0b041628a290cc629aa369c207067e199451446b58c5a0f6c10388f711d21dcc371871f0d621b1c36946938c3e0f3437b8782877b081c1048399073a291c37c85ea83bf081c3a48185041a24741ba883707b607f410483d5077a28a401c82c1067e1a4c2f58a0514d61e3427686b50732291c37c8a6d037e042c09087cb1486226440c871103be1ac44fb46b5867e0b0401c83c503522762349c837067e08341038185123a0b0401c837503fa18c41ef8787073a0f140df81a9021613b43a743bd840e1d240c2820d123a20dc3e781fd04120f5431389d30d6a0ef419b83430676291c5368a430cc229ac27686f90bd61a4c37186fb14d217a43b988f50f5a22e43b8c6c90ecd1a4e1038209030a1be42f5820d123a13b41ba862d03fa1a4c67688b914de1d0c3588d070eaa23944738b0b0f5a1dc491346f98c3e0f3437c87828d6b081c10486b5073a28662f58a191417187c1e68a0a94330f543138765142f24443b34a0b8f061e04493c6ab12c91ad63a48185041a081c48e863107be1ad4162874e8d6b1d240c289d3041a081c48e8375106e07f41e281a913ea298435a866514d91b4e3aa8a6e8d6b1d240c28207124e290c41b820d123a07f44e98375078a06a44fa8a610cc629ac40e88e907aa189c35a87670da6048c53349278e92048441b46b58e920dd40c287cf040e082445c8a6f0a1a1d5435a867b0d62290c4938a2c93eb00ec27589d9837e042a4e9c2070f1a1e2c535866114d91d3e3518a6a8e9308243a78a1b0c4e0f543b287670d4e244433a87489223187c1e6873103c21e0a3a7c207041227141cd820d122220dc318837713a628641a185790e9e27643a587430af20d0c3c4861f03fa0f3440e88d30e1e1b8c3c1474f8412081c3e7861f079a33c44fa877f0bd6081c10489c50be21e24106891103fa281450b82c509da207442188d30e9e1c42502c63107be1a8a4fac7890412083448881fd0c621b8c38788d3103a276615e82c513b2469450b49d38e9620dc4fa87430f9e33c4104820d1222081c5028a170cf219ec53189d914b62e5401d8039141619944e94a5b841a18c4313820b14b61994226913900b9296e10683d507be082c032805f04c22c12502c209041a244410586610cbe274c0328039172927d630f83cd0f061d2c1038209138a20dc3e7820b0de61be437b89f502c204d461089658cea1d1a3e7c61f079a1c843c087ce92bf08341038917058a29624adc2070412296c0c38a04814f081c10480a692ab081c104820b12aa061c4af409f837e027a45cc1850b8a29ba41bc2070412082c4b2818512b520d63c583430af245fa3e7c62707aa1c843b2820d040e082431885eb106a43d449c883711720af416287cf234a2c7a45cc2091402189c1ea87210eca2c8c2e28381040e295c2f883a50416264c10689390f0e07f48b1881d11ee451445c8b1f0dca2c8432f8b1509d615dc42148b983fa207445c820d244e24e28b1c20714ae17c41058993041a24e43c381fd067e0d0c5418b210cc22c7c27686650d3a2c5445b85770f5920de10382090bd6189c1ea87210eca20d487a863107be1a8c3448b1e863720dc18d4835840e08243948725106943d610382090e46029e0538a5c99cf187c318807f010e134a65fc20d04120f541ef829b00f2005405f4c83986e2e7c2428c3a97f30474003825b047e018c33683490f992fce00486730b5227b428b85cf17b7483c1814bb1824e0fc25c8c2c705352d9e2e689aa96870d3c2c3817e82b305642ff81f6967315a42f386149657045487a8116894f19dc253453980de1e8a29bc5370a720c0a58dc02d0f45289e0388a268f8712dc15187c296271084278842295cb05e4570c5810b0e145a55dc38b05f5217642e8418957311dc2778478950f00442014a858d6e16040aa83c902f529ee2e484a494731e743ea882f025e06341704a27803612dc89a49f390ea117a4eec007000a467a422c8450255266e00783a29333047c42785ab055f18e428f42a7855e0a9c180449d802a12724cbc6390c6a1b5c1a886de932b125c239499185da262e10b897f85c209fc4bbc35904f525c6339910e92db13bc357862b0d5e313c543851c92d714b48af49618ab2108a4abc7d5101d250e21d863f0cd524f600380be92770a1410947e5841a081c329864b16a6320a3b7c067168514961ed8207079a082c0ad87e502b90cbe197806900de2e7a197cb9900d62f32123c64d198d06ae0338247065e242c0d5432f848e0cbc03580690a490cbe1978247173201bc3b641ab865e083410380670ede01bc03581ab17311dbe1978247041a081c033876d127601a42928b530b561dba0d5cb530355242e1068207098e03ba292c5ab17990cbe12385a900ce08241068525001a02f413f832f126a2d0c49e806f17a22fcc1b0890a927b091c2d5806704120834292800d017a09fc49a820b184a24f410989418486017249ec93d041a08240338525001a02fc23d820b1022))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c1e6884d010e19dc5f8847704fe11ec3518c3f03821d9c62181df049a1b8c3558c4b19221d3434388a5112a0c143448b270e522d5a182c74d03fa08241058a2116c22d6c4d685bb0d36179441a81230d7109361038209036a011c49f41df840e08240da804718761d1c625874d0d0e22a43d2863b0c82464c61241c1987e19dc0e886a501731924623409f8c4e0f5404f8767017224440e041dd986e30ec106820908f6320c24080c7126a32fc615409f8172070430f83cd013d076e1a18579230102e605c81c1808e081c10481b50c3e0f3462581c10f02076c393872514e1076e91d8a568383081c10481b5008e312c31383d50eca187c1e68a6f14ba1ca43c08a7681730f5431381c0814f1a8c4e3409f924e1e0a023c0a70412027c0238193041a081c0c68905140a271c27682c50f1a082c4a787cf0c5a0f6c1ea86310c4e02e43b389cb0b720ddc0ed85eb0e860e746788cfd0cf21a3c4de89bf03ba15cc2b685770af227044e189bb13920fcc38f86590dea454c24f41dd840e082c104894f0c5a07f43cb884311d60cdc1a18773136e27243718cec83b7189c1ea87671415070e10482070416253c2b6857913861a4c4e440b9814e082404f804703260834103818d120a28144e384ed058a1e34105894f0f9e07f435880b9139616e41bb875511ce1eb42b9856d0af227044e189c90d9a1a4c4da85eb0676184a05cc62707aa1d940538209013e011c0c98207031a28144e380b9038319d468040b98412081c31383d50eca1a9c106890509da082c4a7861f03fa0f343c187310dc618ec36086c5138227242da8834814f027c02381930412081c0c6820b129e187c1ea8627079a177c2f185e1138617ac4df87830f021bf405386730c761d1c3b386cf0da2270409289b4808f0834103863107be070448b804709da1a8c52c40478c620f7c351809f12aa011c4ad857903fa081c10481c1137216ec0e180b90bd6178c3d688b7041a245c52c8689244d02e604f8955008e256c1038209038226e42dd861f03fa0f3405c878303b31b8c41a40b9813e081c0e089550bbe178452a8a51040e08244dc861f07aa189c1e687830f021bf405386730e8e18ec3b386d103b5029e30f86310ab21332023c1c3040e070404f8209014e02e402385df0bc6295434985ea8387081c0e087cf04120f5431387870f122dac2f58a1714b902e610381c10412027c4aa87cf0ae615b42bb8a5314aa293434985eb0386197c4af820714b21a4c053820d122e187c1ea86310c4e0f7c1058665144a00e419f810b0f9606a440c88b7049a1a74107868f14a2106c67384cd0cee2fc4680847705362e5405c805c8387081c1068917041226e43188627011202443618a4e814f081c106891709da13ac52c865f1499011e04f8207041207044dc85bb041a245c4aa81fd0f5a18544738223008e2964330865f144a293416089f4808f027c1038209038226e42dd820d122e25543e783d50c4e1a6416280470d621d9c053850d0cf219ec5278a2d0386294c0ec81db824228da0ecc207041a245c1ed83d503b202240858039060a086451241d987aa18c431383df053612a4320821907e619aa0e1c2070412048c4dc4047840e08244dc83d50c4e011c52e87670d8e048c52941c1813e255410483d50c4e061c0e087670386256c36386c913fa04944f041c38412027c0c38a050bca081c0e185eb0f0e189c1ea81c10ece1ac43b28d010ce625541a185790c6a1c2410682091212280c27681fd0c62189c333871111a21eb42db85b513f644144fe41c1841a082404f81871212281450184ed058a081c0e185eb0f0e07042f289550f9e07f405387430b7233c433d867913ae27ec0ec895b068615e442187ad0ea2234438841d9841a08244848a5b172a00ec01c89f90cca273a0e1c209013e061c31883df03861a8c50141c38382027c0c3861f04120f343c187810dc607644ad81db0b72281c39881c283b7027c4aa820d0412061c48484ed0bca07f441a41d98c3e0f343c1820d0412061c48484ed058a1e342f28955040e07f41ea862704161be434989f102c227fc09a8337182215b438987671832462405341c384120f5431385b90b6a281c4fe86c10ecd07061048207074a286204fc1df0c620f7c04f86a3163d027e10581df13260dd4590857906860ef41048a01041a24e41038a5703fa0f5431381d90f1e1d943b381c30382027a0e1c20714ae08241d289110bd5027e04f84ed058a070c421409f858a027a0ecc2c506860e040ec809f83ba076c1e281a9013d07661c085c509da0b142bc8343108618540ec8223013d0dd61de81df0416264c1048a01041a24e41038a570f9e18b41ed81fd07aa189c1bc8375067e0cdc19d8a8315fe2b5c33086f9163e17ac27685f10c121d9c38f86650f1e1b8c58a85c50aee0f8a304c20b13260824500820714ae07f435886cd0d922c743c785bf0ae625321dec1df040e295c3e7820907aa189c3c3878916d617ac3c787310f250dd60ef86b506f20dd41058993041228041068939040e295c3e781fd07aa189c1ef83c522ea2da40d48609237e206458a8611150600e40918b1d077a1d9c3c7865f0b8a14341268b1f041e13b433d810b1552022414d461183be1ad41bc83750c211ad61038a5704120e941d085eb0df22bfa1bcc20903be) (ReplayFast.packedGroup 6 0x3a6a482c5c70b9e11da474c1b70c491166240845891cf01cc472845b003a12ac9158d1c91cb01cc3d148cf8a522faa45cc5291d8522962948edc90f309fc67448418b521acc4b68478906f171c1814835888a1082410c27f12ee0b723e7c2ef14e51f362408bd12266215443787cb1cca01cc544845a8f9718dc08f851b0a3e171c2c885a508b212ac20e91ed087e0c0a3c9c359060e0b723c7cea309023a923c2ce590902396a3abc6351d8e1d5c75f4775a24244623b8c359053a09f23acc3070e091d5e3a686bf118222f44618859112623643d283f101ce19f410b475585c61cb418387690e0d1d4612282f4866f0a5419b474f89320c0a3a4c07b0b521acc24c89708e8711d439eccf708f11ce609791930e6b06f413f80c4844b0a4c11243bd84060ef20edc20303b51c360388c408dc3161c37043e180ee0f8237fc20310691bf626e8b388df710dc6114347868e09020ecc6a903b110b6004842c818701dc06146f9855608f2369cc1f0481093e152824e8da300345a046cf8c8631ea366c4db0e1917c62bc85f08d93009c90b46c5889225aa35cc11d21e51ad603d899482a70d240a946b38ce627b234dc07f170d1a6603f8b528d2719045e3450d8b8a1432346c6770f0905661d981588cf70204485457f8afe21e233cc0831679184e1ab87cc8c23175441046098cee48ba02dc58b00b516e632391f4816b174c05a45b58bb21d5a284c35302f50e9e2e8876486d3191417c8226866f19d41b441fd85da08520ecc5350a36001c20341c3864a09020d4c5750e1d04ee1a782fe81ab17dc3c040a7808e187c1038209079a27140d48509040e08240e185b513961e242dc820d120a26fc27081fd0bc218548d88337139218c41ef81d9014e081c1058209129e070c2da89cb0f12083448289bf09c207f430a91b1066e27241a1817304461eb447382c502760e9c4db810b021204e403480d50f3a26cc3ea826513620dfc33d87590eea1acc09741d9840e082c104894f0b6a272c2dc820d120a13840fe85e1007200ec4d789bb03b2187c1e6877f0e7a1e521d3c61f079a1bfa09dc207041608244a781c30b6a272c3c4820d120a26fc27081fd0c2a46c419b89c90686088c3b4835913861824183861102e6042c084813b00d203543cc83a71366210c132837f13611846104820d040e24144df84e10416253c30f81fd079a00e401d89af13761e5441a873d0dc61dfa304c209040e270c105894f139226dc0b0813d0dde1c1460e43378386081c1058209129e083448286f90d2626dc4e18337027a05cc01c803b135e19944dd45b587aa189c39a87648353011c30f83cd0f021ce439e863b040e08244e280470c3e0f343c08735139616e439e8739140a271c30f83cd0f061b8c104820d040e241427682c50386082c4a785b5137600ec0d485f113921be4349865b136e05844e18065027a2dca2f8c3430e1d06a6104820d040e2414105894f007613b416288cf11a22c2c0d4869c8b6b081c1058209129e0834482861f03fa18c43ca8659135e272419f8039106a1c3c2ef88cf13861eac20d810901921352284c7390f010f8e2b08420835308241068207120a13ac105894f0aee187c31881a91082042421980c9081612e426a89be877b15e41a18a64874b1abc31d4375a23e1f4c001433b830a27aa182c2070416001c0ae424d80f611da0e0c6ad0c7502e60119134813f1ab42ac851e81370834105844d00bd00ce615862d0c6214242298032808f026c1828207041206d402381c103ba08341ea862704fe031c5cf80b9011e283c4fd809f0e421c9c3b28a108173081c10481b5008e0c1410681c103ba24dc4a2809f041a0f5431387210e4e1d944a3409f840e08240da8047060a083461d827f018e2e7c1428c2501720f54313833a813702e41038209036a011c61d81c1186e077404f820d049a309449a8b9f00da0dd462589650e961a1c45387bf10e6116c04d84ab041a081c0698bcd00fe03ba1bac207041206d402383050382077430f83d50c4e0f34390876506ea1e041de8b370e522d121bac7210c3e0f3458c878107790cee625867512ca22ac3b3424d8172081c10481b5008e30ec0e081dd07aa189c126820f060a02e41038209036a011c0e081dd067625946258375185632fc5558aaf0e4e2a9a1bac047040e08240da80b90676259462583051876070461b81dd06ea0e9434383bd96121c8c3928b16874b02e419d89650c3e0f343c043798c7a1c4c33343778c7a1c4c3344375914e22a442c87a52266085c29082e50c7a1b7a19dc305040e08240da8047187607040ee820d07aa189c105874b0eca1a1c45388a910b21e9419d8c2b07da084c10b8425048601945bb803d1762243219dc6750f4d0c1605c8207041206d402381c10c62189c24f83050c860cec8a78c4a8677189c0e08631093e0c143218209094a00541068079017a09fc10381b5008e30ec49a8c25017230dc0ee861f079a1c8461482ed042e2044406887311261a1431d8269187e1e04345868d0d12116455f87270d0d0c1610486310c4e0704252849f002a083403c80bd04fe081c0da8047187624d461280b903ba0f54126c76718862594625874d0d0e22a43d2919283bf09fc13d40b9840e08240da8047187e1ab405c41c1813e081c10481b5008e30ec1ea86310c4e)) (q (ReplayFast.packedGroup 6 0x93423a8599097e0c0a3a7c4930e9d27e6262920a8cbb26ec32e85210c6e14742d485990a3617cc46789f100f618d42a48303092611d427884f30cfa234c2bf910893ef096c11f49f584fe0a5446b8301060e47ca4d5c07b092611d427a80bf135603024e2c5291d5119764bb88cf0a4218dc31a89f113a6145c2d485a10b32271418187190e0a1c0419187808b1f197412d81770b1d2716003807b0c6a124c23a89c511a613d418380c104fe235a4e9c07b0a22152423b849913a527c6452864f117127662948d2a937714a474349b5875226ea19dc63713b1061e0c3833b136a0634521433b83260cea0c3c9e115ae061c51b49ed888610824f5c387034d0b3656a851715da064c16649d98a8e483c28d49d7823a156c16849d380f6273e23c8ab9149126ee1d582409373090c41249858c2e186429d49378c4618a429d4917959e28d409b897a8f1f39bc73984b11cd904f609e8a41026a26123c2c2f31d85195e1a4817a827b050c09e895c866f260c09b8a3e85a3146c48b851e859b2a2c51f42a188360b3449b40e78ea2039c1f3863705a21f3419b885b0f4a20cc39a8785124e090c11e823f12ee085c13f82a10cae2c4c24f85cf0b92145a32bc73519da0ec42ad832b07b224dc20f922b087e1e3c08b862b0bae002400380bc854309fc4bb823d0e6a1f3431b82a1084620d45898657018e26ce16581168caf06dc28b85d30a750a8613f8735047e33b411e83b10ab60cac1ec8937083e48ac32b843f0f1e045c06385d30bb22bcc56f8aef125e19fc150497785e60bb4754493788362ff43374927842a07f41798ea8922f171c29d478587ce18dc31a87850926126429d878f0846118428b478f8ab6154c1818bef17d62f245db8bd68f0b01ec23a84c5122d1cd62a3844108410cde1f387cd0c6a0fc41f7847b084a108420f855b0aa6151c48b878f0f0a249c18a83371da644cc7664337884a0bcc4e489b913761cd435f812d000a0cdc0b2803f123a349a493ced522663b3a39ac2f3139226e44dd87350d7e04b40058337007e00346934917849a12fc2cc830311932fbc3248be68f9b18dc2ac842108462c4c32c84410e0a1c0419186011922134c03d86b3093216a429d851685a33a0c16887799d12192474242d197a23a1c1f38559124e108448b84410a761f342e789371d01039e3a8877901ce0b444bb8ecc85a3039c1688750891f1f64096433785be235c418867f227d0b463bc82f305a226cc19b89471d7a193c76743379d42193c75542d18c6e0ffc4e282d10e42123c464823f04ae196c381877b060201e419b48c98dc60bcc18389b90d7e1af44dd82df11ae04b409788310be2216446483f1237e19fc28649c9842a2ab440749c7866e0c041528bde891f123c5f347358012001c4dd812f0e6a235a168c2f311a60c1c168847b07e22adc42d49c59d42270e3258ea691a718dc11f82410cb61c14381855507721e02168c3ff05e60f9c183832313721af41688079064a0c8c1ff82f30c6e18d4005800d02ee234c28e851f0af61554607853b0c46189c2e983e112890b36166866e928b25141e982a51425251608b8301052a031a469c7090dc618dc4a281810b4a07ec3c087010a06260c51f8af50be2040c13588d2928b07cc4a242d185e6002400389bb025e06f405f80c5041a0b4414a8300937323044618859106626e24a2c9450b66185c31086230b8e05ec2678adf0a36260c51f8ae70afe136c2f786ff15e127062e5875e937f06f406249bb8faa1f5c42b883113730fc416f878e928b16c430c85f3243122f6152830081cf039c4a2475789ea1352073c0e70ef119f631a860904f208f412082591a0a2fb2073c2f30c6a1d243ab864b1da23b6c3a686cb118222f44618859112623643d283f101ce19f48c949b78c96193c76c49b39d7e193c76a49af97de193c5ee441790aa105c8ef47698ed21c0a4d6c27f06b22fc24cac85b13271e94419894c92ef3aa41768ed3128f44cc240885b128e20924b6c2ef129925ae11f865b0e09251e419894692bf2b1435f495b90222556418894d842a251e12191d305bd2516761893f8c963b5a49cc835088a48ac12d84bf047a08fc8f8857f0cdd249e1f183251781247612d8062922f393c21088350882346c0bc816713060bc473d47799cfe192c74247518ea214a43bc8e989217194476c48e7805223923e5c91d1d2d1de63268ed68ea31d443bc8927122e19347498e9917aa3a5424091330c92215442d8e9b10de242c2ac8e510f96239c7334751922e1de44938e971d963b5c5f38ed1090244cc328875110aa216c76c8e5d10de156401488e50f9639ca48bc9170c9a24763258e90922f247474b4779924e1de448b864d1dae2f9c3288ed90ab224dc41a847b1a5209149008ea68e9301ec31b86350e9216a423c8ab90c0213523bcce991d2e192c7488e9717aa18dc3248e9b0ab23a5449b847b09260fc442b88951d1a0bbc35e86bf0e121d343808e9d0ef22fcc63649378ab201ec31b8635049a11d435985990b4212fc18187190e0245f43824927921a39e248ec6531d81153e220854f08411d4617986511db215841f18835084a1d4469449178ca624463268ec0921b1934742490b9d2e192c74886370ac21a0c1f18e8d084a13c417783ef09a6215c30088950e021c2435e49098c92) (q (ReplayFast.packedGroup 6 0x19f67718a411a910b6e32982da85ef047c17b864b20190b6e05d847b023e0474205800700120b6c176867d034a0b345328f151aea00ac2148167190a214c42d87b50fb21e940218129042e03dc0de827f017919f608f811d05ee0b6e6318f6f1e0a3f4c16d900c85ef0bb4567864b1f790b6e205800905ee19f40d2829d1411089649a82cb0526001c00482b313e2089416d838b05fd2b8629483f095af0bbc4c5475788f61ce2216c6531fa102ee20586350012093423a842d017616840648756958b01bc31a800915892b3e554898a958b43fc43c87c4957f1d2c45e4a4f8042293a55bc2ed21fd262e408883113152abe3b882e2955b0bb452e4aab800e002424c824d0b9a0312532c00914c92aa60139210954f18f484f4a5794ae0692544c2ed12b52a0e17990fe94ef0c441714a738c7a428a538c10d00b929be013853894db096c5124a6b82ca0522534c31f0481299e0b2812c94cb1a6c531c63514c30ab460d88b494bb1e94419898a94b70ab40e1442d8c7a0694166842d0c7e295e17b8a54949f00ac69b4a138a5240322c7c5291fc110b632586530c6a09345278a5714b6193c3258653001218d423a84c1049a17d421680bb01ca29748e5811d0b1e3c4c1768529142608f252ec64f0c96194c0988a5d0b1e0bbc520458fa09e439c288850b0b320ffc11e83030cb6163a52ed08305e629060b38a4094b70bdc6b94a578c9610a42088db11b061444285805105de14a45754a4f801240347ef90050d66142c028901113820bc42948a4e94ab194c325902894a7192c31f8fe694a3017c02e842504862c420d2c63d0e9202240db8635059a02c424b8e7d1d6e0bcc759849908f6001c0048ebb0e9a22f413f811f04f618bc4f5837107a627c2058c0070012093423a80bb09ea045c31283d3034a02c2512c325047d1e4e13d8793047d262e00486351315112e1898e608177001c004844b018202fc1c880ba9443192c75a49d384b6474a166c11f059926ae7f989278c9a3f2a46fc2f10259112e0038009049a069405f42cd811218d40ba82cd17ba06dc2258eae82eb002431b8635021a28940ba8a4d0416237c23c84c915c21d3a46fc46114410b3631f82cc8897201c24b824d0bea001c22542cd823a26ac4bb8051011206dc74f8e55005639ac5ec8eb70c6e18d475982cd0a42237c493851713a6193c75c49279d662f6475b85a10b5211843a78ebb138211443a68adb081e2ba246fc009049a1acc2c88ebb06c2249c170886d9066237a166ce6b1caa001c31b863514a6126452882cd0a0e14ec4c285830b0e07d4031813d04862722166c2cd15da21b451c8191147d29467598eb70b522942529ceb31d6e002412686b314a3142c75d89c1149f1d3457949ab8112001c31a8bd1036e39f424b824d0b42112e2cc850b13560c0c2258a8682eb002431a810d144a2934105814d02ea03bc264874e949b001c9164a25821a001c004824d144a11b24abc12d12ae487a524c42917a5291e2c08178943700ac47243f59436185c30d861908da14241fa849e8a1304340038508948310a490245098da2142403049fd946e27f42364a378c2e188c2664a2d85e614a40968a29a4060fc2510c00914411f463e88854944b173405f4a21821a286c2fc80ee9437002450d4739800e00241798738943f46a42f842f78d36002417b4a1b821a441c0778a19876e07da17bc2ad0cf9069e17b88548177069c05d8a188163069c0588a198b9a093250bc0bd0182175c0d34a1384860bd22bfc5f523ed0a86915825b047a08fc2bf82a094230e0c13d448f82ce123a507c55b0841275e4eb8e9a941701ec3a78303097e11d2503c651140b193476c49ff8902263a4fec4ef093d27d6262874e93e302f457180c493af192474b49c7800e111403141b780a206da4e2c209041a02f24ddc7410d952516015879e8ea31d4410b425784ae0c021c5c38b07062fc2493c74d0e5522f610b880d8d0e224c406475184fe2fc20dbc751036e039a3e6d12105c119763258e72889f10a461a43c990ea103c22d41b787ce233c2908637089e1f3439a89d711a60f242108423162620d428b851b036e045c2fa8009000e0f3c05f43c987ce113c3e689bb0c6e1cd44eb89c5119e148432e86370a3a154c4bb87350c6a01e41a383c9055609ec1ac82e1105220244938243047e33b419582a107a2107c21f83dd060616741b8465d87ce19742278553137627144bb88cf023e22f2469c3cb07b2095c90948bd800e002431a834713ea0f24152862309a648ac08b81a30bae02f2227c65d137622f44f84113801a096c089844f00c122f64e289770a4218dc469851d119e22f4311862b0b3a166c2e680790c6a0ffc00589ff001a18bc4a248bd938a148431b88d30a3625dc28e88cf138e01e431a83ff13fe09ec13c862f06ce22f24e3c5f3119e16c403c863507fe271c4ff862e93eb001c004863513fa0f2614789ff079227d2469c9f1138a25dc46788d2940714a473a4a0187721c0a469c3ff023a047c003800907ce18d44ff827b04f218bc1ac82a5138e0dc417089fd11a60e1c41886210c46195c11c80c5017a216423d8a1f165527f613d89fd13d6127c06249ff84fe0a5414788d706020c1c155824093fb09ec4f580c509f602f24fdc3a906011976467863500f6197439a89f90e9e) (ReplayFast.packedGroup 6 0x20845e38311082d2f1e31e9048903714a440d4a13831202341e48a130a520bc45568ad710b61f5c52483ef025a10940b2808d000e369448e86532079290631e9006942719047fd44178c7a3d3a1e4c63d219d06260c48a41090201cc1e48a130a52105c8994bc1804e14e4259887523452ea62458a299452447a5a2c64b1c8529063208a410d6206240c083e7011a18d40048b4509460bc402881cb1752380424581bf13c92ea61788529011a2b5c3eb8aa90ca6192c88f8c4b1c1d2d165208189011a2d145d486b100a214a45a2808903020f9c0468aad15ae216c554865301ce29246b7811d07e92ea63298fcc968b0224358808d14ca06dc554864b15ae3ff257fc7bf10212906046863d0c96434a4fec2ed1022208459681fc87eb023420583f48313190404689fd0312047c7b48de5090201b452083c9986a1e8c1e44a41804e00b458c418993fa047c5208b4515fe01b40c44b45811a163a4fec9fd023e2c763258f6c962b18f47ff49fd962a047c4fe811f14830bbc0468ad70fae21648bd8007023a3bb452085291aa60fbc0968653084a059448e8f7893fb02342c7807116390fd64fe83f4904318d400488111062208410b4b1d8ca618f45e38e74962b2c5408f8afe962b047c04486b11a02009c016802b036e299408e8ee495ff02342c780bb14270474207458f8c7a3eca207c027005a00ac57740bb8f46216c43a848108b6103c1f6408d8c82163c04680bb142601ac03786531611284e2c7811f011a02ec6f286531639163e320858f011a294a2c7c6411426047404680bb1bfa3be4015863d1fba163c5a24a138c8204740468a130056192c7814a1395fe000c3e9811f011a284c7b5863d200e14a458a4a1395fe1e8c42d808d09160fc431e864b14252bfe04680bb0c962bfa19bc1d700121e740ce87eb06b2065c13e8591066d0fae08e83ea96b72ea404e4acf8c7a41fa0c4c63d1be902360c4811d011a2f04567811d0312047c0468ee700d61e7c4088b5b16563c825adc11d031202341f5c63d1e49023608e8acf031230ec04683eb0c7e2b8a1f5c02d004e0bbc2948b5b050a122c20983ea811b30ec08e811f159e06240468cfd00d634063cf8ad699fb18fc774408d85de29744c5885b0fae02343cf4c3b823a062461d8027005a2bbe31e8aee9877047408f8acf031230ec6744cf185da262a674c63d1de5339e14291b6987701ac176879f13152b3e0c480bb159e2bd608e8dd6959f2bd40c480bb023e04746e88ad71552194c5674af58176062408e863d1bc10626015818918762bd4641c63f023e3e14035863d000641748308809165531ee30181f6989729946e44c3b823e06240158af518762b5c4a2806b00d218fc3298b1e98770bb431f8c3a98830a1487f4c3b954e0a1487f806b0c7a3e7257ac18915e9307e7388a651ef5280e31e8fb8831300ac5018189183e30ec6118811023e2cac7c54c3b8fae21643cf82f30119308e2948374983f06245018ad705de1f5c42c8945011b14a4097808d07e106260c480bb13b6280c01582f305ee194c59b49db823e37a20c4c11f140604c405d8ad710b22514555820f0d62014442c87d705de18d40048529025e0fc40c1818908f623fc23b827f0a1609ec4ed8a3e95570bbc0048df114ba230c36585291bf20fc4359c47b0d65280e555802b140618f408f8f8f20fe01ac0df848b050a45e260dc06b2399280e31e8aab023e0bb4501806b17cf25144c54a0385da3ee4556898b09160a1442d894513420fc4034831114062f1e5328f7e955700ac05d863d1c4a047c6fa82ed05ee194c5554ae3804e00b45714bc1804e00b459e4b878c7e29ca5b5c64b20bd2da6179907e96c3192c7114b5b9cb629947884b579f8e299473d4b539d52299480f437580d60bcc1ba4b45891633325a0cf7314ca39a259ecf0914ca394a59cc48b00d6333259bce0914ca36fa595c28523252c9e3e98828964718f480641cb83960e1c590c39104f52c7e7ba8a651cd52c76035806916333d845328e64962f122c0358c34962b0bc488f4b119d0e29947e94b099b7629946fd4b058c82401257fc6411c092bd605d863f0c9638c2579c2ef12b52bbe72f8a651e292b8e7858a651ca92b3e6db8a651ba92aae70a8a651b95295e035879e909318f47de481b90362b5a05dc63f017518be89780d8857f0afc424449985e20b82249c79f15110cde23c8225853a12ac3e240bb8c8202ea0d2c2790c5e2aac4f58224817718f405d811f023a102c0d28fd71f0a3c6c83082f30056295c17bc63500122b1403781d709561e6c87f84790fd209fc2c8827b06b2066a0d2c0bb0816295c05d811f0c7a102c0648749034a0bc416d8aa910622b5c17083611fd90b6e3258f9a834b18f417b40bb8c8218f416d80bb0926126423d8051081618d45048acf034a299429483f110b61f643d283370ca63f1a19bc529023a001c00482f3145a464c097816504fe06f413c80bd23e2038407284790b521444285875f15d62bcc19b81511e412b3e08f80bb08f60b6c504840b0192009c3a4852907e2333442b806f112a3e2c7c986cb1ec5282632590828cfb0a8c3e242db817611ec08e811f081618d400482db0a520bc41f8885b22161f644198aad025a04bc170816506b209ec0598a4d0cfa29bc0c481a500062c6c532802b1ded)))) (q (q (ReplayFast.packedGroup 6 0xa0e14189fd178d0a0e0c48e75240627f414148478902330a185cac5207d0a0e70a80730902263c00e8cc30c7a322c64382ed102220840fe8217061e0c2c1408283108d2b162408cc3131527f690181891cea2b144fe8a651dcd284631a800924660bec55d8a109dcf18f47738ecd00e629d2901c1891cea2b148bc92030c7a3a62901ce7503122b14901806b19ed372e10381f305560d1a67bd1790c6a002431e873517d6372c49c905d19ee02c2901c9fd22f229d4773438b871648cc17d4ee78c7a458c69549bf88f626fa562c06f00461e7c17689fd05ee43fc562882104fe12ac18a8ee700de008c3ce87eb03ae18d4004827b04f20d6414e819b0f8a115c87950f5847e08f418390f49dcf108c772c559208539d677281891cea01cc04680230f3e3b9c54490329dcf062473a80230a7221d424091a3096e3b9a900c35903393dfe046903314ca3afa73ac08d1d0e3b94176802305ed0b7616e81fc9cdf01cc4ff4bf38996130c181455f8abe212626584228313062408f864d1091163e2118b130c6e163a50fc81103f9163e2628bf28313163c0c4808d0c7a287c08f8fa91ab2299473a4d59890243ca0c4c1890b1f18f408f8f7e8313023431a80090c7a163c50f811f18863ea439a81890e8624e473a84bf098a356418185991cdd47d60db8b08834f069c1f851cd85e247328efc64d1f6d4736096813905bd470625b87c48b5f16bc23b51bf85de29728dbc63d1da546c631e90baa35301ac6e2519f9ffa19347e650418c9a41028cdc08d1d7a299481851998c9a3ec28c5c28516b701ac5ad4d1b803a346a5adc48b037e2d6c1f847858f0a39b28c4c6b11d0a2cac0db8dc89d5318f47545181891601a466647859cfe1e145d48dc28fa31f441f847718c6a0024011806f03ae1e7466687eb08f611dc23a85910956066c3b887c4a2ff02348bec63d20d945e631a8009200d02ee05d8508a2eb18d40048c6f03123a328b1c2a1106936fe0db8dbea2a740643269074a27f008c91a51398c9a41aa884c08d004600a47508a65202d44163f5819aa1eb0a7430e50f380e246f284fc1c502ce05ac3fa88630865417623c89f508ed41260468fa70c9a3dda803c67b03113f86263867b19f53e4e3268ff29f1f19247fb4f4f8c9a3db2792c6491ee13c160118538955f0c440148635001201bc0eb879f0f3220c4557861c9d0f18f48594c6398c633ec2638e87095618d4004911d068d3be631e8ff49dcf02347794cf59de618f467a8ed69dcb02347728a651dcd33d667a84c719f53bce31e90c09dcf18f47614ee58c7a40da39ec63500121cf2771c7051d770ed46484eb7891627b267bc46119ed39be621800908f211dc262847b0e9e27b46fa4db78882153421049ed850a23b239ec90517b512be2a689ec8313481c263873c811b190404640bb8c4218a424f846c811b023405d84ae811b02ec04681890eaf0474790408d817602340c4863f20b90236046802b017606245678529023e3e2c03983750f3a000c6668e210faa20243ab408d811a062483980bb817606246db8e6b823a3be26dbc08d017606247ed802b023e3d8c039863d0c7e3f847eb8481190714a466640bb8c7e02ea5c3c11d1e3d2d0624290fd23b611724f9c073096629bc4f94b3d875a07da1fac11f168102ee0c480bb07ea2bc608e8f1a87eb0fd45c3848115e201cc0c48529199a009c016811d16792bc60c48a73823e047477343f583120faa0a8c63d1e9102ee5c38a73017600ac09881890c6a0024641811f1c363e1403982f30f3e43fc408827f243e09e414e8db71d3e29941fa9015048a35ea05dcb8702a200ac03980ba82a329cc5c384810d6200ac0c4808d000e00241798529145a01448998ccd02ca216c03687d90f4a276c09791930e7206f413f8283017a13ec24f85b30b9e17540e287910fea054444c86550c9e17c45784a7394e62e1c01580bb00e6062408f863d1f1d2d4e31e8b529c6318f483b4e158c7a41026fdc63d21a5378608f8f88970f192c0c4808d20e92c7e08f811d1dc52b8e17887cc94a718dc31a910e83132c7c3238ae30312294a58fcae30312192c3208fe695c72e1c58f8ad70c7e04740c4808d1e5a2b8c08f879f00e636ea6e8c4b308bd36ee08e8ee894e7192c5394be7823e3e62553c63f154d2cb608f8fb085bb2cb416e4b1f970e0bbc6dd8b1f00e62f9a58fcb871b76194c0c48ad7128a01c431f811f163d36ee31f8189011a192c84d4db789661f125c3c1890c962e1a6d8cffb0c8a433a683c11d1dfd341608e8cfd8c8218f47824c8d823e3da258ac6411629312e320863d1edd30ee08e8416960b04747a24aad823e04747764a418402080c0944a1f823e280a509c19b0b22145a3efc11f1f5d163e08f858e8a1b323450b44af8c962c1223fc11f08fe19147dc440f823e047477741899426062420784270a5212bc28687898c82171608e8f008a1b01cc178802b11ca251400188c310621f4c35f86bd05be0b84097812d062a0d842f891c10a1912be320847f823e3daa213c6411481103e5098189081e14a41768ad7155a1f5c42c8873118604bc0968a4907de0fc435f86bd040217141c0842709061e241a18a1f02e61f7c3f091bf228611fc28681c5095e1ff250fc94500e607143278a1e881f0bb408f811d1406103c039879f13fa) (q (ReplayFast.packedGroup 6 0x12ac26284bf00461dc403781d70f8a1cf43cd8799066e0a743f49165024609f40a383590a7a284a0abc64102ae062404a8a651d06299414185290d620144011811f012a04c431a80091b960bd46468fdb00de075c1788a39147e142c52142f58a52047c04a87711ed50a0e011809514ca047c0988635001211fc6d8806f03ae372c5088771066e1e64093812322ca43d40a3895d0a7a016c21041898c82055c08f809503121ac429482831632299473d82f1175247d2141c1890d621cd4294811f012a02340119181050605ac7ed87711ec50a0e0648635000e00240378c8d184a379467d905d127212fc4fa88e882d70bc42948ccd0f3a1e8c24387d5105e225442d812d05be1af41f7816902d6059c18a81978e1e1b6c2194189823e025431e8b1518c6312a0abc64102ad05d641991cc82af047c04a808d00123fbc62a8f6714c639fc3b885291df10506179852907e9039e0b389fd182502ee23d806f000e00240734095841e04c40c480bb012a06040ba8197028200a4179852902ae0dd4039828322f2387c17b82f51afd0bde08682f708f611b431084450a1105060cb8095017606240a0807305e614a40ab801d07020fd62418a288703083c59b828314ca35a408682f70902406a17bc52905e6001c516882502ca2502141c6b11b7d055e29483750a520bcc003879f0f46000c666881110b61f4c23d921f07de04b439c8243084a05940b382828283065c0ba81890d62083c0288095030202ec00482f30a52055c8bc814106ea36fa0abcea32032326c5314141826218d4004917922ea2f5c6e58743098a12fc39e8a3f027e05040998acd15d6055c4c14197812a02ec0c480231e0a01bc42d819700061f4c3cf8811000e0bcc2948375243e33341f7812d0486091423d842502ca1ce4141c0631a1d065e011809500de000c3e9879f10221e64782885b03ae05d405d8189000e0bcc294921f07de04b4121842502ca059c87a80631ad105d604a81810176062404682f30a520a0c1ba81971c3a01bc0398ea120ce29940ba90171afa0bd6122816712ad0a0e05d9108832f14a40468375199a1e7c0018e1d08f620443e9873881cf030406280f7037a036422b8196812b02ec0c486b1041e04c404682f30a5201440738095045e047c14185590a0e3e44196831715990a0e210842505ea091441a8d4c812b02ec0c486b1012a047c6148f73011a039c31a83f514ca01a403889db1bc202c667d87350161025605d81890d62025400e808d01ce047c7b991631a99025629482f30f3e000c87f8ccd10221f4c23d812f0e7202544ed40e7823e3e1a05dc0bb03120bbc0038ad70fae039c141838105ee00a43e78d01105201cc404821504860914185881b0a52109409691e31b490bde0c4828301ce2b5c3eb80bb05de1ac4107805105ee206c2948425025e10840c584898a22141c576430b80d61ac4107805103022b5c3eb82ef22f206dc197881b0a5233ec212812f098a12fc210818b0e7a144457642f787022b5c3eb91bf1186216c1778a7505ee3a5463f8d710a5220d4915812f07e21afc28885470a0e06f423d874b0bb62fca17bcad714ea0e043588a6522c6349a150c529223d0a0e0c48ad70fae02ec177800705061f3c4148809042a090c122811f103614a4212812d23c63552141c0e7031202ec141811f183d0a0e06480231a0201a403887df023e0a0c7bd40e78176062404680e705420b3632690b885430e047bf40e78176023408f8fa4816327d449c80b08177062407383e705de04c4150802906221f3c68088e310520a144048215048a193416682f7030201cc18591791b4e390c22280ba8617083c8c442cd83120a840738aaf05990a860c480e705ee0e04185806b00e60a843599179207e206c21286491dca1082150cad70fae46fc461885b01ce0bbc53284890a520a84221c16702590c2e1c0818115ae039c1778a7508861acc8bc830b0c92211c6b790430ab220d2359c2ef0d62083c2948ba9036e36f2221cad714ea3404358820f00a246fc461885b01ce0bbc1f381310c6a00245328dcb08861224044848b050a128c471813f14751226358820f036e14a48998dc48887299435882a109160fc449c89d88543083c35881b70d962e646e78d0b0542163a1c0c02300de340217bc189059b2b5c3eb91bf1186216c177808d103614a41f8812f025a1afc271848b09120e0484f42838d6246fc42d8635155624e4058847b15c1039e14182ef0d62083c04680e7045e00a418887cf1a02238c41482851012047c10a82450c9a412403990b11b3a0b3471c40e7a37e230c42d808d05ee2994073811f1cd90bde04680090a521b2c89983f120761acc8cd40e783020bbc358820f011a014445c8ba901ce1e12141c02301920234680806f00d201c4141811f1f450a0e8df88c310b61ac4046811f15561d243658fac8473001c0869209050608e4030805d0886195a141c10d0012441c07684cb03ed06261418189104200a417b8b53159e3aa48bc863d1cde41da5a9c28322fd0bde141818922fe0bdc5674821850606240468acf16a645f417bcd591c6201bc011863505ee1dc40938336850706241418c87104201bc0398c8b22f219346fd4c8b991618f47664c8b811a193467a4821862200a43cf82ed1041321e0468ac58c9a3bca4fec7d50259) (ReplayFast.packedGroup 6 0x3e42022c045023a00d4003809505ea1d648f0811f0f2719343248f808eb3120408e811f006a001c35685590c7610845d2806d0c9a20943ef8de685eb011404a8481163e0bd4324848885eb047c2ac8421174a20d421280711a920fb473288530f6a1d24326824306f63d8204ac11f006a001c6468c370c9a236c7bc4045812a04740228821090201cc4c782f70c923c9c00e881a808b047401a80071042120403986db131e0bdc17a86490a261d643c98c1d1eb645bc12a8b01045608a437c80448f2701cc00e87930b260d8422e88710fd620bc474c19b027e0b8a410c11d006a001c4108c0d0c9a3c3c46dd16f04aa08ac8ff82289043047401a80071042478432688b98c92410a455c6751155208601a80070d5a18ec4108825a2de095413482289043001c3568559084210941698035023a208458b87df0c9a383a410c01d005235ba40dc00705a6361a3efd229195219943828701076a0c9a3c9d14f19ca36d23acc0070eb23c5c00f82d31a891d66003801d00520b4c6bb44879ebe00a482b416b8e0a1c0475d8422812b1924326879302d602547ed416b823a00d42434095881600d46839001012a1ab42ac8b5106c2108421188351ac600740b5806f1d0222d41bd83230cca3244380416b82d61e747ff882f0e261d6417147939f9a0bdc7ea4487890201cc4c7848705ee00746b38789888a2fe23c2c01d1cdd1dc61d787828e93007463b473d99a60a4c4e2473980121a6c5304683896e468a1aec01b0a7105460a881c306ba1a0c30191ee8e2b241428b46ed806a002431d85130a2a10842118477084a131c23d91cb227e3a9a36dc48100e62e92359c035000e00241f683ef08f6122c2908e430a2e0a4c06288db04590bde24082f68cfb41e447390208b831d2c2e045db806a002433b914d0a2614542108477084a486a2e2c6730749170617286de86170c2c1eb42f780e60bda284c11f1f69122608f8f70890f0bdc783430b8a5e1c5428b87370dad02568018b51200100d60468095006a0c2c23fc11d023e3baa185c035012a023418583eb823a3c72185c11d06150f8e1788ff4861700d404a808d0c8218f479d8efd1e7e0c2c058c64d1e7900d60588095006a29ca1dcceab0c923a9a1aec68302a203ac0e14035823a00d2141cf470c9a3c3a0c4c6491e4d00d605880951e4202c404a83eb0c7a14a401a8f1f22f2394c8e5806f0c9a0a0c784801b127234da01ac189016202541f582f30a5212047378a2d104a059401a8243138e34da0c4c0b1012a1904735412f8ab23c9a058c0b1012a103c1ae8529025e02c404a8ad710b244cc0c48aac86bb02c404a811f023a33a20b0c47b0d19055e1dc8c90825f02c404a8641163d04b608e811f1de102c60588073012a023409782ed02ae14a440d8a5d15ae216c46187d7006e0fc435e812d08fa15e41a184330b8205ca0abc161025e02c4039884719e104be058809502ae14a417883f505ea1714097811d1bb904be31a800700120a4c8d7835905c220c43eb8859025e26fc1f842f585e214a4039848105ea44cc0d3885b031a32ea0abc0951a0902c60588157012a0d742948789237e216c0c4435d8162058604a8c3a82af02545824151864a15840b083e28163055c0a8835d0c8202c20d2c009052606948d740b18a520bc45d486b1012a0c2c8bc8635023a3bdc5fd80b11ba5058611f805b02c10d760ab8095023a11fc2438aef003618f41ae44878c7a3c5223fc15702a204748bc809519fa0bb44c5879f00d601bc67b8e5086bb458c6a1431b848609fc3c9418987e20fbc23d842503121a320a8c64102a2055c04a8d0706170bc42948095237e2b5c42d88c30fae0fc435e86bf025a15e41a1867f2326268440786ed105e1c3c88c88c706ba0c6a0a8c095023a05420bac0250a71055e3208157023a02540ba8025046a08cc3268afb105220240fe85db1c9d05d60ab8529023a02540ba9179050601bc1858e4e8507000c885828282eb047404a864d1e8d055e04a811d0c7a19347aa40958c8205d404a808d1fe202540ba808d08fe3f2c5328e7f0046047c7b3853910ea055c039848108b612dc7f9447f82ea023404a811f1ece055c0398fd900520c443cf883115f63be20abc08d012a05d47c9815682eb11fc0ab8641023e025431a800902ea3f1c7b18c5114ca0d1c73d829d23823f7a0bac1750c82047c04a8f6b08fe055c0ba8641012a121c358852905e201441fa848900462c240db8a651f9d122623f815700e6239451c885b07de10942448420890f05d404a842688ff05d432080951fba05d4320811f012a3dac188802902ea0254243842682eb11fc0ab84810c8202548798b5708fe055c24080950c82047c8798b1900e605d431e8b1088ff11fc0148641023e02547378f4e88ff190408f80951e9e0254320802908fe0c4424385088bb745e47fe45098c9a2c8a243c52905e22bec415883122ca1f5c42c879f025e0fbc0c1842522ee052a23fcc511fb633ec8bc84ab1cf619f47ef42a386222c3a06ec2a301b911b61c182fe8703075c0ce43758622448a19bc11f1cd105d6294898f02ea0fc217bc559174905d642d87d902e90bd629482f110a244ca141c635001233341f7847b084a11dc0c4c5110841055e3208157023e025404686370c6a00247e58fcd1ec231348bc8cfb1cf2))) (q (ReplayFast.packedGroup 6 0x42d24c8c83113212fb632490b086db1a6c15680a306f609e41b6825917d916be33985ae98ef40d4324903898c7431c32490c085630c8c1588240989719dc8574c3f8c9e192c8424c3b9faa46346bb4c1f9fee19247f94ba989f22e225d2c66d17130b5c3514b878c96414a5afc64d21892d66325904e96af1a9438986d68b8320bc43b82e10b821caa5a9c3a906e12ce65ac8b1f20712cde8358b2d8c9241ba591c36122512c7e326865121852c667a086491e792c5e865864921892c56858864d20612c46762864b1db12c2612d837a960b19348614b019e0e19247814aef9e4a3db2576c64d20412bae324907495c301c40348e1e95af0114324907c955f0b5408b4aad8bfa1df20a8c6a502a129ce557901c94bb21b439649d980e21e7a4bfc65112fd265e037836102ad25fe326900e90372d7c7ea47c18c92414a3c9c649209d1e2689083308f0b131421146ed8c9a437a30ec1d70c3919f600e81670291142612a8228890f19247a543758906263a17bd0ff106225fa169c02900463a520abc02906e90546389816a825f046c0a84045808a121c0ab8035229a19dc356881b0dd90116243804522a6011424381570db61ce417b812f05a619f411cc649203901162438157030200d40229075170e192483c86ad16ba14243c98a5d1d45011608e848702ae060402286db0e720bdc3e090fd025e1e146ac87890c923aac7138d87047222d23c4c157090e1b6c0978785006a1e246c1412f823a3c8c324812e8eb341d42edc64920f117362fe8780890f011417685cd0bb6055c24387390eb222e645c864d0ca2435245cc8b9207d1d662ed8157090e1ce442d803516ba15642118421145210941f785292082434a243c5db006a2d7408e804505da055c3d2883303fa0b8416f836104623c6482288e5062a0bdc24345db806a2d7408e804505da055c0c089931556216c39c85db0f26265c32490db1e961d647674997a1ae43547a38ecb10430d84198802300de44823c9c5590d5a108c2108299084a483419b475986c2008c03787cc8e73216c43a88208d67193486b4157823e1acc0ab8f8d0eb20252359c04505da055c2e6caad10b6176a19bd1c507dd055e08f803502ae37845398d59066e2d747c685cd0c9a3dca2e6c11f1f1a1ce431c80950a1315642af89d882af047c284815706171e4c3598fbe82af00d45ae804505da00242ac86ad0616108c42d87a51066085c17082df04fe0d64183827502ae1c1a284c04505da047408f899310b60c2c55585cd132e19242848d591ced265e5968d591ce5173677886491de90c2e08f8045041e00d400380090ab21ab42118421162618ec21283ef07da1484294847b0916120428b8fb31bde30dc2fa830b0b6217342e580c50dbe265c55d430b8d5a0c2a556c7a510662ab255fc9ad05c12abe3249020955b0b844d6821694e3001c5384aab85da0dec45a8243060e2722514ca2903c127664ec842094ef19248454a65898e108a0a5c06f0046075c0a5879c94bb3c1442d4a4380de008c0eb91050f3928a631c8a290e26106c51dcee30e0128e61728abe94531c4c1bc866d05ae2ff2509c6491fa9052e3ee814a9423192474449fd86c21f9a0b0c59102c11da6183876893b70dc402341a5971606924a0c6a51281276645a837b06461e043328700937f1924800498b8ca23d5a4abc06b00de37224a0c7130db91ee63dc874892730a4c11648a58ca2403a44ac6a50e261c0242bc67504f91f7e352914c8c4b164c22e4489887e1a8a235c36b04e90b4e0148e6e858f0d9c14a827484a719d45e741a5994a47ec1299221047e08ac16383b124660c02022c11f006a001c02281a505a63db461f88db1efa194417a8fbe85a700d4003811d008a069400484891e06305416988db13f23504789801f0ca23d5c35685591b6e18ec210842316261094263846308d60c0c58b85170ba618946ef4489806a069400380450eb212248428fdf1942236c328901c8913001c01a811d0eb2215c244865123c200d42e287df20a5122601a85c5000e33e487588db06c24144188848905c5215e3ac80350b8a403c80887df86c20cc4244c83110b2176a0d2c045034a04b402281a50912001c01a811f1eda30fc7df88db0d6719447be4489800e00d408e8559023e1ab441a84211aae3db461f8b2d003a236c240898f00da1f7c6f941a5808a04740d28f23034a01147ef800705a6360c3c29074834b01140d2848910ae1aca289c5130c75215e08e8035000e30547ab88db104b194478946b3834a011408e8f0289130694022811d05ee3d1a0d2c0450d66122401a800705a606943288825090201cc4c7801d1ae62e2446d4825a07e336446d44898d6601142444821890201cc6584489806a2d748088ffd0912403a359c0450ab20bdc2108425104200d4356800722361acc86b8cd910b60d8446d883314ee40fa410c0451ff9122624080730b260d8422e88970661069600382d321aa1e146d94045808a069401a811f0eb2001c324864d188e122446d8f80834b01140d28759103704747f085db10b619247938f051d5506960228759006a171408e811f0cee45347f085db0a261aa442d8857106a2254324881b034a20847af8f5b0a520bc467548219e0a34b44528dcd003a2ce240dcf071e0a3a223acc03505eb1ab48a640958c92) (q (ReplayFast.packedGroup 6 0x47410481b302ba011c1e68005041a087c13983db02b61574194846f00be0c1c03e806711f70d64684912288df18b41068631041623ec229427388de1134139446f823a081c105846f246e011c1ea811d0c7e0f347e38505840e0824282446f823a081c10483d5079a11bc023851d0d5e0dc4282c083036511be237811d05160d642828d09023a081c105815b060e448a237c8650c7e0474103820904162c8c0ae8b5d0a1e2d2c489846e964704741ed8207079a082c8ae446f8c3e189c591846f0b61141608e83db041a081c1e6820b02ba056c2ae869906510a2e103820907aa0f3403381ab008e06cc28e86af06e109ce08e828b0416081c0ae82730a09319e8908afa8a0b00148af42738a061414023827316952e5653e815a9647087c08e820707aa0f34105815b00160c1c1928011002e00546338fff10622c8c02383710d1a1abc1fdc3fb0a392c8e3f68591035616a43cf802116ee2db45918b949fff0b7c1718359008e16a41768c6b87b60f541ef83cd18d60d846124c679e9e0cbc684879f10620b7c176864f18cd3dfe1768bd09a1300840138b7085170a2c182c3050aba192c3278cf899bb09148814cd985da314a653c4d30e89314621d915e92530834105897b125200e44e44bb188760cf25c1c20d041203e40df8906956f120c6414a3599360bc466e49df80fa06ca4b3c1671705254e3278ca692a31ed43cc494f8ca6302248fc94f1982247c663494f896612e466c48f991f231ca49ec20d0412002449e491f896212dc5ee4919896e32ca47dc25b00b923e63298caa8edf0f6c1ef9156807b11ec318862707ce34247bf88fb023a09fc33b8a5107ce18b41ed863107be0f3401e8263064e1dbc5bc8bfb18a2253c62683110cf6114c62a842912651dbe1ef83db04c608341ea82fb11f22dcc5ff86d5180624643b782ed0076247a47cc3db07aa0bec1ed83cd064e081c10488f916fa2dec08f82ed062200a45bb90ff146a060c4ef48f987b60f3419383df04c618b430f82070416059c516811f0ede31bc644895305da078433d8563122d1dbe104820b048a2e3c4a88967102221645d84125830629d201ec20d040e1a6413f894f007a2dcc5e48c030036047c55b8bf6807b0834103869904fe08241058fff0ede2df453a801d10221e8c61a90ff199a084c42d8bb1024a00f447c4fff823e254e1ed820704120f541058fff16e22f3400e82fb02ce0bb487f895d0306254a7ffc02307b6083410383d504160bec77c8b7702ce0bb447e90ff0196257277cc023156f01bc55b494f87b6081c10483d504162de45fd8bd1023e0bec612816706ba075c4ae885b1762253a528c007041a081c105805f14a2109408f811d184a2fec77c8699227e2f4277ccc4d088a3be27eec02500462ffa7e6cbeb232614a48da83f09f8f2d741b84cf1803e33c247dc3e70c62189c68488fb07aa0f7c14d4f938cee213a47dcf7f010e475a01fc20d040e082c61a800310122e3c1098bd517fe00f401f81d711f53dfe1f38f738c62189c24f4f638c9a305263cc7e518f1091e32982469ec32e5453a8c209e9f187c10682070c6213340774f418b220d64023444f8042113a77cc65318a92946106820b14a120ee41d870e9de7161c0bc4ee78c7e19b2772c483034d3b8e755817a9d9b08fc16482409d771d848c28e150ec93aae2c085870a353aa616a8118843b3a4c74b84b11d21086610c821d0dbd292e3208a4a9d4f15ec2e883029ceb01dc03d85b09cdf0ecc0af81f48b6f17b43c382c50d1e459a22bc4570b6e1f1c44485969cd719441254e698d1e1a748fe82048bb317643b342d98a020b62732c39104e938c603c829304e932c63208cb09c2b14cc6e549fb868a27ea359c6b32089245e09e8916958f0c445634e0f97ea180c8f782409bdf40447b685931ff92f6e5ed84d49bcb414c7be8593207d273e48289ce9bc3172423085b09ba7021c33b82789b9f17242d84b2181062c840d84c7b81da31ec07842d985b204526e5c6a90a39371635485350a35273e2bd89ce9b7f171c2bd85f3060536c66d884069b7701b4241845c9b6b2ae48c784788db30d141a586d89b631024624851c9b4b17d41814d6f8bf6134a651c407080a15ec6514b3f887e2cfc3334d67892e1012458d14b1161358e0f08ed8836f02240db459f80ee167a2c7c58f18d9356603d905c8f8701c43e1436d80fe0db239ec0790e79305e08f8dba908319cc4204b5780fe305a108c63d04212c7e3298b1e965f18f45ab42c780ee0b1a0ecc64303b103a600880e88d9f1aa436745af810a16ba2d3c00d165d167e2cf85a720b935361228d4985da27226a1c64d1b392c1e3288faa941716440dd459fa0ba167c50540a3916a0dec0518c1707522c1a530c69b00fe2982685c29d10ad04ae3ea812a982f0ab434d8a69182d341e222866c9a0b13f48d24d018c96435267ec06f1d95095e1bd869b0562096412b4a638d36298a67bc35903be43fa46dc64111b533d63398bce86db19d41b64cd380f2334a678d101171d33ae389863d04b608f41bb866d19d313f48f84cbb84aa0dea474c8e911c90a8e01482a299630984007822a994b0bb416f4a6380fe298a60bc37b055a0ac460b4ca18c9a42c2436c2e10e5721b43954c8b8102401a108c6a50421321e32590748e7b19d439e4bed97da) (ReplayFast.packedGroup 6 0xc460c83a18c7a1ea215ec20d04120af20c1c00d0306056a0b6c05f02da2f241d08c090966468c43a802708aa1d9c3d143a182da017c22a861f0c62305426989610c9230720b6c05f006230641068207027a01fc0b680ef182a192460e837d8c7a28a20b6c05f041a081c34c8816819716c44ed4039823e1412018c6b107aa00c41ed82fe806f081c10489228063017c0188c05007200dc5cd848b182100de018803906fa11ec02f816d17920e8460286b10c5a083410382090c4e01ec063853b0516056c13f890317f62dcc1799193147e2044065803686fb017c6028c0d02df12046084039874200c4358862d0c62189c01c853b093e133a01cc3a100be00c460286b10c5a189c105853b1206133c1f8803d10b61e940b78b9b00f62714145800d17f62dcc179921f0072260a0b7c05f07421ac43168627006214ec481816d1792081c03480f90f463f740668509172d05b61d0805f00621ac431686310c4e05b4044853b077a133c250867b181205bc1be44cf8412082c56f899f14190df602f8031180a0e840b683bd07e2216c3ec88550f7a2fdc035911f037e320c58d82f3108a0df21dec05f006230140b68483181a19ec604864b18290e8602f80310a5230120b6c05f17360a2c5fd82f302d90af605f8183807a27120b6c13d00be00c4358862d0c4e14ec10483d5041630843b187910e9a3042018c05f041a08240b68bc900622e6c00a8075051602fc4e28bfb08f609fc1798c11027a30843a688bc8063017c0b68bc9006201b40358c0d02de2fda018c05f02da2f24018861f0c4e0af40c180470a160e6409e85b08733081c10489488307017c0b6818317910df65cb8bfe857b24ac02f816d179205bc5fb81bf0306017c104804713c216a46018361184105be08f85ab0d3505b602f890f00be300c06486d10e4a00c4290805f16ca187c1068207041218c4105816d16e603a4604816f173602941458c0d099e2fec25990ff147a260449689e700062c3c1be82bd074222441de86bc82df017c103820900061e7c3e98831223e0b845fb8359023e244a0b6c05f01921b443928207041205b45cd8b8317ee1e7c08f883105c20d64489416d80be00bc06486d10e4a00c4290820d00062c3c3cf87d31012224441888df05c205b40b783590732011c281828b17f6487c35e86d5007220ec37789308517082410689348063017c0188c0305160bc45e486d10e4a24a45b18b73126623ec47e80f91736005462848fd841a082410588fd0246241a499c05f041a082405285ab17362e0c5fb48fb80be30245e4861f041218c41058c0d099e12cc4c0812313cd1c9602f820d0416006c0138b7301d23022368c05f1792083410480690ece02945cd428b8062017c35882070412082c60182f105161b44091895d129e25f2368c05f0c3e08241ea8627079a082c4f0813d18421d8c3c087910e4a27ba145c3d5079a060c145811f125d060e02f8c0305e20d641708831041a081c499879f00221b4434c8bfe8063017c10382090416240c47d8bc9125627a451f89831806254c1ac82e11062060c3cf8933006200445b9418380be0a2c0c1811f17ed254e1038a3f041227a402f8ad5129f06145fb811f129301f40d8493387aa0f348ca892f86e204f603f813c9257017c487c2f1180523ee02f80c911f61d9c606820b041a243c0748b73003624a42c88a27182924a602f804706b22b8c60148fb80be083410480a511f62e6a491c5ab010a06ca47dc05f120603e447d4921884a0cf2487c05f1812032430f82090c62082c60684cf0966268c50a812115cd240e1068209041624bc4878121120523ee5b18b72913b24d45cd4817929e2ffa3b3c05f179201c460646d180be007c0148b728a130bcc51f432980be30ac5ec8a431809098e3cf8a1e827b04f410682070d3231e4123813d827a20d42ac8675179e082c09e820d01d2111433d86d1040e339434c820914620ca463e8c8918e631345d38141184d04f610682070d32017c284876701de04f47b183db027a0f7c59d83292236098c40b82450c9a317a43cc63f16b904f6637813d189a19045ae413d80be0f6c1e683270cea2f3c6448bff040e0f54105820f05de0bf4494813d062a1564647481780be0f6c1068207079a082c188832712d2288c4908137007629fc20d89328f5f01b444e47678fca083410386991255142610682070d32248a0bec4ab02f90c16354851a843f036c43c809682b70834104800d017d017e08e821f0416081c02f850918de056c19283048a13017c11785088d37081c10489de8137004404d4525986206fc5d945098a4a2d1a237c79d0fd644a2194c64d0ca233e2182c953192d099e31686310816114c40b405f80be087c08e82070416099c0ad8325199e09ce3248cc684cf04741ed8207079a082c5ca815c80bf0c1402f811d04ce09cc00542778c821422139c61f0c4e020c24685b084cf099c08e83db041a081c1e6820b02b601740ae825b14f9099e08e83db040e0f34105894904e621940ad832900161a6c35783db04e621941e68207041604740ad8329060e189c02f81ab07aa0f7c33a8267179e0a6c3b3846f11f609da237c67504de1eba139c05f023a081c105923680bf0f541e6804700be0dc408e8c4f0aba1abc33a861f0c4e0f348a78bcf0f06294a02fc20b040e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36e0eb81951e82036a0d0c06b00061eec0c78bd117c243f45f1418f8062081c10481d7027306fc4de403f80ba0604047820d041219d409e803f126a2ed419788e510ea216c357863b006a068201fc08f027a19d409c805d006206041ed83d507be0f3401f8ba3065e1e7c4188bab22320cc45df81e1178500fe047813d0cea04e402e820d0412031c13f803f031e2f845e88be309022f3c7e6418f80f224f4018808f00be0f6c1e68a430b22011c132832b060e1aac0a5853d0a3d00fe03c820d0412031c0ad827f027a00c4103820b031e01bc0eb800310121f0c01f8c5916f212040b38962807f01bc018803f1df22df201fc05f171e00fc2408c7c831f017c5f08bd117c62dc40398481007d04e602e808f041a08241ac80470356000c404813d0272063c5cc8bd5018e01e449a827f02b61bba0c7c0470356000c40487a310b621d4357820d04121e44267893d018e01e413f815b0f8647540c747c3970a316c5c78c7e899f00c40eb80470b22133a3c8c03103ae011c2c8820d041224d4267cbb5174e1f0c5de41a1a3aa2ee209cc13d06b2011c2c8820d041204e449a8b8b176a2e645b68a27177904e61ac804703561e6400188090f4621d42c881a1176a2f9409e81391731068609e8047035616441068209018e01e413f815b10ae0a740d082170426090c2678f7f17ad133e01887c5123e474c30e41a197a231645bc8a2718bd0176047813d00b904ce0078a4a80bb00c40118be102662f8c0188023003a2dc4105820d000a0174121802917aa2e2c5e8802b17ba2f840d08079173104ce018802300522f5400e8b7117162f441ea83df0416056c5cc848305362f8c14289730266133a0d0c28503421ce23b7c01d00462dc23b3c593222d1c962c98a428ddf2f445c78b70899f08341038209145e26c404889148083059c020413f97a22de433d826718a904e625b8bbc826b06fc06dc02303ae46ea047c0db0106023c1ac86ee811f133c06d8083040e08240478039035604d40d880370062326c106820702ae31f434c8be100461e7c41882e305c20c1c176826518b233545da8b8b0916259c3924135823e036a047c0db0106081c104808f03561b52047c0db011e133c018820d040e04d42408139027e2eac0ab82e3174e20c434c879f00462e6209fc20d0412031c145827f18b6268464e413981b6020c37784cf00620c1c5dc8265193a0c4463f413581061bbc1068207027e1a643b38791060e04e43cf883105c209945cc84550062081c1048725026a04844de4265841a0824063828b030609943b74791841a081c09f869900621f9c1068207027e1a641048b99018e09fc3c8472584160834480820712c61a6430f863101a6134c4ce408f81b6020c37784cf041a081c104820b090604fc39283070fa625644b18901011e25cc132879101a225e23e9c20d040e120c09f86990062205c09987d2902f08341038483027e1a640188209123626f404787910fcf008c3e9c08322461d9a3c8c20d040e1a64041803104122f5c171883110e629d422e8b710b222e2c52881b28e4b083410380db099e120c09f80830dde00c410487250fa604d448d89bd011e1e4451747d3841a082410589591202023c4b9879184ca090209cc031040e082c09c476780621b445eb914710e904fe041805f07b60f34193813f006231bc368802922291c960418031040e082c522898d02661e6c43786d18e4a117209fc031040e082c368872508ba21d43d18139827204fc4b14725840e08242c886d5823e06ca368c031040e082c1718a45131a20c4099879e899f036c0418031192a133c65786d118e61b54377835902ad1bbe103820916e91b561038209035601b40d9893d17591b46267861f041a081c318869909a632cc368864b19551b4621185590c9232e2284c8b10f35133e34685ab01b5091e1068207048d036e018861f041a081c1ea8627079a0dc402385910b62129c30484ab053a036c64a8c2b197a0d843f382fd97b2091e34c867b11f1036e1e683d506e2187c31380470b62182414e84a7095600c4106820701b630a43e28bd70d3219ec56c40db879a0f541b8861f0c4e011c2d8867701b605be35481d081b70f341ea83710c3e189c02385b10c120a745f8827f010e129c0d5859100be18b41ed80db099e091c5e2828b03060bf47b0853b102205ba123c0310c120a745f8827f094e12ac04380470356164431683db07aa189c12385090516060c17e853b0da22ddc612801d05e243fa368c03106c21f147bf88cf15a914260188b9f13fa2e62267c4a7095600c46218d0306c21f9c1238bea81b700c41e683d506e2187c31380470b62182414e84ab0356083410380db1886340c3e2836117d6055c34c8c8881b700c41e683d506e2187c31380470b62182414e84ab0356133c1238bcd00461e7c3cd88111062452c06d80f916ee14246138b8b12da3092284c3df079a08bc15942478cf6091c043820d040e1a6433d8c78899f18b41ed820907aa189c0df82f10a520bfc29d89e882df0bc4294919318d62b520b6c521034d00c6267805f006230340b6816f1809133e02f8031181a05b423d820d0412133c6088cbf090a2272267c05f02da11ec1068209018e2e6c2428c108063017c0184037823e00da250c04500150ef6013879e82db017c0b68c0d0063) (ReplayFast.packedGroup 6 0xc48c740e980620c0a06dc0310601036601884230bea2c4c28d833b106d032e192896a814b27dc48e814f0692469a02ec0310b8e15645898da50845011e0f487f3006f0574019c34902fd00c63188209040e083430f862d0066011c0658031002a01dc05f847b00ba047c1f085910f4621d422e8031008e01dc10682090066005405f847b014a02f4103805d0196047c3d18875006e1e7c41881b106b20a4c40a8c5880732bfc5594037819600e402340318c4e00c431884a5006e011a02fc643044100e63688c9a8063011c0c0805f00721db4023805f1756020c0658031041a081c1048bb501b206c409e835917321a640ab8ba6807300e4023405f808e020c06580330062081c1048037023e14140d8859106b2017c015879f0f46036c418887501d2041c09e82e1146a0bb429a88af18b104f60188047023e14142c8805f0056032c3d188751ba1041e02f80cb1ba2326a06dc047023e14142c8805f010600dc06d40e98062011c08f85050b22017c015803701962f843d1887508ba12145f140db88163d3a06cc11f008d032e0d58047040e082403386d4814f191c599405f808e00dc02f405d8066083410580a701d2017204dc5592385017e018805f013633045ee802300e21e8c43a891f08bd026e019861f0c62329a02fc04700fa3d3c0198b55008e01f410682070066047c34d850f01da0e641388b4a808f187c1ea8627079a026c065805f0066082410680a501b62f0c623806b008e333c06c80810fc9036e023864f04e5017602e80328137017c0238107027a036a02ec09b00b904fe008914081b7036c0198209041a029409f815b0c9e060a0adc0330412083406d80a5027e017c06c40db80be011c01981a1002a056c23d813d135e00c40ee804700be3c1443a80db19c2333c123c4b32345036e0188023008e0774037879f1062036c78288750c9e330422e818d0662325a0eec04700be041a0d0c04700be041c09f805f034204f432780d9978603645f741a1827e04f40c141918d5e145a0c1c0471862149406d8bdc808f00cc0c18017002a0f3430f83d50c4e06441b880470b6218245c88bf0832321e4019418380660f541e68183008e21e41b8418380662d542818c50827f04f4197405f806618fc02f408f800e0fea02fc61f07aa189c1e686ad229a2d44065405d806200ac00e8b80807f15645aa4033811e00dc019403d8f8a2a940a54033811e017c33d813f006600fc01e847b0c62189c254807b0306271402e8007199a14840c88c83188618f435483f91b95064601f808f0c4e18c401984a900f6060c01e805f0cf6017409f847b186a1e648b28ccd138a001c0c88425011e19ec01f803102ce07740eb81a1119d0776212803122ee051a0d0c521011e00cc6e58461083d0646019847b027e023c01f803d0c62189c254807b0306017c33d805d199a14843cc9165138a001c0188b711906075c06d8b8d02461aa40a3853d0a35017e09f808f006600fc01e847b0062017c316861f0c62189c254808900f6060c4e2828b000e06840158267199a1484294819117190686003803f011e00cc23d803100be18b430f8b8118aa00740d08ccd0a4206463548dcb0a36119c0f085628317059c60987d5025104fe1ea83cd0356011c0c5813f0356011c033808f006600fc23d803103060a2c5bb8c2502ce28b462183d5079a33d41b8413f80ce023c019803f007a11ec018806b00de06440c189c5051604fc0ee8b710cee059c5168beb03c223220eec1ab008e0f541e6892e834300fc019847b0062059c1338a2d199506460d5804707aa0f340c5c92f065d04e600e8774814f00c410682070052007402e869916f501763b78030807f04e402e808f040e083401f8bad00d20bf201fc0a71856081c104803f0b22019c0d98c95000e011c1ac820d22d624d413f8c5319b223fa053c03f0b22081c10483d50c4e01bc0c8818b17b2029c4e6813d0eca32f439189ca827300c410682070052008c639869917b1023e7b9803280bb189c3188033095200fc2c8804706b20834104879f10623254170893519b100fe0198f73027200fc01b8c2b01920ca41ac80470b5232541b08cbc807f00c4011803308f632bc0389116806700c4047803300ba19cc2d78c2b03422f640ee8bad00f6093423a8591095600fa0eec03303422f64047805d0b5e30ac03780d8834300cc123805c8273091c5ec40d9837e036a02ec08f00ba00cc047813d17b206845d68031040e082461581d7027200c4019808f027a2f6461581d7004632bc0d08bad00da1e6489780db0122036206dc03100461e743f580da81b3246406c41a180663254047803107b6083410382090416031c0ad8013001a04f402e8abb19b22dfc5ec8c2b031f059c0eb895c82b708341048079017d00ce04780330b521a3201fca430f8a0d646854033811e00c401f818f03422e7c61b813d00f22f3415e815b03ba008c038898f0065068602e808e831f00fc0d0808f031e120c02e8c36834306ac0368039186d063e047813d0062023c01f818f00461e7c41887a310ea320c33a805d18860684023835918520cc40f08c4683432cc461b405d840e082402e418f840e08245e6805d810628c201fc08f00ba00fc035879b0fd204f413284830342063c64188ab17d5063e241818e84cb01ac0188be1037e)) (q (ReplayFast.packedGroup 6 0x17542e885cb152a2a740c683410fee1eac02b43c58f022a8a02bc12102fe016c017805714f2249404884e70582042a1a0c1c501220484492828780ae05fa024c1cf07260e3c0938143152e0e24548839b072a27540c2820106e61ffc402914311ea0714143834115260d5c07485d50ba22a5454c8091009224921abc5830b1604821a0c1cf07260e3c1ca89d504d6049c3c5820107a615d416cc61509d20a7a0e7c393071e049c0a18a9707122a441cd839513aa06141e985b30c1616fc2e185bb15322a5454e85f5079e03a454d85870b0625bc54981370686078c40087e10df600bc01d8925023202b4050850b0015049e1c98389071e2a441cd839513aa06141e3861b024e170c2dd8a95153a13ec27c84ef124a2a7c54b80d303ca200c58592270d1e2a8c0b4c7330f01049e26c839307120e3c548839513aa06143c5820107a21d2c0e7816918ba1e5c2ba856b0af22a4c54d896f09ee024c0938a9482d313643118a91073606143c5820103ca05a48a187c70aea15ac5498a9b029e13fc54b80d3124905a6548839b030a07940f1802309b2073c290878b06e6071403480fb0f3e25bc460857902d2080c46886bf0e21073e3c58201153215c430a826b01f604820a1c143039d0ad61c98389071e2a441cd839513aa06141e783db153a17f455181ff8e52081425b859682870e3c1c981ff15360e544ea85bf028615ec54c41cf871e0e4c0ff8a9b07122a441cd839513aa06143c5820107a20ad454c81210ae2024c07d81310092073c49242b5871e0e4c0ff8a9b0f160f441e783db153a17f455182b50af225bc2ab8092856b0e4c1c4838f15221ca41cd839513aa06141b983d305b20ad410241ff87260e241c78a9107360e544ea81850f1608041e8837307a615ac1a087ff18ba09ac8a18357038a1bf43cb80891526138426d8925152a04640ff85d50d850d5e1e983d1071e0e4c1ca89d507122a440c2839b06822004442856b078e16fc2dd8a99153a050c30c85870b0625bc5498137081a151437186e715461ccc3bf414387260e3c1ca89d50b762a742d9814301d10d062b5878b040207940f180c901a604c409b892512de045c01780571526137420684330ce2212c2df91a715310b6610088ef11ea450c40287ad038a0794270808901921e420a1c39307120e3c548839b072a27540c285f30bee2a6c55186e705b21ddc47a880503c604c40a18137151e195c4b742d987260e3c1e982b58d1e0a7e3518a9e850f177430085f50bf62a8c54e8a9b0e521b9c3b941f98d8e1c7a093c13107260e241c78a910736078c3ff914304d6317426c839513aa08041b985c3038a0244492850109fe13d454f8a93152e1e3437e8797153615d42bb8aa112de1b1c2ae835680ab06140c68a2b153a17e40fc404986e61ffc8a181c501122004431826b18ba0e4c1c781270a4204841e883d300aa05ec0bf805700922a4c2b782870c2a1e3454f850105b20adc3b785d5053e12a2143c393071e13642718a9503ff17545b184a880ab18a42c6858b0b0204645508a93153601543c58a790dfa0d0454b881f21e20ad454640fb95220e6c0c281ff07a20dcc1e981e303ca04c4064817b02ee184c04986290aca162c5508a9b15261e2c0a18a8f01f6249402a811514f202241a081c50fea0a1c3fd8899078a1bf438782b5152e1b8c3738a8d19022a8a07dc78b15220e6c0c281ff06e603442758a8d0f8e450c0e280fb10860d044458a788f87138c3e39143038a02240488791822a24923b7c121024e2a543ff8c5d22860714044811900ae2a1c54984e307d215bc6168796824304844b7812315310486093812112e9073e0ff84e101a617bc0e743ad875a07ea3b6c9dd056d1d3e2e784f701d11bde2e7894b09ee154c07443578b1a0d5c38f46f18de21dca101c2030af21eb2292c6f7222513b62768524853f15bc2908425005e0f9c008842f080e0a7c04691408e8713bc8b846fb826e05ca377c6ad0aaa147a36ac52d01d11b4e31a8b4e840f125c103438589ea3aa20f7c07f03de07a4075827d070a0dc2368cab90ab6131c2628519120a0efa34dc5890cf713c40744631a09e0bbc80e462d9e4e3c1c1778f5a8c4f3c5c30fc64d1ead182673781f88b5f0bc47b7459fa02a193482f458f85da38922bfc2ed16d114de014814488af178426d84568a4b0b14084403382ba058c2c380328a0b023431d44cfa32e1ae42ad81dd0a9e17d41fb8b130b3a03a21ddc4cf0c0a0eec5ab8782899f18141dd84618cea1e021fec36716410a3e14782a504e90fee86782ef1ff50fe6223840487bb17ec20284ef07b90fde28d857f0a3d0f963548535006106ae31f8405093606aa018c0310a350f7e31b86b90ab60362018c0311b610f760188ca287b700c475343d78062273a1eac0311b690f3e0188dbe879b00c44fd43bf80622f6a1cfc0310b3d0e6601888da869300c4669434780621d0a197c03117e50ca6018858e860700c46ac43018062210217ec0310e9d0af601889f4854f00c429b429780620a5a146c03105190a2e01882a684e700c462442718062336a133c03119fd099601886fa841b00c467d420b80621b4a104c031068d081e018839e83cf00c41fe41dd80620fda0d5c03107c9068601883dc830700c41eb415b80620f3a0a7c03103cd04f601883be820f) (q (ReplayFast.packedGroup 6 0x170c28180fd87260e3c55080490c360f1c54d83c501c715ac3c6804909b2188c1ca8393071e2754100838915220e740a140578f1a012431186c70ebe0f44024862903f21b8c26c839507260e3c4ea820107122a4439087330e6e45645518659073a2a4c2818a9b0ad217a43b988f111ea22143d685410b86103454a84ef152d01261c78393072a27541c48a9107a20f4c02485b30c0e18342df85bb15322a7402b8aa3073a038c55085850d8e03a40fc85f50dc62a5c3518a9f0d1e45144798b0b0d3a0b0c4e08a790e6e196c8ac40e387260e241c7805715460e544ea80490b762a742df8a99079e183c30385b306e60f4c0e78a2b0bf203a42c1858712de0a7c070c34315262a6c3738a91073a06a40ed88c7058a0ae44758925151a4514070868f152e1084634405787260e3c1ca89d5009216ec54e83c700ad034e1e38393071e0e544ea85bb153a015e2fb816880930e4c1c78049072a27540818aa102122a8c02b80e90b1a03f202bc04901a60e4c1c7805715260e544ea838915220dcc1e985d50ba2172c54a8a99153a15bc0714109878e1e043c1875d0e3203a2081c393071e015c5498103153e13a402480d3072a2754100838915220dcc1e3857502122a8c09187810f062a743ae872f0e621b8c0c680e9169604dc2548089038a1fd48a188990f8e17c42ef896f0b022a6a09bca91153a06341e387810e421e0c2ba820106e60f4c54a8457152e04dc3e189a71b6e477209bca9d0bbe179454d8a2b0aa215340fd89a7099904261c9838f00ae2a4c2ba804901a60e544ea838915220dcc1e9810901d217542e58a9501c62a72084c393071e04dc1c48a91073a015c549857502062a7c274804901a60e544ea82010c42050c0848a9a828717a437387ad11ea23443b9870b0e421ac43af413787260e3c02b8a9302062a7c27480490ba20f6c0748a9b0b0e17a437386ff12dd048e2e587330efe0de43af409382aa024a071c4e30402063439484570bc61f0c54b861501921fec13584dd038a28ac04880e3124904262c0812082070f4c35140fd8b0a0482069c38f07260f1c3c687870f162a7c5518aa101a6195438c877f0e5e1cc431d40d3878e03a43ae878080930e3c1c9838915220e544ea81730bba015c549820106e60f4c024892501a628ac1cd80fd11ee040c16c838f07260e24548839513aa05cc30c861715261e1c55181070bee17f454b81b51536103420e8c32820718642ee839307120e3c54883d10ade15d42b48a9915422a6c0fc85f30bfa1b8c54e8aa30e521dca07ec37307a61fec13581c509ba0224064811481a705cc10085f90c0a180c2ff8a9d15462a5c54d87290f0e0e7437e883d06c901261c7839307122a441ca89d502e6177402b8a9304020f4427580fd009225bc2bb80d31456181430185ff15462a5c54d8787081a2bf2069c6190bba185c1cd810301a62a5c08385fb15462a6c3c381372445040e0f2880318ba1eac3cb83c3021101261ca8393071e27541c48a9100ae2a4c1e880fd09d617741008123145603ec081880300921eac55084ed02122a7c160866114f1048e30c85dd0bf218142ff8153153a2a8c54d8a8f0e521e1c1ce8569117e1bc2081c4eb0c32177430b820101a603ec54b8c5d020e17ec5518a9b0f0e15a43cb40fd8c32033e017803b02fe25ba02bc39507260e3c4ea838915220f441b980570246249414380e902e607fc0e2808901222a54067802f02fe1b0c09040cf86e60e3c1c9838915220e544ea820100ae048c492828701d205cc0ff81c50116033c2ee83d302062a8c3028a2b0736079440187ab01f9040e1b9838f07260e24548839513aa080402b8123124a0a1c074817303fe071404580cf0bba078c2fc85f514562a5c081814310062a843d584ed0cbe2a7a0f1c373071e0e4c1c48a91072a275410080570246249414380e902e607fc0e2808b019e177454e87290b2a0e4c1c783d3111a088c07ec4ed053d033e07485dd01fa078c51585f90c0a180c2ff8a9d15462a5c54d839d0e52033c2ca888d10ce20f447a83630de22c3a0f1c0e90bba0e6c0698a97029e041c2fa8a9b15462a743c387290b2a2234443886704d61e5c47a81e30a7e1dca0ffca9113aa03a40b985dd0fe223ac443833f03fe28ac0698a97020e17d415a41ff8bba17e43028603153a2a8c54b839d03fd0cfe3f8888718ba2a444ea81730bba137451585f90c0a0ad654e8aa30e521652143c38f07260e541ab89d480ab060402a4123872a0e4c1c789d506ae0e3c1c98287072a2754091812082e706140c68a2b0bf22a72091c393071e0f4c091811900b229e402b828712de0ad40b9853a856b0e3c19f805701d217741ca839313aa08041e986b10d8e14d455084a90f1615e454a871111a21eb4272829e82e70fcc234412380ae03a41c78393050e25bc04484db005e01640868a79067e2b041c9838f06e60e544ea812315320e2454883c700aa07143f887f511d6317444387e1056a28ac2ff81f3153604c42b68172856b17741c98389071e2a441cd81e303ca04dc54d85fb056a2a5a26dc057050e0f4c08b84db01d244c4229855309c1136e02b80e900ea0e3c1c9839513aa001c06284db02411386424845289bb0e6c0f244db8dee21244a5428787a2162c1434057872a0e4c1c789d507122a441e883730c42) (ReplayFast.packedGroup 6 0x18d436982d70cd90f0e0408300875b147c28e839d8aa60e6e29880e8870f01ac237437386c201cc2c9836f88be21c443a87eb105e23a205fc0bf16ce0302153c40706f213e4153436b8c7e10841ee841e86cb2c4c8cb811d099e1ae453289f90b320efa0d5c0150355023e32185350d521004047840686c710a4010841908be14f42c883ef0a4214621abc7dd028d0d564a8804283a71db434f838703a50d061778b0e867f057c40987048627173c074418d89ea063216cd16514d50b163258d828587324c50b42b980ea30f215ac64b1d9504d6034813480c3096c030429f80e23112143c5f923dd09ae034801b01f218bc3cc4223800e08162ac82038a3e080628d8423162617d42e3920f01d107fe356855905a107e61c183cc83cb162438f41098cda122433440df932a2f4a052c2ed1299028633987a680c308f4226801116c611a4052806109f6002c06f80a10211078e02290f683b7005c32388ad04520b9412184430e92148449041cf8bfe180c4cc41b5837606cc1c38cc48353122c642418d81ca26ca0bfc4b70906468a0b9c0ed070a03d20b8c087060105b62458169850a22f20aac1b3075a06e20a9c591034d053628d859102d9050e04191eb0b5a19e41b780b5037104de041827b04f20dac1b38136824718dc2d581230a3d032e31b855d0195042e345810a826f0a9406d4127824e3d2c2ad90b4824f15642ae8f38824718dc31a85ab010a0f5c28e40d98c6e036428f41218b52147208ac38316a5042e26f84bc82130b2c08a41058bea134a081c371075609e207ec4b700e202e2071c6430d5232b2070c2ed0b5d024e29880d30126106c0718409195a001431c80e081f70c4c58740e38a62024c069841b0c6a18dc28e800901c311dc51b40d38806100400380cf8c6e1472049c5170a3218dc62b409188e211cc31a80050811015e31f912712860d545a68b5480ab15f4074404986aa036a01dc393071e0e241ca83d106e60f1c54889d50402012426c862900762a642df809300aa249428084ff09ea13ec54f8a93152e2a543c683e9024205ec0bf80cf005e212c338843480ab00ec024838f07260e541c480f7078e0dcc1e88a9113aa024c54c85bf0c521364100812102f605fc0178055153e13f427984f915262a1c54b8a95018e0fa40678091175e015c30a405582420f44314817f005e05ec09883c706e62a440498a990b7e1364100878d00aa024454a84f709de2a4c54b80cf0f2e317444180fb1456055454d840d0a85033e2f385ef153605545154055858a1e3454c85bf0c361364311820100ae042c30a87c9228607140c0818500aa28ac0aa814d153645cc2f384c1152d024e54c85bf0c5215bc2b885730ace2a4c550896f153613dc27884ff09fa149454a8a97124a2a7c551868f019e0d040c280931455033e3fb8b0b244d00ee024862907260e3c1e8803b153e13f427c8a93019e15d42bb8aa112de1b1c37081f8819f0e541c9838f13aa012401d8a9f09f22a542e18501124a02442798a9709fa2a4c31484d907122a441e88373078e033c02b887d01c221a41f3842f0d9a103406940e1878e0dcc1c7839307122a441ca89d50092136401d8a9f0a02249427c8a950122170c1e8862909fa2a4c067805709e62a5c10089370d8e2a843c586150dfa1784069ca9b0a062a7202bc7fb0446071408280c900a900ee024862909b20e541c9838f13aa08041e8878d00ae2a742dd803b09f613dc277892515262a5c2f080d3153615a4206883f10c6033c21940d387260e3c02b8a9d009200ec2778a970bc213dc54984fb124a0e24548839513aa06342dd878d0c36136410083c701a62a842ba87ad0f2e22dc44392270d1e2a8c3c087210b29034e1c98389071e2a441ca89d500ae2a74024803b09de2a5c2f084fb124a16ec3c6862909b208041e88373078e07e429286e30dea2a8c283855d073a1a3c77185b7230e05c44b7403b87260e241c78a91072a275402b8a9d031a16ec02484d906e60f1c54a80d30bbe17842f28a9b152e28ac27a84f1124a2a4c04882c5038a2cd43fb80c90f561adc085803b12dd034e1c9838f152a0e24548839513aa015c54e818d0b761e3402484d904020dcc0708aa1024e28ac06989250122038c0e2887b1535034e1e3838f07260e24548839513aa012430d878d00ae2a740698aa3031a080427f84f515262a5c2ba84570e421e02071c78d040202440e28b35228603243e38a850af225ba070c393071e034c5518057009218a41e883c70d8e07e429286f30c52188c29d851f0c7e111c003840481a70e4c1c4838f15220e544ea8057153a06342dd80490c520f441ce87290bc6034c55081f90dc61dcc47788890b29034e2f1839307120e3c5488729073a0e544ea85bb0f1a012426c820107a2049c51580d311ea1eb4101856b12de024c54d40d38ee6081437386e90d1e1a4454d8a8f152e2a340758c0e80af01241ca8393071e27541c48a9100ae2a8406987210e662a8c1ce80e1152a170c07185031535038626c84fb09de249454b82c50bda39a2069c0490c461d7c1c9838f0092040c2778a9709ee13ec02b8aa10f1a18a430d862307120e541e88373021216c428585350a06128c54d80fd1cea45ac00685e7036205fc4b780d301c22a8a084c10308ce1b02081c393071e015c1ca89d5152a)))) (q (q (ReplayFast.packedGroup 6 0x5140978187060e051431e803515e204948b1818f11c63524121823d023a09fc01a81810c6a001c0048f2f050a376453082a504f627c40a489eb0c46045a0c3c145030218f432080350c6e18d4004823f1d9a0904121879504b2063457881fd05da0494028880f084220bc0c7847906b22984155827b19de036c2888391030d063e1ef8f32831b190401a808d025f3f8c77d812f08e90516320803501463f5c0a2829d047a090c051863d006a4184531921f102208dc74f41458146051401a8a631d3d05963248eb8828b00d4046802303ae01bc3e284ab0f32000c89791651012035c07b818d047e0c1c24c814502ca059c5268d8a831b18f401a808d0c6e18d41218795243e107c849417b8556036a0a4c00700121432092c035011a047479540a38c7a190401a808d0c6a04c408f8051024a052484982f31f2a05ec1838311204627dc11f82410146362c25e82ab1d5e07cc0c7417b806a023431e90931f2a423c17981310c6a001c0048b4911ae2724415883104fe0a1412191651c5606346c582730b4e29c4086845102f60f4450b42739f2a3abc11bc02324210636098801d048a059c81181450146075c7574149824a047c098863d006a18dc31a8009029219643ca84450666063429e85590aa6106c16c827305de2d24471882b04fe459433e8d4f1b1a01cc13d814b05462cf469081af1ad5063601a81250292111432c8441026205e4320863d00a208dc0c68d9321520b6417681670dd6261a0c6c237084600d40928149088a18dc32c86350f2a0ccc220813102f2190431e8051023e002417788e304fe063419689170c062cf413d418d8c6e00d40a486590c6a1e54199812516921114471827f105608dc211811f0262001c004823f047a0a741d8818d06560f4450b83291bd613940518dc0865304c401a8635050a2f9c27280a31d6508de2118035024a052422286370cb218d43ca8333088204c40bc843f0c8218f4028811f0e0a1c041da8601046e32441948a6309a508de098863d006a0c9c1e884310a0e364c0b38245046d141e01a82ef139209146c782ef006a18d4003800911c6272413f8285048a344450b818d04f110c631e80350c6a001c00490272056238c13f828504f2382c0c68a1686670c1c1888315047e44f48164149823e04c401a86350842107c2ac84ab02920c1c18a824b04823e7c14e80a30f8a3ae20a4c125006a18f4210853d0ab2052416c85110a8e107c5a48829101220ac8b280350c6a001c00489a104fe19f46c78b2b04f234440c681a3060602f4277882685b3364c854801d02ce0c5417688a28293108428385590a8e0494320863d00a204c401a9163065a092c0a482d884970c442c3414985de00bc210853d026200d40468b491a9226845668ac91056090c15d852322ca271c218816502f621a40a48333150200a412541258c8218f408f8035011a3f8c7f48f6505e2177c7e4831115f620ac4189165024a10842ac86511fd504963eb84451abe059c29b81250251177e01a863d0c823fa4178811f1eca02347f186370c6a458c6af801d0bbe108c21084ab0f2a08fc11e8307053a2c3c3e280731cfa45e47f245df82ce007429e85591fd60c543ed8afa85b318f401a808d2126458c41a82ed1a9240ac29e82df048600a441582d9138d126603784e50f3111e624c8af088eb19247f54273883e18d4004842308f209cc23a45dd8cda2ea433345cd8b3203a22e4c48122660fb429084250a49035638988950e0a0ed406a45c38b9209b42d845bf864a058a229c7130c7a0ddc33684fd08a516ee08e86d086ab00741aa4489823e1222023c11b008d028e03f80a28b6f01cc31244cf823a133a071c53501c504863578120851f01e414745b38b921d0a2d7c0151acd16b62fa8de08b2f004c39e41a5801e06922cac63d1281077608e81dc84471ab41114123823e048a1efc11d07bd163e2c1874e89ff1c4c352863d0dae0e3c4a0405989fe0164557435582ce0d522c6c00f09190de6003836a854f101415383790e26186c5c48ee68b13192c7c64587862a40b22c0c65d00e215e63258fb08ae3192c7be456f8cee201a2b6c2ed1d0902b627d84a5093e02b4203456b974a199a2b2c2f10ac915a64858e968acf0f8c83682f31fb11596176900c886b139c21a82f31bf915863298e368aa33b2475984831b8d15367be864b1eed15163268f0287c70bb41f145438306313a2a0c2ed161d14fe2fe87708a4b2cbc45d83788a03257c17044ed91aa4462191c3ad0b4a03a218fc323063e036a275ca5d066113a633985a908e1139e178843489cb01bc30e44e3810e19dc35685590c760ca451d84e30b321c52271c559098a1a6c21044e18d5a147a26ec46916c611340998cb104c202cc032834f869e469a26dc64b1e25136603a810d18f512f61a98176891316ac042846508e618e426284bf0a3a147c0aa857b0ba603a2237c75b09490dae21d836a88cf03bc50c80f088af002400283e58c860f920a1c0830286002a1dbc285090a2aca18cc3b718010ba63d6884310720ba418c444391221aea21ac58f1c0d10ce2ea8764885f15f427b8555165e17540744403802e0e621f9c49101d10f7600285f50bf203d21edc007064a0cfa1b2c5610d5a0d9443243cf8a6a372a1e6c4bf17410ebe3828703075e17321e2c3d9169a) (q (ReplayFast.packedGroup 6 0x5320f9c13103ae07cc52f43d385de10c201bc55b023a00da159c3d3056502fe03d80be855f047c1578464874f0e241d343cd8c8614d4367814f08010e7600a80c483e30d84170410789e2041a0b1c4c1093103be0b180ee806704742ab81f10065024e04285ab08ca11cc4708488812316640498090867714c41ce854306460fdc20e41638a5a10e42b0833b080103be0b183cd08e20dfc26280ee82c7034c31a863918ca14b42988421086e1e140744037806e058a2efd07b0e9a41ca2ecc1671b51173608e80328323173c36a418383060642275c76b09d516be296837e871f18443b2838f15f1169e29a86a90a2d15ee28f85190d522612236caf9196a11b220dc497010a047c0da439b8af60e6a1f9d0c521721d3486040d38b4e154c2a383f3097e106c1ce837f01a5169e5d085530a8e0fcc1ce837f012111c61e6837f08e10b5e0a785ae82330b5c3318bfd083d0206040837f01d211cc17e862b023e0462244c4c70911144e01a85128b0f03a431f8582819f14c406785838a62127229fc67512ca14fc39f4577886e10042778ba08adf443c29f8c988ad710ec31f856a8ac3001c01a840689d30fcc29884e90cf61012291cf1d1d42075c7c345078876023a08cc467023247a41e591b287e712541f944d7894e1a3425f837e8597156429f40ef812603a2026c2b700fa135c07782cb0099054e432855d0a42054c27043a990ea141a0a6c559029a027a1bfc5a10b990c5e18b814a85370ec41d483cb078e0a6c13a435585f2036a15dc59514722cba024c2cf00910a2603980711b71087e10f86510c9a392a10fce170c92384a06cc03501b1077e29e814a830f38841aa81df1a2a061c70880a505de09144e483110575061e11780a506aa0bbc10f895b0f3e0dfc720818700de048c6f8421f845e077c68a801b030d077e1448359014a1ac431a821f06aa148c708916313ee38dc183802b1342077c633452386aa148c10f828906b2029431a83110546238c0efc06703bd14de0158b0e843f029429b8ddd0d62458c12d8e37144a087a29bc2bb1c210a262b785371052202441880350f3e158472080711b8e0d5414483a28ac318d40918df100de061c6e38c8b0ac115be29b856f030e00a415d456f800220c405286b1004a006c1de8e111a2a458c71b4537814a44641aa452386aa0bbc052437f80e2061a15dc6531bba0f7c71b4289814a18fc717852905da085c13f81fd057618d41078005003209ec017835922321404418882906fe1f5c42c88910512237c1f786bd10460d0c2bb8899103239ac3874511a266120446644278d5a0fa606a851e879300d42ac80d886ab1904701421f8c9e39220c3ce1114c6371a052c03506aa15bc03c80a50782160a052caa701a246dc0c391b1004e02941e480710f46216c43a8861096600d41b141878a22160c1f483550ade02941e480d1236e01c42138aa7159e0bb410f81868a230d542b78035082f01e41e043e986aa15bc05283c901a246dc0388aa7006a01e41e0887f0b050d5605283c9154e120c1f4835523610fa605283c901a21c348db4355814a0f24553848301a246dc03883df237a105a13ec0710779087e00e847b21fe039c0c5827f07d206f41aa80f7018d03460688a63178d0346068802d236200a40c340d1814a0f2455380350c6e03442c190f90ade05f6241806d0f46333443a85210a3a16446dd40d18ca646c42138245006a03641ef853d082e2b3c0fe83111016459433e40a5824614dc04380350c6a280c0be80a52362322c1e091b7041a15bc25581bf04fa000c3cc87bb225e087c06887c5030d09f605291b10a22061e1ef8416814b02940168027178e298c8db40a58ca614dc2138bc7000620243ce882f0149034614e80d1240209f20bec5830b4e2f1c53191b70a4614dc0c3885b10c22a9c2c380350c6e10a422783ef08f61484253817d0a35169e2c18523084e091429b8427000620240fe8ace8a6f18d40918a0300de14da2cfc00d239d144631a8023005614422c3d1b10a4600d409183df01b2280c20b853d06ad02960528ace8b0718f46d64187884e1e940c3827f042e0bb45674187810e109c31a827b06b2061c567456f8c7a391a29bd1b714c6322c5e386532361148e31a801b004214468db8c8b2361143601a86370a171e6c3d1886f0a0f216c8ea40b381661ec207ac07d01e913262b784c1099100e62458285007224ea1dac3cb076913963208ff0899300d4004912b0b5e201c4828583093313240744479806a44ac24b850b0d1911d629785490a2d00d631f803486af075c037816706ae304a1a9c35302ed10c61b0874d0b2621b201dc03b0ec10ed616a8c7a872b399c0398e9286670ccc194c02906510cce1998e51003e345a199c02500460cca0faca8b03ea180c211435386a647e21c8c07319f90ce600d818e8667006c69a43298046007468e42d980e2028e00d8492811b0e542ec4035823a028c01a808d1e6109ce2718960846f19347e4408d814602320c7c0030f3e20244aa408d823a00d4046864d1e15063685386492159061e1768338822f090c6a440a38146045a0a2c64d1d1d04963269024822f00d42cf808d822e023401a812507be3cc208bc08d006a028c82f408d806a023408b8c16825f19247cf4117811a028c01a811f1f0902363208035011a) (ReplayFast.packedGroup 6 0x16a40a743d58622052a0e2c6af0ce62f3c31d80350389053e426868d07aa12542b0814f0a2d15fe08d912c8adf1934739452785da03ea248c79f10620bbc67b9118880b1abc282817087ab1abc24885cf0b52101400483d4880b16a41e78c6d07360fde2fe897086d71944852435f803e348a126c64d212104f600a8497100e093431f813d08090b2e408899085032c9c88f42638ca24252100c555130a145a0e2c12118da1abc2d48673013e154c0e2417782ee17120e2c56f0ba21d1c165873e82ef00d40b840e1823a44c206fc37d06d6037c100806106be0a041b2803f0bda01443128aab038a181c1ff826302ee0c1c1fb807101c1098e1b283ff047e05dc12183f700e2098a1fbc4d10f1e393468c897702ce26020e2cc33185e3eb46a88fa91cda159c7758fa500e2008c0e2437d81be0d7c01f837c86d708040c8835f86be0dac3014169890a05a21b5c60d06bf037c100806105022d541b58745002a0fdc283835e87ef0dec45a84c31d52056434c435f80ae2d543a284f31add0a0643c80de8493192c7e041c58eea2a0c073818b22060d6c1af82850502149c0e2824922a90df62c48f86867321d46dd42a985522f7a13ec2ef067105ae12d8c6122c61114915863d2291037e13e80df040216643178f651f323e84356855912c205ac1be8f850e123e74176874d1326230c35d40df84fa166410083650b020fdc06f85890afe01c43258aab1ce515fe325812d128a2a2206fc5e301be3e941768993128e216c45485290b923ea206fc5590be20544210857f01be3ee22f1cf870be23e2a1fbcf6b1eda0fdc2f14581840213c41b281910d5a195c32c85890bea2aac2c045f58cb2196c015850b0be9196e77784810a16113c3038b091a6119667d28eeb1f0e19642858071155639b232cc023003a39b45848d508caf13c43124609928a256a13ec59904fa2d4401a86088c5f0b6c7ca46099f3613c43258f94831f0bbc0c746078056009c726427d86ca080431786550d5a06445a8836d04fa1204304864b0c0d182631e8f871dd63ea43048e6d05de27dc0388023060e2c3a13ecfa51f16029413e8e70832315740c8465589e200d45a8462f9ed617c4312cb1d1ecd09f6177827d12b516662cc861d8c1a180a16ec81110620b72306c6490c9e3e9a2ccc2010b322bbc1b2860d1f3e3f147dd8f910c5e211c46086250d521872312c04506ca133c77a86250a1518be0388aab1ced189600e80231ab62c2473b461d8d963f0a30cc7350c2b156c8cb88351c1e00da308c25b1a0d183630686108c27006c3ba46118c923e6a306c2010b322bbc1b2860d0c923edc7de8fc11f1a183e3a682ef0a521802306c3650d52133c3248ef11f6e3e3418a860d00e239cc08b837a8c1b0114101853d164a142c6ab802304b60dec739460b862a008c587460597ea00da2ccc59904020d943028f9f1f763eac240836d0e1a39da302c5990c0a193c7ca460584020d94324836d0c0a12043034609806a39b46a880710036142a303cfa70e1a39ca302c64f1f49180e7d5864b1f7d1666577820106ca094c0ee91630c063e7c7dd8ef51ab600741b6859916b9180e3248f9b0c920db47de8f8d1f6e39cc177848100e2330c4ad454d81d210fc238420184020c2c2ff803f0a9917fe1008f750bfe0c2c7bd83f70a99180689987410d7d05462ac81508bff08041858b51079215322d8c6ad0c4218642d884748bef007c66e45f58c963eda100c201061600fc2f445ed8d5a18fc29a85ad09fe2cbc22484470866165465685cb00a9080618582011eca3e142f686ad099e15647748835062235346a745f1808a13c22f3c285101a084a100c201061617c42f343e98d5a157408e83e88be317a435684cf0ab220d41fb8f8b1dde35542f7c3111a99179e7b585e707ef1ab42ac804507ed0cde42d8591066d0fde1fb8960846708cc11a89c88463440c1188b0e840308042f4c6530c9a3e9a100c30b0d56477c2f48559008a080404f451190a622842e442bb89020aec290851123721d2c17282108af3157408e85790a3d17b63298f948bd319347cd45e78ca63d9a2f2c63d22b21c4c35581dd0ab22254382877b0e621b6419345ad8a6a023c0ec84010be6373a283c43b0c7e14d428387450b5a10022f1c64b1ecd03860708b0e8bc315dc0d045999cee01c428644fb8902091a26ec06d128911c62388420869f156c35c811d04010646356811d10ca0c9406584e10e0e18ec2fb873b23ed01966588b63069e0984234844d09ba09b40c884fb00c916562d381d90d9e22542fb815a8af3109c0f0873b1129155e27f82fb0b290d961b285791f4511c6238841e86cb0d947c444c1802e0daa1b2c3651ed2190426091991ef209548e8916f07320ec4111832b06961a4c67486688983133c35684c086cb0d942ac84c189823ed21b2c8351aa6155c1778b551f2e13047da83651dda163c7bc842101bf109406f458f848a0c444e445579f66155c7cb83791b89155e7d986a9040601147d745438c8a0d22278c6ad040913063248fb08933166c70a414d890205321eac6af0952129429a852d0ce60f544b8431389de0c4a244c55b023a1462239c2ed0f9901562f98054837748c40dd44718a8e0cba21cc6010ef910de30084d28863163c20f415d8c1205721ebc6ad0a3a0f5c270414d8d5a))) (q (ReplayFast.packedGroup 6 0x6ce0418455016a07ac33781b283d7047c27887350d7506ce08f84f108aa02d4469808300161cd4101855302d601dc21f8319083e197c25584f322d213d431e871d0cd60ff412185910a061a7410a881110e6116476881378c923b5205ac11f0106002c2ad834f08462c4c18e863909a6041409b81eb036602d4244466f8106047c27887350cde1aee31b86a90cbe2cfc30886b9823e002c03b85530b4a15ea337c11f09e2234c038808300161cd422a82030aa605ac03b843f0632107c32f84ab09e645a427a863d0e3a19ac12183fd0b22140c22f886b1012085610a821305ca09fc36f85b5018e00621fec11f0106002c6e58155003202d40e380db136a0aac13a407781d201dc00c4319810610fc59f841f0c6a13cc104866f05560c6412c83fd01b51ade2ad86078c0e108a350c7c120ad1a7e77d814b1cf91a760b28eb48d23192479a468f9cba1924730467b896e3c4a32bc6571e250eb68258649208d0c8e191859d0759181e58986068ce3156c589919716aa0474303466d8af6134a2e8c03f0ba1199e6a2801b1cc119863248f5e8cbf1c7c67691f28cb7351c13e8f5c8c5f047c31746598c92415a32bc6491e2d18be2ce8e148c4b156c5899197023a156c22a8b550c0f134c082857a8aef2d543a285350aa615dc26946039d1a008c78445fd8bfa347c0118d368bfb006c00e8e528ba32d541e6c7450aa60a648b484d309e60f3402b407780ee047c30b81c90b3a0552261c4c31741050e08f81428a9b1574432815f0a42299a0a4c10d02910e9603980de80bb19d402e8035074911c608e8f3c888b2f3c79943778a6a2d8a18bc425062d0b36839804520b5098e329913880bb050c02e41ff93c634141bb41e78aa615320d0c76d0ba6074a0bad22b088a0682068c22f0ca62c52026c1e9009901760bb805d0b0a18fc33a9159163d0176329817701be017430180730ba2098c35781dd040615640f3867500fe2d740688175003e194432685fd20c505d66bd8d391b2600a424840d18406156403981ff003e01fc2858175092203420ffc2030ab201cc166864d03fd079e24c81e708e10b36014865103a1098e2e8817701be180c039805d0cea01fc1668d8b20b2007c248909303c2098a166c0731a86007c357850b0599174602e86070ba21542306c27f09d9174602e85d10c0f48ac22288350343130c0d045d180ba19d40bb80df0c0643e45e7864d1c720504860453f8f4621d42418cd11b75068635784710ab206842cd85d10a7d180e0bb8ca1045e1abc10288b88bfb439c33a807f092117de177823289db0bbc27642a78c7a113400882a680bb05dc02e80df023e17622f7c0691c6917965e78d2a8bc3075450545d982ee01740a180de8b8b09fc67845818d5e133a2a8c64d0ca64242293d10d07e112be328864d2109112e39c907c80bb01741eac03516b90c5e2908560816312c489a405d8ca605dc058805d1222091400f86af0b0a133c18b80730f3e20441ea81fd1d3d0f563cf88110a1607f475243179cb217bc751405d816205dc02e8d231a4a01cc1178d250d5e16142678d211a4e0ccc285405d816205dc02e85851221017618b807301621abc0bb805d1d5e3a7c17682a3099e395202ec31700e602c43578177045e19d41ea805d099e05bc20b832d00a225dc25184af0a1612040148acb0896394a257ce5b1da615442c043d58cea0f547618141082e370a1eac22f03c22ce218bc0b10d5e05dc75e805d0b8907fe6ce84cf1a8107466d7850b1b2905d6328908081f7417c285907c8163194c07d817703a212bc05885850d5e08bc0ff806f004a1944376850b062d02c603781750ca221d43578b050a4e14f42ae83d50161149e012879f1022147c2fb8591053e42e42859090895f01bc65085850d5e08bc25781ff8bca07fa257c0250c9a149a0e8c0fb02ee12bc2ec81d10b0b1abc31f803f0876178429a852d00ae0cec3508bfd0e8907460bb86510d5e161433a81d103fe418a2c2c06f004a1abc28585850c7a1bb40ffc559013e07fc28d8629020a47b22c2c6af045e18ec37685e50ab2027c0ff851b0e76161438045d990f217622fbc51f1b8a164414f8d9d2182091490f45d982ee03ec30184af99421abc03780250ca212bc0eb879d0fba080c29e85590bb2051a257c6af099e08bc7a58d3d0bca17dc1798f48862f193485240fb81f60c5c0bb84ae8beb14f410144af8ca619d4012806f0f3a20bc35784af0bea01740f09159169617f43e790930a1602922fecf2b0a163cea2fac02500de1e74417864d0ca23d5c1ea87cf0a7a20d45e790c6895f19d43578181099e105c2fa855d10ca07845a584ae8beb0094037879b0f7a194471e90fd217903ee18b81770ca603ea293c52721a903ee33a806f004a1abc07d85fd1e7217d41e4863a8bfb19341ea853d106a42c22fac5271e9503ee012806f0f3a1f5409884cf082e0bb471a911f0a42146c07d8126895f0b444c28eab02b90c5e329831680bb027c2ac84af00ba146a18bc879005e01bc01286af02ee17f43d1879b0f7a180c26788350a7a156418b83a921fa17d218bcf21062e4202301c06f004a1abc82c850b20d117f665086af099e20d429e85591e3e0c5c83c45f59af6105c70d45e38c9a3b2a2e2c6511d9d0ce63d183388b3301cc03791a88b0300a4641414f8d5e) (q (ReplayFast.packedGroup 6 0xcec31c8348814b063405280d900ee060c03881d0830701dc6728329030507462608e8e8307047c041879d0fba04c41968ce508aa13040058d6b0496004c587816705e219f425191ab131a40ac29e8ef3060902d68178e8f016a3dd206cc07719ca0ca422a80a501b227fc083c0710729036603b80d900da01c46de80fb802632da06cc0a5090201dc6728329131d02968268e95014a02d47bd40a5831a0eb203bc077042e029406c80fb08aa0f840ee8183020e3c6a07dc1dd1e410366052816b08aa0f8407d8183020e050c06f8e9f1af62d7406c853d0669041e3578045020e142a0c1c45500e6050c1be410782d607742fe40fb814a11540a180df1d4a01cc22a865507c2008c84086490d5e2d7401a80fa814b05ac22a83e103ba1abc08380a51c9e34cc7808efb00e2006c32d40a5820e05ac22a83e103ba050c06f8073014a395469c867504fa1112052c07303ba05ac05286af0be2211c022850b102220c4333894d0c920bbc0c18e5f0c7a453a0c1c1dd0d5e134a052cd3f1cb62d7403880a4820f05ac22a83e103ba1abc083814301be060c0e88b5d079203647f5853d062a1a7a0e8c073090201141d4898f1e0a346a0c1ce830caa40245ae831503be0362083c73508aa0f840e8855912c210845898299020e060c44a853a83a3094c16984550286037c22c816b08aa0f843578b5d006a036429e869d00e6008c0a58315215209f40e8445980e605ac35785f1108e120402283a91062263c782801d1a5a19d45db85e485a705ac22a814301be195416940a584fa0292169c07304a60b4c22c8ed51b5e09f48714459862a256c5878a750046349a169c2ef014a2d7210bc21700ee11541f081dd0d5e11540a185ff00e62d7401a8603202a142c80d421780ee11541f081dd0d5e050c2ff8073042e3bdc7e78fc90d8239e210bc45500ee0f840ee81430bfe01cc35782d30cea2d745e7821685a701cc22a83e10d5e19d45ae8bcf05a60f24039902d20961b0474d42d3862a11d458782df00460b4c41984591d1d11d63248630842f00d478a8f0b1e220bbc1d4850d0f4a0ccc10b8417050a3752236c64708d9110e29684e8832f15d40cb43cd81a60f32220c06d156d010600e8040876b190c2d642c985920ed220dc5bb232d0f861bc8584878b1ab42bc438f8baa0e3a1abc5ab08350cd600d8356864700d45fc42af8b560aba048c49501210a26036828885d31ab423a405d841e0172100c33505d1079e08f832281d701dc22a80eb205e414c0f380df0c92415c2ac86db2099079e8ca82230cb103ae03b845501d6037c2c9836103ce25842558be506de21c45e58ef683cf080432b86a90c7a0d842c9807306de12ac915842303ce14cc2e0879d003a0f12100c81b06c2164c1009119106220b443988d90e5a0f843fe86951e250f86039836f095648ac53a83c59ae619246bb436f80e60dba075c11f01d609e6354862f0406079e2a381e681d74654111881b232a088c32b919504460cb408f84eb0882151c2a98aad03ce167402880eb21f248ac2558279205a385c241806d0a52149c22d427985de0c545db8ad315a220a43728723088503ae31182ef00fa291c00c83e1039206e41ac911909da20c413f885901d6109413c8bd3205909e618a864912f6059c6b940eb883e03ac13c86d3078a2ff2220c2ef023e01f441a842308422c4c10184cb088218e4074859d0a3201440bc85d3122e06e407583590c1a09e2275d19504460802225c36111361ff203bc45500ee112c1e6c03f0799112e5aa807687b318fc2bb421580ae15ac5fe83d90e3d08160398593226901de22a80770ab6047430341b38e9a18020c6c6ad023e081203bc07708aa063406f807303663a3474e8e791d2e0d843248e9b0ab2054441a8e9906661dd20d9c1b30ab220d419982151e3240bc82980fd0b22413402284e0842b01cc2c9821506c21c9433d9134842b3c2407e901c83671a8453983610e4a195a0c6c11f09e2275c08f8083103629cc0c681b30c721aa432b802300e21244100c79320a906ce32b802300e2142c1d6418d80e240b47858139862a008c2a0407788aa174439a845500ee037c30a8455027202e40c68e7b1c9e3a2c7448e8506c2164c27540b98ab21ab405c418d827205ac0c6821520250636100844b016a2c0209cc0730e6a06340d986370d5a1aa432f861102723ab47708e631a5e3b7c18a801d068104e603983b906c21a3c36186491a5a04e476e46c39a5204e476b41b388aa05ac0d9869d00e61a3c35d86491daa19bc69646bb9a523b44337c01d0cb70114285418d80e61cd40c686370d5a1aa432f86110d7619bc361865b00461b1e4ec8a888d8729dc843466f80e6164c22583610e4a19bc6a0827d1ea91aee03982011b2e419413e90aa831b11540b581b3031a1aec3618f050e72438432490e48d8719847ac46c19e0a116235dc59308960d8439284d30cdf19245138d4489a701cc6a08f4d06ba116602283a88897164c22c8f0501fa112a22ccf270c923c8a0c6c18d0403164c10083610e4a34e45138f308403417c07e8f1a8367156405cc96116260544082820109a502d61b0872480ef1cd422a811f09e2020c00580b511a607ac101855302d601dc21f8319083e197c255871d07fa16440d9877909e202e210ac649202102e603880b91601) (ReplayFast.packedGroup 6 0x4dc04a80c1038a04bc326811d075a192410684e31e2d0eb608f803500460d0417a830a872b01bc1b0802308e504be09780450c9a41321c0c64d1211027e2ac86ad013e138c28d85a1094e10748f6815a84d3193432c412f8c9a40ba04ac0c1025e025482f848d03e7011483e41e583ca19a204ac48d012a3a7c0228ea4812b025457880450ead025608f820b041a138c14e84ab0f8a025209bc48d018104be09780c1026e123408e8f31008a3d3209bc12f0182123408e8137008a09cc0b2c6491ea104de08e820d09c61a42097c12f018204dc75a848d0273011476841378182123401a82f5018204bc2468139008a04da09cc165025f03040e28139025e07cc7f3848d008a40120f9c269091a00d417a8045023e3c94037836103e64022134c48d006a192417a8fea825f07140608139025e0e041348045023e0a0c7db43818046123408f8f9b06830bb4037833b86c21f32097c0c1025e09a401a82f5023e00d40048677229a082c10685130d52145414e84ab084211dc3e28649084a11ec7e183ed10b22bca141c02300de07d61b0879f03e909a6011800b00ce124a097c0c1091a00d408f82f50416083414e84ab0f8a04ba09cc48d02723fb4022900a844b089410541398272429c02290e0827300d417a811f027219247e24139804601bc24940c1838a015c0608139023e047406f9153050609a48cf802300de1e7441786b305330d8440a42698bc63a4a09cc057018213c445c40c1838a015c06081391ffa3f6c7008e81200601a4134811d191a3bfc0df836104df008c1c0426980ae13c44df41f380461e2209cc057018207140f9811f01be166413481390eb109a62cc811d00ae1564356896108422c4c2558425020a0de41ca87c50a2e008c782829d0a42000c42d823d10120fbc1218e2d1276426209cc11d00ae04e42438f4682730cec011879f0272436c1b081f585da0b720f9c057038a13c400587590106037c0f984f100ae07d430c8f4a83eb015c30c83e683e713c402b833b00ce13c402b80230f3e09a40eb8083026207d429e8aad007a052c2558307062a107c11f824121aa436c33182ab04de0d840f9868914b109a610186a915e6436432490d28183015c8b0811d06f2458465b80df00ae03047f280451ff5030602b80c10842108c58984ab05320e5403780230f8a1e7c14e8811047a127c1218059242a068a060c00900ae14f42898395029600f418384ab047e090420f805904d2030405e84f7104d07160e283d500ae0eb420783cd0b020d021e6c14301be166402b84f1233e0f641e6440f80ae13c419d86af069e080c02b840b0286037c20786af0cea080c29e814b007a0c1c255823f0f2a107a207c12707cf19247a343d980ba410c09c9018879b3a4c02e8e80875b0f548b043959d620114764437da136011486643799e5a01147a243419dfe1764787433b9d960ca63248ece83bf0bc47e940dd8b2e01e401a800a8137156c41a405783be015c19d86ad069e0f3472e405786760ca404d805703be0374039856e81bb037419d4329875a0cea06ec6ad03be0374672803f06510cee02b8a0703bf03740ef911b0675077e0ef833b00e2015c012834106f212dc356834f0ab200fc89a8f370b22164c60b84e086f31ab41a7803f1e610d0602b864d07ce077c19d86ad069e01c41bc433b8c4a077c1ca4335808a103c2118f53095607420efc33500ae077c356803f004a0cea19ac1df08aa0d0402b86ad066a00944ec88310622193401f8afb21450cd601280710cb600944ec88310622193457d90dc83bf0df402b864d01ba077c19a836a83bf1944038864d004a437c32d8639004a01c4328815706b247644c784810906392206ec05703be017406e890c879b193402b40dd80ae077c02e83d903ba151422a809b01be01c4012805d03ae1e6c8a580dd079a00fc7f340dd80e2009425b80dc879b017435783cc87b3015c0ef805d12fd0f3603880250cb61934802430581be17d40a5414d9e36053479041df83be054418243418ab20d0444a437d895e015a0efc37d060a1aa402b845507b201c401286510c9a077a182c305075b115405cc03f01710c163128305072b0d2c02b437d940e015a1bccf4d1e620536022814c8697194430f43418ab2108c5898436867701c419bc64d20fa196c82f432980ae193435d8eb4860b015c1948651140a00a41824335879a2d52194c311095d0c16038864d05a742148738341201d041e22a8106842f162c0ae4209a23a08220efd0a50cb6437a0e8c5930ffa0d84438882f10ee1d520c6cac101bd060e8098af321d9042602291d481b31d34242868080ef1e8c19b913480af115403b8057016b339405a405781b201dc02b84c12029036606c805708aa19c478440d980ee3394194805701b227fc0388e8c81b3406c02bc07719ca115402b80b58e6a47441cc8223014a18148cb40a5a3a2095411e83b10c82234c195834b0211015e03b864116ba01dc02b80a508aa19c42608f0a814b01dc6728057016a02943128332816b115403680711b7a39444478394814b27fc3d1887500ae01dc0528f11209a3dec8cb84ab0ff9029622a80a50ce23942052cce51e2235c48cb854f111e12ac01b8e1103aa09aa02bc0d900ee190422a80a5016a0de4283803f0876005c2dc8bb10d8a015c2e784f9094a))))) (q (q (q (ReplayFast.packedGroup 6 0x27a052c2ed03bd027e26182150e8902565568439084502063b58be8807b1cd401c84c71916299401e922b0c72154c04040939aba487c6c24085823e09e401c405b9b1238a400e837480af120c8888dba8073024c02b808507be04742ad803919ca153c0748b13141e27e41bf815d09122d0c02d822a8127015c1398093014a15a404980a50701024e02b809500ae021c05c809f00ae09cc052830b00ae021c33b80390b56024c08f8123109e2ae41a484c502aa175c254409f80ae09cc043809f0173047406b409f8072015c04f8181014a0334149827f0172030c06086270c922092060c0d30182389c8408045091616344768d8681a701bc1b0882102ae385c8258045091616344768d768187029404f80c3028a414a066c0870cee374c5f883ab0566040a061c0a5013e09a205cc0a501720dac81440b9814a1924326902c814b00e405c80a4810b16ac04288e10835030632882388173088c1cc8038816f2bb484240b58456327c38d82fe80af015c01c80b5013e02e445c409f8d5e00e4320914e807300e404a85d10071025606980ef0842108c262826480a7053c636403d897e335a01cc095044600e41dc8039012a015c029803d20ea03a4791403d807a014c01c8095044603a40c440538072025411180b7095e001c002805720ea04c480e8053013e3e3205bc095007a00e43268007000a04c40298007044604bc3248f91013f0894106403d812a015c01c82230bb500e604a80570072027c765803d01d2397201ec09f007202541118569012a088c01c809f0262001c00280571d960c0474280c11db20c5409880571d96083410584bf098a0aac01e86a91dae0bbc47189c904fe090c5f8823f06e20f44195409f807202541118007000a015c04f8ffd201e02dc0748f02816f015c7fe8301202204c441080531ed9027e01c8095000e027c05b80c3044603a44c540c3812a00e404f8005000e02dc07f80e91e260334029c5ab0126014c31c83471572131406140cd800e0014778806f06c207d400d8d410b3e377c17681bf05ba1fb433b820b041a0e2c0e5819521e2033448340ff800e001418080e91eb102de02b86b71e8d027e01c80950446001c00281310046027c18080ff0622194487589970cee3efc42785ab0126048c262914d02aa1aa405b811705a503fe01c809f012a03fc00380050602008c098822321d641441418fbf0b56024c02986390d520d1c87384c515e605543cf80b7022f01a472540ff812a00e404f8023026203fc4108007000a045c7be85ab0126048c33b820d0c7613143548155209e02dc24880691c25045e003800501823e6c33b820d0e6a05bc7db84c509ae0bf47de874d1be60bbc0b640ff812a001c002809f060204c401c905301fe03047e040ff862a01bc0a5860b0a7a0bbc10186a921d1027e04a822300ae22e404a82230072015c86a83150262001c002809f21ae208406f873511a607ac0b582030d720c6421f865f083e18f427981170cd5027e11190d5062a027a01cc095007203fc1118a1081ff03fc01c80950446001c00283010c923ae477087350cee083426b816f057a3b746e68ed5020b0bbc3a6816c81ff00e404a822300ae0ca201cc0950072041407f8649044603a478341058c9a001c00280ff044604c43248fd50416083414e84ab097e13143e2803d03d63dc207fc22300ae26fa04fc0070d5e050c18240398c9a0254003809f0072088c07480ff0c923cd410684bf098a00f4354862d1eb6059439a874d09ae05b417e8de281ff025404f80e9000e0014180803904461982074c007000a035e2ad834f1626283c8cb8639098a106c2d5821706fd027e01c80950446001c02b840b0c923d2c093834f1626465c04f866c80730254111800700ae008c01c88b90c9219dc06b806900de385c7c0839f0b56151c907851881af088c002849102de4152061c1550bae0efc07485470a3100e60988095000e001401c8649041a12fc262803d03d6001c10684bf098a00f4354820b053a12ac3e286770046088c0028fc3092201a46fb873506fe0c0a060c1eb00a7048c04985ab040618ec28e855308c610c201ec2030a8e135c31580e8807302540298131000a00f406f864903d6088c4698057213a001c00282030a8e154c0b590d11b521ae418c843f0cbe1c7420f863d07fa13bc27984f50a0619ac12180391c8a030c17d8ebb0dbd027e28784231626041201ec0950446001c0028057007a14f410184230c7212ac10440538446001c00280570d5e0c04101853d007a050c06f403d804601bc0eb8539007a052c3cc885b095612ec2568307062a0c3c8979165083e08fc120909d19c6337c0a384250486014c14e83ef07da440c6d480d70b7a15cc07f8200812b030404a812d026e417c80e81f30ca2027c8424137825a0254060864d202a04bc022901a825f192404f9020825b025406081c5025a04bc8088fd1026e3c0c08e84f1114904de7428137023e265c7b64137813e25fa097c64d046e04bc0228fce825f13c4509412d812a03040e2812f091a04b409c8eb4825b047408f8137075a01141ca8025079a0d0409643cd823e265c7db43959efa0e5478943ada0523e6c4cb8f30826f414c7e081371eb1051632890ea826f0094037879d105e1f3c1d090e8825f025409b812f028a01143268e94825f) (ReplayFast.packedGroup 6 0x20c480781f104421592055c64b085a192c7ef90110cee021c0928e8502a23db41b08aa910620b8c0558f03062a290c807859107ad02ae07580aa82a319dc043840b024d053633b8126829704748a04145855a115c08e912d226201dc6e28159048104de0418677026d04e608f90f90aba21940f485cc81af1ab400a811f006214b406b84e10b4a161c24d83f881af155406b81aa80ef0ab403b40a983d20adc0d7869909ea02a426685a50ed9034e08f80d3232a44c40264137823e16ac1eb412f802a4582096c6430f51049e08f85ab109e119455c84d5039e17ec1ab857a824b19dc530411b8cee193c5ab900e807b0c7401e41198c7220c446e82e30ed21cb208bc07f055a095c1b38e650371043622487190bb90426034850881a744c40694103853a09fc6e9404d8106298c156804d119607a407683dd173903fe1ff855681df1e8c430887510b60d8a027c55d064a289402780e881d715740e180c1050e16fa027c04f02bd03a6356855d07b5035e223839a818702e405540c18aba138205cc6ad064a157419f40b7895600ac07a80f103aa03dc0a3840d0085013608d81a103d201f40da81d30802188c51b804c816b047c2d583ce8157193c807409b8e260eba04ac591079d021600d89d880ef05cc11e405b80da006c13585e122690116439895a807f264c461403d81b60aac1904039890a1a0a01bc03d0ab600e4532803d023a00dc278805b117100de0228455007e00e401e84cf0a9e465c31c81ef006d016e01e811d0ab600e453086390405011604d803c807f077401ec03d0ab21ab44b082230792108403b8a3b007e0544042403f807200f42ac84210abe2584356807714761a6c384805b079218ec278800914ca02dc332803f06f60b341bc837d024a0114867903d07f614a456340778caa00f202dc03d0ab210841e4822312c21ab45ae8a3b00b601dc042c665016901de01e83c916ba054202dc039007a15644b086ad07922d742788223232a12ac53280df00e600fc02d814d03a20cd479b405b807200f427889610956156435683c90c762d742af8a3b0842002434d80b7007e19941bd883514ca088c8ca80df00e6025403b805b0b2644d400e80291ad602ac6864077812a00e401e89610956156435683c916ba28ec210803f0cca0dec5328223232a037c039842503a203ac042802900ed025601c803d12c2156435683c916ba28ec210803f0cca0dec5328223232a037c03980b9012a00a419b40b9807200f427889610956156435683c916ba157c51d842100121a6c01f866506f620d45328223232a037c039842503a203ac473802910ea216c89a845b0b2211ec28b85210ba60fbc0628d970b8a3fb205bc6ad0e2e14cc28b85cb0dbe0bec55d83c70706118413a8707055a0c9a02dc05b20c902ae6bc8d4b1aea164c2948ee4813f06fc0c540859e6e428471988e710ea1eba01ec039007a021406080ab013e3c9c8109079005202dc2609062816f00e405b8e2700da11043d1908910ea216c3548109210102de00981e32101027e04284c1013d029613f90fa813f00e4042803d0182027c32880ab007201fc7849019202a382403680a51ad2007489d84410f4621bc80f885b0d52042480d40a5801e128480d409f8072004c3288095a02a078c80d4085807a021405b8085007a00e403f82ad116a034c7f08c392102027c195809520c50216328803d007202140698238810b021401c803d1fc22baa042c455013e021204ac1e3078e26d490487e304e9021601e8239007a00e403f82ad116a30e419583c7136a482413a87e300162b5c324905e807b029404a803d069602ac04240af801e01fc149810d0585021601c84c1005208bc32688b9214a437c2408045131e460c036821e807b0254052803d069608bc45c8029013e08bc057864d12fe429486f8db30902263c2c7807305de0c2c04290e6815f00e4014809f045e193485290df0902263c022806d21f2087a04ac0a5007202540608f170072412c0559043098233948168d770902011400e9183131e01b470b40ab9fc200e204ac0a50072025478b8aab1e0d025604a803d013e029482180eb0286037c03980b8812b00e401e809f014a1cd403f82ad14c20db4531837b116a030c0698c390c72025408c830706560f1c4da83b324120bec13a88b304fe02ac05784ab065e465406f80d70b22171c2e586df01d24364471900081d30dbc5f2836110e6060a06bc5eb0d2e1a245198ac303262af2052c651014a00e406b80c116dd035e05280390c923c4c5558f0281a701fc15688b518720a6c19540a58ca200e401e8735014a33940608179065a00e46728315013e192445c9029208e35cc240804502ce460c251898c819b004c49c40a5807a029404fc3e1013d02963248315007a0294061803d01d622e2061c03d007201fc156816b06f622d461c8243065626d414d83b304ea482405588b304fe465400584ab01be0df403980c3003a36ac0228d908187000c89a8809042637ba052c03906da050c06f80a5208e22e481482df090201cc6618830814b00e433a836d02de0292060ca610c6a01fc156837b116a069461c832b136a0ecc7188172813f00e439a84c308762d5404f80c103ce143c04740c18a0e027a05cd04300721abc1f0904b205a011410181750cde35da04fc0390e6a)) (q (ReplayFast.packedGroup 6 0x8c00e8d2280fb00dc0388073028639b201dc36d012a00ec08f845501be01cc03e804d023a00240d082b1055a22d41bd8a6918f6090c16480db01ee03b401580b109b20a5413a879f0f320e2408a88110f6a08440208092816301cc7148e230b2602c2076c07323963ca457a84b10b2613645279134812b0684643804d0d5a06bc01d407d8112013401d811d023e0ac41bd8b09029900ee0d0803b00fa05d4026837b0486052c0d080950902070c07690f90c96360c21487b9190903b61d182ad18c2006204ac1a116d501f60d0804d0d5a298c8a68c86807701dc026814b03421ab41589131007602546eb8e29055a01fc1bd8a69225a38847718d0f029a059c03e83bb022e03b44e08051086a38943a68988812b01b4898814b0562025479082ad00fe22d41bd912d060e05840a681d500f90256036814b006e12141bd82431276179c4088873034e1d3404a403ba26206840b2803b024a387a0b2c12520e500ee0d081c500ee01340a586ad050a072c033912d06a605940288a63229a41dc6bf82f30bbe059c01d898882cb059402641cb80ee2514408893b04860dea0e2c04d0296049478f416182c236020e1c64b1e4506d635681af806a45320a5c04f02960644027919483432aac03b41658a6a0592026c36d009902568f2845d012a420a026c1a1155601320d5c6c50b0d069e83889451e5106960af8bec834300dc07a419b88663322026c037009a307a0cac10f142d064e03b804a831312c43d74183990e419a0bcc64b1b4d05d6325907c829b01fc1568c7b070a3aa40a681ae82e738e40b6c6491c7905ae6ce811b8c923682061c0c3212103d608d864b165903b60b28503112901f603e80f501da0e1411e416585620aa41ff84ff01b5046e08d906a82c300740b38b92817b02f41c68a1682bf193c680415d8c960572025c04b1fe505763278f5682b3079433540d58d4a035208dc64f2109035628180d48187192484a405b90ea1a0a025c077006e26ac02583d5006e01dc025805b02363f8c0bb8fef1cfe050c7b380c3082e37fc0bf88751e0a3bf40c88f8e829b186c0fb40c380ee00dc0258d6102363f8c02d80c31cfd051608e80c0818700dc0a18f6706ba21d40bb8fef01861a0a02dc03700b502e608e80b8823721e402540d3878619cc264814e80b701dc025836d1355012e03b80371fb2012c069805b124e00dc03b8e7f1ff23d9c1b0811b006a047477e872510423fbc17a8ff6823701dc01b8ff91ece39fc0378361082e37fc0df811b01d609bc77e411b80ee00dc7c740d3809601dc01b805b1cfe020c0558fef135601c408f8037158244b40058dff1fc605fc43a87a300463bf40278f8e816f00441f2405b809601dc01b8b091355012e03b8037135601dc01b8d611ff23f640258e7f1816016c7f180d31fde19dc0558f6700de1e7441781f107c6192405b40d380e212dc3d188752346030e2408ff08157020c01b814c80b700dc03b8d610096302c73f8ff91fb2016c7b3836100de1e7441781f107c614d435486430b8216442c980ab1fdd016e01b80771ac2012c6058e7f1ff23f6408f808301863fbc2688a27096e02142c88831079e01442b382e106b21c9c02d81b915d237fc0e481c70ec5030e01b85ab0155012e03b80371ff20ab40258fe3024a3fbc0698f6700e6164c7f884810c92069c7fb85210a5230e406140e19b761fbc89440d3806e01dc156919502360062025c2ad00ee00dc6b08fd91ff2012c7b38361024a3fbc039859301a637fc0708efd06e6304c25587eb0f4222ca069c0371ff23d9c7f7859306c244a41c387e9003a20b477e81f1028a0f8a025c03700ee3584092804b1dfa007403b8037023e44c46ff8fef00da1e8c43a8ff1090a034c22e8591022d026603781bf01f244a40b0809882af190c24e8b2f09fe1d9208dc2c70c92095c7fb410980360422081c6770279030e2ab8ff4816f07847fb40ab8d1a213423d8497095637fc03488ed02061422054c9ab00ef013433a86af0a0a192c02681431eda02ac7fe80730d5e01dc7428027015202dc7f340778c9601340a18f6d01563ff403986af01523f9c03b8fd1005a02de2859004815321e4026407786da01363258fdf202202ac7fe804d023e04747b68def1e0601cc1b089f300560dcc0ab8e850f3a12ac7e887eb0f4206ba026c64b01563ff40268f6d1bde01cc4f98e850ca63f4403b82ad004231846b2404d8c9610b4325804d1fce02a4742864b0156009c7fe80710f3621bc1238481200902a632580ab1ffa102c0258f03005602a4036807681530ab43258e05058e193c12b900e80ef192c0268fe701563ff43d18a610c720ea4802404ba32a020c05481e90d3201dc025837a809b02ac3258ffd009a3a1405b8f6d1bde27ca05bc64b085a020c32580ab1ffa013474284b300e2009c20584d11fbe44b46b280b71e0644d42c8864f079e403c356805115ca059c2b28980816f192c041912d018501363258fdf202202ac7fe807f225a3594010804d1eda37bc0398361226a1e7425587eb033607540d7842c809b192c216864b00fe44b46b2802101563ff420582ad232a44c4702804d00da3c0c0b387990f361ed48b2886f016e117c3278591022e403a055c677080a192c7ef90110cee02ac01a811f023a3db478186531fa2046c7428aa91042) (q (ReplayFast.packedGroup 6 0x1b2c0b7906c802300dc0068011023a03ac07a40119f0e06fc750806f010e19dc78e8523004604d40ce80030b220d643dd868d04f611ec052400d806e00e40088ec7007e3af4022800d01be2b046e189f7060e26841428ebe801b0bb403983610b260a6441888290fda21cc4048199225216dc0de8dc308f601e400689d10189011601b801100723b1c01f8ebd1a460114760811f05da264c324885b11523b1405c8e571d7e024c02d8dc3118a3abc2e4917b1d85016e0368c40808b3af406f807306c20a64418882d14ea236472b81911d8a0204760403f806e004401c8ec7007e0a640558e6c807f19dc7638829112205bc7618ec10c923b143568b4b1d7e1b2c7574011806e00fc01c80850146004404a82ef00b6011429480b701be2b0471c8483132a0fc205bc3610b261c94060404580b602541778045016e037c5608529128e38da02dc05b00c2424202dc09505de01c402d80df023e020c89689f7060e030c5878a6d00463caa04ac071012a2b0408f8083225a035407090c11c720bb435480cb2171038689680d505da03843548109008a376c1e2816c821301c4011853f0a1638da070ce3b008b01140bf40d5a12633ac061409581be0d842c98725012a02dc060c0e11c7211c420b40b7896e274c225409586c21c9402d9091218211c405b405b8b260a7c438882f053100460518011218a016c06f8ac1023e020c71f912d212e14a404a405ba18a018402d401185da01c486486a900222b0408f8e3f016e425c06590be8023037c86290c90022016e84b90bf09021a0c43588750f763c1487e8f431c7e047420b4011802202dc664811d08f6431402d8f42814742dc0518ac10181028e06f834100463ce40c881a4811b1ebc8ed83b6810b00fc01b8085011a0b6405182ed021236742c980df023e23146c5899310ea1a0c2408d9a81470b6468982ed1b3a12dc4c988750f5e366a046c085006e00e46d1807100361e8c43a803f006e00e417690ff04fe42fc1428e3f00f2134486284b70d0611ec240867f212e0054664839d00a202345744085807e00dc1768039216e021403c8d990146264c03781a51186037c08f88c5215e423436590b301fe02c606a80b0810b366400d90b71c6a0214034883105da205414c90ff06b2037c13f82850106312c13d41099b3a011414f40c18182274c4d040c19c6a0a14857408580361e7c04285ee807f0e8401f40b19b9614bc06086ef08a6055412c85b5038e0bec108407d892e16ac091811f055e033c16b86b4807f00e401b803f00fa040c07480b1020604247d48fa502263e52092c72b2231044e3a682ef0a521b2c28088c306b21e943a841098cee01ec09340e984b627dc630859f02260a9401a83230d46453422886690d5a33b2058c36100de0424058836101d2046e177874d0a521402074c06f1b3e006c092407da19201ec33b807d00de049c7d6407d85de045c13e80231b463d0c08e859e807f046c03e803701d219dc0b784e7007e018471d8e2b0d9638da074c3a100d201f44fb8307006e19dc04380e914da050424888e300460a1479d41419e7e008c092c3e3022d03a64fb830700c200dc63182ef11c62d2414288310fae02ac84782a11f4901f601b807d0cee344c07481e102e503a601b8e3b04fa01bc6f6813702e501f601b8677024a05bc03480e904fa01f484940e9810e19dc6cf8491004634ec6ce811d01d21232092c67700d22d2c092801b05da045a092c6ad02d501f685d848b00f9046e01b8039023627dc1838061212e38fc33b816f219202ac1768afb0a520a047d6411b806e00e433b80871b46006c71f8069092243240f08b16822f1e7c87f8831157d045600a83e4821342ec3098d9a8163362c3099092807300e40588037006a2d4407a40b1807200dc7508fd910f241640b880ed20ce02c46be84171c3a41ac0bf886b0f7643f483440b180de05c483386af003614e41d49068813326b404c403987aa00e202dcf0500b501f671d8d9f13da42ea01cc039009700dc0254039806e21e40b880390cea01f4757908d1b16021408480b11c5504260428831194a0c1c8488241096e0a74084407d8072045403e40b180f20b2a03ec67501da01f475e8d991c6a01bc00d8079092205bc859407d85da19d403e80b1022e05bc7614117828619d408b80790236006c04282f6823701e43578d9d1b36142c011800b1a7603a6074811a81631ac40588dc3036e2d72058c675016201e424880230036002c69d80e902d5045601c867501da045475e8d99003605bc61190b2822b1abc17683f50a4214742c8806b019604546cd8a27217100e60b88039028603b420b85991b86045e7158e350d5e38e471b850b0046376c0c8816c8073094c01c4115811216643578ebd05da3afc065cce7075100e6076817102861abc04480390ace014484990b31d860fd40df84830a4214742cd81cd13ca1d4c4f384b7218100e6358805102e203b420b80b100723abc0a08ebc816338ac71a852905de2d744a38186807305c407684d10b3200e405881a480730bbc0b886af022e12dc01c84a316ba045456e86490196120c84a41178282424208ac1411e5503b60a1817101bd02c60448037028605c45a880df01d63af42cc8f390046063c74340958906149c0bf4039806e3c1401188750a7e424401c908e8127) (ReplayFast.packedGroup 6 0x230c3ea830d0612290406a84710275035632680e101aa12143d7874d01b20d6c34384df057d04ee01b86ad00620fcc8e4404b86c2012a088c47b01d1018e00b813304c232c422682910276018a05fc11d074502ce31c8637069102462268261026611a40598bba80a7191c029407da25614b403e8091092e058c35a85af022202fa0a8c6530c9a03f20a7d06920da45ec82c414b806e38e2076c01301d900b601691e6828300dc2a8413d806e367203ac07500260a5c0ca80da824309840ff813280a7053c1f286af029e014c09041358d4e14d41f28cc9080e04740a7826d09ee29ec252846f0b4e188436b812f8e26158a093c38f12961b5a091c01707c9001600280070601045e035833a82272ff460384a6821b020c235410981f22c7a081c037218903fe01b80d081fb00dc83540f98d5a471a07ac037045e19343298b15163e38e4241809481df1664144836481db0a5c114407b80f619cc10340eb806e2c7a074c5b7112e07c206ec02501b90386328865321790376016835e81ab194432990ca819f194486540c7802a06aa060c63f021902de00b846c8163004c06e40a982ba2c62049c02b0125029603b8ff2807700ec006404d809a0032048c5310121028e107800c813304742a64095823a054a046c313018d01a688a868280c314d40ab404f806e0034054403f806e064a010c0371df900462fc81fa801b003403b803f01320034008803f00420184034811f1582020c005804f05da256c3258e5d1d9613746e44069801a008406f8061032200fc325856d1cba0e4430440218042004403086ad001a19dc2828417026e00fc32580b11ce637247688ed70a52462a030c03f136e0032010c00d0042288401fc03f00c205d40064061804200fc006801100c201a4037818d15c101a601387a310ea192c82f84fb20e90186010803f0022003420580870cee049c0408b6b0cee01840378069014637a2030c3bd0c962304843816f0d96420a01fc00d002200fc04a806f00e2037c56080c0807f003401080110816021c33b812700c200fc0378069011a37c4051c16f01d10236034806f0cee05bc04080e91bf2044c6fa4061807e01bc16d40538a6216a402983f708850116041857e80430184008c00d0042270c006808d096601c4022802700420044162811f01de2daa046c0450042004400682c5081602342558f932321023608f80270816192c07a907520be1ab42d584290a3a147c290853d10b9017e33b805e808b0114010800d00220b1425980a3011a05d2051c40b0c9603d406b8e22808b008400880ab190e0032010c0a501460084008800d016e03540228a210c9e192c214811f08162c44067863d01863b44297851108a61ed4121874881ab193c325840b16223ad433c8ed104fe0aea05bc0a3004214d4006864f081603fc58840b18c9e358a052c0a3004200343258ecb0cee07844db40a3801a02940108011001a028c0a180b7001a192c008909b1b4e020c8668eb7016102de35480b7002102c6006864b023e1ac4205815f1bf6390c05880c38e261aa436b84ff1d7502de091914c8147047c05a81150c96390c03480948043028c05b8011001a24fc15a80c30041033e58880b91cb900863258d290042193c32582ef08162c4476d8ed100b6372406a80d71d69030e08f818101d9028e00680a3014b009c36340a3816e003406181790146029403480ce81af18fc06b40cf802202dc006814321ae390c067909b219a03564dd8a48819f004408f812e818702dc05190d2818301a45a240b78022054400640a5877a2bca01cc0691881004600880390b12003201cc039002202664e1800c807300440068099007229bc42d8c87058a192c82f8429156a41f201cca6f0c9621d483a803910f2421a04cc099001a004433b81e1187d02660068011058a0264537885b141229245b54099858a040c037802715521e7400188110fd61eec052907f1c4202648c940a59552040c0528b6110222caa052c02700de000c3dd8677014a04f471240a580de03e414287f88147192c00640858042345a01cc4b30ff9004601c800d0022028c32e8039001a021414c88291122003433b840b0c96193c4ab8b11020607847688eb50d963b5a051c07100d201bc1b2840b0cee0bb44c9864b0c3a230c6f981e102063ef47db86cb1f35012e2c991288023028c025879d105e0a6400840a3804e0d0401f80de8023004406f40398072003405180a500de0922051c039001a028c052c64b1db5028e0068095877a2a22008c2ed0cee004201cc039001a020406f804b092602163258390810319d4202404b804201163258d28807300e400686750d5e1414076403f85da009c08b403985da0034554895a8023021c87f831b220500360258037001a3a84008906700e200e401f9071008a2b046be801b0f4621d408f906b2322134451386830b22020408a80cf20da01442b3875f135241a2040d059090241a2022d06720d6464470e8083023e01c40058045225a41640bf88750f461924011906f009e3c72022ce1d1afa0234834403fa0ce41c47c38593007e38740228d7d082e0fac07e906a808b41c47c38593144e41aa01fd06720e23e1c2c981351e3a064407a4011815600dc00680391d4241c47c380111c3a040c8349059007e3c741f580eb166d00fe33b8f051186)))) (q (q (ReplayFast.packedGroup 6 0x14d42008499015a0f3c2d991eb0b46119c43280e0818f00dc06a80370ca6033c29a8b2f018e13fc003819a8257059c0958c12813f01ac04f40dd963e0372085c45b02161a12093c64b1c2504965ac8037206d048601b8fca80af40fc01b8056802306e400881b08237048408d9030824312e4259903e80c3018403bc0771f95046e25b9034823309548ce916e82231c7c349410f89620812084c0070731040e49f80371d8503f60fc8226810b024c0428e5680f72d7403d80f58c820032078c403001901ee03d80ed806e1f2a03dc01f00ba013a029c2512466089a002c00500f6014a06bc00d16ae0132065c069032502ce0398b40814728748778af8813709c4133827f08f6306a046c0371e1902060348ef68047009c0118f0c80d3083c07680810076028c52d82ad16ae00dc1bd86770486006478e906920ce01a470e806d127620446308a751af901a61078037007600640518b570cee419c52d8f1d06f6090c15882ad016602346be906d0ace487c00e881122062164039814f01ae3e1a00cc0a306f6090c45a830716ae19dc1078a6316ba00dc01d801900d2026a00cc0a301962c24107837b0562296c0a680192329032e107803b006e028c1bd8243116a0c1c046809b87c62722046c2ad1872298c5ae88b500fe023418f82950aae09d41d3809b042102361bd807f0d5a0ab452d810f05920b3c147869901e2047c0d681ed033e1474174808c81672b0426c4081806e01860238051a03a192c80b4047806e00e601c8047207e0144040903480a3011c8238039207e19dc076905300c2014481440618072011c81f867701da04dc0b78f7d209e0d8408d40478072011c02bc64b2061011e04380ed008e19d48ac80350601011e01c80ed0c9640c48198047207501463568b4a808f19dc04381e1206e1d3435681370c763ddc01a836107ae16440924039808e40d407680390d5619d40288b4b205101460769047090219d40a18f7d00e60254789802b0a1a4562023c0ed0072192c33a86ab008e2d2c8118f0d2066083c22a814301be01cc355867503c2456481b80350a1a0bbc065801d1c1a105c6b640478c961aac33a80471696408a023d033041e120422a8143074a025201cc047007240d478980ed00a240a48238f130056414c176805b1c26018406b904f07a63df2028d053208e00ac35680511c26015c31880ff209d015e35690470902414c0f087130c7a03d47be811f0a16030c03885211d2e44cc87c885b05da123c6b9405188aa05f4028811f1bc900e602380ed00ae192c81d903308aa083c1768039206e1d3405980df01ae05a470640b38b260d840924039a06614d40ab82a700d238347488333007101a629a86430186001c0594057808e03b432580571e1a40cc24080691d2240ec07e860f206d03fe29481b281fb40cc240903b08aa083c31e871302de0aec1428e0d01ea037c08f8427018643e42a4852108a60bb44dc40f58b260d842db8873023101a6038802300d1015e52a902280a301b402b84130671011e023845501da03d4814904720a640d4107811d0aba05146e285910c62413c4e080510e9a049457b8361082210547be8adb15d2169422384cc81eb011c82380ed20a621941f485210c6206cc827404781da011c3259032808f1154107864b20760fa42ae8865028a40dc290859105de1d340d981250d7e408c1b088c10a5a037c43980830afe011c14f8e9081db00dc07640f3849614da076c20f01c3013406ec0dd206a193c82840dd8c962ce206ac05d003e064a063c6430a6a030a059c6430a6a332420391950b6210bc2ca403390ca15740a280330b9a07a48fb402d8cee150a00fc037163e00b400f86450fbd00b601b802c80c7191406685970166018c1e58713013638c41d88a0081371a940fc809a80b3031c2ca402d81a2007c322802d0b2e0162063c555018d018e009825f0c8a0a5c076822d04ba0d5202cc02d003e1914131865300c6016414980b3019a0b940998b5f01ba2444038824d0f9a0a8c1b0864d08fe142c85c405980c600b400f8645019a0be4149801300f201649144063805a007c32280b3019a32a491482f9051638c406a806303f2026c58f40d581aa007a03ac64d020501661f28535023e101c02c8a1680c70a2c718829300260f2c16a82b900ea068c0e4819f00c5035632292290166004c6648535071e456c2034063893e13bc079402d81a200b488d8b1e805b194c031801f0d52193458f90b91c724314090848500da03d4016853f0ece047c7d3406380c60502062c48b183502fe148836880c7007c00b864507ca1aa466485350d8a0474136840716c6056c09a8127025e169a00fc037003e19dc084401f841e00dc326865301fa02fc17880ff003e018c0a08529018a18d427291d922f60d6442840c58b2e42e41f9860080c701e414980130c9a194c07e80370c8e2be42cb8ca905fe2c7c862838d01ae031408885e8803f03fc3268653017e007c01b806301a102fe01b90c0803f050432986510c9a03f417880bf003e08d457d883110521f5c42c88910a522f4c46f83f10d7a0d0c23e8196817f194c3268037029611042a840638ca6193401b801700c6052c05f90c10c8e005c326865301aa03f205fc03723ce02fc06e40d585e201b41518b5d0ca6193401b87a30f3a2c3c3e688751152) (q (ReplayFast.packedGroup 6 0x1e003800300ba01d2003c00300320bb41888029006e0d844cb84730b1e2684326865100e601ac09e827f1c72000c01b80d1023e00dc01a867717e207040a48ec4800700240038069004e000a004c02100d200dc0048193000600b4020805700e600640158131005e0f5401d803f1c3238443b38065235500fe039801900561e6c3f48a1b10ea012c826818920a500ee039801900561e6c3f4914b023e00d414980af01da075c05d8bc0805f006450d8875006a35c40178d790b2e34340c48d72805f0064015810f1ae500b60018041003200ac01a8007005a19dc0bb83491af234341b0806b14ae1f3441882e5066203e461d402d808200b41308cb105ca006401580350cee48a407c821f00d6026c079402d8082006465882e504c200ac01a802d245205dc7088117209900b6099827f04c20064015802d0cee03e432780c51c2d00b601a92288013008400c8069000600dc0178167005a003409282f1007e064c02184790012039c18b803a8013015c08f8f7b001a00d42c180a3024a00640988009020e48a42cb80cd052612f47c18049016e3df43a68275096203944d24043801a049401a8007008601bc03980ed00fa015a021c2f10032059c0158035000e304c3cd87cd0316039c3ee886f030a14840a3912b081210548a88056807f000c006812505e20064020809f024d00ee0068019006a001c58182430456327c03d82fe805b01a4001811f007600b401f804d1bce3dec214801902ce00ac01a80070352122c429885b089e1ed43ec87490086090c045822b05ca04a2026c429024e006401a800700d6027c8d08b02805b000c01f802d0083047c2b8402d852610a400c8035000e08a4121874916061ed4039885300ae292401681248077008400c8069000600ac08f8035000e3f247ba8c7518e200ec7058293045a0b94024822901ee090c02087b70f6a20bc3cc81f100e640bc0bb80568093047c0038009017900ee010801900d2000c0158035000e01ac04f81bf0f360b9417882e705d604ac3de822d04560494290827f04861aa410c8c1b012e2c0c36e83930b7a040421580490a560e5c40e8880804301a4001809300a1000e01b8003202e04247ec4003806e00ec0109033204631dc01b8fcb001a0494178811f1eee006409886ad1696446c33b903b00ae01941b0874d00e635b40018500807700ec17282f1006e001c061811f006e00d40038fcb1eee40cc092822d019a1aa413f8e0d037e01ac5ad848b013a14843df86df114e2c3201dc037004240cc01d86ad023e00dc01a8b5d229a40ec02b848100b100ee01b8c76804300dc00380c2803304740598019003e023408480198152021400c80371e71006605a8073010a00ec01b802105da031c04080190099031e02e8f4306c208cc3e640b5810a00dc23f403b816a031c01d80ce818f001c00f80c6819f194c78440858076194c26d401b80360212063c3991e1102a601b81b50151030e1cc8192816b00dc78e40b38ca6136c049c007004f0e6401d401b8192009c049801b1a7502b61278641010e19dc12a8113015a474407e8bf0815b09543349125226e0a32050c455011e21ac06e848322160fc42908cf3084a227c81985250a520492047c08f0d5a0372047c0570906023c01a914f2076047c2db8f76811f015c241806d08ba116c81983a923aa20cc42a8893011e453c81d903501ba1a2c06c8681206e1d2c39382111562405a047d0330c6a023c14286411f95023e241863b006a01b422e859108b640cc28e85210fa21a2c81a4005800a049403c829301f6023c811864715f2165c65482e520760bfc02c838d08f60e72047d0330902405c1788059016240ea002c0691f95000e00e8521024214a481188af08f6304c53a80030faa229c3d980a103b609fc343874d2076001402b808f2069028601b9032811f14a4290801d0f4621d400187b314ea229c60987d502ce192c81180691f960cf445781db084a11ec13f87490086116c3419033058212d4085407b8c8e005c65a834d06a219a46828ee680bf44dc3344051806e0142006c00d0e421aa43218535006e0284096805f03b237142d38c65023e01a40c9838f015a170a02fc0b30142003439086a90c8614d401b807b00be185c30d85f3011e01a40c9838f094a02b68ad922880f70034390857d0a9601ec1da405f80be00dc2b1811d024602b2059c0a100be14d401b88af01c1028602f80ea80f7017c35486430a6a00dc08f862f016a0f941e7851b0be6158c314857d087a100202fc5350c860034390805f023e030a02fc00d0e42017c2f64059a02e03a47bb40558166015a006c055001a031c01b8403007601a47fc4055818e003400ac037170e40ea006c0c706ee028429a91eb0c8600dc02a807b002a109419e808f0ac2100406f800d0b22045423d8057178202ca00ac05900aa03c402a807b00e2005423d80a1006e1b243d188750236116a00ac05500f6028429a91eb006e332436780e3115e005429e859101be003402b86c9016612cc20c885f17c9016602a80a101e2015a02ac055002a032c1cc805500b2030601b80dc80b314d43218015080e332427b80c100b1032e01b80ca815b013406e40558a6a1aa43218037026a001c1e7851b093202b42238054816740cc70680b31f9502b63218037026a001c00b845701a6) (ReplayFast.packedGroup 5 0x3c5af8677000608bc06e864d03c242e46ce90c1007e00d42a881051c71003e13180028017000c1318003048a194417681fd10221f5c00589c90b1e193418380991e79002e58280028013194c00140058c9a000e001800b0195000e0088003019600140178013002e003c01b8009003200741bd822705ca08fc18380150172006c3d1885b10ea2c3c8b68183029e116c32591ad20f9007606582550005006600e80188013002400180cb049e00b200ec0090006032c1278b2905f205ea00cc16f0196046400140098006032c0088008802b000c00880cb04aa002437c800301964744065800304aa0044127832b0032056400a86a28013002402940198006032c1278255017e00f200ac62909fa0442008c00314c603d2005c399000500160658067000a004c0054005800600140178cbb01dd0016001824f00ce09543209229000a0a44892800901b60aac11d83b3008500263208027226e34143494005800609541bd8641049e019c319800523a209dc0538b2903f20d1413d80db0c720da41c68b750022303c512815923e218a401d400585560432001c02f00ae00dc00a8003001a00240028e0c801300dc00a901700060024076807f0016005c0114009806e0054017805700da032400487a310ea40cc00c87ae8013005401b800300121b240228f770192022401780dd028a164404880548007005401b802f00ae408c00e80ed00e240cc24080031c1a00ac09286a90042002404a8c76800700dc00a9033204600bc02b801d01da01c403c80050d52010400186c8805700dc00a90230a5200bc02b8483002a00dc1f8910d011d007601b8015204601a401b801500563f2c00a8037007235b4017805701ba1ab4019808d003a00847068063000900ae0178057002a00dc80b80471f9602c40508e0c802b00dc01780570c9600c406e901d14aa1ab482384810092049401580230c82446c02580148057000401580951e25012e01780570042384c06682e501fd012601b80dd0d5a00c452a864b203a00bc02b81e10cea0fa478980230056018c0108e128063192c0608031203a00dc01140318d5a00340928647002e453c0188015208e4074290874d05e214041b08f7d0106002a017c037005e19dc06e80f900c1000e00183c08023000c0084043800606ea020c0030a1500fe001813e8063000c018403b80060b4201cc003133500d600190f88017000c005402f8cee02b406b402d84360a4437c80da804f094402f4023807201da010c00302f9006608d821c8013009401140078192013a001c00302a2000c00f80370326000c3298003003e047c01b8035000e037c33b81c1160d))) (q (ReplayFast.packedGroup 3 0x18fc31e800700fe00242fb8490801300dc00186531589001e76381031d5e3afc0db81051b8500061768001000a000c3268653003e08bc01b80dd1d82002485c80d100b601cc00380df006a04e46ce858f1e79001e001864d0ca6052a002c011001601c40018025000a1ab40074005800a002c0388003004a007c0038653006e00342b38230802303ac001400f8c9a194c01b8551008242e2005c003006e0344004c0090006002c01b89110012002c01b80050006007c02780870cee08bc01280dd0c9a0784860849100de02ac2f44005801200dc002906a80170024001801f00163f840c9400b8cee322c00181770016) (q (ReplayFast.packedGroup 1 0xc3268653045e00dc06e90c10d5a00341f4914d2172154479e80d100520102003c001000617dc1778230800b0004001805d000a194c00f80370c6a) (ReplayFast.packedGroup 0 0x600dc13180030c9a007c01b80a5000601740008005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38797 : (runProg 6 (evenMask 217) (s38797,get4 s38797 0) p38797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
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
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h85 h89 h105 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s38797 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,Z7544,(R u1 Z8 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5143,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u97 97),Z6244,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2435 112),Z6951,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3715,(R (R Z7725 u89 89) u118 118),(R u65 Z233 65)⟩,⟨Z1108,Z5362,Z1108,Z1108⟩,⟨Z1930,(R Z6432 u118 118),Z1930,Z1930⟩,⟨(R (R Z2755 u50 50) u53 53),Z7087,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z365,Z4742,Z365,Z365⟩,⟨(R (R Z1357 u74 74) u89 89),Z5661,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2076 112),Z6704,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3046 u115 115),(R Z7315 u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z618,Z4983,Z618,Z618⟩,⟨(R u32 Z1535 32),Z5994,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),(R (R Z6834 u89 89) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3261 u119 119),Z7421,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3528,(R Z7586 u89 89),(R u1 Z92 1)⟩,⟨Z926,Z5192,Z926,Z926⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6290,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2477 112),(R (R Z6987 u89 89) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z277,Z3811,(R Z7762 u118 118),Z277⟩,⟨Z1166,Z5440,Z1166,Z1166⟩,⟨Z1972,(R (R Z6518 u89 89) u119 119),Z1972,Z1972⟩,⟨(R u116 Z2885 116),(R Z7119 u89 89),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u10 Z471 10),Z4787,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1403,Z5744,Z1403,Z1403⟩,⟨Z2136,Z6738,Z2136,Z2136⟩,⟨Z3105,(R (R Z7348 u89 89) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z648,Z5028,Z648,Z648⟩,⟨(R u32 Z1578 32),Z6044,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u105 Z2332 105),Z6854,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3326,Z7452,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3613,Z7609,(R Z162 u2 2)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5241,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1852 116),(R Z6336 u119 119),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7011 u118 118),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z296,Z3848,(R Z7791 u119 119),Z296⟩,⟨(R u32 Z1218 32),Z5555,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z6570,Z2007,Z2007⟩,⟨Z2978,(R Z7141 u119 119),Z2978,Z2978⟩⟩,⟨⟨Z530,Z4865,Z530,Z530⟩,⟨(R u32 Z1431 32),Z5814,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2210 u41 41),(R Z6775 u119 119),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3153,Z7368,Z3153,Z3153⟩⟩,⟨⟨(R u10 Z677 10),Z5066,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1633 32),Z6092,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2362 48),Z6891,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3380,(R Z7485 u119 119),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3651,(R Z7694 u89 89),(R Z190 u67 67)⟩,⟨(R u116 Z1031 116),Z5272,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1899,(R Z6388 u119 119),Z1899,Z1899⟩,⟨(R u116 Z2672 116),Z7066,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z334,Z3874,(R (R Z7845 u118 118) u119 119),Z334⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5621,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z6622,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2998,Z7172,Z2998,Z2998⟩⟩,⟨⟨(R Z563 u67 67),Z4927,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1485,Z5871,Z1485,Z1485⟩,⟨Z2235,Z6797,Z2235,Z2235⟩,⟨(R Z3206 u118 118),Z7398,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z746,Z5116,Z746,Z746⟩,⟨(R u96 Z1656 96),Z6138,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),Z6929,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,(R Z7519 u89 89),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R Z7559 u118 118),(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5147,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1763 u97 97),Z6258,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2457 48),(R Z6960 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z247,Z3735,(R Z7730 u89 89),Z247⟩,⟨(R Z1119 u21 21),Z5414,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1941,Z6438,Z1941,Z1941⟩,⟨(R u51 Z2792 51),Z7093,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z378,Z4757,Z378,Z378⟩,⟨Z1362,Z5692,Z1362,Z1362⟩,⟨(R u105 Z2115 105),Z6712,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨Z3052,(R Z7321 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z626,Z4989,Z626,Z626⟩,⟨(R u96 Z1549 96),(R Z6014 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),(R Z6838 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7436 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3553,(R Z7593 u119 119),(R u1 Z102 1)⟩,⟨(R Z932 u81 81),Z5203,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1822,(R Z6306 u89 89),Z1822,Z1822⟩,⟨(R u112 Z2481 112),(R Z6991 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z284,Z3817,Z7766,Z284⟩,⟨Z1180,Z5459,Z1180,Z1180⟩,⟨(R Z1976 u118 118),(R Z6528 u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 (R u105 Z2927 105) 113),(R Z7125 u89 89),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4826,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R Z1408 u89 89),Z5749,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u10 Z2156 10),(R Z6744 u119 119),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3121,(R Z7352 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z658,Z5053,Z658,Z658⟩,⟨(R u96 Z1599 96),Z6052,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2338 105),Z6861,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3333,Z7458,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z178,Z3617,(R Z7624 u118 118),Z178⟩,⟨Z1003,Z5256,Z1003,Z1003⟩,⟨(R u116 Z1858 116),Z6344,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7029 u118 118),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z300,Z3859,Z7795,Z300⟩,⟨(R u96 Z1232 96),Z5588,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,(R Z6588 u119 119),Z2018,Z2018⟩,⟨Z2985,(R Z7147 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R Z536 u9 9),Z4875,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1445 96),Z5834,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2218 105),Z6779,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3157,Z7374,Z3157,Z3157⟩⟩,⟨⟨Z706,Z5070,Z706,Z706⟩,⟨(R u96 Z1644 96),Z6106,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R Z6897 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7491,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3660,(R (R Z7700 u89 89) u118 118),(R u1 Z195 1)⟩,⟨(R u85 Z1072 85),Z5298,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1906,Z6396,Z1906,Z1906⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7071 u89 89),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z342,Z3879,(R Z7850 u119 119),Z342⟩,⟨Z1312,Z5630,Z1312,Z1312⟩,⟨(R u48 Z2047 48),Z6628,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,Z7297,Z3006,Z3006⟩⟩,⟨⟨(R u10 Z568 10),Z4940,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u85 Z1501 85),(R Z5934 u118 118),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2247 48),(R Z6807 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,Z7403,Z3211,Z3211⟩⟩,⟨⟨Z761,Z5120,Z761,Z761⟩,⟨Z1723,(R Z6156 u119 119),Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R Z6935 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3445,Z7528,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3495,(R Z7563 u119 119),(R u65 Z65 65)⟩,⟨Z894,Z5163,Z894,Z894⟩,⟨(R u51 Z1773 51),(R Z6274 u118 118),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2466 48),(R Z6966 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z262,Z3758,(R Z7737 u119 119),Z262⟩,⟨(R u85 Z1126 85),Z5432,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1951,Z6444,Z1951,Z1951⟩,⟨Z2796,Z7098,Z2796,Z2796⟩⟩,⟨⟨Z383,Z4763,Z383,Z383⟩,⟨Z1374,Z5706,Z1374,Z1374⟩,⟨(R u105 Z2122 105),Z6721,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R Z3078 u52 52),(R Z7327 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z633,Z5002,Z633,Z633⟩,⟨(R u96 Z1559 96),Z6022,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,(R Z6844 u119 119),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7442 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z146,Z3560,Z7597,Z146⟩,⟨(R u51 Z945 51),Z5217,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1842 u52 52),Z6314,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u112 Z2485 112),(R Z6997 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z288,Z3828,(R Z7772 u119 119),Z288⟩,⟨Z1191,Z5480,Z1191,Z1191⟩,⟨Z1989,(R Z6552 u118 118),Z1989,Z1989⟩,⟨Z2946,Z7129,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4832,Z512,Z512⟩,⟨(R Z1412 u89 89),Z5788,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u105 Z2167 105),Z6764,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3133,(R Z7358 u119 119),Z3133,Z3133⟩⟩,⟨⟨Z665,Z5058,Z665,Z665⟩,⟨(R u96 Z1603 96),Z6064,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2345,(R Z6878 u119 119),Z2345,Z2345⟩,⟨Z3341,(R Z7464 u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z182,Z3632,(R Z7628 u119 119),Z182⟩,⟨Z1017,Z5260,Z1017,Z1017⟩,⟨(R u116 Z1864 116),(R Z6358 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7055,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z308,Z3863,(R Z7810 u118 118),Z308⟩,⟨(R u96 Z1241 96),Z5593,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2026 u119 119),Z6596,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2990,(R (R Z7163 u118 118) u119 119),Z2990,Z2990⟩⟩,⟨⟨Z542,Z4905,Z542,Z542⟩,⟨(R u96 Z1452 96),Z5858,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2225,Z6784,Z2225,Z2225⟩,⟨Z3176,(R Z7390 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z721,Z5078,Z721,Z721⟩,⟨(R u96 Z1648 96),Z6114,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6917,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R Z7497 u119 119),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3666,(R Z7704 u89 89),(R u1 Z207 1)⟩,⟨(R u85 Z1083 85),Z5306,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1918 u97 97),Z6409,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2680 116),(R Z7077 u118 118),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3883,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u10 Z1317 10),Z5635,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u112 Z2061 112),(R Z6686 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,(R Z7303 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u10 Z581 10),Z4956,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R Z1515 u89 89),Z5958,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2254 48),(R Z6813 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3228,Z7409,Z3228,Z3228⟩⟩,⟨⟨Z768,Z5127,Z768,Z768⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6164,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6941 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3451,(R Z7534 u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3510,(R Z7580 u89 89),(R Z87 u74 74)⟩,⟨Z920,Z5184,Z920,Z920⟩,⟨(R Z1787 u33 33),Z6282,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2473 112),Z6970,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3762,(R Z7743 u118 118),(R Z269 u2 2)⟩,⟨Z1138,Z5436,Z1138,Z1138⟩,⟨Z1959,(R Z6500 u89 89),Z1959,Z1959⟩,⟨Z2840,Z7104,Z2840,Z2840⟩⟩,⟨⟨Z405,Z4774,Z405,Z405⟩,⟨Z1382,Z5723,Z1382,Z1382⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6733,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u116 Z3086 116),Z7331,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z643 u9 9),Z5015,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1573 32),Z6030,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2326 105),Z6848,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3319,(R Z7448 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z158,Z3578,Z7603,Z158⟩,⟨Z967,Z5237,Z967,Z967⟩,⟨Z1846,Z6320,Z1846,Z1846⟩,⟨(R u113 Z2515 113),(R Z7005 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3832,(R (R Z7787 u118 118) u119 119),Z292⟩,⟨(R u32 Z1210 32),Z5511,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1996,Z6562,Z1996,Z1996⟩,⟨(R (R Z2967 u50 50) u57 57),Z7135,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z520,Z4854,Z520,Z520⟩,⟨(R u32 Z1420 32),Z5810,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,Z6769,Z2179,Z2179⟩,⟨Z3144,Z7362,Z3144,Z3144⟩⟩,⟨⟨Z669,Z5062,Z669,Z669⟩,⟨(R u96 Z1607 96),(R Z6082 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6886,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3359,(R Z7480 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z186,Z3639,(R Z7688 u89 89),Z186⟩,⟨(R u116 Z1024 116),Z5264,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6370,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2668 116),Z7060,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z322,Z3869,Z7815,Z322⟩,⟨(R u96 Z1247 96),Z5606,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,(R Z6614 u119 119),Z2030,Z2030⟩,⟨Z2994,(R Z7168 u119 119),Z2994,Z2994⟩⟩,⟨⟨Z557,Z4912,Z557,Z557⟩,⟨Z1466,Z5865,Z1466,Z1466⟩,⟨(R u105 Z2229 105),Z6790,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3184,(R Z7394 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z738,Z5097,Z738,Z738⟩,⟨(R u96 Z1652 96),Z6130,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6922,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,(R Z7513 u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3675,(R Z7710 u89 89),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5314,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R Z1923 u97 97),Z6414,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2748,Z7082,Z2748,Z2748⟩⟩,⟨⟨Z354,Z4733,Z354,Z354⟩,⟨Z1351,Z5648,Z1351,Z1351⟩,⟨(R u112 Z2070 112),(R Z6694 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,(R Z7309 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R Z613 u74 74),Z4970,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1531 32),Z5974,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z6817,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3249,Z7415,Z3249,Z3249⟩⟩,⟨⟨Z774,Z5138,Z774,Z774⟩,⟨Z1755,Z6236,Z1755,Z1755⟩,⟨(R u112 Z2431 112),Z6945,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,Z7538,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3464,Z7545,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5144,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1760 u97 97),(R Z6250 u89 89),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2436 112),(R Z6954 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3716,(R (R Z7727 u89 89) u119 119),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1113,Z5368,Z1113,Z1113⟩,⟨Z1931,(R Z6434 u119 119),Z1931,Z1931⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7090 u118 118),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z374,Z4744,Z374,Z374⟩,⟨(R (R Z1358 u74 74) u89 89),Z5671,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u105 Z2110 105),Z6706,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3047 u115 115),(R Z7316 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z620,Z4984,Z620,Z620⟩,⟨(R u96 Z1546 96),Z5998,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),(R (R Z6835 u89 89) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3262 u119 119),Z7422,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3530,Z7588,(R u1 Z99 1)⟩,⟨Z927,Z5196,Z927,Z927⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6292,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z6988 u89 89) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z281,Z3813,(R Z7763 u119 119),Z281⟩,⟨Z1167,Z5442,Z1167,Z1167⟩,⟨(R Z1973 u118 118),(R (R Z6520 u89 89) u119 119),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7120 u89 89),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R u10 Z472 10),Z4790,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1404,Z5745,Z1404,Z1404⟩,⟨(R u10 Z2152 10),Z6739,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨Z3108,(R (R Z7349 u89 89) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z650,Z5029,Z650,Z650⟩,⟨(R u32 Z1580 32),Z6046,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2333 105),Z6855,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3327,Z7453,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3614,Z7610,(R Z163 u2 2)⟩,⟨Z989,Z5242,Z989,Z989⟩,⟨Z1853,Z6338,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7012 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z297,Z3849,(R Z7792 u119 119),Z297⟩,⟨(R u32 Z1219 32),Z5577,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,Z6572,Z2010,Z2010⟩,⟨Z2982,Z7142,Z2982,Z2982⟩⟩,⟨⟨Z531,Z4866,Z531,Z531⟩,⟨(R u32 Z1432 32),Z5815,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2211 u41 41),Z6776,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3154,Z7369,Z3154,Z3154⟩⟩,⟨⟨(R u10 Z678 10),Z5067,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1640 32),Z6094,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),Z6892,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,Z7486,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3654,(R Z7695 u89 89),(R Z191 u67 67)⟩,⟨Z1036,Z5280,Z1036,Z1036⟩,⟨Z1900,Z6390,Z1900,Z1900⟩,⟨(R u116 Z2673 116),Z7067,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z335,Z3875,(R Z7846 u118 118),Z335⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5623,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z6623,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,Z7293,Z2999,Z2999⟩⟩,⟨⟨(R Z564 u67 67),Z4928,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1489,Z5872,Z1489,Z1489⟩,⟨Z2240,Z6798,Z2240,Z2240⟩,⟨Z3207,(R Z7400 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z747,Z5117,Z747,Z747⟩,⟨(R u96 Z1657 96),(R Z6150 u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),Z6930,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,Z7522,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3489,(R Z7560 u118 118),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5152,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨(R u48 Z2461 48),Z6961,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z249,Z3739,(R Z7732 u89 89),Z249⟩,⟨Z1121,Z5417,Z1121,Z1121⟩,⟨Z1943,Z6439,Z1943,Z1943⟩,⟨(R u51 Z2793 51),Z7094,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z379,Z4758,Z379,Z379⟩,⟨Z1363,Z5697,Z1363,Z1363⟩,⟨(R u105 Z2116 105),Z6713,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R Z3073 u52 52),Z7322,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z627,Z4992,Z627,Z627⟩,⟨(R u96 Z1556 96),(R Z6016 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),Z6839,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7439 u89 89) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3555,Z7594,(R u1 Z103 1)⟩,⟨(R Z933 u81 81),Z5209,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1827,Z6310,Z1827,Z1827⟩,⟨(R u112 Z2482 112),Z6992,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z285,Z3823,Z7767,Z285⟩,⟨(R u85 Z1185 85),Z5476,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1977,Z6534,Z1977,Z1977⟩,⟨(R u113 Z2930 113),(R Z7126 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4828,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R Z1409 u89 89),Z5752,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2157 u41 41),Z6745,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7353,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z659,Z5054,Z659,Z659⟩,⟨(R u96 Z1600 96),(R Z6058 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2339 105),(R (R Z6874 u118 118) u119 119),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3335,Z7459,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z179,Z3618,(R Z7625 u118 118),Z179⟩,⟨(R Z1014 u52 52),Z5257,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1859,Z6346,Z1859,Z1859⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7032 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z302,Z3860,Z7796,Z302⟩,⟨(R u96 Z1235 96),Z5589,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6590,Z2021,Z2021⟩,⟨Z2986,(R Z7148 u119 119),Z2986,Z2986⟩⟩,⟨⟨(R Z538 u9 9),Z4900,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1446 96),Z5837,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2219 105),Z6780,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3158,Z7375,Z3158,Z3158⟩⟩,⟨⟨(R Z718 u74 74),Z5071,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1645 96),Z6108,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6898,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7492,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3661,(R (R Z7701 u89 89) u119 119),(R u1 Z199 1)⟩,⟨(R u85 Z1076 85),Z5303,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1911,Z6398,Z1911,Z1911⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7072,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z346,Z3880,(R Z7851 u119 119),Z346⟩,⟨(R u10 Z1313 10),Z5632,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u48 Z2048 48),(R (R Z6676 u118 118) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z3007 51),Z7298,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u10 Z569 10),Z4942,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u85 Z1506 85),Z5951,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2248 48),Z6808,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3222,(R Z7406 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z763,Z5122,Z763,Z763⟩,⟨(R (R Z1733 u33 33) u50 50),Z6158,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6936,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3446,Z7529,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3496,Z7566,(R u65 Z67 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5164,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1775 51),(R Z6276 u118 118),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2467 48),(R Z6967 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z263,Z3759,Z7738,Z263⟩,⟨(R u85 Z1127 85),Z5433,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1954,Z6448,Z1954,Z1954⟩,⟨Z2797,Z7099,Z2797,Z2797⟩⟩,⟨⟨Z392,Z4767,Z392,Z392⟩,⟨Z1375,Z5707,Z1375,Z1375⟩,⟨(R u105 Z2125 105),Z6722,(R u105 Z2125 105),(R u105 Z2125 105)⟩,⟨(R u116 Z3080 116),(R Z7328 u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z634,Z5007,Z634,Z634⟩,⟨(R u96 Z1560 96),Z6024,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,Z6845,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7443 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z147,Z3561,(R Z7600 u118 118),Z147⟩,⟨(R u51 Z946 51),Z5231,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1843 u52 52),Z6315,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2487 112),Z7000,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z289,Z3829,Z7773,Z289⟩,⟨(R Z1199 u119 119),Z5501,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1990,(R Z6554 u119 119),Z1990,Z1990⟩,⟨Z2958,(R Z7132 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z517,Z4839,Z517,Z517⟩,⟨Z1413,Z5792,Z1413,Z1413⟩,⟨(R u105 Z2168 105),Z6765,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3134,Z7359,Z3134,Z3134⟩⟩,⟨⟨Z666,Z5059,Z666,Z666⟩,⟨(R u96 Z1604 96),Z6066,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,(R Z6879 u119 119),Z2348,Z2348⟩,⟨Z3351,Z7465,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z183,Z3633,(R Z7629 u119 119),Z183⟩,⟨Z1018,Z5261,Z1018,Z1018⟩,⟨Z1866,Z6362,Z1866,Z1866⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7057 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z309,Z3864,(R Z7812 u119 119),Z309⟩,⟨(R u96 Z1242 96),Z5597,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2027 u119 119),Z6600,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2991,(R Z7164 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z544,Z4908,Z544,Z544⟩,⟨(R u96 Z1456 96),Z5859,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2226 105),Z6785,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3179,(R Z7391 u118 118),Z3179,Z3179⟩⟩,⟨⟨(R Z723 u74 74),Z5083,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),Z6116,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6918,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,Z7498,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3668,(R (R Z7707 u89 89) u118 118),(R u1 Z212 1)⟩,⟨(R u85 Z1088 85),Z5308,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨(R Z1919 u97 97),Z6410,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2724 113),(R Z7078 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3884,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u10 Z1327 10),Z5636,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2064 112),(R Z6688 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3026,Z7304,Z3026,Z3026⟩⟩,⟨⟨Z590,Z4957,Z590,Z590⟩,⟨Z1519,Z5966,Z1519,Z1519⟩,⟨(R u48 Z2255 48),(R Z6814 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3234,(R Z7412 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z771,Z5128,Z771,Z771⟩,⟨Z1749,Z6166,Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R Z6942 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,(R Z7535 u119 119),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3514,(R (R Z7583 u89 89) u118 118),(R u1 Z89 1)⟩,⟨Z921,Z5185,Z921,Z921⟩,⟨Z1796,Z6284,Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R Z6982 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3763,(R Z7744 u119 119),(R Z270 u2 2)⟩,⟨(R Z1147 u118 118),Z5437,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1963,(R Z6502 u89 89),Z1963,Z1963⟩,⟨Z2843,Z7105,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z443 65),Z4775,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1385,Z5724,Z1385,Z1385⟩,⟨(R u105 (R Z2133 u97 97) 105),Z6734,(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨(R u116 Z3087 116),(R Z7343 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z644 u9 9),Z5016,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z6038,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2327 105),(R Z6851 u118 118),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3321,(R Z7449 u119 119),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3579,Z7604,Z159⟩,⟨(R (R Z984 u81 81) u115 115),Z5238,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u116 Z1847 116),(R Z6330 u118 118),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7006,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z293,Z3842,(R Z7788 u118 118),Z293⟩,⟨(R u32 Z1212 32),Z5512,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1997,Z6564,Z1997,Z1997⟩,⟨(R (R Z2968 u50 50) u57 57),Z7136,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z521,Z4861,Z521,Z521⟩,⟨(R u32 Z1425 32),Z5811,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u74 74),Z6770,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3145,(R Z7365 u118 118),Z3145,Z3145⟩⟩,⟨⟨Z670,Z5063,Z670,Z670⟩,⟨(R u96 Z1608 96),(R Z6084 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6887,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,(R Z7481 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z187,Z3641,(R Z7689 u89 89),Z187⟩,⟨(R u116 Z1025 116),Z5265,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6382 u118 118),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 Z2669 116),(R Z7063 u118 118),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z323,Z3870,Z7817,Z323⟩,⟨Z1255,Z5615,Z1255,Z1255⟩,⟨(R u48 Z2032 48),(R Z6616 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2995,(R Z7169 u119 119),Z2995,Z2995⟩⟩,⟨⟨(R Z559 u67 67),Z4916,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1473,Z5868,Z1473,Z1473⟩,⟨(R u105 Z2230 105),Z6791,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3190,Z7395,Z3190,Z3190⟩⟩,⟨⟨Z739,Z5101,Z739,Z739⟩,⟨(R u96 Z1653 96),Z6132,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2399,Z6923,Z2399,Z2399⟩,⟨Z3424,(R Z7514 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3677,(R Z7711 u89 89),(R u65 Z227 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5342,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1924,Z6416,Z1924,Z1924⟩,⟨Z2749,(R Z7084 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z356,Z4734,Z356,Z356⟩,⟨(R (R Z1354 u74 74) u89 89),Z5649,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2071 112),(R Z6696 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,Z7310,Z3035,Z3035⟩⟩,⟨⟨(R Z614 u74 74),Z4979,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1532 32),Z5978,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),(R Z6829 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3250,(R Z7418 u118 118),Z3250,Z3250⟩⟩,⟨⟨Z775,Z5139,Z775,Z775⟩,⟨Z1756,Z6238,Z1756,Z1756⟩,⟨(R u112 Z2432 112),Z6946,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3458,(R Z7541 u118 118),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R (R Z7557 u118 118) u119 119),(R u65 Z20 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5145,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1761 u97 97),Z6254,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2437 112),(R Z6955 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R (R Z7728 u89 89) u119 119),(R u65 Z238 65)⟩,⟨Z1114,Z5375,Z1114,Z1114⟩,⟨Z1934,(R Z6436 u119 119),Z1934,Z1934⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7091 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z375,Z4751,Z375,Z375⟩,⟨(R Z1359 u74 74),Z5679,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u105 Z2112 105),Z6708,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨(R Z3049 u115 115),Z7317,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z621,Z4985,Z621,Z621⟩,⟨(R u96 Z1547 96),(R Z6010 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),(R Z6836 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,(R Z7434 u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,Z7589,(R u1 Z100 1)⟩,⟨(R Z930 u81 81),Z5197,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1818,Z6294,Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R Z6989 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z282,Z3814,(R Z7764 u119 119),Z282⟩,⟨(R u85 Z1175 85),Z5453,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1974 u118 118),(R Z6524 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2921 113),(R (R Z7123 u89 89) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u10 Z475 10),Z4800,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1406,Z5746,Z1406,Z1406⟩,⟨(R u10 Z2154 10),Z6740,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3109,(R Z7350 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z651,Z5034,Z651,Z651⟩,⟨(R u32 Z1582 32),Z6048,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 Z2334 105),(R Z6858 u118 118),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3328,(R Z7456 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3615,Z7611,(R Z164 u2 2)⟩,⟨Z992,Z5249,Z992,Z992⟩,⟨(R u116 Z1854 116),Z6340,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2557 113),Z7014,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z298,Z3854,(R Z7793 u119 119),Z298⟩,⟨(R u32 Z1221 32),Z5583,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,(R Z6584 u118 118),Z2014,Z2014⟩,⟨Z2983,Z7143,Z2983,Z2983⟩⟩,⟨⟨(R Z533 u9 9),Z4871,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1440 96),Z5816,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2214,Z6777,Z2214,Z2214⟩,⟨Z3155,(R Z7372 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z695,Z5068,Z695,Z695⟩,⟨(R u32 Z1642 32),Z6098,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6893,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,Z7488,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3656,(R Z7696 u89 89),(R Z192 u67 67)⟩,⟨(R u85 Z1070 85),Z5284,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1901,Z6392,Z1901,Z1901⟩,⟨(R u116 Z2674 116),Z7068,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z336,Z3877,(R Z7848 u118 118),Z336⟩,⟨Z1307,Z5624,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z6624,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z3004 51),Z7294,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z565,Z4932,Z565,Z565⟩,⟨(R Z1490 u21 21),Z5891,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2242,(R Z6802 u119 119),Z2242,Z2242⟩,⟨(R Z3208 u118 118),Z7401,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z748,Z5118,Z748,Z748⟩,⟨(R u96 Z1658 96),(R Z6152 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),Z6932,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3439,Z7523,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3491,(R Z7561 u119 119),(R u65 Z62 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5158,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z6262,Z1770,Z1770⟩,⟨(R u48 Z2462 48),Z6962,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z256,Z3741,Z7733,Z256⟩,⟨(R u85 Z1122 85),Z5418,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1946,Z6440,Z1946,Z1946⟩,⟨(R u51 Z2794 51),(R Z7096 u89 89),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z380,Z4759,Z380,Z380⟩,⟨Z1371,Z5700,Z1371,Z1371⟩,⟨(R u105 Z2119 105),Z6718,(R u105 Z2119 105),(R u105 Z2119 105)⟩,⟨Z3075,Z7323,Z3075,Z3075⟩⟩,⟨⟨Z628,Z4993,Z628,Z628⟩,⟨(R u96 Z1557 96),Z6018,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z6840,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7440 u89 89) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,Z7595,(R u1 Z104 1)⟩,⟨(R Z934 u81 81),Z5211,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1831,Z6311,Z1831,Z1831⟩,⟨(R u112 Z2483 112),Z6993,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z286,Z3826,Z7768,Z286⟩,⟨(R u85 Z1186 85),Z5478,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1987,Z6536,Z1987,Z1987⟩,⟨(R u113 (R u105 Z2933 105) 113),(R Z7127 u89 89),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4830,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R Z1410 u89 89),Z5760,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u105 Z2164 105),Z6746,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7354,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z660,Z5056,Z660,Z660⟩,⟨(R u96 Z1601 96),Z6062,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2340 105),(R Z6875 u118 118),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3337,Z7460,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z180,Z3619,(R Z7626 u118 118),Z180⟩,⟨(R Z1015 u52 52),Z5258,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1860 116),Z6350,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7053,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z305,Z3861,(R (R Z7808 u118 118) u119 119),Z305⟩,⟨(R u96 Z1236 96),Z5591,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2024 u119 119),Z6592,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2988,Z7149,Z2988,Z2988⟩⟩,⟨⟨Z539,Z4903,Z539,Z539⟩,⟨(R u96 Z1450 96),Z5849,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,(R Z6782 u89 89),Z2223,Z2223⟩,⟨Z3163,(R (R Z7388 u118 118) u119 119),Z3163,Z3163⟩⟩,⟨⟨(R Z719 u74 74),Z5072,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1646 96),Z6110,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6899,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7493,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3663,(R Z7702 u89 89),(R u1 Z201 1)⟩,⟨(R u85 Z1077 85),Z5304,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1912,Z6400,Z1912,Z1912⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7073,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3881,Z7852,(R Z347 u67 67)⟩,⟨(R u10 Z1315 10),Z5633,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u48 Z2050 48),(R Z6680 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z3008 51),Z7299,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u10 Z579 10),Z4943,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u85 Z1507 85),Z5954,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2249 48),Z6809,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3225,(R Z7407 u119 119),Z3225,Z3225⟩⟩,⟨⟨Z765,Z5125,Z765,Z765⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6160,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6937,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3447,Z7530,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3498,(R Z7578 u89 89),(R u65 Z68 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5165,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1782 51),(R Z6278 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2471 48),Z6968,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z267,Z3760,Z7739,Z267⟩,⟨(R u85 Z1129 85),Z5434,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1955,(R Z6494 u89 89),Z1955,Z1955⟩,⟨(R u51 Z2804 51),(R Z7102 u118 118),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z403,Z4769,Z403,Z403⟩,⟨Z1376,Z5712,Z1376,Z1376⟩,⟨(R u105 Z2128 105),(R Z6726 u118 118),(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3081,Z7329,Z3081,Z3081⟩⟩,⟨⟨(R Z639 u9 9),Z5012,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1561 96),Z6026,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2318 u41 41),Z6846,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7444,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z149,Z3564,(R Z7601 u119 119),Z149⟩,⟨(R u51 Z956 51),Z5235,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1844 u52 52),Z6316,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2507 113),Z7001,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3830,Z7774,Z290⟩,⟨(R u32 Z1206 32),Z5505,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1991,(R Z6556 u119 119),Z1991,Z1991⟩,⟨Z2959,(R Z7133 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z518,Z4848,Z518,Z518⟩,⟨(R u32 Z1414 32),Z5803,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2170 105),Z6766,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3135,Z7360,Z3135,Z3135⟩⟩,⟨⟨Z667,Z5060,Z667,Z667⟩,⟨(R u96 Z1605 96),Z6070,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z6883,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,Z7466,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z184,Z3635,Z7630,Z184⟩,⟨(R u116 Z1019 116),Z5262,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1871,Z6366,Z1871,Z1871⟩,⟨(R u116 Z2665 116),Z7058,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z310,Z3866,(R Z7813 u119 119),Z310⟩,⟨(R u96 Z1244 96),Z5601,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2028 u119 119),(R Z6610 u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2992,(R Z7165 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z545,Z4910,Z545,Z545⟩,⟨(R u96 Z1457 96),Z5862,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2227 105),(R Z6788 u118 118),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3181,(R Z7392 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z724,Z5089,Z724,Z724⟩,⟨(R u96 Z1650 96),Z6118,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6919,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,Z7499,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3670,(R (R Z7708 u89 89) u119 119),(R u65 Z221 65)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5309,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R Z1920 u97 97),Z6411,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7079,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3885,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1329,Z5637,Z1329,Z1329⟩,⟨(R u112 Z2065 112),(R Z6690 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3028,Z7305,Z3028,Z3028⟩⟩,⟨⟨Z600,Z4959,Z600,Z600⟩,⟨(R u32 Z1522 32),Z5968,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z6815,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3235,Z7413,Z3235,Z3235⟩⟩,⟨⟨Z772,Z5133,Z772,Z772⟩,⟨Z1750,Z6168,Z1750,Z1750⟩,⟨(R u112 Z2429 112),Z6943,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,Z7536,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3515,(R (R Z7584 u89 89) u119 119),(R u1 Z90 1)⟩,⟨Z922,Z5186,Z922,Z922⟩,⟨(R (R Z1812 u97 97) u115 115),Z6286,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R Z6983 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3764,Z7746,(R Z272 u2 2)⟩,⟨Z1148,Z5438,Z1148,Z1148⟩,⟨Z1968,(R (R Z6514 u89 89) u118 118),Z1968,Z1968⟩,⟨(R Z2865 u52 52),Z7106,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4779,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1394,Z5733,Z1394,Z1394⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6735,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨(R u116 Z3093 116),(R Z7344 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z645,Z5021,Z645,Z645⟩,⟨(R u32 Z1576 32),Z6040,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u105 Z2328 105),(R Z6852 u119 119),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3323,Z7450,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z160,Z3596,(R Z7607 u118 118),Z160⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5239,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1848,(R Z6332 u118 118),Z1848,Z1848⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7007,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z294,Z3845,(R Z7789 u118 118),Z294⟩,⟨(R u32 Z1215 32),Z5538,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2002,Z6566,Z2002,Z2002⟩,⟨(R (R Z2970 u50 50) u57 57),Z7137,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z4862,Z522,Z522⟩,⟨(R u32 Z1426 32),Z5812,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6771,Z2189,Z2189⟩,⟨Z3146,(R Z7366 u119 119),Z3146,Z3146⟩⟩,⟨⟨Z671,Z5064,Z671,Z671⟩,⟨(R u32 Z1628 32),(R Z6086 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),Z6888,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R Z7483 u119 119),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3642,(R (R Z7692 u89 89) u118 118),(R Z188 u67 67)⟩,⟨(R u116 Z1028 116),Z5266,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6384 u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u116 Z2670 116),(R Z7064 u119 119),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z326,Z3871,(R (R Z7843 u118 118) u119 119),Z326⟩,⟨(R (R Z1275 u9 9) u17 17),Z5617,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),Z6618,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2996,Z7170,Z2996,Z2996⟩⟩,⟨⟨(R Z560 u67 67),Z4924,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1478,Z5869,Z1478,Z1478⟩,⟨(R u105 Z2231 105),(R Z6795 u89 89),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3194,Z7396,Z3194,Z3194⟩⟩,⟨⟨Z740,Z5105,Z740,Z740⟩,⟨(R u96 Z1654 96),Z6134,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,(R Z6927 u118 118),Z2401,Z2401⟩,⟨Z3427,(R (R Z7517 u89 89) u118 118),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3679,(R (R (R Z7723 u89 89) u118 118) u119 119),(R u65 Z231 65)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5353,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1925,Z6418,Z1925,Z1925⟩,⟨Z2750,Z7085,Z2750,Z2750⟩⟩,⟨⟨Z357,Z4738,Z357,Z357⟩,⟨(R Z1355 u89 89),Z5652,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2073 112),(R Z6698 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3037,Z7311,Z3037,Z3037⟩⟩,⟨⟨Z616,Z4980,Z616,Z616⟩,⟨(R u32 Z1533 32),(R Z5986 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),(R Z6830 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3258 u119 119),(R Z7419 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z777,Z5141,Z777,Z777⟩,⟨Z1757,Z6240,Z1757,Z1757⟩,⟨(R u112 Z2433 112),(R Z6948 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,(R Z7542 u119 119),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R Z7558 u118 118),(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5146,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1762 u97 97),Z6256,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2456 48),Z6956,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3733,(R (R Z7729 u89 89) u119 119),(R u85 (R u65 Z239 65) 85)⟩,⟨(R Z1116 u21 21),Z5386,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1936,Z6437,Z1936,Z1936⟩,⟨(R (R Z2759 u50 50) u53 53),Z7092,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z377,Z4755,Z377,Z377⟩,⟨Z1360,Z5686,Z1360,Z1360⟩,⟨(R u105 Z2113 105),Z6710,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R Z3051 u115 115),Z7318,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z622,Z4988,Z622,Z622⟩,⟨(R u96 Z1548 96),(R Z6012 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),(R Z6837 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7435 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3533,(R Z7592 u118 118),(R u1 Z101 1)⟩,⟨(R Z931 u81 81),Z5198,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1820,Z6298,Z1820,Z1820⟩,⟨(R u112 Z2480 112),(R Z6990 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z283,Z3816,(R Z7765 u119 119),Z283⟩,⟨(R u85 Z1177 85),Z5455,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1975 u118 118),(R Z6526 u89 89),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2924 113),(R (R Z7124 u89 89) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u10 Z478 10),Z4812,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1407 u89 89),Z5748,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u10 Z2155 10),(R Z6743 u118 118),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3115,(R Z7351 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z652,Z5051,Z652,Z652⟩,⟨Z1598,Z6050,Z1598,Z1598⟩,⟨Z2336,(R Z6859 u119 119),Z2336,Z2336⟩,⟨Z3331,(R Z7457 u119 119),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3616,(R (R Z7623 u118 118) u119 119),(R Z165 u2 2)⟩,⟨Z1001,Z5253,Z1001,Z1001⟩,⟨(R u116 Z1856 116),Z6342,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2558 113),(R Z7028 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z299,Z3858,Z7794,Z299⟩,⟨(R u96 Z1229 96),Z5586,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,(R Z6586 u119 119),Z2016,Z2016⟩,⟨Z2984,Z7144,Z2984,Z2984⟩⟩,⟨⟨(R Z534 u9 9),Z4874,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1444 96),Z5833,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2217 105),Z6778,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3156,(R Z7373 u119 119),Z3156,Z3156⟩⟩,⟨⟨Z705,Z5069,Z705,Z705⟩,⟨(R u96 Z1643 96),Z6100,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R Z6896 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,(R Z7490 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z194,Z3658,(R Z7697 u89 89),Z194⟩,⟨(R u85 Z1071 85),Z5293,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1905,Z6394,Z1905,Z1905⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7069,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z340,Z3878,(R Z7849 u119 119),Z340⟩,⟨(R u10 Z1310 10),Z5625,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u48 Z2045 48),Z6626,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,(R Z7296 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R u10 Z567 10),Z4939,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u85 Z1500 85),Z5923,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2243 48),Z6804,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3210 u118 118),Z7402,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z749,Z5119,Z749,Z749⟩,⟨Z1712,(R Z6154 u119 119),Z1712,Z1712⟩,⟨(R u48 Z2406 48),Z6933,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3443,(R Z7527 u119 119),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3493,(R Z7562 u119 119),(R u65 Z64 65)⟩,⟨Z883,Z5160,Z883,Z883⟩,⟨(R u51 Z1771 51),Z6264,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2463 48),Z6963,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z261,Z3756,(R Z7736 u118 118),Z261⟩,⟨(R u85 Z1124 85),Z5431,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1950,Z6442,Z1950,Z1950⟩,⟨Z2795,Z7097,Z2795,Z2795⟩⟩,⟨⟨Z382,Z4761,Z382,Z382⟩,⟨Z1372,Z5704,Z1372,Z1372⟩,⟨(R u105 Z2121 105),(R Z6720 u89 89),(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨(R Z3077 u52 52),Z7324,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z632,Z5001,Z632,Z632⟩,⟨(R u96 Z1558 96),Z6020,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2292,(R Z6843 u118 118),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7441 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3559,Z7596,Z141⟩,⟨Z936,Z5213,Z936,Z936⟩,⟨Z1840,Z6313,Z1840,Z1840⟩,⟨(R u112 Z2484 112),(R Z6996 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z287,Z3827,(R Z7771 u118 118),Z287⟩,⟨(R u85 Z1188 85),Z5479,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1988,Z6538,Z1988,Z1988⟩,⟨(R u113 (R u105 Z2936 105) 113),Z7128,(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4831,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1411,Z5785,Z1411,Z1411⟩,⟨(R u105 Z2165 105),Z6747,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3132,(R Z7357 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z663,Z5057,Z663,Z663⟩,⟨(R u96 Z1602 96),Z6063,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2341,(R Z6876 u118 118),Z2341,Z2341⟩,⟨Z3339,(R Z7463 u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z181,Z3620,(R Z7627 u119 119),Z181⟩,⟨Z1016,Z5259,Z1016,Z1016⟩,⟨(R u116 Z1863 116),Z6352,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7054,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z307,Z3862,(R Z7809 u118 118),Z307⟩,⟨(R u96 Z1238 96),Z5592,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z6594,Z2025,Z2025⟩,⟨Z2989,Z7150,Z2989,Z2989⟩⟩,⟨⟨Z541,Z4904,Z541,Z541⟩,⟨(R u96 Z1451 96),Z5852,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2224,Z6783,Z2224,Z2224⟩,⟨Z3175,(R Z7389 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z720 u74 74),Z5077,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1647 96),Z6112,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6900,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R Z7496 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3665,(R Z7703 u89 89),(R u1 Z205 1)⟩,⟨(R u85 Z1082 85),Z5305,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1917,(R Z6406 u89 89),Z1917,Z1917⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7074,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3882,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1316,Z5634,Z1316,Z1316⟩,⟨(R u112 Z2058 112),(R Z6684 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,(R Z7302 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u10 Z580 10),Z4953,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u85 Z1512 85),Z5956,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2253 48),Z6810,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3226,Z7408,Z3226,Z3226⟩⟩,⟨⟨Z767,Z5126,Z767,Z767⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6162,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6938,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3449,Z7531,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3505,(R Z7579 u89 89),(R u65 Z71 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5183,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1784 51),(R Z6280 u119 119),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2472 112),Z6969,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z268 u2 2),Z3761,Z7740,(R Z268 u2 2)⟩,⟨Z1133,Z5435,Z1133,Z1133⟩,⟨Z1957,(R Z6498 u89 89),Z1957,Z1957⟩,⟨(R u51 Z2805 51),(R Z7103 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z404,Z4773,Z404,Z404⟩,⟨Z1380,Z5720,Z1380,Z1380⟩,⟨(R u105 (R Z2130 u97 97) 105),Z6732,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨Z3082,Z7330,Z3082,Z3082⟩⟩,⟨⟨(R Z640 u9 9),Z5014,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1572,Z6028,Z1572,Z1572⟩,⟨Z2319,Z6847,Z2319,Z2319⟩,⟨Z3317,Z7445,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z150,Z3572,Z7602,Z150⟩,⟨(R Z957 u17 17),Z5236,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1845,Z6318,Z1845,Z1845⟩,⟨(R u113 Z2508 113),(R Z7004 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z291,Z3831,Z7775,Z291⟩,⟨(R u32 Z1209 32),Z5508,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1993,Z6560,Z1993,Z1993⟩,⟨Z2962,Z7134,Z2962,Z2962⟩⟩,⟨⟨Z519,Z4850,Z519,Z519⟩,⟨(R u32 Z1419 32),Z5809,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2176,(R Z6768 u89 89),Z2176,Z2176⟩,⟨Z3139,Z7361,Z3139,Z3139⟩⟩,⟨⟨Z668,Z5061,Z668,Z668⟩,⟨(R u96 Z1606 96),Z6072,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z6885,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3355,(R (R Z7479 u118 118) u119 119),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z185,Z3637,Z7632,Z185⟩,⟨(R u116 Z1022 116),Z5263,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1873,Z6368,Z1873,Z1873⟩,⟨(R u116 Z2666 116),Z7059,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z321,Z3868,(R Z7814 u119 119),Z321⟩,⟨(R u96 Z1245 96),Z5603,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2029 u119 119),(R Z6612 u118 118),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2993,(R Z7167 u119 119),Z2993,Z2993⟩⟩,⟨⟨Z548,Z4911,Z548,Z548⟩,⟨(R u96 Z1458 96),Z5864,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2228 105),(R Z6789 u119 119),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3182,(R Z7393 u119 119),Z3182,Z3182⟩⟩,⟨⟨Z735,Z5091,Z735,Z735⟩,⟨(R u96 Z1651 96),(R Z6126 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z6921 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,(R Z7512 u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3672,(R Z7709 u89 89),(R u65 Z225 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5312,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R Z1922 u97 97),Z6412,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7080,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨Z1348,Z5641,Z1348,Z1348⟩,⟨(R u112 Z2067 112),(R Z6692 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,Z7307,Z3031,Z3031⟩⟩,⟨⟨(R Z612 u74 74),Z4969,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z5970,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z6816,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3236,Z7414,Z3236,Z3236⟩⟩,⟨⟨Z773,Z5137,Z773,Z773⟩,⟨Z1751,Z6234,Z1751,Z1751⟩,⟨(R u112 Z2430 112),Z6944,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,Z7537,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3527,(R Z7585 u89 89),(R u1 Z91 1)⟩,⟨Z923,Z5189,Z923,Z923⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6288,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2476 112),(R Z6984 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z276,Z3810,(R Z7760 u118 118),Z276⟩,⟨Z1155,Z5439,Z1155,Z1155⟩,⟨(R Z1971 u118 118),(R (R Z6516 u89 89) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2866 u52 52),(R Z7118 u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4786,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1395,Z5743,Z1395,Z1395⟩,⟨(R u105 (R Z2135 u97 97) 105),(R Z6737 u89 89),(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨Z3101,(R Z7345 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z647,Z5022,Z647,Z647⟩,⟨(R u32 Z1577 32),Z6042,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2330,Z6853,Z2330,Z2330⟩,⟨Z3325,Z7451,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z161,Z3608,(R Z7608 u119 119),Z161⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5240,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1850 116),(R Z6334 u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7008,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z295,Z3847,(R Z7790 u118 118),Z295⟩,⟨(R u32 Z1216 32),Z5541,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2004,Z6568,Z2004,Z2004⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7140 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z529,Z4863,Z529,Z529⟩,⟨(R u32 Z1430 32),Z5813,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2199,(R Z6774 u118 118),Z2199,Z2199⟩,⟨Z3152,Z7367,Z3152,Z3152⟩⟩,⟨⟨(R u10 Z676 10),Z5065,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1629 32),Z6090,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R Z6890 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,(R Z7484 u119 119),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3644,(R (R Z7693 u89 89) u119 119),(R Z189 u67 67)⟩,⟨(R u116 Z1030 116),Z5267,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6386 u119 119),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u116 Z2671 116),Z7065,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z329,Z3872,(R (R Z7844 u118 118) u119 119),Z329⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5618,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z6621,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2997,Z7171,Z2997,Z2997⟩⟩,⟨⟨(R Z562 u67 67),Z4926,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1479,Z5870,Z1479,Z1479⟩,⟨Z2232,Z6796,Z2232,Z2232⟩,⟨(R Z3205 u118 118),Z7397,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z742,Z5115,Z742,Z742⟩,⟨(R u96 Z1655 96),Z6136,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),(R Z6928 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,(R (R Z7518 u89 89) u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3680,(R (R Z7724 u89 89) u118 118),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1095,Z5357,Z1095,Z1095⟩,⟨Z1929,(R Z6430 u118 118),Z1929,Z1929⟩,⟨Z2754,Z7086,Z2754,Z2754⟩⟩,⟨⟨Z359,Z4741,Z359,Z359⟩,⟨(R (R Z1356 u74 74) u89 89),Z5658,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2074 112),(R Z6700 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,Z7312,Z3044,Z3044⟩⟩,⟨⟨(R Z617 u74 74),Z4981,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),Z5990,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),(R Z6831 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3260,Z7420,Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5142,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1758,Z6242,Z1758,Z1758⟩,⟨(R u112 Z2434 112),Z6950,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,Z7543,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38797 ok38797)
