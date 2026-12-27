import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s41909 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3424565) (lf 882787998121885718) (lf 2113540)) (node (lf 100617059360903) (lf 8043618172535514284062) (lf 127551537053800) (lf 100617059360903)) (node (lf 179226167279687) (lf 1135023662652325972) (lf 179226167279687) (lf 179226167279687)) (node (lf 761937) (lf 1157555960211685458) (lf 761937) (lf 761937))) (node (node (lf 13758734493) (lf 3252619) (lf 6272640672762163413028) (lf 13758734493)) (node (lf 61026184060967) (lf 9298086847040151207976) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793849541) (lf 725164211931660302) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943819) (lf 1071946878649925640) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 8043564121643404345360) (lf 8781532975879558823974) (lf 1237015)) (node (lf 12416639127) (lf 9371873826633658515502) (lf 12416639127) (lf 12416639127)) (node (lf 6107619411) (lf 1071945232067444758) (lf 6107619411) (lf 6107619411)) (node (lf 136354878636214) (lf 8781343811501069385742) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 103914386186389) (lf 6641584557038233780252) (lf 8781541999571487998020) (lf 103914386186389)) (node (lf 8523341855) (lf 9298122885732774887482) (lf 8523341855) (lf 8523341855)) (node (lf 9150562459341049888920) (lf 1071947981584711718) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3350935) (lf 8781388850795878055956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3211591) (lf 8781713111068560949270) (lf 1351813)) (node (lf 128104447402149) (lf 9150566932148176764958) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 9372081016405773746266) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105553) (lf 141303082811500) (lf 2105553) (lf 2105553))) (node (node (lf 87420906365063) (lf 3539325) (lf 765702104391434276) (lf 87420906365063)) (node (lf 105015105904783) (lf 9372080988917983051816) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104534087) (lf 1044923633766301710) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135037413930598572) (lf 1062942977795899400) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171532423) (lf 5829873772398985314328) (lf 8707809049979369701414) (lf 118208171532423)) (node (lf 8120639513) (lf 8043618184630142189620) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785941) (lf 909815645750247450) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 7305676343195658960910) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550765582) (lf 7600896313666168111132) (lf 1062957271984472132) (lf 86441664369572614550765582)) (node (lf 499761) (lf 9371864833728054919240) (lf 499761) (lf 499761)) (node (lf 122610245001371) (lf 1157554858015686698) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440913) (lf 891794097865015316) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 7748398207562563272730) (lf 22541666230281)) (node (lf 163831125229611) (lf 9150368779262130241576) (lf 163831125229611) (lf 163831125229611)) (node (lf 1044953874296258756) (lf 88520618311688) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1062977070777794724) (lf 1062927584632881160) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1187857) (lf 981891933633462330) (lf 891802894360690724) (lf 1187857)) (node (lf 7583703081) (lf 9150503889449974857772) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 765700457271476244) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 945866977925742600) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 828750302635278484) (lf 7822230218754297856024) (lf 8781532978078582079530) (lf 828750302635278484)) (node (lf 11585104751533025091626) (lf 8043618185729653817398) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 119311441748167) (lf 765702107411333156) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754468831452) (lf 891790799732785166) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1319065) (lf 9150566931048665137180) (lf 8707908146763358076998) (lf 1319065)) (node (lf 2105521) (lf 1144024264971518024) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 107762944999492) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 6051225692985136201750) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13624369291) (lf 3309929) (lf 891797396399898650) (lf 13624369291)) (node (lf 11068532865974057410596) (lf 9297996775047603634216) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 120410416439435) (lf 141300800765960) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621357445551554600) (lf 1071939182068416520) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10182836931263069331460) (lf 8043465042451602014224) (lf 1062939680201080868) (lf 10182836931263069331460)) (node (lf 64324987297813) (lf 8043618181331607306286) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 141297177280532) (lf 5436465169) (lf 5436465169)) (node (lf 8121131061) (lf 129750560243720) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073885339) (lf 6198817663272125448220) (lf 8781596028473365381162) (lf 120409073885339)) (node (lf 12685107381) (lf 8043681238323460374586) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 90170759004196) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 1071934784425279502) (lf 1056889) (lf 1056889))) (node (node (lf 1026919682631073957) (lf 9371720695450234617886) (lf 1062960570519355466) (lf 1026919682631073957)) (node (lf 112713432342661) (lf 9298276018015710412876) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 108862456676422) (lf 8523604047) (lf 8523604047)) (node (lf 3260711) (lf 7305658333195195957270) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 8560181045397803286550) (lf 1138823)) (node (lf 1035927981128999046) (lf 9371783745845017919518) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127008023060679) (lf 981902374027870294) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827037) (lf 141301337981010) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453732490) (lf 3449251) (lf 7748380198661611896868) (lf 918828892453732490)) (node (lf 61027123585063) (lf 963862686750916648) (lf 61027123585063) (lf 61027123585063)) (node (lf 15906480331) (lf 747686058359308302) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 882796790993436680) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 7822320286348798918672) (lf 7748524314949199642662) (lf 47832447049751)) (node (lf 12819292327) (lf 963865985285799982) (lf 12819292327) (lf 12819292327)) (node (lf 119860996235458) (lf 88520753365014) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528306077753) (lf 7305649321597894688782) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14832345237) (lf 6862963500321660567580) (lf 8560199085085080240196) (lf 14832345237)) (node (lf 17114325179) (lf 9298140900131284402234) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 91270270631974) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7305658332095684329492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 82471560314902) (lf 13221798021)) (node (lf 828759099802173604) (lf 1144001175227334686) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 99135754527527676485877828) (lf 9372081032898448162936) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 130852689231982) (lf 1925349) (lf 1925349))) (node (node (lf 113811198713999) (lf 3506559) (lf 7748515306650433257508) (lf 113811198713999)) (node (lf 131403384938639) (lf 9371729710346070769708) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534031) (lf 1071945231530573838) (lf 52232104534031) (lf 52232104534031)) (node (lf 1957999) (lf 891820483057057800) (lf 1957999) (lf 1957999))) (node (node (lf 963857191877664902) (lf 8043483061248158040088) (lf 8707908129171172032550) (lf 963857191877664902)) (node (lf 16711622839) (lf 9371864822732938641460) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 1044923634571608090) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243499579) (lf 8707628892800135020558) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 122606218043535) (lf 9150422815860589019164) (lf 107760327753796) (lf 122606218043535)) (node (lf 1564857) (lf 9371873840927309676616) (lf 1564857) (lf 1564857)) (node (lf 999920078253867162) (lf 141298653626410) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 8560235087493820203028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061028098951421956) (lf 3539287) (lf 765696607235948570) (lf 9740061028098951421956)) (node (lf 129205167038635) (lf 7822230227550390878248) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033081294923) (lf 141297579147272) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 765693303332175880) (lf 15638257831) (lf 15638257831))) (node (node (lf 82209907429036952849072136) (lf 1144024269602144328) (lf 8781559996377811468324) (lf 82209907429036952849072136)) (node (lf 11879702673) (lf 9371873825534146887724) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717199) (lf 891801246838079508) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696787118) (lf 111058862293000) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 972878685320454292) (lf 7600896311467144855576) (lf 7748524317148222898218) (lf 972878685320454292)) (node (lf 12819325083) (lf 9371864823832450269238) (lf 12819325083) (lf 12819325083)) (node (lf 119311441649815) (lf 891802896977936420) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 909805198242299918) (lf 2089087) (lf 2089087))) (node (node (lf 24741763391493) (lf 1144000075715706908) (lf 8781713137456840015942) (lf 24741763391493)) (node (lf 1630403) (lf 927853680941187148) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 909835987185123398) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 693636813771980822) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11611119755) (lf 3342701) (lf 8781596019677272358938) (lf 11611119755)) (node (lf 130303739125925) (lf 7822320299542938452008) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058123378647646346) (lf 141302814277640) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835899561) (lf 1044919782924828680) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 99516339658901) (lf 7379400270195359711248) (lf 7231889380094826070054) (lf 99516339658901)) (node (lf 12416622757) (lf 9371783754641110941742) (lf 12416622757) (lf 12416622757)) (node (lf 7583965257) (lf 765700457405693974) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 6051198666989325418510) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981886983952629915) (lf 6715326497336932417564) (lf 8781695107665167712298) (lf 981886983952629915)) (node (lf 12685058221) (lf 9371846811632964010042) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 882796797234806822) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 675621316153491476) (lf 2105593) (lf 2105593))) (node (node (lf 1368103) (lf 8043564129339985739806) (lf 8707908153360427843666) (lf 1368103)) (node (lf 125908377247941) (lf 8043744299713359953998) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070927) (lf 1044946175029739594) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 747680009703178262) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 891795197779296278) (lf 1089541)) (node (lf 57727112241189) (lf 8043699237328807100446) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489772093634) (lf 1144031961552912470) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826977) (lf 141301338030162) (lf 1826977) (lf 1826977))) (node (node (lf 25840603766799) (lf 3187075) (lf 747687706284572708) (lf 25840603766799)) (node (lf 97318524510351) (lf 9150566937645734903848) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832738501) (lf 882794047180668942) (lf 14832738501) (lf 14832738501)) (node (lf 68726792233005) (lf 1044926379994693640) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1252047979033116695) (lf 9371846788543219826704) (lf 891803993469665318) (lf 1252047979033116695)) (node (lf 1499303) (lf 981880383795314734) (lf 1499303) (lf 1499303)) (node (lf 46734814781461) (lf 747686059164614682) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016089) (lf 738668411999256590) (lf 16712016089) (lf 16712016089))) (node (node (lf 34636696870935) (lf 9371729701549977747484) (lf 909834885056249924) (lf 34636696870935)) (node (lf 12819226783) (lf 1144016568390123578) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694811) (lf 891806195512819754) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211529) (lf 7231889370199221420052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 7748371185964799000602) (lf 11208417415)) (node (lf 1044936280432255142) (lf 9150359772062875484200) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128106595147973) (lf 141300800765985) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 693632409685573640) (lf 1925315) (lf 1925315))) (node (node (lf 113811198697607) (lf 878304192388087836) (lf 882795694703280164) (lf 113811198697607)) (node (lf 8781442908838841073806) (lf 837764096207568940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61029271330831) (lf 88520216494094) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826438094895) (lf 107759924707336) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 7600770210677578252312) (lf 1062940779310055462) (lf 1253401)) (node (lf 12416524441) (lf 9371909858729212428340) (lf 12416524441) (lf 12416524441)) (node (lf 990909030104334484) (lf 1071945232335880218) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727732084797) (lf 8781532962685419290638) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140627843072142) (lf 9371846795140289593372) (lf 8781560015069509140550) (lf 8191210140627843072142)) (node (lf 1548473) (lf 8043744296414825070664) (lf 1548473) (lf 1548473)) (node (lf 6241869901) (lf 1157533969039278148) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 945837293796212756) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171595) (lf 3408225) (lf 8707745992987516633114) (lf 1171595)) (node (lf 837765199746654346) (lf 819747498674798632) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 181425459003467) (lf 141298384551944) (lf 181425459003467) (lf 181425459003467)) (node (lf 1892551) (lf 945837291111350280) (lf 1892551) (lf 1892551))) (node (node (lf 14027202705) (lf 138551552344176) (lf 8707809048879858073636) (lf 14027202705)) (node (lf 12550856885) (lf 1144008871808729132) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092566125297862) (lf 1157540562887917588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 115456506216456) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50031738724379) (lf 9298059816646293913624) (lf 891806192492920874) (lf 50031738724379)) (node (lf 4094124061) (lf 981884781841825846) (lf 4094124061) (lf 4094124061)) (node (lf 14430134471) (lf 945846092506480676) (lf 14430134471) (lf 14430134471)) (node (lf 14093889002893577273406) (lf 945833994858676238) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1315079681179164676) (lf 6862945487022662680606) (lf 108859839381574) (lf 1315079681179164676)) (node (lf 46734412161093) (lf 954875278705459276) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 1044943976006484038) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 7231862349700968775702) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11611021445) (lf 3309935) (lf 1044919783730774042) (lf 11611021445)) (node (lf 130304007577765) (lf 9298059825442386935848) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688581) (lf 141303216979976) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117020816129425576) (lf 747687700647411720) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 99516339626117) (lf 7379409277394614468624) (lf 8560054953404329705510) (lf 99516339626117)) (node (lf 12148056213) (lf 9371846805035894243374) (lf 12148056213) (lf 12148056213)) (node (lf 14027448521) (lf 891801246972297238) (lf 14027448521) (lf 14027448521)) (node (lf 17114800343) (lf 6051207674188580175886) (lf 17114800343) (lf 17114800343))) (node (node (lf 33537051025429) (lf 7600770212876601507868) (lf 1062942978735964202) (lf 33537051025429)) (node (lf 16980091053) (lf 9371864826031473524794) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 909818394999078950) (lf 16711885015) (lf 16711885015)) (node (lf 3219847) (lf 8781343814799604269076) (lf 3219847) (lf 3219847))) (node (node (lf 161631296618535) (lf 7379508364282998194206) (lf 1062964968565866578) (lf 161631296618535)) (node (lf 8412634141899923931268) (lf 981897975981359182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 111061479882826) (lf 17114587351) (lf 17114587351)) (node (lf 3260715) (lf 8707628897198181531670) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 2483200005) (lf 3227973) (lf 945838392905187350) (lf 2483200005)) (node (lf 57727112224777) (lf 9371873817837565493278) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466157489704943750) (lf 1135026961187209306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810593) (lf 141302814376040) (lf 1810593) (lf 1810593))) (node (node (lf 1215997190170869775) (lf 3416479) (lf 7748398213060121411620) (lf 1215997190170869775)) (node (lf 131403519221903) (lf 1134999473396514856) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 909815644944941070) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 882798990016725000) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834823) (lf 9371873810140984098832) (lf 8781559997477323096102) (lf 100615582834823)) (node (lf 8120639543) (lf 1144009971320356910) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400518164) (lf 882794047985975322) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523849851) (lf 8560036925811680657422) (lf 8523849851) (lf 8523849851))) (node (node (lf 34636696838159) (lf 8043600157037493141532) (lf 8707908145663846449220) (lf 34636696838159)) (node (lf 516153) (lf 7600977402648716738632) (lf 516153) (lf 516153)) (node (lf 121510733439131) (lf 945849391041364010) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244303) (lf 7748515297854340235284) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13745036271621) (lf 3391821) (lf 7305658335394219212826) (lf 13745036271621)) (node (lf 1342104577880981547) (lf 7600842277067709333544) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107668906181) (lf 17247928353) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 891790796242665480) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600842263877932630150) (lf 1135014319756378152) (lf 8560181053094384680996) (lf 7600842263877932630150)) (node (lf 3288719377) (lf 9150485875051465343020) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 738678859507204116) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485231) (lf 1062958370958917640) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252200188107210772) (lf 8043537104443686584344) (lf 91267653337126) (lf 84628054252200188107210772)) (node (lf 67624059232283) (lf 1135006070466281524) (lf 67624059232283) (lf 67624059232283)) (node (lf 47834326425623) (lf 88521021800474) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329235005) (lf 8560181040999756775438) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270361) (lf 8043735265026314502172) (lf 8707809067571555745862) (lf 270361)) (node (lf 1515697) (lf 9371909869724328706120) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 1044942876494856260) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 1062930884108058644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10403045515) (lf 3514795) (lf 7748524308352129875994) (lf 10403045515)) (node (lf 1417261) (lf 7600896320263237877800) (lf 1417261) (lf 1417261)) (node (lf 113813212455051) (lf 141300398063624) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 738672804676943880) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29139004497941) (lf 5756068777307456864272) (lf 8781695104366632828964) (lf 29139004497941)) (node (lf 1523894) (lf 7600869301964008489006) (lf 1523894) (lf 1523894)) (node (lf 8781650092566125265038) (lf 1071945231933227028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958547) (lf 127551134302216) (lf 958547) (lf 958547))) (node (node (lf 1270064576834289691) (lf 9371873814539030609944) (lf 8781559999676346351658) (lf 1270064576834289691)) (node (lf 8389107765) (lf 1144014369366868022) (lf 8389107765) (lf 8389107765)) (node (lf 14430036119) (lf 1071946882073083940) (lf 14430036119) (lf 14430036119)) (node (lf 1153061708313116862) (lf 1044913186661007374) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 99517145063557) (lf 6862963501421172195358) (lf 8781695125257353756746) (lf 99517145063557)) (node (lf 1459212463588810756) (lf 9371927886321861476428) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376087583) (lf 1071965573770756166) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 8560027923010472411158) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13758734481) (lf 3457393) (lf 1062934182642941978) (lf 13758734481)) (node (lf 15906218149) (lf 9371864816135868874792) (lf 15906218149) (lf 15906218149)) (node (lf 12249124504285802504266) (lf 17247977480) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1117020815994978472) (lf 909817289648668680) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 954848893111279748) (lf 8043537100045640073232) (lf 7453367402570055188518) (lf 954848893111279748)) (node (lf 1499191) (lf 8043708253324154880046) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 945844442500841494) (lf 14027399313) (lf 14027399313)) (node (lf 15503909047) (lf 675618017618608142) (lf 15503909047) (lf 15503909047))) (node (node (lf 85837127663781805736280084) (lf 711654510547943452) (lf 7453376426261984362564) (lf 85837127663781805736280084)) (node (lf 8523341883) (lf 9298086856935755857978) (lf 8523341883) (lf 8523341883)) (node (lf 14564368537) (lf 1044926383820439590) (lf 14564368537) (lf 14564368537)) (node (lf 3285391) (lf 6272631656766815633428) (lf 3285391) (lf 3285391))) (node (node (lf 96218610196615) (lf 9371765731446508404766) (lf 115456909148242) (lf 96218610196615)) (node (lf 47834058006599) (lf 1135020364117442638) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 1044950573076250706) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 7453367393773962166294) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 882787998524538902) (lf 1106053)) (node (lf 819750800968704134) (lf 837756399626174494) (lf 129750560309356) (lf 819750800968704134)) (node (lf 179226167328839) (lf 1144030862041284692) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 115456506216481) (lf 729169) (lf 729169))) (node (node (lf 774704907479498884) (lf 3375481) (lf 7231871364596804927524) (lf 774704907479498884)) (node (lf 25841409253391) (lf 954855487496159272) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 1157509776159227918) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 90167738400776) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650343447) (lf 9371765723749927010320) (lf 882796794214907942) (lf 30238650343447)) (node (lf 1515703) (lf 954858786031042606) (lf 1515703) (lf 1515703)) (node (lf 120410953392339) (lf 1157555956185153558) (lf 120410953392339) (lf 120410953392339)) (node (lf 139653413519542) (lf 6125057700878335901710) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 12684861595) (lf 6862945485923151052828) (lf 891820486144081988) (lf 12684861595)) (node (lf 12819325111) (lf 9371909862027747311674) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 1157555957258895398) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 738671710534139924) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3227975) (lf 1062931983217033238) (lf 1613957)) (node (lf 128104984289447) (lf 9298140884738121613342) (lf 128104984289447) (lf 128104984289447)) (node (lf 57730333745223) (lf 1135043453861691504) (lf 57730333745223) (lf 57730333745223)) (node (lf 1712289) (lf 129753177604204) (lf 1712289) (lf 1712289))) (node (node (lf 96216999387271) (lf 3359103) (lf 765702104794087460) (lf 96216999387271)) (node (lf 131404458746027) (lf 7600842279266732589100) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197556295) (lf 1157552657113350158) (lf 61028197556295) (lf 61028197556295)) (node (lf 1067481769849749676) (lf 1071950177184858120) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782210711) (lf 6198808653873847435288) (lf 8781596026274342125606) (lf 118209782210711)) (node (lf 12416639157) (lf 837768494254080052) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 1157536165243994138) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727731871803) (lf 7453250295785603809294) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 87421577519247) (lf 7896044218846057807900) (lf 1062957272387125316) (lf 87421577519247)) (node (lf 401441) (lf 927851481917931592) (lf 401441) (lf 401441)) (node (lf 120410684874907) (lf 1071950180607967274) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457297) (lf 891794098267668500) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 8560054946807259938842) (lf 40133852274697)) (node (lf 102816082665643) (lf 9297942731852075089960) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874766045382) (lf 141297176444936) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040927463) (lf 78073110315016) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 927851487487967304) (lf 7748542328248197529636) (lf 44533509398537)) (node (lf 7583703057) (lf 9371864818334892130348) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 1157518572655034388) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983758) (lf 1044946171204288520) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 972865490711134356) (lf 9297969744653746339864) (lf 882798993238163498) (lf 972865490711134356)) (node (lf 12685107371) (lf 900819988549009462) (lf 12685107371) (lf 12685107371)) (node (lf 14564384979) (lf 1157518573728776228) (lf 14564384979) (lf 14564384979)) (node (lf 140754468831420) (lf 7748542316153569624078) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 1319057) (lf 9298140883638609985564) (lf 8781695123058330501190) (lf 1319057)) (node (lf 2105505) (lf 9298276015816687157320) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 141300398456900) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 6272586621870053474326) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624500363) (lf 3342697) (lf 891797396802551834) (lf 13624500363)) (node (lf 97318390292645) (lf 9371783751342576058408) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478226456770) (lf 115459526115336) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621361843598065704) (lf 738675003700232200) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10182981046451145187332) (lf 5829873768000938803216) (lf 1071946879053185060) (lf 10182981046451145187332)) (node (lf 11363716799950966136868) (lf 837765195719196718) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448841) (lf 738678859641421846) (lf 5436448841) (lf 5436448841)) (node (lf 8389566549) (lf 130849669234696) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073901723) (lf 6346391615862070296604) (lf 945849388021465130) (lf 120409073901723)) (node (lf 12685107373) (lf 900822187572265018) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 141298251022372) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 1071934784827932686) (lf 1056881) (lf 1056881))) (node (node (lf 1026915284316102788) (lf 7379481342685233922078) (lf 1062960570922008650) (lf 1026915284316102788)) (node (lf 125908377215173) (lf 9372062994310682837068) (lf 125908377215173) (lf 125908377215173)) (node (lf 6375989279) (lf 141300532723782) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 7453232285785140805654) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 8707754997987748134934) (lf 1597575)) (node (lf 1035927981531652230) (lf 7600959365160463040542) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118210990497927) (lf 9298140915524447191126) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827033) (lf 115456908869665) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453683332) (lf 3473785) (lf 8707610890496253411364) (lf 918828892453683332)) (node (lf 61026049777679) (lf 9150548923247225389096) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432133) (lf 1157516373229092878) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930637) (lf 891803990382395400) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252030385236410391) (lf 7896107262643771342864) (lf 8560181054193896308774) (lf 1252030385236410391)) (node (lf 12819292311) (lf 9150548926545760272430) (lf 12819292311) (lf 12819292311)) (node (lf 119861130453186) (lf 141297311498262) (lf 119861130453186) (lf 119861130453186)) (node (lf 13872528070710125068344) (lf 7453223274187839537166) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8117414157133615939732) (lf 6862972507520915324956) (lf 8707773037675025088580) (lf 8117414157133615939732)) (node (lf 12819292335) (lf 9371927876426256826426) (lf 12819292335) (lf 12819292335)) (node (lf 67626341195803) (lf 141298385240102) (lf 67626341195803) (lf 67626341195803)) (node (lf 3547567) (lf 7453232284685629177876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3539273) (lf 7231862351899992031258) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 9372062969021915398174) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485861384) (lf 17247248392) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 141303217078382) (lf 1876163) (lf 1876163))) (node (node (lf 113811198697611) (lf 3539327) (lf 8560172045895129923620) (lf 113811198697611)) (node (lf 131404458745999) (lf 9297969755648862617644) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556239) (lf 1157555955648282638) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 909834881834975240) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 963870386419859607) (lf 6198817661073102192664) (lf 8781695105466144456742) (lf 963870386419859607)) (node (lf 12416622761) (lf 9150539922645040398388) (lf 12416622761) (lf 12416622761)) (node (lf 8117540287063797563540) (lf 1157552657918656538) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255135803) (lf 8781415869095107444750) (lf 8255135803) (lf 8255135803))) (node (node (lf 7010483411371519295630) (lf 9297996768450533867548) (lf 7748542346939895201862) (lf 7010483411371519295630)) (node (lf 1564849) (lf 954873079682203720) (lf 1564849) (lf 1564849)) (node (lf 999920078253801626) (lf 93469293887530) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277077) (lf 8707809040083765051412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143287027277828) (lf 3490139) (lf 7305793443383040573466) (lf 9740205143287027277828)) (node (lf 102816082649227) (lf 810740299420041256) (lf 102816082649227) (lf 102816082649227)) (node (lf 1486237360290627659) (lf 90170758299656) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1958119) (lf 882786895388639240) (lf 1958119) (lf 1958119))) (node (node (lf 10035389090458612408328) (lf 1144026468625399884) (lf 909817292467552292) (lf 10035389090458612408328)) (node (lf 11879686313) (lf 954857686519414828) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491847) (lf 1157533965818052628) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144045712428351662) (lf 1044950569250865160) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269787) (lf 8043618169236979400728) (lf 8560181056392919564330) (lf 1269787)) (node (lf 12550758555) (lf 9371873831031705026614) (lf 12550758555) (lf 12550758555)) (node (lf 122609976631495) (lf 1157533966891794468) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243663423) (lf 8560235084195285319694) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10773132750418941878276) (lf 9372062967922403770396) (lf 1062958371496099910) (lf 10773132750418941878276)) (node (lf 1663171) (lf 9150512914241415659596) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 1157536168196784198) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 693636814174634006) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13758603403) (lf 3211631) (lf 945840591928442906) (lf 13758603403)) (node (lf 12684992683) (lf 7896107275837910876200) (lf 12684992683) (lf 12684992683)) (node (lf 8634058124478159274122) (lf 129753177489416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108474212521) (lf 1071941381091704840) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108525703317) (lf 8043483056850111528976) (lf 7305676356389798494246) (lf 117108525703317)) (node (lf 12416622741) (lf 7600959373956556062766) (lf 12416622741) (lf 12416622741)) (node (lf 5436416017) (lf 1157518572789252118) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 7231790287708884205582) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981886983818403978) (lf 6862900449926877265948) (lf 1044928579823796266) (lf 981886983818403978)) (node (lf 12685058205) (lf 8043699252721969889338) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 1157532867514368038) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 6272586620770541846548) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 783713204097630238) (lf 1044950570056351826) (lf 30239724216359)) (node (lf 117111747289221) (lf 963883577471844430) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587355) (lf 1157552661139882058) (lf 17114587355) (lf 17114587355)) (node (lf 3162411) (lf 7231889371298733047830) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1409359877) (lf 3547567) (lf 8560199059796312801302) (lf 1409359877)) (node (lf 57727649128487) (lf 9371864810638310735902) (lf 57727649128487) (lf 57727649128487)) (node (lf 7896134315035445444742) (lf 9372062999808240975958) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810649) (lf 1157554862176436328) (lf 1810649) (lf 1810649))) (node (node (lf 43432789811215) (lf 3219847) (lf 7231889378995314442276) (lf 43432789811215)) (node (lf 131403519221931) (lf 9298140890235679752232) (lf 131403519221931) (lf 131403519221931)) (node (lf 15906480325) (lf 1157532865903755278) (lf 15906480325) (lf 15906480325)) (node (lf 1639371844329504812) (lf 1071947978161569800) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 87421443301511) (lf 9371864802941729341456) (lf 891803993872318502) (lf 87421443301511)) (node (lf 1499287) (lf 9371927869829187059758) (lf 1499287) (lf 1499287)) (node (lf 64327135158293) (lf 1157516374034399258) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712016057) (lf 738668412401909774) (lf 16712016057) (lf 16712016057))) (node (node (lf 34636696870927) (lf 6862999529118679597084) (lf 8707809066472044118084) (lf 34636696870927)) (node (lf 17114325167) (lf 9298276008120105762874) (lf 17114325167) (lf 17114325167)) (node (lf 67626072629275) (lf 1157533967294447658) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293449) (lf 7305676346494193844244) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 8560027925209495666714) (lf 13355901063)) (node (lf 1044936280432255140) (lf 9297933724652820332584) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128107132035271) (lf 141302814277665) (lf 128107132035271) (lf 128107132035271)) (node (lf 128658297356482) (lf 738668406630367240) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 113811198828687) (lf 981891931620196380) (lf 882795695105933348) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 9297996777246626889772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929432590) (lf 141296774627342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648379043718479918) (lf 107760327360520) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 13745439023113) (lf 8043492068447412797464) (lf 1062940779712708646) (lf 13745439023113)) (node (lf 16711622825) (lf 981883682330198068) (lf 16711622825) (lf 16711622825)) (node (lf 990910679573102740) (lf 1157555956453589018) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 68727732019261) (lf 882783600075374606) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1318945) (lf 8043699236229295472668) (lf 909835984165224518) (lf 1318945)) (node (lf 1548465) (lf 963880278936961096) (lf 1548465) (lf 1548465)) (node (lf 8389369947) (lf 909834887673495620) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 1044916485195890708) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1269899) (lf 3440993) (lf 882790197145141274) (lf 1269899)) (node (lf 1053937981860438154) (lf 9150404808059149271080) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 181425459019851) (lf 93469293232136) (lf 181425459019851) (lf 181425459019851)) (node (lf 1892519) (lf 1071938082556772360) (lf 1892519) (lf 1892519))) (node (node (lf 936845490254913678) (lf 139651063988336) (lf 8781596025174830497828) (lf 936845490254913678)) (node (lf 12483739828) (lf 9372062976718496792620) (lf 12483739828) (lf 12483739828)) (node (lf 8191291231262545068174) (lf 1044923634168954900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 115456908869640) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738740763) (lf 9371846792941266337816) (lf 891806192895574058) (lf 50031738740763)) (node (lf 8389107771) (lf 9150566945342316298294) (lf 8389107771) (lf 8389107771)) (node (lf 118211661586583) (lf 1044925284308811812) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186097745982) (lf 945833995261329422) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1315079681447600132) (lf 7379454321087469649950) (lf 8781596046065551425610) (lf 1315079681447600132)) (node (lf 42336097181701) (lf 9371900864724097204300) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087639) (lf 1157552660871446598) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 7305649325995941199894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13758505093) (lf 3342703) (lf 1044919784133427226) (lf 13758505093)) (node (lf 15906250925) (lf 9371846801737359360040) (lf 15906250925) (lf 15906250925)) (node (lf 59928551710789) (lf 10805477384) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 765702099425329160) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136348821) (lf 8043492064049366286352) (lf 8707628905994274553894) (lf 117110136348821)) (node (lf 101716973625493) (lf 9371864819434403758126) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448465) (lf 1157533965952270358) (lf 14027448465) (lf 14027448465)) (node (lf 17114800311) (lf 6272568603073497448462) (lf 17114800311) (lf 17114800311))) (node (node (lf 51129237069845) (lf 7822131141761518780444) (lf 1071950177588068394) (lf 51129237069845)) (node (lf 4228341815) (lf 8043708259921224646714) (lf 4228341815) (lf 4228341815)) (node (lf 14564384921) (lf 1157536166049300518) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 693635714260353044) (lf 3227907) (lf 3227907))) (node (node (lf 161631833489447) (lf 8043591150937750011934) (lf 1062964968968519762) (lf 161631833489447)) (node (lf 8412670170696942895236) (lf 9298140911126400680014) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 141300801110090) (lf 14967038111) (lf 14967038111)) (node (lf 3309867) (lf 8781415873493153955862) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 4630683653) (lf 3293509) (lf 945838393307840534) (lf 4630683653)) (node (lf 89464347826477860678565896) (lf 8043735266125826129950) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1646665) (lf 1144034160576168026) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 127554154348648) (lf 1777873) (lf 1777873))) (node (node (lf 1216014782356914191) (lf 3441021) (lf 8560054952304818077732) (lf 1216014782356914191)) (node (lf 105015105904807) (lf 1144006672785473576) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523139655) (lf 1157536164438687758) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307497500845) (lf 891806189405683720) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118207768879239) (lf 1143993478645940240) (lf 909818391979180070) (lf 118207768879239)) (node (lf 8120639541) (lf 9372062977818008420398) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 1157532866709061658) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979483) (lf 747675611254013966) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882882575) (lf 9371765730346996776988) (lf 8781695121958818873412) (lf 52228882882575)) (node (lf 516145) (lf 918844282663174216) (lf 516145) (lf 516145)) (node (lf 121510733373595) (lf 1157540564364312618) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 8560172037099036901396) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133315338245) (lf 3457357) (lf 747682208323780634) (lf 40133315338245)) (node (lf 1342104577880981547) (lf 7895990182247599030312) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8560262142083443769540) (lf 17247977505) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 909805195020582920) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600842271574581174410) (lf 927848737299611694) (lf 8707755005684329529380) (lf 7600842271574581174410)) (node (lf 3288702993) (lf 9371846803936382615596) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 1157515274120101908) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407411798191) (lf 1071965570347876360) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 84628054252200188107210760) (lf 7379481339386699038744) (lf 7305793452179133595690) (lf 84628054252200188107210760)) (node (lf 34638576050203) (lf 1144013269855240244) (lf 34638576050203) (lf 34638576050203)) (node (lf 103366625961301253300994070) (lf 141297579933722) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672658288700) (lf 8707754993589701623822) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 8043744272225569259548) (lf 8781596043866528170054) (lf 270353)) (node (lf 1515681) (lf 981894677446475848) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 1157552660737228868) (lf 8389369933) (lf 8389369933)) (node (lf 3522841) (lf 1071938082960162836) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11476787339) (lf 3539297) (lf 8560181047596826542106) (lf 11476787339)) (node (lf 59926672416811) (lf 8043618178033072422952) (lf 59926672416811) (lf 59926672416811)) (node (lf 129207314784459) (lf 108862456250376) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 882787994900283400) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46731190542357) (lf 5829855753602429288464) (lf 1044925281288912932) (lf 46731190542357)) (node (lf 1482805) (lf 9371765740242601426990) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1157555956050935828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007699) (lf 127551536955400) (lf 1007699) (lf 1007699))) (node (node (lf 102815008792731) (lf 1143997876692451352) (lf 909820591002435626) (lf 102815008792731)) (node (lf 4094009373) (lf 9372062982216054931510) (lf 4094009373) (lf 4094009373)) (node (lf 8191327264458147414166) (lf 1157555957124677668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105473) (lf 1044913187063660558) (lf 2105473) (lf 2105473))) (node (node (lf 125906229469349) (lf 8043555122140730982430) (lf 1044946172009840714) (lf 125906229469349)) (node (lf 1459212463857246212) (lf 1117004865827897420) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376054863) (lf 1157555959406379078) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 738672810045767702) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11611119749) (lf 3482023) (lf 1071941381495046170) (lf 11611119749)) (node (lf 15906349229) (lf 8043708250025619996712) (lf 15906349229) (lf 15906349229)) (node (lf 12249124504285802504260) (lf 725160913396727822) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040960235) (lf 945846087204503560) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519273109) (lf 7379481334988652527632) (lf 7748515307749944885286) (lf 954862087519273109)) (node (lf 31339772698647) (lf 927837188266770478) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 1157552657650221078) (lf 1728595) (lf 1728595)) (node (lf 139654621610198) (lf 6051225688587089690638) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 10478164998020239958042) (lf 9150296715071022415900) (lf 7748524331441874059332) (lf 10478164998020239958042)) (node (lf 4228309023) (lf 9371873833230728282170) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 1157552658723962918) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443))) (node (node (lf 100616656707719) (lf 7379535385880762466334) (lf 1062977063193772136) (lf 100616656707719)) (node (lf 1468220762757857351) (lf 1144027563506401358) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 1157552661676752978) (lf 778333) (lf 778333)) (node (lf 3506477) (lf 8560172038198548529174) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 1138821) (lf 3350935) (lf 7453376400973216923670) (lf 1138821)) (node (lf 1035927981531660455) (lf 9150422816960100646942) (lf 130850071937134) (lf 1035927981531660455)) (node (lf 118211393167559) (lf 9372062998708729348180) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 115459526393938) (lf 1056857) (lf 1056857))) (node (node (lf 918820095555354756) (lf 3408249) (lf 7305658340891777351716) (lf 918820095555354756)) (node (lf 61026049810471) (lf 9298113868637915480104) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980293) (lf 738678859104550926) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 90168141053960) (lf 15772246187) (lf 15772246187))) (node (node (lf 47830836387863) (lf 8043618164838932889616) (lf 882796794617561126) (lf 47830836387863)) (node (lf 101717107859607) (lf 9371900848231422787630) (lf 101717107859607) (lf 101717107859607)) (node (lf 981902380739748034) (lf 88520753315862) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2039929) (lf 6272631653468280750094) (lf 2039929) (lf 2039929))) (node (node (lf 14832345243) (lf 7379454319987958022172) (lf 891820486546735172) (lf 14832345243)) (node (lf 12819325103) (lf 981886980865081402) (lf 12819325103) (lf 12819325103)) (node (lf 51133398212635) (lf 91270270582822) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 738671710936793108) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 1062931983619686422) (lf 11074183301)) (node (lf 128105521160359) (lf 9371927861033094037534) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 1144050653250650224) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 141303082860652) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113809185431687) (lf 3383707) (lf 7305793448880598712356) (lf 113809185431687)) (node (lf 131403384971407) (lf 783720900679024684) (lf 131403384971407) (lf 131403384971407)) (node (lf 43435743043599) (lf 1062938032275816462) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930401964) (lf 93466273333256) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118209782145159) (lf 6862891440528599253016) (lf 945847188998209574) (lf 118209782145159)) (node (lf 12416639145) (lf 7527172400960118521908) (lf 12416639145) (lf 12416639145)) (node (lf 119311307415701) (lf 945844442769276954) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523833435) (lf 7748398200965493506062) (lf 8523833435) (lf 8523833435))) (node (node (lf 122606218076311) (lf 8043618171436002656284) (lf 1071964471239229508) (lf 122606218076311)) (node (lf 96718788214909369626001440) (lf 9150512912042392404040) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 999920078253867210) (lf 1157555957527330858) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490065) (lf 909808496374530068) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 8781415875692177211418) (lf 40134926016521)) (node (lf 96218878664843) (lf 9371729708147047514152) (lf 96218878664843) (lf 96218878664843)) (node (lf 1044953874766045380) (lf 88520752545800) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1908967) (lf 78073512968200) (lf 1908967) (lf 1908967))) (node (node (lf 10035244966473436872712) (lf 109964249923656) (lf 8560199067492894195748) (lf 10035244966473436872712)) (node (lf 11879702701) (lf 927836088755142700) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491851) (lf 882794047583322132) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144045712696983726) (lf 1071967769371164680) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7969822190145161576596) (lf 9371765728147973521432) (lf 882798993640816682) (lf 7969822190145161576596)) (node (lf 12685107355) (lf 9150485880549023481910) (lf 12685107355) (lf 12685107355)) (node (lf 119311441748119) (lf 882795697723179044) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754468700348) (lf 8560199055398266290190) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1351717) (lf 9371927859933582409756) (lf 1044943972986585158) (lf 1351717)) (node (lf 9445588753034933305504) (lf 9372062992111659581512) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 107762945048644) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 7305604289999667413014) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11611021451) (lf 3178861) (lf 909811794909413402) (lf 11611021451)) (node (lf 11879686315) (lf 7527172394363048755240) (lf 11879686315) (lf 11879686315)) (node (lf 8043708269824413548682) (lf 141301337702408) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608430249) (lf 882790193923571720) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10182981059645284720644) (lf 6198808649475800924176) (lf 1071946879455838244) (lf 10182981059645284720644)) (node (lf 11363716799950966136852) (lf 9150422825756193669166) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7583965261) (lf 747686058896179222) (lf 7583965261) (lf 7583965261)) (node (lf 8389566517) (lf 130850071887880) (lf 8389566517) (lf 8389566517))) (node (node (lf 837756402579759242) (lf 6420178592157042720796) (lf 945849388424118314) (lf 837756402579759242)) (node (lf 12685107357) (lf 9150485882748046737466) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 765703206922960934) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 78073513803790) (lf 2105599) (lf 2105599))) (node (node (lf 1026919682362613892) (lf 7600842271570151194654) (lf 1071967770176766026) (lf 1026919682362613892)) (node (lf 117111478853765) (lf 9372081008709192351820) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523603999) (lf 945866983227408458) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 8560036930209727168534) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 8781541974282720559126) (lf 1597579)) (node (lf 1384489) (lf 8043681222930297585694) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 9371927891819419615318) (lf 127007083520135) (lf 127007083520135)) (node (lf 1827025) (lf 115459526443090) (lf 1827025) (lf 1827025))) (node (node (lf 918828892453732484) (lf 3506553) (lf 8781397866791225835556) (lf 918828892453732484)) (node (lf 91277957943850287122137102) (lf 9298122875837170237480) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906513101) (lf 765700456868823054) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930605) (lf 909818389160312840) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047977422454807) (lf 8043681215233716191248) (lf 8707755006783841157158) (lf 1252047977422454807)) (node (lf 1564855) (lf 9298122879135705120814) (lf 1564855) (lf 1564855)) (node (lf 1744981) (lf 738678859909857306) (lf 1744981) (lf 1744981)) (node (lf 13872528070709319761976) (lf 7748371179367729233934) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1302559) (lf 7379481341585722294300) (lf 8781560013969997512772) (lf 1302559)) (node (lf 12819292319) (lf 1116994970223247418) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694859) (lf 882798996258062378) (lf 67626072694859) (lf 67626072694859)) (node (lf 3383707) (lf 747678909788897300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 7305649328194964455450) (lf 11208351879)) (node (lf 1044931881915957412) (lf 9372080983420424912926) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455614661) (lf 88520619204628) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925351) (lf 17247977588) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 900827137522073616) (lf 8707745998485074772004) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 9371765739143089799212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61029271330887) (lf 88520216444942) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826572574767) (lf 1044942872669356040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870386017198214) (lf 6862900447727854010392) (lf 1044926380800540710) (lf 963870386017198214)) (node (lf 12416622745) (lf 9298113875234985246772) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573217428) (lf 1062938033081122842) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727732084845) (lf 765690009763528718) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627843104918) (lf 9371783744745506291740) (lf 8560199086184591867974) (lf 8191210140627843104918)) (node (lf 1564833) (lf 9150539933640156676168) (lf 1564833) (lf 1564833)) (node (lf 990912328639266970) (lf 141298653675562) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326229) (lf 8781596016378737475604) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205152083120300036) (lf 3318163) (lf 7453367395972985421850) (lf 9740205152083120300036)) (node (lf 129205167055019) (lf 7379517376979811090472) (lf 129205167055019) (lf 129205167055019)) (node (lf 1486237360290627659) (lf 141298250317832) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040911047) (lf 891794094777597960) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879456911) (lf 1135020368882270286) (lf 909817292870205476) (lf 11879456911)) (node (lf 11879686289) (lf 1116987273641852972) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 909815645347594260) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856946281) (lf 1062964968028782600) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 32437673631771) (lf 837753101091291160) (lf 8707755008982864412714) (lf 32437673631771)) (node (lf 855787295844155546) (lf 9371900852629469298742) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967038163) (lf 909817295487451172) (lf 14967038163) (lf 14967038163)) (node (lf 14093889002893577404510) (lf 8707809036785230168078) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 1315079681447624741) (lf 9372080982320913285148) (lf 1062958371898753094) (lf 1315079681447624741)) (node (lf 1728707) (lf 9298086866831360507980) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 945864784204152902) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 6125057705276382412822) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13758734475) (lf 3244399) (lf 945840592331096090) (lf 13758734475)) (node (lf 15906218155) (lf 900812291967615016) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 141303082745864) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 84670180179976) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190661) (lf 6198817656675055681552) (lf 7453250308979743342630) (lf 99516071190661)) (node (lf 12685058213) (lf 900815590502498350) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 882794047717539862) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 666610817961197582) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981886983952621706) (lf 7379409283991684235292) (lf 1044928580226449450) (lf 981886983952621706)) (node (lf 16980091061) (lf 918836586081779770) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 891803996489564198) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 7231817312605183361044) (lf 3187075) (lf 3187075))) (node (node (lf 1324087980348211239) (lf 9297942726354516951070) (lf 1044950570459005010) (lf 1324087980348211239)) (node (lf 125907840311429) (lf 9298122896727891165262) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070879) (lf 1157554860163170378) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 7305676347593705472022) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 2483101701) (lf 3178821) (lf 8781559988681230073878) (lf 2483101701)) (node (lf 57727112241161) (lf 8043708244528061857822) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 9372081014206750490710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810641) (lf 1157555961688080488) (lf 1810641) (lf 1810641))) (node (node (lf 43433863553039) (lf 3375485) (lf 7305676355290286866468) (lf 43433863553039)) (node (lf 97318524477583) (lf 9371927866530652176424) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 891801246435426318) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399271468) (lf 91267250044936) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 100615985504407) (lf 8043708236831480463376) (lf 8560199068592405823526) (lf 100615985504407)) (node (lf 12282290327) (lf 1116988373153480750) (lf 12282290327) (lf 12282290327)) (node (lf 64327135043605) (lf 765700457674129434) (lf 64327135043605) (lf 64327135043605)) (node (lf 16711884985) (lf 7231871352502177021966) (lf 16711884985) (lf 16711884985))) (node (node (lf 52228882915343) (lf 9297969746852769595420) (lf 945863681672626244) (lf 52228882915343)) (node (lf 17114325151) (lf 9372062984415078187066) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608357357961290) (lf 909820594022334506) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 765693308298412052) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 738675009069023258) (lf 13356032135)) (node (lf 1400875) (lf 6862972514117985091624) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 141303082745889) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 765690004797243400) (lf 15906709733) (lf 15906709733))) (node (node (lf 6420178585566483398790) (lf 878304192522305566) (lf 7453376408669798318116) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 9371783753541599313964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300615) (lf 725162013311025172) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740299874350) (lf 909835981346619400) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 31337759301641) (lf 6641584554839210524696) (lf 1071947978564812838) (lf 31337759301641)) (node (lf 16711622809) (lf 9371927873127721943092) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 88521021751322) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 882783600478027790) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270367) (lf 9371864809538799108124) (lf 909835984567877702) (lf 270367)) (node (lf 1548449) (lf 9150548940839411433544) (lf 1548449) (lf 1548449)) (node (lf 6241869853) (lf 1157536168062566468) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 1044916485598543892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1400971) (lf 3473761) (lf 882790197547794458) (lf 1400971)) (node (lf 1053944578930204810) (lf 9371765736944066543656) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410416455883) (lf 141298653020168) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503777959) (lf 81371645247496) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 1144050657881211000) (lf 945846089486581796) (lf 1220629)) (node (lf 1491124) (lf 9372080991117006307372) (lf 1491124) (lf 1491124)) (node (lf 8781587041621250719886) (lf 1157552657516003348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279994892218925104) (lf 1062977062656868360) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1270046982769180699) (lf 9371864807339775852568) (lf 7748542331546732412970) (lf 1270046982769180699)) (node (lf 4094074925) (lf 9371927874227233570870) (lf 4094074925) (lf 4094074925)) (node (lf 14430134423) (lf 1157552658589745188) (lf 14430134423) (lf 14430134423)) (node (lf 17114718431) (lf 8707908115977032499214) (lf 17114718431) (lf 17114718431))) (node (node (lf 99517413531813) (lf 8043537107742221467678) (lf 945866980207509578) (lf 99517413531813)) (node (lf 46734412128261) (lf 981896876469731404) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087631) (lf 1062958374515998790) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 7453223278585886048278) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11611119761) (lf 3408241) (lf 8781713113267584204826) (lf 11611119761)) (node (lf 12684992677) (lf 918826690477129768) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162629) (lf 17247928328) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 882795691481792520) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117110136283269) (lf 6346436645261274316816) (lf 765703203903062054) (lf 117110136283269)) (node (lf 103915996881045) (lf 7822347324439237607470) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 909815645481811990) (lf 14027432137) (lf 14027432137)) (node (lf 16711868599) (lf 7231799294908138962958) (lf 16711868599) (lf 16711868599))) (node (node (lf 10478020867438799962132) (lf 7895918118056491204636) (lf 1071950177990721578) (lf 10478020867438799962132)) (node (lf 4228341807) (lf 927843785336537146) (lf 4228341807) (lf 4228341807)) (node (lf 14564368585) (lf 945847192018108454) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 693635714663006228) (lf 3252619) (lf 3252619))) (node (node (lf 161631833538599) (lf 6863008537417445982238) (lf 1071972167820623954) (lf 161631833538599)) (node (lf 8412670172895966150788) (lf 9371927887421373104206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587343) (lf 111061479931978) (lf 17114587343) (lf 17114587343)) (node (lf 3326251) (lf 765694408212693014) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 4630814725) (lf 3342661) (lf 8781695096670051434518) (lf 4630814725)) (node (lf 97318121824421) (lf 8043744273325080887326) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 9298276025712291807322) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 141302814425192) (lf 2105561) (lf 2105561))) (node (node (lf 1216014783430656015) (lf 3473789) (lf 8707628904894762926116) (lf 1216014783430656015)) (node (lf 96218744414351) (lf 9298275998224501112872) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806795) (lf 945844441963970574) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127393965) (lf 909820588183601160) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782161559) (lf 9372062961325334003728) (lf 909818392381833254) (lf 118209782161559)) (node (lf 3825541145) (lf 9372080992216517935150) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530389) (lf 891801247240732698) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827377979451) (lf 747675611656667150) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431767) (lf 7379535384781250838556) (lf 1044942873474957380) (lf 52231030431767)) (node (lf 1056831) (lf 9150503904843137646664) (lf 1056831) (lf 1056831)) (node (lf 122610245066955) (lf 1044928582843695146) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375377) (lf 882786898610257940) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852209157) (lf 3490125) (lf 747682208726433818) (lf 40133852209157)) (node (lf 163830319906859) (lf 8043564134837543878696) (lf 163830319906859) (lf 163830319906859)) (node (lf 972891882211819716) (lf 88520215609352) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906676901) (lf 945833992576417800) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842271574581174406) (lf 1135014320159031342) (lf 8781541981979301953572) (lf 7600842271574581174406)) (node (lf 7583703085) (lf 7600977387255553949740) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 747686058761961492) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452495) (lf 108859436351496) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84628054252200188107194376) (lf 7600842268271616311320) (lf 7453367404769078444074) (lf 84628054252200188107194376)) (node (lf 67624193450011) (lf 9372062981116543303732) (lf 67624193450011) (lf 67624193450011)) (node (lf 12617996333166656897046) (lf 747687708901818404) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 114852675792889672121417788) (lf 8781541969884674048014) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319071) (lf 9371909845535072895004) (lf 945864781184254022) (lf 1319071)) (node (lf 2105529) (lf 1117002666804641864) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 1157554859760517188) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 1071938083362816020) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13624270987) (lf 3178857) (lf 8707755000186771390490) (lf 13624270987)) (node (lf 59926403964965) (lf 837761897184313384) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410282221707) (lf 141300532297736) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129453998121) (lf 891795194289242120) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801155093) (lf 6198790635077291409424) (lf 1044925281691566116) (lf 46732801155093)) (node (lf 64325255864357) (lf 7527109347266800336942) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 141297177231380) (lf 5436465229) (lf 5436465229)) (node (lf 8389599349) (lf 1071986461069115400) (lf 8389599349) (lf 8389599349))) (node (node (lf 120407194837147) (lf 9372062965723380514840) (lf 909820591405088810) (lf 120407194837147)) (node (lf 8389107757) (lf 9372080996614564446262) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 90170758955044) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 1062927585170522126) (lf 1056895) (lf 1056895))) (node (node (lf 125906229502117) (lf 774706004842872862) (lf 1044946172412493898) (lf 125906229502117)) (node (lf 117111747322053) (lf 1135019264605814860) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 108862456627270) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 738672810448420886) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13758603397) (lf 3506545) (lf 1071941381897699354) (lf 13758603397)) (node (lf 8707709976289488486564) (lf 927833889731887144) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1157506477624295438) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1044925280483049480) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087250813060) (lf 7600842263873569800208) (lf 8560172046994641551398) (lf 954862087250813060)) (node (lf 34638307581975) (lf 9150512897748741242926) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1062938032812687382) (lf 5839167571) (lf 5839167571)) (node (lf 139654621610166) (lf 7231817309306648477710) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 10478164998020239958036) (lf 9297870667660967264284) (lf 8560181070686570725444) (lf 10478164998020239958036)) (node (lf 8523341879) (lf 8043744288718243676218) (lf 8523341879) (lf 8523341879)) (node (lf 14564270233) (lf 1062940782329954342) (lf 14564270233) (lf 14564270233)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 7600896314765679738910) (lf 1062977063596425320) (lf 127005875314855)) (node (lf 1468220762757857351) (lf 9372062995410194464846) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778329) (lf 1157554860700041298) (lf 778329) (lf 778329)) (node (lf 3506479) (lf 8707745990788493377558) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 1597573) (lf 3375425) (lf 7748524306153106620438) (lf 1597573)) (node (lf 1035923583082487942) (lf 9297996769550045495326) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113812943986823) (lf 9372081013107238862932) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194915959185433296928) (lf 115457378910290) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828891648376964) (lf 3424633) (lf 7453232293481722200100) (lf 918828891648376964)) (node (lf 61026049810447) (lf 8043744278822639026216) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738507) (lf 1157515273717448718) (lf 14832738507) (lf 14832738507)) (node (lf 1071986469458493610) (lf 765703198936973320) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447000599) (lf 7600959357463881646096) (lf 7453376409769309945894) (lf 47832447000599)) (node (lf 12416639143) (lf 8043744282121173909550) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 141297311449110) (lf 117661972979906) (lf 117661972979906)) (node (lf 66528306077785) (lf 7231862345302922264590) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12684861589) (lf 8043537106642709839900) (lf 7748542345840383574084) (lf 12684861589)) (node (lf 12819325087) (lf 9150566947541339553850) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978075) (lf 141298385190950) (lf 67626206978075) (lf 67626206978075)) (node (lf 3482023) (lf 7231871355800711905300) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 1071939182874443798) (lf 13221666949)) (node (lf 128104984289445) (lf 1134993975838375966) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 1144052852273938544) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 141303217029230) (lf 1892581) (lf 1892581))) (node (node (lf 96217938927759) (lf 3473791) (lf 7453367401470543560740) (lf 96217938927759)) (node (lf 131404458746023) (lf 9297942734051098345516) (lf 131404458746023) (lf 131404458746023)) (node (lf 61029271330891) (lf 1157554856136638478) (lf 61029271330891) (lf 61029271330891)) (node (lf 1135037413527748780) (lf 93466675986440) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 819742003801809030) (lf 7379400274593406222360) (lf 945847189400862758) (lf 819742003801809030)) (node (lf 12416639129) (lf 9371846808334429126708) (lf 12416639129) (lf 12416639129)) (node (lf 121510330671253) (lf 1157540563290570778) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523833403) (lf 8560054940210190172174) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218076303) (lf 837755300114546716) (lf 1071964471641882692) (lf 122606218076303)) (node (lf 1564861) (lf 9298086864632337252424) (lf 1564861) (lf 1564861)) (node (lf 8191345281055680184474) (lf 93469293838378) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522833) (lf 909808496777183252) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 765696606833295386) (lf 40134926082057)) (node (lf 102815948431499) (lf 7379508369780556333096) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663051) (lf 88521021014024) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 738671705165299720) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090458612408334) (lf 1135017070347386952) (lf 8707773020082839044132) (lf 10035389090458612408334)) (node (lf 11879702697) (lf 9298086849239174463532) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 1157532866306408468) (lf 122609439694991) (lf 122609439694991)) (node (lf 1076488969238724782) (lf 111058459639816) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 972878685320454294) (lf 7379535382582227583000) (lf 7453376411968333201450) (lf 972878685320454294)) (node (lf 12819325099) (lf 9371846809433940754486) (lf 12819325099) (lf 12819325099)) (node (lf 14564384967) (lf 1157532867380150308) (lf 14564384967) (lf 14564384967)) (node (lf 1153060608667254972) (lf 909805197839646734) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 29140078370853) (lf 1134992876326748188) (lf 1044943973389238342) (lf 29140078370853)) (node (lf 1614019) (lf 9372081006510169096264) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 141300398506052) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 8781343815899115896854) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13758505099) (lf 3244397) (lf 909811795312066586) (lf 13758505099)) (node (lf 11611234469) (lf 7600959370658021179432) (lf 11611234469) (lf 11611234469)) (node (lf 8634004080183119200394) (lf 127554154201096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 891797393312530440) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10182981059645553156100) (lf 6862891436130552741904) (lf 90168141709348) (lf 10182981059645553156100)) (node (lf 93091568025198314593222676) (lf 9297996778346138517550) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 1157516373765963798) (lf 5436448785) (lf 5436448785)) (node (lf 7852433461) (lf 8188231688) (lf 7852433461) (lf 7852433461))) (node (node (lf 981871590655615114) (lf 6641539521041959993372) (lf 8707908131370195288106) (lf 981871590655615114)) (node (lf 16980091067) (lf 9298059835337991585850) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 1157518573862993958) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 7231799298206673846292) (lf 2105597) (lf 2105597))) (node (node (lf 1026919682631049348) (lf 7895990176750040891422) (lf 111058862637130) (lf 1026919682631049348)) (node (lf 125907571875973) (lf 954876378217087054) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967070935) (lf 1157540566511796298) (lf 14967070935) (lf 14967070935)) (node (lf 3424553) (lf 747680009300525078) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 106661890015364) (lf 3506497) (lf 891795197376643094) (lf 106661890015364)) (node (lf 22542605918217) (lf 9371846796239801221150) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393151111) (lf 1117010363386036310) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 115457378959442) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 3539321) (lf 747687705881919524) (lf 1171471)) (node (lf 97318524510375) (lf 981877085260431400) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 1157518572252381198) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 945847186716147720) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1252047979033067543) (lf 9150485859658302554128) (lf 8781541983078813581350) (lf 1252047979033067543)) (node (lf 12282290327) (lf 9371909855430677545006) (lf 12282290327) (lf 12282290327)) (node (lf 64327135158341) (lf 1157515274522755098) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 8560027918612425900046) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 17044242358287) (lf 8043564128240474112028) (lf 909834884653596740) (lf 17044242358287)) (node (lf 17114325175) (lf 1135009369001164858) (lf 17114325175) (lf 17114325175)) (node (lf 50033349713947) (lf 1157532867782803498) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 747678910191550484) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 7453223280784909303834) (lf 13355835527)) (node (lf 1044936279962468516) (lf 6420241649148895789096) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125765) (lf 141300532297761) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892547) (lf 666610811518697480) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955783) (lf 878288799225069596) (lf 8781532974780047196196) (lf 113810124955783)) (node (lf 8781505959783715651750) (lf 8043618180232095678508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197523471) (lf 141296774578190) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1071964470836232200) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963870386419851398) (lf 7379409281792660979736) (lf 1044926381203193894) (lf 963870386419851398)) (node (lf 16711622837) (lf 9371900851529957670964) (lf 16711622837) (lf 16711622837)) (node (lf 972894631594852500) (lf 1157554856941944858) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727732084829) (lf 765690010166181902) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8191210140627843104910) (lf 8043681221830785957916) (lf 8707773038774536716358) (lf 8191210140627843104910)) (node (lf 2105535) (lf 9371900862525073948744) (lf 2105535) (lf 2105535)) (node (lf 999919527894007962) (lf 891820489163980868) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 945837293393559572) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205152083657170948) (lf 3375457) (lf 7748515301152875118618) (lf 9740205152083657170948)) (node (lf 129205167022219) (lf 8043600163634562908200) (lf 129205167022219) (lf 129205167022219)) (node (lf 181424653697099) (lf 91270269943816) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040911015) (lf 909808493555515400) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940559) (lf 1135026965952036954) (lf 8560235096289913225252) (lf 14026940559)) (node (lf 11879653521) (lf 1135001672419770412) (lf 11879653521) (lf 11879653521)) (node (lf 131405532684431) (lf 945844442366623764) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695729) (lf 1071972167417741320) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 50029859676187) (lf 7822320290746845429784) (lf 8781541985277836836906) (lf 50029859676187)) (node (lf 4094124077) (lf 9371909859828724056118) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631447) (lf 1157536165915082788) (lf 122609976631447) (lf 122609976631447)) (node (lf 14093889002893577404478) (lf 8781596013080202592270) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 1315075283132653572) (lf 6346436652957855711262) (lf 1071965571153510470) (lf 1315075283132653572)) (node (lf 1613893) (lf 9371873843126332932172) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 1157540566243360838) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 6272631657866327261206) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10537279621) (lf 3285391) (lf 8781695098869074690074) (lf 10537279621)) (node (lf 11879686309) (lf 9150485872852442087464) (lf 11879686309) (lf 11879686309)) (node (lf 44535388921925) (lf 130852689133576) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 84670582833160) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136316053) (lf 6862900443329807499280) (lf 7748398214159633039398) (lf 117110136316053)) (node (lf 12685058197) (lf 9150485876150976970798) (lf 12685058197) (lf 12685058197)) (node (lf 14027448525) (lf 1157532866440626198) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 666610818363850766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 1062942978333311018) (lf 1286173)) (node (lf 12684992669) (lf 9298077849736501100602) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 1157533967026012198) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 7305604288900155785236) (lf 3195139) (lf 3195139))) (node (node (lf 1324087980348211239) (lf 6862999530218191224862) (lf 8781713144053909782610) (lf 1324087980348211239)) (node (lf 7822338331541218279556) (lf 9371909873022863589454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 1157555959674814538) (lf 14967038159) (lf 14967038159)) (node (lf 3244331) (lf 7453250300183650320406) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 4630585349) (lf 3195205) (lf 909809596288811030) (lf 4630585349)) (node (lf 26940786647049) (lf 927828392173748254) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 1117012562409291866) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105565) (lf 127554154299496) (lf 2105565) (lf 2105565))) (node (node (lf 43433863667727) (lf 3391869) (lf 7453250307880231714852) (lf 43433863667727)) (node (lf 131403519221927) (lf 1116985074618597416) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 1157533965415399438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 91267652698120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171548823) (lf 927820695592353808) (lf 8707773021182350671910) (lf 118208171548823)) (node (lf 3825655833) (lf 1135002771931398190) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 1157518573057687578) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058409375531192) (lf 7748380186566983991310) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 52231030431771) (lf 6863008536317934354460) (lf 945863682075279428) (lf 52231030431771)) (node (lf 516157) (lf 9372080998813587701818) (lf 516157) (lf 516157)) (node (lf 121510733439179) (lf 1157536166317735978) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211535) (lf 765693308701065236) (lf 3211535) (lf 3211535)))) (node (node (node (lf 891803995751956615) (lf 3342667) (lf 738675009471676442) (lf 891803995751956615)) (node (lf 32438747504683) (lf 7379481348182792060968) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 141303216980001) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 882783596853706760) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600770206283894702214) (lf 900827138461597726) (lf 7748524313849688014884) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 7527172396562072010796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967755) (lf 725164212334313492) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 945864778902454280) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84626873552489231146975240) (lf 7379454317788934766616) (lf 1071947978967466022) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 1116991671688364084) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 141297579884570) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329366077) (lf 7748524301755060109326) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270365) (lf 8043708243428550230044) (lf 8560235114981610897478) (lf 270365)) (node (lf 2105533) (lf 9298122893429356281928) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 1157540566109143108) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 1062930883705405460) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1663115) (lf 3490145) (lf 7453376403172240179226) (lf 1663115)) (node (lf 1053944579064422538) (lf 7379535391378320605224) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129206509478091) (lf 107762944606216) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908841) (lf 81372047900680) (lf 1908841) (lf 1908841))) (node (node (lf 15944596496389) (lf 1144052856904466556) (lf 945846089889234980) (lf 15944596496389)) (node (lf 1523892) (lf 7379508373079091216430) (lf 1523892) (lf 1523892)) (node (lf 8781650092566125297806) (lf 1157554856539291668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1007733) (lf 1071984262045827080) (lf 1007733) (lf 1007733))) (node (node (lf 1270064574955225115) (lf 9298086838244058185752) (lf 8560199070791429079082) (lf 1270064574955225115)) (node (lf 4094074909) (lf 1116992771199991862) (lf 4094074909) (lf 4094074909)) (node (lf 14967038103) (lf 1157554857613033508) (lf 14967038103) (lf 14967038103)) (node (lf 17114718399) (lf 8781695092272004923406) (lf 17114718399) (lf 17114718399))) (node (node (lf 125905692598437) (lf 6420241643651337650206) (lf 945866980610162762) (lf 125905692598437)) (node (lf 1459208065542299652) (lf 9298140910026889052236) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604059) (lf 1157554859894734918) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 7748371183765775745046) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13758603409) (lf 3441009) (lf 1062934182240288794) (lf 13758603409)) (node (lf 130304812884133) (lf 9298077839840896450600) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249052440094493458500) (lf 10805526536) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1117020816129196200) (lf 891802890870751240) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 810733705035423876) (lf 7379454313390888255504) (lf 765703204305715238) (lf 810733705035423876)) (node (lf 846777897163456660) (lf 7896134300734210031662) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027432081) (lf 1157536164975558678) (lf 14027432081) (lf 14027432081)) (node (lf 17114521783) (lf 675618017215954958) (lf 17114521783) (lf 17114521783))) (node (node (lf 10478164982626875818004) (lf 8043492070646436053020) (lf 93466676592682) (lf 10478164982626875818004)) (node (lf 4228341791) (lf 9150512904345811009594) (lf 4228341791) (lf 4228341791)) (node (lf 16711885013) (lf 1157540564095877158) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 6125057704176870785044) (lf 3260675) (lf 3260675))) (node (node (lf 100617059377319) (lf 8043600158137004769310) (lf 1071972168223277138) (lf 100617059377319)) (node (lf 1630279) (lf 1117005965339525198) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 141300801159242) (lf 14966972575) (lf 14966972575)) (node (lf 3391789) (lf 7305793441184017317910) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1220741) (lf 3162439) (lf 1044917584707518486) (lf 1220741)) (node (lf 101716168335525) (lf 981871587702292510) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 9372063002007264231514) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 1157555961956515948) (lf 1777825) (lf 1777825))) (node (node (lf 1216014783430770703) (lf 3506557) (lf 8781415881189735350308) (lf 1216014783430770703)) (node (lf 131403384971431) (lf 9372062974519473537064) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806791) (lf 1157540562485264398) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135037413930598604) (lf 1044928579017981960) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615985488007) (lf 9372080975723843518480) (lf 8560235097389424853030) (lf 100615985488007)) (node (lf 8120639529) (lf 9371765743541136310324) (lf 8120639529) (lf 8120639529)) (node (lf 121510330785989) (lf 1157533966220705818) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615707) (lf 7231889366900686536718) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614550798350) (lf 7527109337371195686940) (lf 1044942873877610564) (lf 86441664369572614550798350)) (node (lf 499769) (lf 9298077857433082495048) (lf 499769) (lf 499769)) (node (lf 122610245066907) (lf 1157552658992398378) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408145) (lf 882786899012911124) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134925950981) (lf 3359055) (lf 7305676349792728727578) (lf 40134925950981)) (node (lf 163831125213227) (lf 783718701655769128) (lf 163831125213227) (lf 163831125213227)) (node (lf 1044949476249747652) (lf 141296773742600) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15369543845) (lf 1044913185854963720) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574514024582) (lf 1144021519950659638) (lf 891802893958037540) (lf 7600842271574514024582)) (node (lf 3288670225) (lf 8043699245025388494892) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 1157516373631746068) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 108859839004680) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 119307280507029) (lf 7379508360984463310872) (lf 8560172049193664806954) (lf 119307280507029)) (node (lf 67623924883483) (lf 9372080995515052818484) (lf 67623924883483) (lf 67623924883483)) (node (lf 12617996333166656798742) (lf 1157516374705487908) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 114852675792886373586534460) (lf 891790799330131982) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 981870488190664732) (lf 945864781586907206) (lf 1319069)) (node (lf 1450145) (lf 1135017065582559304) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 1157555959272161348) (lf 8389369885) (lf 8389369885)) (node (lf 3244315) (lf 81372048687124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11476885643) (lf 3211625) (lf 8781541976481743814682) (lf 11476885643)) (node (lf 11068532865974057410602) (lf 9150422822457658785832) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 129207314800843) (lf 111061479538696) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 909809593067159560) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801187861) (lf 7379382255796850196496) (lf 1062939679798427684) (lf 46732801187861)) (node (lf 33538661720085) (lf 7600896323561772761134) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965263) (lf 88520619147284) (lf 7583965263) (lf 7583965263)) (node (lf 8121131093) (lf 129750157590536) (lf 8121131093) (lf 8121131093))) (node (node (lf 102814874558603) (lf 9372080980121890029592) (lf 8560235099588448108586) (lf 102814874558603)) (node (lf 8389107741) (lf 7600959380553625829434) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 141298250973220) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 1062927585573175310) (lf 1056893) (lf 1056893))) (node (node (lf 810742502202318980) (lf 9297933719155262193694) (lf 8781713139655863271498) (lf 810742502202318980)) (node (lf 125907840344261) (lf 1144026463994773580) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 141300532674630) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 7231871356900223533078) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13758734469) (lf 3539313) (lf 84670583570458) (lf 13758734469)) (node (lf 1433647) (lf 9150512894450206359592) (lf 1433647) (lf 1433647)) (node (lf 14027432139) (lf 1157507577135939598) (lf 14027432139) (lf 14027432139)) (node (lf 15906726059) (lf 1062939679260966920) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087519248516) (lf 7895990169053459496976) (lf 8707745999584586399782) (lf 954862087519248516)) (node (lf 12416639143) (lf 9298086850338686091310) (lf 12416639143) (lf 12416639143)) (node (lf 6107603027) (lf 1157554856673509398) (lf 6107603027) (lf 6107603027)) (node (lf 139654621479094) (lf 7305604285601620901902) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 10537361557) (lf 9371657643955939688476) (lf 8707755023276515573828) (lf 10537361557)) (node (lf 4228243487) (lf 963872582355566650) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 1157554857747251238) (lf 16711884953) (lf 16711884953)) (node (lf 3326211) (lf 7748371182666264117268) (lf 3326211) (lf 3326211))) (node (node (lf 127004935774343) (lf 7896044219945569435678) (lf 1071984262448529512) (lf 127004935774343)) (node (lf 179225630408775) (lf 9372081009808703979598) (lf 179225630408775) (lf 179225630408775)) (node (lf 778321) (lf 1071972170840522834) (lf 778321) (lf 778321)) (node (lf 3391797) (lf 8781532967083465801750) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p41909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2a9d7c1510e4634ea9d6cb4b0bc627e29d5c5bf02f91b2e31686fc8d931b2c31686c8a7530d2c16c53a78c3a0f0c1de8148a74b368470f82851afd4e8e6f184a31c554e8602c816ca73f1d9c33d869ea73b192c361539b8c9a4dfa9ccc7690eca192c37d53978c4218740118444a72b04cc000804f0ed61e3e448878ea5631f949588400a7270f041d78035005e0ab29c8c3c1075e00c401582aca71f154c9bf538d9c564e2e36b8e26a7130164007523785c248da9c3c6db1c014e163b3867f0d3d4e0e16581d504514e063b0855d0ba6181a9bfc3c908314dc627a9370a68f4d1c0be53518c1e1d949a8537d875e183c0d7415f82be003a9bdc32d05a94de631b83f4a6ef014c043533da67a181a9bac6070ea24cc4427536f837e171c9b752e78ed24b9a9b9c32d064e0b529b8c3dd08794d061638053269e003c0b2838526814dbe2f48624a6db15d4296536b850607c490f92c294170f1c27885e926c6282c31284550aea0fd29b4c1f904514d9e307861107894d96332866b0c654d8e2e085c307e932ee65d8cb907894d8622a84d2a6bf0e2c16c53578d9a1aca505c4f126ae18924f1ca0b012a024c4f14a0b94160244575535d878e0fca999c75126660e929adc38d070e0b629acc1d504654bae97586fca6af10bc269535588aa02129a9c3c9080e003a9a8c4d309b21a04362534f80a6020a9a6c78b10b54d2e38693498f0a221a9a3c6070f8a22644285315a62a05d29a2c8990fed4d0e195832505a94d0612181f905594cfe3408632a67b214499dc8991081215e3c488570c0d4ce62c98778a66f101c01b533587ba14ca41ec85910794cce4039331914a228a3dec7bd0f5f224c3d7532fa1ae163c866532d846200d4221532b9a8e35141e253298c6e0fca993c29b04ad4c9632a8632a5cf19b438b47f9a5ce1fe2991cd611ac60f12990c1c1260e18741e2531f87ba14a298ec17d05ce1f1c4448800a63718f431f8496828307040a053198aea13d41ee8444a62f12941ff53158f960e943c4880ea62732f465f83c4a62306f40e0892a9acb35946b383c4a61f00d400747f18f8221bc3f8530d8af24c1a985c2f101ed330e6608cc307894c260e0857d028d4c1e0e08146835706f41c381aa8f2f1e5c449882ea5d718bc32992eaa60b027c981d2f710454c063268632a5cb0d7c97252ff8d064bf63258632a5f7027c97cc7df25ef22043cc52f58d020f2c325863f0c654bce1e5868508d54bc61ff92ef90421dc4417844ea5db0f242a8850aa5d7194401b800ea5d30b5c16a830d0699200e4528802a5b70f3496d441187921042973c87b0f914b3e17c92cea5cb1d7c2df83a502fa2024971c8990f894b863b186d325bf0e9443c887b10194b7613c81e6a5b7148c284477982b21f043bc883308a54b6644c8874a5af0f1c218841085fb0154133808285f70bec17e83a4a5ab2294422483f914a20fa432c89110c949d693a8450a5a70a0c968d26d0fda08f2967c33705b14b3632587008fc31f843d8c86f0f614b2e3b3876517fe1ab45fc4a5f87820ebc3408685055d29763b48a5f14ae196452e52a9a5520ffa964c84d10494b1e9408452a58b4aec12047738ee60002961c28304814b060f881d1257f4a143ed47bfa4fe1efa607c05125151fd63b48c0e8f031e043fa52bd8f02207295dc7f3257300043bdc77d0ef54ade229927504814ad63c087e4a5671f9420192b18f02209a957c18f02b2027c3de92ad91261e5a955c7690cde19c420d820d07fe07c4954c825109a1f8a5abc7690cba197c5ab4c0f8cba197c6074831910220c23f7c01d03a51dd63f781cf0eea1f52953c7810fb14a963f687710fba1da43b29249a4921bf2951c6d91c414a463b39290a5430f2c011848507e94a7e3b687d103a54a763b383c1076e015c01184850d3e09f4045529b80ae008c242808aa533074c94bd2850fd509a63b38268a47b000491e81d2a52b03d4007426984d21a82949c28504794a46241869ea51f14d437d528d851607d2945c023001d4a2606e8cdca50f189c3b486210c3a191c21e8678a50b22443e8528388a24a06000883124ff22043b9527d80a202e293dc01d039d49e636e8bf8a48f01449354aa78ece491c553527788e600742289257a4ae0f5a93ac7f324e7213441a52458ed21d9c922527197ba49be36e8bdaa4db1dc43ee81f0a4d700bc00752699abe084470c41ef8ee21f740f752678ed21d9454f8a970d5a2902932c7710fba498e92482d8a4c3128c92fc45324bb100c92dd235105d496622883db24af20b492ac8911029494e00d83daa4a31da43b285510df5493e10a8c70a49b0be416c524b84b208f2924c2f903e9491e3b3868f0d222c5a553caa70d162a92922cb150dba2c5a921c02b001d49060e8923f800248f63e888910ed548ee028800ea47311cc1ed52378032074a91ac893104148ce44087eea46334cc6f7858f1c014886910824095b31da43b38ad915fa1bac57f522f9bbe37cc2518e26a45b2fd43568bf0a4571bec914c3130ab5489e2a9850aa44b379c36c8df2a4474854910c1f5243f1fb490ec8930fb9486e2518402a433340c1428ceaa42f1d9414f86c4a42b0a141205213850a07d2908cd9f050a3852907c311241b194c37e520b9c020a146bb520987820ef40fb822aa40f188430e84050875) (ReplayFast.packedGroup 6 0x14645a4868b02f218841e183c101a6028c0528adb16961b243578e1e9083188430e80a70886195c3ec83cf0eca2d6428c8b4909ca1d9c5ae868b0b7622fc3ad83c3078211ec41c878310ea1b541618903181e034a053c7d907ca0f3c0bc876516b21d9c5ae851916921a2c61a84e50b761da45ad875b07820ef41d784311082384c32d8a55046608c432a820b13f211ec9ec88390f061e7c42888750c0e029c48180870586031c13393b4814f1d9431083c30782034c05480a727591f663ec861d0c4210f44fc8b4e8fb31f6430e8621087a21043b28b590ece2d7428c8b490d1605e430b83c3077a335c0a4852b128a04cc67f8553025927e6420876516b21d9c5ae851916921a2c0bc862107860f04029805126fa34bc0698ca713f2240c0c7809319fe2d2c202812e969f007c30e8621087a21043b288bf001d21063b28b590ece2d7428c8b490d1605e430783c307820ef41db83af005e00cc20581b1264233fc5a789f9020a251228cc7d902f21d9445f86210c3a185c1e183c1077a0edc1d7930f14aa14641ee9371092e015c299801f001e00bc01980d32642240c02089448a331d945ac876916b64c3c52a865b063e1f640bc876716ba22fc3ad86210c3a185c1e183bd169a1ba42b185b70e1e22143c1884127721a345568079120601044a28149260e035428c83cf092e10f402b807f0066003a9dcc7670eca2d743b48b5b169a1ba40bc8e20a61f05e49878e2102f21d943b48b5b0ece2d7445f86210c3a185c1e183c1077a1ba43758b4d163e0f749b8853301e6125c00f8057001e00bc01a80d32706020a987c1790eca1da45ad8b590ece2d7445f86210c3a185c1de868d27ae2ab403c89032772125c222843d00ae01fc040865713364f649e486eb163e4c3c9c153d98eca1da45ad88bf0aba2d3c205800ea7931d9c3b28b5d06be16fc5ac84ed058606ec3b48b5b0eb60f0c9e453d58ece1d945ae835f0b7e2d6427682c303761da45ad875b07861ba42b193c98e1e221444387830f0a1f143d0885302f6031c303814b032a023c9be89f8a7731d945ac876716ba1a3455693d70ed22d6c3ad861d07860ef41e783dd169a1ba42b185b72792195c38788850f06210428c80d50292251406d93b8a7931d9c3b28b5d07c22d643468aad117e188430e83c1077a110c118803527612d56035800e833b04043b3876516ba1d6c30783c3075e16fc1af860702f60e940ce814b035a27e23ecc76516b21d9c5ae93c90d1a1a2c5568b4927aa2d5403c80811206266c0dd82c30b7e0d7c9e8879f0f061f143ec817ca7af1d945ac876716ba1a2c5a4868d155a1da45ad88bf0c3a0f0c1de831f06420c6c52a8945163e4e0c0a4930701da00c49d853d58eca1da45ad8b4d0ece2d743748c74a7a301e448186cb83761b2a9e4c17918d94f1620093b787b24c7e92a881e96ab05e43b28b590ece2d741ee8b49112f1a2c63647d98c3a185c06a85328d9713b406541798eca1da40bc86270df905e636587650ed22d6c3b3861d0c2e1a7c3ec81790ac6159c5a6931f168d05e63ec87670d961a7c9db86890eca1da45ad8b5d0eb6187430b860f278a03549e486e90dd62d3458f852901de03cc2418945133606e42df835f27a21e0c3e2889702f21cf40a585a716aa16449e9c5931bcd4f463b2876916b60c843ad88850e194f269e280d50d121d943b38b5d0eb64f244cd81b70b7e0d7c9e7c73f113e1e243e5817ca7934f143b386cb0d3e1a849db86890eca1da45ad8b590eb64f2438788870f0a21dc03c8903279b0b0c27686d4a7970d6439f53c986420c6c4a280e9163d4f163ec87670d961a7c3508765278a4ee49db86890eca1da45ad876716ba1d6c30e83c3077a4f0c190814912894f163b2876916b61d9c5ae861d0c2e1ba42968b4ca7870d7c2df870f0e7e4f0644292879132225a3ecc7670d961a7c35093b70d121d943b48b5b16b21d6c3ec8a55063e0b049e1928727821c3a943d28701aa1d9c365869f0eca1da45ad861d0c2e158c2b38b4d266a2d1a9e1c7670eca1da45ad86dd16b94a1e3b2876916b61f6452a831f09f61d9c365869f0d424edc5ae875b0c3a0f0c1de933b169a4f0c9e2870f0dd62c7c9438079120601044a293c781de0522943c769188631a429192870ce14f163ad87670eca2d743b48b5b276e13ec3ec8a55063e4cec5a686cb0d3e22fc310861d0aba159c5a78b4707ba18cc204843ca7871d945ac82c10ece1b2c34f86a1276e1a243ad93c1910e1e1443b86d509da4efe03c8902a6771ba42b185b70e1e145c99d8884a77700749dd83daa77b191433853bb903a4a9c0e952bfa57e07ca9d9c7d7257b213440d47d98eca1da45ad93b3041a1d9c365869f08da1a8412c93b716ba22fc1de83b727762c7c0ea82f70c664ef43748b4d0a464efc6aa8dbb039a00743ec92bd07b54efe3b386cb0d420ef43249382a77b191470c53bb8eca1da45ad8b470ace1d9c365869f0d424edc3448b5d0eb61bac1ac831b0e1e22143c188970e7e16fc9dcc08113354ece3658765117e4ecc3328632a7671d943658767276e1da45ad8b5d1c321bac9d98b1ea76f1d945ac876916b619645a3865b14aa195c36586210c3a0b549d9863b08894ed6368808f0d520aca9d9c76707820ef49ac86a0a76301b400747bb8f161eea365c7650ed2)) (q (ReplayFast.packedGroup 6 0x384c32d823314f10b8e0bd87650ed22f8c3b38be517be00841718a790cb6200456181e30d1a18e470948018ed21d945f1876717ca1b7440081dd04ce1da43b28be317be0b8c53c865b1c322d3c3388643169120063b4876517c62f7c1718a790cb600843b38be51652079437586391c310b8e0e287650ed22f8c3b38be517be1d6c4008ba10ace13a432c87f71586075459486eb06b20c6c38782e311091fde15e868d06ba098436a92d90fed2006010817b0eca232c3b48be30ece2f945ef86210c3a185c1e183c1077a0edc40086eb0dd22ca45e981d515861a346368b5901e605240c58cd712aa014c0998087001e33fc01580d296b318841e183c1011a022c02880d2900300840e287690eca2f8c3b38be50c4218741e183c1077a200448980d300a22d6c4da808b0b7e0d7c0ea8b2906364c3c06a80d916b14c3e0db931c96b705ec3b2876717ca2f7c03a8b5a900305ec3b2876717ca2f7c40081d516b520063b28bdf09da0b0c0dd81c50ed22f8c3b38be50eb618741e183bd16520d6418d930f12aa052406a82e70ffe20043c187850f3e20243e380c7074a4cb49d589b4a65b023c3b283c302fe4df450981931a6d4c3e3b4876517c60c6c3b38be506b200840e2861707860edc2b5930f01aa03644da818b00a64cb4171c7830ffe0b8a996c7690eca2f8c18d88cb0eb62214387865717b2003a987c7690eca2f8c2b5831b0ece2f941ac8bdf09da0b0c0dd81c50eb6183c1e183af05ce1ffc3c1879f0f6a20240638139074a023c08081990362284a90bc683242d2f66310861d07820ef49964bcf806a08c25adcac30d1a38825acc14912a92d3e31c87690c9208843384b4d8dba38625a5c02d001d2d267138da90eca0f041d782af1b0e0a145794b4787ae2c7e9d981ce93371da43b28be30ece2f941de83b70dd61ba45948bd305ee035407980ef136a25540db85bf06be05f42b58321027a1a9e3e288990f6905ee3b4876517c61d9c5f28bdf02f61bac594899b0d4e196c53c417b8ece1a9413c87690eca2f8c5ef83c1077a05ec1198a790cb638620bdc7670d4a09b4344876517be1d6c310860f07820ebc32b86350d3e4e7c33e817b136a01d448981bb058613b436a887d0f121e94063808f0566135c5798095179d05ee3b2876717ca1d6c30b860f076e0ebc0db85bf06be1cfc44f87890f9605ec0a5834d0b562dc40a88bd8955b1e1c43c46a78ece1a9413c86a70d121d94465876917c62f945ef875b0c420f0c1e083bd076e1ba417b8bd301aa03cc07789b512aa06dc2df835f02fa15ac19087c50f061ed443a813d133629e416080410daa244c26f806501a62f3c52ac0a5001d266e3b2876717ca1da45f186e917a60ef43528279076e0bdc07989b506be1a242df875b036e03540be87cb0f12227c39e826d0d4e232c31083c3078208cc9c186350d3e19f44cd8053001e02144fcc02d01a5266e3b2876717ca185c30783b7075e0d342d58b710e462f62353c7670d4a1d941de83b7003e1a9c4cd8b2900420bda353c7690eca2f8c5ef86570cb24e5c5d046a58d4e18a4352499b8ed21d945f1831b0ece2f9437586890eb618741e183bd00f6007c4da8149278615ac4aa494587820edc02a827c8cf319e431386769207317462c841d18d120a643d8828917f09e43504897878e1d941e083bd0cae22fc32c865f112e2a6a45fc657078e1da43b283c1077a309432e8a9f112f0674016800f0a3300a4119419d878205e61de8230814f1d945ac80a7168e13a43b48b5b0cb21d9c5ae8897155a1a343ad82bd0daa21e43c38855101a21dc3c287b710ea1e0c3fb87c502f238843758b1f06ba27e44a28321037214642b383bd076e09840e282f701aa03cc09c819d1335225e3b289f9128a14645ac876916b6029c5a3865902f21d9c5ae88bf0c420f0c1e083bd076e2d2c3758b1f12062d243458e13169a0bdc13e80f501e6015444b800f010a011c0698a55005a4e0a5a6c76903ba075433c489782f21d945ac8767112e2d72481c7650ed22d6c4fc8945064206e40538b470ace2d642748b4d010201e44cd890305864f443cf87a10f461e0c3c287870f8a1edc4068855033a04ea3f4c78b0fd12d2e3b289f9128a2d640bc876716ba38843458b4916962d363b289f9128a029c5a38043277d27e628c87650ed22d6c5a68b4f274e03bc0758b1f13360c6c4fc4b4f8a321d943b48b5b0ece2d743758b1f01de4e9a5a6c5190eca2d643b48b5b02f21d9c5ae861d07860ef4556868d1c421bac9e38b1e96971d945ac876916b6029c5a386590ace13a43ad83210e1e221c3c289f903721e844cd807512060b0c06549f98eca2d643b48b5b014e2d1c32c85670ece2d743ad93c327921a2c4818079169114663b28b590ed22d6c0538b470cb21d9c5ae88bf169a1ba428c802310834ca470c45198ece1d945ae876916b62d343748b59014e2d1c32c8179117e188430e8617077a14645a4849700ae38843468aad00f201fc040890313364f5418f8321063629544a28b1f001e4c1c01893828a331a2c1e88dbc814f05e43b2876916b62d643b38b5d0a322d2434580a7169a1f663748e20814f1d945ac8519169213943b38b5d0d1616ec3ad86210c3a1f641e780a70886195c42089f912060b0c36a88750f062b6e41c847a93f31d945ac876716ba) (q (ReplayFast.packedGroup 6 0x272c1af8c2b0b6e03543ad93ce88bb052c3b487650786117402e8c1f26fa053c51540e98ed21d940748b3d0dde377c6e186210c3a10f43b48765178a107c63a4c2b8ed21d940db81b9139625740748c390dde2cf25f1c4930fa12f7e3e6819e97a722943e64b5982264c1a26fc7650ed23094310860f09be13b45fe891d014a134a3b8c77110420ffa3e8c50d0fa22b0e1e3876c8fa31f440cd87650c4218741e083bd16b218f431a843b15861ba46e18e1907a2196c1198a729743018c0074ac395862d6e3718dc296b31d9c0cd87690eca1884307869f273e18b433e84d116b21ba45fe8b5b158636c46df84a31b692d6e3b486210c3a10f43374b598c42183c26887650c3a377c6e18e271be60f44251843d17511f460cd850d0ed21d94310861d11a63094374876d1b860f4421e8bc08edb18ec59443d58ece1d943b48c29180e158c2728e210eb6188430e8dbd07a2143c1ea8bc71bfa10ec32b876d0cd62a84160831f0daa4d2c43b476d8ece1d9471087691852301c3768b3f11ae375c1788d570a0e14d4200881f0eda1f440e8820d27792ca601383f495e7009c9bc4ac38ed21d94310861d079e0f4421d8bc492ab1da43b2895494f3014c9be4945928a003a4aac5590df5232e481842711951df63b387650efa25546134a138cbe2a6a4a9c65b14e5244e310861d088a1da43b2895b12ba244c4a949b5808a31a24cdc6070e1e4d2442949558d1e2b523bec7650ef9244e32c89031b76232e20f8dd290131da430e8621087a19e43b28bc512ba2a7c023890290031da433c8765184a256c54d8bc10cbe011c634477d8d161a4456842e38ed2188430e83c1077a08a421e86490cdd066e171817b0eca2f7c3b38be503361a3456189450efa232c007899b0eca2f7c3b38be503361a34561880900ea244c27682c303762d640bf80d51002195c3b48be30eb6183c1e183af16b62f4c2b186e905ca1c3c69b8b29110e223407487850f1225543d087b90272031c080818f035a284a404c77d05c605ec3b28bdf0ece2f940cd868d158625144658b59001e03543b48be30eb618841e183c1136a02140db85bf06be05f43e289f90f0629e440482c101a6028c0508af314260dfc18f83a496b32d6417187650ece2f943b48be30c3a185c1de83b705ee4e9c2968b2912aa2f4c5b8c6eb25112d66171817b0eca2f7c3b38be503361a3456183b7078209f43be88010cae232c3b48be30eb6185c1e183bd16b218dc1fa8523274e0bdc4aa8b2905ae15ac190834b05ca062c06c89b496b31df4171817b0eca2f7c3b38be503361a3456189451196003c400876917c6188430e861707860f045b88a790cf20c7c5ac8bd30a662d6c04280d3005e10f25adc0d51002195c3b4876517c61d9c5f2875b16b52dc63be82e302f61d945ef876717ca066c3468ac3128a232c00788010cae1da45f1875b0c3a185c4cd8b5917a614cc06a89f9010a2d6e07580f312aa2ca42b582e493f318841e183c1077a27e411442e58dd60d6417287ff8e1e1ffc44c888496b30b8c3b2876717ca13ec40086570ed22f8c3ad83bd076e4cec06a93a705ee255406e8b2893371da43b28be30c3a0ef4190831912aa029c08c930690f30c5437f481b8e720f5a3fbc3db0e734ecc0e8419b8fee1df4171817b0eca232c30b83c3076e1ce40cd830f001e2514029805116b2062c9be812701d20b520cdc7f70efa1d94465923b03351fde39c8031005a066a39cc17b18da0b8c6ab876507820ef43fb419b9002195c3b28bdf0c420f041e180d312260b0c3ad84ed0daa21e43c38855101a21dc3c2888702f6329c61a876917c61d9c5f2860f077a0edc1d78cff264206c44aa8a130ad60c840cd81990e1e181c39c83a48fef08a46bf820f14f11df63be88010cae0b8c0bd87690eca2f8c3b38be517be1d6c30e83c3077a007c4cd8c6d185605243468955158615ac19080710e1e244c44782c309da032c3c5c78b0f4d1df6171817b0eca1d9c5f28bdf0c3a0f0c1de83b7003e05244aa877d122601c40378ac3136a1a3466b80d905ee2ca23bec7690eca2f8c1e183bd0c3a007c0a48955064215ac011880116b6004432b817b0ece2f945ef82c309da010c3be8ac300f626d43fb8b290dd6036466e47f7876e0b8c1de82f68efb1d6c34687f70daa36f443b83d70f0a206c443877d0e1e1f5c37581d096b71da43b28be3063e200432b82e30ece2f945ef875b0c3a0f0c1de83b7003e05244aa856b0082244c17b807100de2ca456189b50dd61a349e148018ed21d945f18bdf10022d6c53c865b16e24e5c0388ba118d201144894b7196e21da43b28be317be2d6c53c865b19aa0b8c6aa817b10022514465800f274e255498a8cfb026631a298ac03126294c761078d7a96e30b8c3b4876517c62f7c5ad8a790cb635540bd8801128a232c00f800f16e2052c98e93159af6083c6344b7185c605ec40089450eca232c1db83c1003e003c06a876917c62f7c5ad8a790cb630cc160831f04fa1d9c5f2875b0c1e0f0c1d78d2b02fe0d2c4da808516e205941af931506e60284053811f03614c763b4876517c62f7c5ad8a790cb634ac30783c3075e00c40168cfb035a328c0c78a12a61f010463452d9831e328a5adc2e316930f041de823290030b8c0bd87650ed22f8c3b38be517be0f041de8ac30d1a) (ReplayFast.packedGroup 6 0x1da46128c0301f21ba40bf8d37031e32ba074c7650ece309c34480e892271d943078477075e0f0c0d88a2901d6256c4898c11020a1ed2489c60f0eca03ac4ad83af078606c451489bd136a122400486210f6a040c05389130df227e49a88201006d27e63b38765184e234c1e083af17f611ac979868105662c6404b8caf194e1cb465949bd8eca18841e183c1081e102c5fd80d31782246c0218093187d26d63b2860f075e0f0c0d88a29001203ac4ad88d30ed20f041de87b5020a30444da846508ce244c314862d006a102c400866f046126d6004876511a61884307840f1226136434084688f6b03543b28769184a03ac4ad83210ad606e43b38c271a0e04e437486eb0f6a300c59d878301e61f142ed89c892271d9430783af078606c45148767184e1da4612861d0ab6140c2d18c030dd234dc657818f1a0d24463b2860f075e0f0c0d88a290ece309c3b48c250c4218742ec85e30bbe306c5fd8c11081e156c26985030b46300c3748d37032a32ba23bc0d50eca1da461280eb12b60c842b581b90ece309c3ad86210c3a183c1e183c1077a0404018802b006604e406987b50f6e246c3c187850f8a20e440588530bb627240bf937d14521f6430385d90bc6177c60d8bfb1822134c26c8455024a111c0cd80a708ee0dec1e783a5087a0ae45e0880116321f4411486bf0ff318e433747d98eca18841e083c301a6246c30e860f09c213ac2738bfb1782066c2698485087903ae3b287690ff21f64464876511a6003c488805100a6015c07589c912261d9c3b28c270ed2309437486eb180603bc59d491191921fe43b288d3001e0144029805701d62724488891293630a1c6c149138eca0f0c9be8a290c2e183c69b814f0b56306a488c7650ece309c4698769184a187430b860f0dd2300c29689110b56142a488c76507864df451486210c1e140c2a98c1b09a6053c5fd8c831a46129468f48c98c3a0f0c1de801f02911fe61e083bd076e0ebc99047d98232046c37f40eb8ece1d946138769184a185c1e183b700a601ac034818b03361a9456880eb0d221f6460144df90b21ee2160c26102f610749088d7a82f735bc6c982851bb503a63b486210c3a05ec21e80e90c6a2022130cd8f1b7e0a146b540f598ea107c6e140e98c3a18840bd843d01d203543b4876507860f043e888c917822f145d787f9186638643758b2701e603bc07a89b112260c841308a730582117448880d300a24b9400780a10146283c1bf8af084c305ec3e8861d0c4210f43b28769178a1fe470c86eb164e1d9c1e083bd0466137c31e82610d411fe60bd861d0eca188421e87d10ed22f143b383c1077a254c119863d04c222fa15ec05d169509863b280e90c3a18840bd843d175e1da45e2860f0cf619f42688ba904c22c9c375922e84c307143b28bc101aa03cc0ea89b1157606dc2df835f057a09843fc85da82f7188430e83c7004e18ec0bd844309260fc24aec65d136924663b2864f05521b12481c76911971d9437e483b9ba637ac2518e1482f718ec3b4817b101115765788b0107f22c3a23dc7690eca30945e28bfd18262c6c1fc86af1bb505ee31d8027078e03a43b487670eca188430e86170c1e0f041d7817b184a30149b8852303361a7c9cf93850cfa13442d28bfd183e11246e58df71bce37bc2c884af0d5e348c64d8b1b00b20e8e5a582ae82f715741d1849302f50e8e32b863b079e0f1c3b487670c42183c2368af30d3e4e7c291862d0cfa134433884dd12ba1e0c43a83a30ece11b435285bb01aa1da43b2875b0c3a183c1e083bd04f211ec114883b0f0e1f2444e89030bb6232c2ad83150df9232e59880f31379176e1af817c8747188430784d10eca1d6c1d18c2f186230dc36a84a317f5157632b863b004e0f3c1e387690ece188430e86170c1e1db49b8852303361a9434f939f0b7618b433e84d10ce2169426e895d0f06214443a855d00ca09e44fc800e8abb15743b2875b1196176c30381bb07461b5448d48cb97ea24640dd88ca92bb13742dd8ada89bb1d9427284dd17f51db61e384930ed9240e37593ca919716cc9c047d19196240c6d884251b7503a628687d117c603a4374861d0c4210f43b283c1077a31d46e18ddf083e2f044ae8a1314e608cc31a82e294271da4106865b0cf238624aec0250c7a0bc407f808103cd254e3b289530cb2284a4a9c76512a62f02404c6450cdd137e1e083bd26b1117632d930e81d32f8c3e885b70a1a1da43b286210c3a309461580e912ba159422e800301f203f426f8489010201dc0bf8ad3123a0af461a802d167a10f4404819d0c5218b43374c358ed21d943ad86210c1e0f0c9be84d314562ff42f180930c0e031c2b0885496ab2f4c4274b3d8ece0ef40168809033a4e0c31a86a089bf122426f49cb8c0e1edc444885288bb1da43b288d50fa2007c5aa850d01f103a661587690eca23545f187d10b6e03541e180e913960d7c61a86ef167a03b4636800f08ba28ac0368067269e01449be45618f0e1e8a22ec7650ed230943ad86210c3a183c21e8bc50ac213a422e8051268e134c2f18bfc88bb1da43b2861d0c4210f45e2806108ba346c68f841f189131b63b48765139630943ad86210c3a0f041de83b7075e31b4515843d26422f1408d856109d2304c2ef934698db18741de8b58986b1da43b28be301d2)))) (q (q (ReplayFast.packedGroup 6 0x1d94310861d07820ef41198443154225745e349bd84ba35524dac55302511f2e42c87ca935b191c222497f8d0a18ca443c887138a26b40a9897e910f221c504814f1715264669986cd1a55256e1e492269237054c69d49138c2e183c2d54911a5be1b52469c0770ed21d945ca865b14c5221e0a8814d1449220e03b87650d9a1abc6978e251bda164c5fa48098eca20244c8480b8c9a1b0a404c7670eca2c7458993af15d120060498ca68fff0d7c2df873b27821c2a3ecc5030a511f16281852a8f6f18e43c6c6450c651e1e02d800e87e718fc1f947838aaa0c4c37f477d876e0bda2edc1b90b7e03642ed407780ee19ae3b48765241d139e029800e89bb22243db40a98c420f0c1e080a901a503d607a8dde85cf007c00740eb90160e92053c3c300a229e203bc76501d601dc469800f0ece1d941e183c1075e0154028805305ce0ab49be8b191452024448d806700ca066c352877d1b42029c6bf40eb8eca03ac4ad8767184e1da4612861d0c2e0ef41db8021003e008c29982f718062dc459d42e78ece1d9461386170c1e0edc1d7805500a2014c02b834d0b5632cc5c88723183503a631b866e814f1d941e083af011e0a0c1568b188147008400740778eca234c00480e905ca00bc015802d0146029458c8bfb0d9201dc6798ce71a0648642518cf70d0a094c03c846680ef1d9407480eb12b60b940508a29014a2fec2f180a316320dfc017802d09ba195c04780770ed23094190856b03721d9c613875b0c2e0f0c1db8103014e1c3444188850f1a1e0c3e687c5033e052c0c589c90b7e05342ed8b9101b20b4459d42e58c420f0c1e080d285771d9431093510d9103a61728765123603ac4ad862107820ef417380e91782010c27582bb09ce1e1411887d103f207fc9a8866a8f0b1da43b283c1077a190c33786290c724da436244e7987e31743b286210c1e136463884af17f50aee3b483c1077a00b40ce82b9845218e440440e985ca03a43b2891b00ee1da461280eb12b60c842b581b90ece309c3ad861707860ef41db8bd90cae1f64047802d09ce2fec27082b9163202b451485e30f0a0e6c15d8ad127062cec37580d90e1e2724441818b0f1a052c5ef47858eca1da461280eb12b60c842b581b90eb61e1215cc7650ed23094075895b064215ac0dc875b05721e16063934b0f41139e3ec802d011e0b945ec86570eca03ac4ad891b05ce03a43b48c25064215ac0dc8767184e1d6c30e80af016228a458c837f05721e1406380c50bfe139c099819b03424dc43e68c030f1a1ba4441870e8f0b1d943b48c25064215ac0dc8767184e1d6c1de87a10f461e143c38887101a1c3c1d286eb06ba2cec9c18ad08fb31d94075895b12360b94173861d0c4210f45ec86650012000c30783c1077a0ebc3ec866b09a64d4424281f9055a021c13382288cd70b943b2891b0ed23094075895b0ad606e43b38c270eb62fec3008b190d92025415c8cab192e031c25684a30f46326c3c3848510aa066c2dd86068c031d941e083af03f20ab415a84778d061b0a173c00900061d943b4860f07860f041de83af006600bc01a81b1046208a451486470c7226f43378c1126a604145fd809318fd0b963b2891b0012000c075895b03722a6c02082bf10020b943c287a101960314270808f17f64d4c3ec42e580821d943b48c25064215ac0dc875b0c4218743db88870276040417282e708850b9600480030eca183c1e183af26a600bc5fd8c3f0362024c51440e98eca246c07482e509ce1384275819b17f62f04001876500124d4c03b8767184e1da4612861d26e2300c3748cdc81d301dc3b280eb12b60aec56880e918850b9e32b870c85cb1d9448d80770012000c3b48c2501d6256c190856b0ece309c30e86170f6a010c5e080e9010e33743749335180503a61de83c10eca010454d82e5045207140218bc117b2195c3b48c25064215ac3b38c270eb603a49c18b3b0dd61ffc17342e58eca183c1e183af005a00c40fc8c7d03622c640488a2881d31d9c3b28c270c2e0f0c1de83b706be0d641a989c916762e440c5938302b600b40fc8a2918fa024458c40778eca1da461280eb12b60c842b58767184e234c1de80d500ee0e841af835906ba272459d8ad101e6020403a819b1236139c3da804300822f0454d8bd927060754579866b006a0b8a03bc0d50eca1da461280eb12b60c842b58767184e1d6c1e180e90c0216fc2db85bb1392300c0cd817f01e6020403b8b3b15a2246c37582bb05ca4df451484770e1e195c3da804300822f045ec8a9a8f6b06e409e80cb0f131edc44487a088ef06e4443888d0f0a1e243d0880b0f72031c1d2819902710b963b38765184e1da461280f316761bac4ad861d005e4dc45e0804318e903a63b28769184a03ac4ad83210ad61d6c23b80e9005e00b426e86570e1a03543b28769184a03ac4ad83210ad606e43b38c270eb6187430783c3075e221444687830f121f143dc85db027227240bf81ad14520414608855b09f64cec1728c0301e62cea26ec6210c3a0f041de823108862002074c47701aa1d943b48c2501d6256c2b581b90eb6188430e86170c1e0f0c1d781b11452244448987b5020a30444de84d30ab62fec07489b50a06148c60d84970336112426e8ded19364d1c3be8093139201d448d49b5800603ac3b38765184e) (q (ReplayFast.packedGroup 6 0xf54012800f04962f1c3d386590ff2139c02b887b1bf5092e29f813110f20f5403d87670eca1da4614841b0832191c31c84310ce208341258caf1926005c0278795100a20741ec86ed05e22cfa125c24b08ee1d9c3b288d707aa0094007862107820f0c069891f075e029c02a8a2d055a024458e4419849614fc23b87670eca235c1ea8025001e18841e0861d077a1114118863f03ca078c077806d07e9092e29f8765049601ec3b48419080a25744e2c1150dfd257623b824b0bbf0c54097441980f6195412587650ece11dc46b8559083114fe23b87670eca235c1ea80250496003c43c862107820f0c069891f00f6257c0218041178e2a8429f8a09080a25740fb80a7024d14fe3b287670c420f041e180d3123e06ec1ea80d5049604043b48c290ad60c8409c87b910b221f443c8041154211dc46b8025001e01dc27682c30eb6183c1de83af0462195c36986a9056a257402b84d6849721e43b287670c420f041e180d3123e06ec1ea802501aa01ec1fb847711ae187430783bd075e051c0d8895f145a010c0208bc7154214fc2028bff12ba024c63f810316ba07dc17882ad001e092c16b453f8ece1d943b48c290ad60c8460a81050bbe04e43d988a5108a14fa43cc07b0ece1d943b48c29078618741de8879028e257c2b58321138921e643c8a7908621e9a53cc879144a154c4fc4a2598b231d43b387650c3a185c63289cd8a52143c60348798ece1d943b48c2900ee0f041de8c690cb62a84118855910f1271603b87650ece18841e083c301a6247c27682c307aa03543da482b8cfe09a631e826890030c7c10d47f987aa009403d84770ece1d9446b86210c1e1fe40078413082e015c32684d68ff301ec3d380770ece1d943b48c29178e19641ea802508ee235c2a9800f138a33ea3d3c7690f4d0f563b38765078618841e083d501a6247a3d3c6470ff11afe328925087ab01ec23b87670eca235c1e1861d0c2e183c1de814912be008407a8bc707aa310c66e8041154211742188533198e301c2878cd1001e1424300c05300ae16aa22ec3c1077a10ae335823087ab1d9c3b280f5178e0f0c1de861d0292257c060807b08ee1da461480770c2e2a6c4e680db180e14cc2188a7908b903d63b2876707860ef430e814912be1da46148077008610ac63a8601188501ee23b87670eca235c1e1860f075e01ec51681af014e139c17380f480f711dc3b3876511ae0f5400f807b02eb015c007407b87aa03543b3876500f6273403b862107820f0c069891f09da0b0c30b860f09a62ffc0ba814b029e16ac6104665890a015c04243d58ece1d9403d89cd0c420f041e180d3123e1da461480770c3a183c1de814912be03d41ea83cf08562f1c22186370d7e0104550866514f231f466580910126289458e8bff2556336c26986bb197e485c5a7929c8d7f1d943b3862107820f0c069891f00f627341ea861d00ee1da461483bd0292257c1e7842b178e110c31b80f5187e317462180910126289453c8b1d17fe31c435f8670885715ac27682c30376196402180cb08561e9c409882a87ab1d943b383c3077a18740a4895f0c42185c21e8533178e301c02180db188503d63b387650c4218740118021087a284c07a8bc680f711dc3b3876511ae187430b83d5145a20040078023003e01ea1eac4770ece1d9446b83c30c3a185c30783af035e029c27382e7004601ee03e807b0a660f5456a48018eca1d9c31083c10786034c48f80770c1e015c034806b09a62b543528be517fe1a3c4004a9b8ece1d9446b83c30c2e0edc06a84e7031529e606a87670eca0ef41db89cd01b603646038b3f07ba0bdc0ea808c87ab1d943b38be500ee096434786a51c4236f41ea860119ad298e66a82f705c22cfa512c7670eca188430786a9095e13645ff46018ece1d9430e8617079e14543004a138ece1d943b48c290c3a185c1de83b705ee14cc59f86ed180d1e167108d5705c2335a300c533180d11de03b87670eca1da46148477178e19641e186210c3a183c1e083bd075e034c48f8785006a00cc0a381b112be28b40218c3f18d2024430082b516391e1603b87670eca1da46148477178e1964310860f1426328c6e987851bd6134c2528bfe94271d943b3862107820f0c069891f08ee1da430783af0cf2180426c895d03f20ad24aec7670eca2ffc03b8b1d0d5e298a3c2c7650ece18841e083c301a6247c23b8bc70006235c4ae87d10c7e12141f846018ed21e1433c44778c4218743078477080e134c50984430c864d4417287690c4218741e083bd075e110c21e86370ce207e411482ad000600241338485010d11de3b2876705ca247c310861d07820ebc5ff8a250c0200cc018844314c60ad49c8864308ed298e3b3876517fe2c743648095195518063b3876517fe2894172891f0786187430783bd075e051c0d8895f145a024c61f8cab00821b245508bd90cca1802514c87d0f4b21643d24a25800600243b3876500ee1da41e083af0d521abc58e82b5040200c49754a138c42183c20384d8941f0b0c27680c69413029c09449f98ed21d9432286fa939333ec29c8dfa88bb117455049c58ece1d94053805300a228b496c8d2a90f737ac2d38d2b0b1e30823e6c53918291e8e076800e82eb06ec04985e3018e1e743d188a510f61f343e4819f072e05d24aec0770ece) (ReplayFast.packedGroup 6 0x375a54dc62f0c4e008c1f84a798ece1d945b98b7b0e362de2531c7191711285e3b3819b16de1c6c5b549e588e6346a032ca1700ca0184404cdf700d71b5c6f9406580ae0192034caa50d562a8a032c6270c5a1d9c03486a1076e01541d7834d078227940478a630566285c0328d2314f237bc6fb8ded050e202419f8aa700d62b72034c9e5011e0154034805714f101a602b83b700aa0ebc1a683c113ca023c53182b3142e01946f780691011298e4f2808f00aa015c4ae4a1780a627940478055088e257454d806512370f0404783af0566111c30b860f076e0d342d5891b14c62b7c5b98287142d298e22386170c1e16ac1e1808f26fa12ac50b8a01012e2b8248dc4470c2e183c2d583c3011e4df43b3876514260a1c25589cd16022bfc57c871d12352796531805d0c422794307864b0ca21342531c9e514c62a6e02a844700a229e6310860f12ba135a4f2c05113c920266918df7067e185c30785ab0ece20243298d73050a2b8438d8ae690131d9403b88090d5e2dea4f2c9e514c7015c64d4a2d883a0f5a512d2750481279602880531906192c223805500ca185c30783b7075e0d342d58cb313ca0cfc2c98b72943349d411f46b18d621abc03b4a179a66164c7154a139a660cfc7154901942623cc04b89009427024c04a89e893cb32ac2518651192d27363b28a19142e1ab44f249179b5a1b5c6d440a797ae2f543468abe80cf066c3b38bc90d562af43468bcc80cb2734310860f07820ebc02b80511b2e323c4ae8da509ae0acc2558a131b42019436686451b3d0196053876715f6285c5fc8091122e019c0328bc90d222b12509c62d0c4e1d9c504c4930d3d257631686210c1e25724e6c62d0c42183c02b8051139a25764ae864d09a527360288c8f00ae365c3228d9f1b1e1d94310861d0c1e0f041d78da509ae0acc25586511b2610ec20e89c595d62ea43568ba2920f278c4834799831e027c000927f0f3125763b283c1075e1b24361864f055921c6939887088830f340b6850b0be606c221fc43f0c3611024a2c4ef26c1247e27a85c30c491b4e3b186d2822f070408b81b091af172c3a2487b82560cb40a4487986be1cf2422c63b07e11fe631d83f48f7f15bc2f784f10c4914fe01580b487ab181c5aa81a0857300043df815481eb015c232407b81ea01ec3b487670eca188430e83c1077a0f54017802d087a2f1c3e882b90cf10f561ea807b00a214fa3e6c02b09cd0f5607a8021003e0f5229fc7670eca235c00743199c2a0a146bd40f580f6008c02887670eca235c007853f0eca1d9c1e183bd00f600ac30e814712be00b407a80e90c6e1da418c82f90c8a19c433789f9041a106c29a87cd0ff21ee4673813318a11fe6679813318b91f3665f8ccb0f734ac40f9453f87860ef403d802b0c3a051c01680f501d218dc3b4860f0782191433889f90452156c178852301f90c6607a87690eca191437e40f58ece1d943b48c2900ee188430e80f50f7214fc07a87670eca235c18c8cd5004e003c03d87670eca0f0c310861d07820ef4016802b18d2110c1188147178e2a84023895e86331d943b387cd01ea235c310861d01aa0c64014844307e51f3629f807b0ece1d9446b87f90f9a0c6466a8029001e00ac9d38c6919f604cc4af47cd81ea1fe46e9853f00f61d9c3b288d70c3a183c0138523001e37ec0158cfb0ab61f323fcc0f50ece1d943b48c2900ee188430e87b98cb2110c5e3453f80a201ea23bc29d04ad092e18782d481eb01ec017807b0ece1d9446b8c0e80f71d9c3b28769185201dc1e083bd00f6092c07a847701d2328c32d8233154103a63b48647086203a223bc07b0d7e11da274cb1f07b111de07a8c93195e1d9c3b2861d0c2e273464f40f58eca1da41e1861d077a13a40a380f5022e271208ec01f09cd03d6125807b01ea047421883d507861d943b386210782034c48f847711ae0ebc5168091163a14fc15687b3803e1e9e02a800e8a7f1d9c3b28a2d01ea01ec31083c10786034c48f809317fe10141de861d09d2051c23b85de89d31d943b3862107820f0c03d80f5023a034c48f843104960ef44af84e9144a0104550853b8cd608a2274c7670eca1da4614895f0ad60c84125807b01ea047421883d501aa01dc31083c10786034c48f84ed058606ec323865707ee11dc3ad860f075e13ec27481010aa64e3c09c8c1502521ecc3dc81af114a2164422887d0a761b4c2e986a91842168c26b44e98eca1d9c31083c1078601ec07a811d01a6247c30783af036228b40498bff080a27e220cc01f01f90f563b387650786187430b83bd076e0bdc0a48a130a662cfc4af8cdd01ba301a08ec7670eca1da46148077023a196c550824b1691047612587670eca0f041de8d5518d208cc335931d154103d607a80770ece1d943b48c29178e196408e8c68863338646aa87670eca0ef41db8a62823b1da403d86470cde18dc23b87670eca235c20b8551144903d63b38765178e092c03d84770ed230a446b80770786188430e83c1077a034c48f81bb0586010c02280f512be2a840a382330c8e105c20a866f022e047431a8a2d16ba0c641bd80770ece1d943b48c290cb213a4125847711ae188430783b7075e007c273800f128a015c02a8ad509ae1aa4970834d069e2e5a125c07b08ee1d9c3b287691852235c03b86170c1e))) (q (ReplayFast.packedGroup 6 0x189c3b38b6f14fe291413f82430d422b9c6bd8d7f0d9a24da522c765148a34ac6fd8591160e30343568c0894ff38046998e150b221fd454343f9875e183c1e181ad0c4213445468a43168a0fe413f8b5703ea1f9440288730fc6213441a876916ca2c7435986590cba29fa1fcc6210c1e134405f89c510761ac41fc49c58eca2712546c6210c1e13445b78b7110762a3440a87f50e362a1a5b8c7670eca2fb45f7871b17d102fe032862f0c5a189c12980bf0176000c03c83f10fa12dbe3b3876517722ec438d8bb696cb4aa40fa4ae18ece1d945708abf17061c6c5c04b5d9c221b647164b578946379c29c8cf6954b1d9c35a8a79157e2a925a2ce010a72340a436c88110d92a4632e8a909687487440b4b318d16066a593d3a3163d2c766958deb161f164c2294b0d80222c7a577caef19652c2632f8bf695df1b5c6574ae18ece1d945708b7c95cb085463c4a8f8ed22eec60b865f151d28fe3b48a3e95bb1c8452e4ad583ea1dee000877b0fc52af600f853294bb1da40ce8ad114ba254c32e865b16c92a7e0158ae495131d9458e8af6948b20545448a3488f714e458f4261893209fc364414788f6192c0a38c8f0ca236b46d287690eca0f041de83b7075e364c32286531b3e0abc6b282610dfe0be41898ceb148a366c29c8ad1033a0fe440a8a898d5a24da522c3b7075e2c2c568819d069a20544a986ab0d5a28f24a9c8150ed2253438e8a5d171a197c5b1494d8ed21d9c56a42618ca61914032862f0c5a1da430e860f076e0ebc29a86f905b20d3456e855b15a206742d18815149a11ac24c840310462204436894d04c21ea4359494d8ece07ac3568a990e362a3a0a3c653028d24de54487f5176520563b4876500ee254c54f865d1789051e32883c1075e192c157894d08f61914593819d15a2051c17c83130df22c2c40a8b45270e24dc1fc855d8db6373a1fcca350eca290c51e849907f215743558aec9487339c29c8d76947b07d43f187e5109a2014412887307fe1acc32c865d24cd28d63b48a34926f1d9c3b28dd319f637ec29c8b0f16122c34355871d07d5205659886db2415051e3228ad10c5e01940ce83c1075e0abc31687690eca187430786ff05b20b5456e8535066e156c2d1846b08d2142424c8b45028e09841f587a916862c523d4c65b0cba2bba1f5c62d0c4e1d9c6e984031042224c3f6823b04b21a8455e42618ece1d945228a430e3628f20a3c50d09320b6c032862f07820ef41db83af063205ec0a382850806207c44887a9102a098400780af02ce31440b780f32626004c073426188da00441f58b5704c1051e0bd849915a218bc032819d078618741de8d831a06493c201881f112220545ae800f015e059c0a38c7101e6109466d8133126d2d76236801107d636fc5abc2c107ad2d163b48e2b166238745298a3f962a28fc5a1c65f15d92c9e032862f0c5a18843078cb309b211ac2d186db193d2c2e31785a30a152b760d1802b15b92b960d1812e95b7115434f4a538c5a189c3b386cd1c4a28ee244869e929b194c4a64a35961628ec32d8b08929b2b6c32b83b7075e0d34325876907820ef41578b270e4225345728ae30cb608c451a494d8c962b6c3288b27076e0ebc1a682d90e42183c1e18313035a1be423d862f0c3a0ef40bd8b43050a294c67386ad16fe280c29c81051aee2534283814501de0b5a5a1cd830cae0674568924f14b9294e32b87690eca188430e8077172a294c3668659274a2da4241843a96771ac43b28b750d5a2dea593c3c1075e0abc1db834d0c5a189c3b38e2b1b162cc416c82f903ea1f7444987ed047a09643508e250d9a49147164adb8ca60edc1d7834d0c961da43b283c1055e19143288e1d1c2a34ac18c8d7b1ba60cfc1208a5115d22b8c3f682f90d56224c37f882115b52c7e2018a7d80022084449876e94a701dc03d862d0c4e1d9c34f819b0d164e92526c769149a2d5c5a1865b1689294670e8d2b067e4882526c76914a2294c32c8a4c88f711ec32586531b4a365c3b486210c1e0f041d782af0c8a19446cf8d9309a2128c0ce8ad114fa2baa56ec62f00ca003c1e1861d077a0b54076c12701da052223dc47b0ca6192c6f7876907820ebc1578d73050a19143288deb033a2b4456e8a37147e1964520447b8c96188430783c1075e19143298651055e134458f819d15a22c9c5aa883b1676128c6b7847b066e09043f688930fba07c410a8c5c88f719443b382d90df211ec3558ae30e3a2c5a59dc6510ca6376c6c18b3b066e09043f688930fba493c0f84b558ece1d945808aff167f1c7438d92b6963f191432986510ed20c64598819d15a24e2c3588a7d963e1ab453e8bf70cbe2e8a59eca7d14fe19645334a9f8ed21d944a98a9e9677194c6c186450ca22b440ce876705b21be423d924f14ba1c745408a8d07f229c2598ce2b050a362a593ce1d27462bae3b48afd15f619645754a8d8ece2a343fa8bb688f7254c23d4b1f8ed21d944a98bfc963b2fbc3568bea963320d442687f316271c84120486b912621aa579c49908a52b9e95981f4951719645454ae198161c746064add9bd608546304adb8a6a100a56acc231532197c5df4ad18c4218742214abf8e521c8c03d4abd84b2189c709825d1aaa2aee01081e28e431c9c390807a954f29e45fa8aa58e3a2fca550ce1f0946) (q (ReplayFast.packedGroup 6 0x108c0fa87dd11261fb447f8a3713ce157251bc7690ece1d9457d8b0115fa2bfc56f871d1bc6387432c8b6491ff02fc325860f0c42023c26c83c3075e1d943b486ff062606c41be833705a223fc56c89e72586364a4f3c4af168923fe9618da88b2b0edc1d7834c8847290c6b7437d811e0f0c31083c115ee279c04980d311fd07ae05f808f075e0f0432582b50c1e188426c864500ca18b430b8257069616a497983f908461be40ce81eb06f9108e05f864b0c1e188404784d900ca185c31683af07820ad412b834b0b524bcc1fc87690eca1bfc51b831305a2165457c8ad9084638b22cac5951bb60a2c6b7459594860a2c5a243f9906a16546ed437d8c1e185c2d4876915f62bf457c8a390846196c70e41eb8c1e185c2d48621011e13643b281eb1ade360c6bb8d8b095e0fe491641eb8c1e188404784d90516376c70a92311bde0df425281eb14f528de3078621011e13643b487650dfe0c4c51b8835151128de1e1808f26fa34cc9188d03031e28723d4ca3f0f52290432c8a36948b1d9c57d868d15fd26c64d88283051636924d8c9b11acd28f610a8a368fcb02fc6e98d7b126e2b9a225c7690fca112a49bcd9f050635ea452c403114748d43f648698c5a189c3b383c1076e28ec13e4835895612bc6e547f58e5a377a3f2c769126e1fd45454595894a37ba24fc19b0d5a2e6a05fc653017d112e49b8bb50cb629aa05fc651017d108e1fc93d31a4d0fe62c8858d1a450df63b48b5316a2196c52742138ed21d9403b8c1f0cb62a520a3c76700ee306438e8b84817f051c032862d0ece18843078aef0c96191405f834b04ae067456883f91bb6378c6e9881514ba254c38e86ab06fa1344059821302d90fe60a380bf06960b6437c831305f20194316825704fe1914568862f033a192c2118d8b1c3a38ac68581f507f21f8c29c884d1c2220d4585850b1bee160c9d1844b16ca11b420e8a9b1b8d108e0a38aef017e0d2c16c86f905f20194316825704fe1914568864b148a108c6bd81f50fc61f944268805106a21cc24f8b0b095b1b6c6fd449f80ca18b412b827f0c4e188430784d1107637ac5528583089611b49c28a9b1c2611d62398dba88470d2c16c86f90c8a2b44032819d0c5a095c32587670c42183c40a8a5d12a61c74355837d09a202cc51e816c86fb2a0432e8ba6817f02fc17dc0ed1bc5084e568819d1ba620546b7862d0c4e1d9c52e89530e3a1aac3668dd70d3e09a422a8d4b04222a02076c6d71bbd02fe57781470c8a03b4568819d09f6192c3ad83c30c1e0ebc56d8c3b1b163874715881508ea14d437c855505b229340d68d0b06fa02fc2238a53129a165454785031522389471687370e6a21a413f8add093e12b43a888a3114a213c403860705f6108c1098a6c95bb100c3598a4b90da208a434c94d147e07ac933884b8dd22a0a2cac5b30bae16543a8884b10b222a205fce2b15a2067431386210c1e0f041de83b7075e13446fb93a3164e2c3405f824303c631e400a932288eb192c71586451c3a2b44032862f0c5a1da43b283c30c2e183c1d786ff0a160be418985ab035a2a4471286cd08ea095412b825904fe07d43f2880510d221cc34986b308da126423344758c8a38743258e2b1c4a1b344a683f90eca1da437f83131a1614dc40a85dd0c4e0f041de83b7075e0b44716873508ea090c0f093230422292c3708a9688eb387471286cd102a30ec3ad8a3f0d620a2405f875108aa228c54d88a51b8e213c20e860708ea2e6a56dc1470c8a291454889c715a20674543ca8710292a4631686270ece29fe13686a0947b1914568819d102a28f453f8adb12a61aac5484adb8c5a189c3b382431b0e1a846bf86cd0e5a2532548cad1033a205431686270ece29744a9871d0d9a35fc34f929108aa35ac20e8ba694ff1914568819d102a18b431387671b0e29fc51f86ab0d9a2bac56d8d7e94ff2b440ce88150c5a189c3b386b10d5a25343968d7f14fe1a7a51ec64515a2067440a862d0c4e1d9c51e8add04861a84543ca870d9a2a3636b8e20947b20543b287690dfe0be45468a3f0d5628f2546c8150d5a2a1e38c894c94ff115405fc0bf13892916325938a938f1b5c70c40ed81da15762ae8de281db183c30b85a90c8a1da43b2819d01da362c70889c70a6a14e437f83131a15271e3258e2b0c8a387456880650c5e187430783f90ab600ac0078011164e29146fb43f9902a1da43b286ff126e0be435686ab15cd03b63228ad10c5e01940ce864b0c3a183c1fc85350df2156c16a802b001e00444e380ed163e20ec40a938709461aac6f38d230b222a3a076c62f00ca00ac00783c30c3a0ef497980b301d9271e00880650c5a094c4e38a45a5e6272624c8b1e938f0194310860f09a201c405c43f98c8a2b443178065033a192c31687690eca1bfc17c831307f24bcc2348499138e095c570827f148627245b28a5d12a62afc32c8a90938f1d943b486ff06260be4322864b0c5a189c3b382d1148a290c5a289c9138e09fc12181f50d421f9440288730d661b3436d8dfc938f0ebc30783c3035a01943168253147a02043b48765138e2a1c356807b102a307c53f8b34950f1da43b38c19151e2ccc60b8a7f8dd638624e3c9c7102a34ac2c88dfa938f1d9c356871b129a289c4e3814f1a5529163b287690dfe0be4322864b0c5a) (ReplayFast.packedGroup 6 0xb8e5a780650ed20b8c33847f58c6a1fd46eb4825904a362a4bfd2350fa525762398db091ff009c007447780b611da05fc0bf0cd623fc6c5493780be0d2c12b48ff817e209636b8d86904301943b487650df5177e01885de8f0719fc13682548eef0fe42518c9a87d7496c229437d8eee0002134c29d005a082a05fc2691bc609a41be862907d601943b4876507820ef41db83af0dfa1bec17c85351c5638743c188930fa6208403180bf05ae095416d81dd04b24c8c10881cc817f2084031826906fa18a43b4876500ca1bf41f58e2b03d2387431582d1104a103424c8467017e067440a8e2d0d562534441c6dd0dca2cda412c2690ed21d9403286fb0dfa0be429a83eb1c5638743588403104a21343f18ae503e520860f4837d04d218a41f58e2b0fba387431586210c3a185c30784d11bee4e8c206827f051632cc02d819d04ae108c1a5843b07c616ac28447dd8ed21d9403286fb0dfa1874307922884d303b413489c68f0720843ee84030d6207d2134c76906fa01943b286fd0df614d417c862903d21e0c44182690802107436b8dc3033a18ec5434269904a21343f181f30dae08349348269150d220e3b4876500ca1bec29a86fd05f2188430e841b08761ee431f86d724d121a69db83fe8fef00741ec47e5879625fa33bca79157e19da1bec3eb00ca1da43b387650c42187430786fd0df60c4c2ad83cd0c6619fc34284d106fa37dc7158e1d1c4a4e8c3668bf717f21e6e36e8e2c86fb03b43b480650eca1bf417c83130df614d430e860f0ab60f3431988690c420fac34284d10cfe0df441d8e13081a1fdc965437d8ed201943b286fd05f20c4c37d85350c3a183c2ad83cd0c661e6c1a588690d0a18841f584d10fca1da43b280650df614d437e82f906f921a61f58e151bb631c492784250f710df63b48403104a21343f181f30e4208341be8b748f3718841f5860f00ca18743b487650df61bf4189855b079a18cc34284d10cfe185c2d587830f36374c68f8dcb149a164c5f881470d620934588479b8c1e188426887e5081a1e6c9658e130fef1cb470c47e5894601aa3cdc6170c1e16ac20692cb11061ab438d8bf08f070fac9c546778ece1d9455345958dae38222aec0650c650fae03287650d061b1415286210d86183c26983eb0aba018c1e183af0b460d2c16c8313088115761f580650ed21d9430e860f069648ac16c440d80ca1da43b286fd0df6102617c853515cd0fae3b280650d061b0c36282a504fe126490b87690dfa1bec17c83130a6a0fac6458d6f19ce344c201818f26090fae5738c971a3e33cc0c783e5a5f607d20ffc84d0f3507f603287690c4218741e083bd045210f433b41eb803a1fda05fc6210c3a0f7c21d406587ca019431783c1077a02fc32481ff03fa003c16a81d9046505e66c98d9f083a363a05fc3e507820ef405f8647046102fe32581eb017e023c032862f0c5a188430784d907d605e41fc8a410b2a0b6417c840c82f302fc32583eb0c1e188404784d9078207ac1f280650c5e18b41de817914821e0c32b823082f302fc32583eb1362183c310808f09b21d9c1d783c1056a2bfc3b28b010c5a189c1db834d15be05e438e86a1154629147124179876e0fac1d7864b069a0b5c1f281790cae1e0c0ea886882f30f040bc83e487d702fc04780650c5a192c1d783c1056a094c1f283bd0c8a099c11543e58ca619441f2855d03d602fc04780650c5e18b4310860f07d613642048a410f07183c31080bf011e13643b283c1075e0ab44d883f916021d9c57f864513ce35ea206c0bf136223fc0fa87dd11261fb42068de3095e38aa206c783076e0ebc1a6840d14260cfc2578d1e8f07364c2578da4881b26c41e083af011e0ab43b28ae315d21aac1208da4881302fc1f5855d1362023c1e083af055a27321f5c1eb07ca15741e083af017e023c15687650c861b244ae8d7b1b3e24dc24c8409161614d43f292cf07d510266cf8595249a29421f2c65707820ebc2ae80bf011e0ab40f580650c5e188430e84090c9a26c41f2440983d60f041d7855d017e023c15680650c5e18b4310860f0812192c26c89b1148628da204c65707820ebc2ae80bf011e0ab432589b10f050f963d4840d0812003c28383e5088929366ed86cd1bad157632980bf011e0ebc1e0855d0c960ad2211c423149a197c32d8ba2949b1da45fb865d17491576328855c93cf02fc1fc87690eca374c70a8e1d1bd61c6c229882f112620843ee8403251a14d417c86fe8abb18b42ae806504ae0d2c32589cd8c8a1e0e3078621017e023c26c83c326fa07ac3b4876515a21ea470a89e71a5627340c7878319f5157605f86210c3a2934325864508861572527c21503e5293632580bf05164e32521c3f91483168c2354a3f803a0f6a0f5c65103d528de3b48a3915fa196c57d41eb8ca607aa4f3cdd3095e3852256c4ad1c391ea63b487a88abb023c1d783c1056a183c31084d90ed2360c6bd88ff138a205421186ad1611108e3b48b3c86fb296432d8b7683d7192c32281eb06fa14d437c82d9033a0cdc2ae842291ff35bc2578d828abb157405f84af1c021b6c7154423817e26c404783af07820ad4307862109b21da457d8afd1472196c1f58d9e86fb02fc32581eb1362023c1d783c1056a183c31084d90c8a1da43b283c30dfe0be418981b106fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c31e8cea97771264206449f80ca2954103861d0c4210ec2728d6b1af635bc3d48815083a127c35684551776253438d8d8a94ab1874310843b09ca183c3cf84d90cfa0f2c05f8065005a1f4467b8a5519ff18f43194c7198e2385410a8d8299ef20e466dc48914c9139630786210f3e136433e80bf0ece1874236869f0c7a18ec21d84e5169233ac0168cda99d701941038cdb9072295669f8d551ab6350c14287a8907320e4634821118a120e610782191af51e7e03287650cf61b12272c76708da1a9434483cb088e017433e869f0c7a2d24272807114a9139630e86210876023c3e8876714da29c447b84e50b76283c23c88390f3d32fe17b82d68e9719ec361473f8cfa119a0dbc2c309da0d7c2df81b7113e21f439e873f0da206e4384874b0749327e2e085aa992701740074c8380520fc263ec035041531d61c881ae98db15d42b6841098cb008c9ae4c499922324c3124c4394fa0ffa61ac41b0ce530ce16b82d5066e0be49114c318946113a617c573029130ae23983db1853114428685830a11309e95d823e984b0bc416b4c218a1a141a60dc6430c652d4612c8b50982f12642014c15879a139a609c3cd271130461be87c102ad303e1b482c507893036326841498174aec11e4c098002495491c4befa46a2fbc1f84c079dfa107c7184c05884a0ffa601c41f1cd12c9e12c8b2697ff0cac1184afd80362dbc57e4bfd804248ea5d4cba9106d2fee00b8e7097eb189c20a4bf3802e1dca580c773178220c4580408d811a005c0098f7a811b39d400d8e4681130234002808897e309fc3cc4bef8836100244cc4a511312fb63ea9233047d226644c83fe97d7054c04f4be98c6e10c41f84be58a1a2f8e5b783da97bf14842844b0188362c025ecc5830a6a142a5eac02307e12f1e0668082860b19241824bc196de0f5a182c225060a08225dcc01306f92ede3668660976b059c0df81850c492ece9198b26976307fc3f94bafa4ae113a5d4c78104792e5e1908810972310b420a4aef841e2bba5c5c4ef07e12e0e00a92b897031ebc0884b7f8f9e0e925bdc58308a52de614181f496ef18dc0118a5907e215b42e4862496eb4a5c11e4b73878e18dc3194b71803a00547444b6fa4aa00025abc28304792d4e21284008d1f00a431f82590d1e2d4610681e28d1f11b434783f1083619825a2c4271ccd2cf6252925d089d043e0998013021e1ec41be4b3580261dfa599c63f14812ca627b80d2964f0cdc11f4885910a4a1c39d4b1d89220fd2588c38d03612c3600992b8961711cc00b83d69613097457b4b079cb2005c7e84b019516105257ec4730a22494a57bc21915df00540e74aeb8a6a12649bf4ae18ee60004919928515b708fc0e98ad9866e21e2568c05325152a96105820904fe08345524aa784fe08f2552c77504792a8e13f86c68d9f00540e9469380a6008c1e3800e84b71b3c12d8692952b215c4544a918c7e0fd2547c63f00520fd2545c499089d290601481e69237129497784009133113c449c41b08da0fc2448c76f246a1002444c05302fe05aa437c3c910dd220616d81d290f30b6c16b486f8066139a433c4a50805217e368885d955a214242cc23512351ffe3af87fe858302fc16047778d521dda420c3c7108121360329350900b01949554179817e05e23a9c06114811d463af887882f702fc0bd470f8ec21c3a386c7610e1905de0db817682fb06dc0be474f8eba1d423a6c75d0ea51c2e3ae874c83771d743a740c58376031236ac7610e15032e0dd80ca818f06ec06341b98ec61b5209ec1b9027904e60dc8138826f06e409b413b837204ea39dc75f0e751cfe3af873e8e7b1d7c39e46d18ec61b423e7c8590f9d1dfe402877e8f5b20143d64795900a1e523c9c84d0f25211e4448846908722244214839913220e23e0c86f0f811eae43787aa90b7220443348559126217a3c8c8930f21214e448885c8c0f216c303485190aa181a427c8530c0d203e4288606901b213c30343a5901e0e923b5c80d074900063b580008eff1dfc000476f8ede0002544c0650eca1b0a543c3c7181d067e0da819e819306ec06441a1836a068208bc5f3022d25162f4894491af1d9c46b4665804619921f9c02907e521161e3884481eb0f2c07a47f9878e1fe2507c1bb141d2a063b193cc94f70f1c5944a7980664e3a15dc06505752556032895494d70f1c9b14a5d8aea4dc217ec02105f929661e3932894a71ac496540d38386034a0c5c1bf03150fc61e383f088cf0f2c23341b1837a06c20d6c1bd03590fbe1e383ee87eb0f1c1fa4507879a141a282c3cd0a09105e1e4841688270f24209441587921052284c3cd0a11142e1e6850a88c70f2c231446b879611aa0a4c1c10291050e0e08142828b07040a2446587961192234c3cb08d1294633e92908e2f1da438b41af837a06ba3acc7650eb11d1e3b387468e8b1d9c3a247438ece1d0a3a0c7670e811e0e02a8782920701944814a4380c64bca51bc0bf1b25204e32792168fcf22243f34811874a181c9a68810900f201c1d244db874a204c40844d5805e4dfa15bc4db0c1a1352158c2b107560ada05fc0bf05f527e603f800e93cf12bc3cc40bf8cd61da403287650dfa0be405f89f90a6a279c314866f0ce2106c10687b91049279e3ee8065017e0f3431986390c6e07f24e6c18f1429) (q (ReplayFast.packedGroup 6 0x482a078c8bf0c7603c416087671c320e8c4aa867f048a1a824aac0f11c3229840788d9f1a3e37ac6e9895514fe208c1ff43a39a3e03c46f588bf0c760f1c160827f0ece298405f89551b3e008c1d1867b273e1a84571c46d04b2084a1d1c0bf07820ebc1d182b294c303c428948bf81e222fc5308adf8a26386253fc2c104fe1d9c9198831047a2b242274a6181e222fc68f82c104fe18843078dd312aa298426884d3055210346bd4a6181e222fc4aa8e190c3a188421d87690ece2e9436e8ba692ab347c24c874b107522fe03287690c42187431a866f117e10f2465c01d168d22fe3b480650c6a19c416088bf152607dc46548bf8ece19fc45f863514fd22fe0788e1901e202fc289c6bf19b903c668f82c100ca1da43b2865701e202fc41588bf0a26255437e9209028e326a4aac0f10a26347c45f882b0cae0b0403287690eca38b437e9209028d144e078867f017e1afc4158657058201943b487670eca187430b82430d4218ec37e89550a5248241688a6116ca2b7c57185131b852b7e1e083bd076e0ebc00f932101f9144e56f8db70a26331a5b2c769175a29a432d8baa917f02fc35f86170c1e1692078ce671a3e0b0413f80650ed21d9430e861707820edc1d780f1066e0d343358dfb055e0ab454986fd079a1d2c05882f90c66126431d811d0a6614242c188bf1b962d946b948bfa56e245a078ce67058201943b4876507820ebc73480f1117e482e15781f70df922fe45f8efd8cd62a4a45fc74b1cce39a407886571a3e0b04310860f07820ef426982a9117e08aa734c2c104fe01943b4876507820ebc33582af1b162a4c37d86fd0e96378c29a82f91227126457340f19a3e0b0403286210c2e183c1de83b7028e169448983cd0d7e33fc734874b09a602c402c80b305ae059417b80f1182539a616083c1075e391a733c2c107820ebc33d8e478cd60aba718c6170c1e140c2d24dfb8cd62a4c3ee4ddb89ae10526e7d2b510c51d2e03287650e9536c617c8ba985b60b525c9c67b0c65084e5d4844e828f051c1094a93858201943b283c1075e0abc156867b099e1b0a469c3c926a6003c5448d1a8427234c55f821294c319fc16087670c42187412186a50d420f7c22241478ed21d9c0a38abf0e362e3c5c9865b14c1051e3b381471b62196c549871d14b536c63b48767183a1c745c34d9b80ca0f041d782b3055e00b410448bf8ece18f445f4d93804621126bbc67f0c65359e70a841d1bb5347e160867d1a3e02fc6abc66b1a8701943b283c1075e0abc15684c90d85347e6858d1e9a67063c04f4d2780ca1d9426086c29a3f0b041e083af1476349c26084c31a3d349e51d84991bbe0b0413f866b081a361a68fc66b0569346e1e083af005e00d415a4d138cd63592685c6d719351f6630e86170fb1341e14581f099d719fc136805504a5337636c8dfa99a3101437d4c9b8db21afc7084c978d7e2d72564c259159101be02c816500de02d2582c50d151d0b0616086bf160a38b436d8e08960b1b5c36c8e1096071aac58b4af5957e08fa574c4550b492b8e56f8e090a22337256fc50f0a2a33423bbc77715bd20d63b28b0516061aac57a47778eca1ddc574479f9b520a1c65747778d562b8a33bc0350451127e3bd81f28583127c31a82c10ed2019433888350cdd0b8e05f83f919350b063bb879f058219dc1fc8cab093e18d466d82e28cef1e7c3bb849f0c6a0b8c1608def0ed2019433886210c1e134405f849300460fd466d8c970d2619da64bc0650ed21d9442c4c618956128c64b4a55817e0f041de83b7075e29546308c8f1aca326e4d8880498c32bb45aa88051b152bb614382851915295651b817b16aa378a3bbc76900ca127c31a86710cde1ddc41ac7670c4218741e083bd087a08a42498a548eef1ddc3b48065093e18d433886210f3e183c16084d105c6124c01183f519b62bb451b8c971bc620d41438b5495db188430784d1017e01943b48765094619dc349885983f61bf233bc60f076e0ebc64f834d0cee36b442c8cb28eef1da4032849f0c6a19c4106866f083618843cf860f0582134405f8dcb1b2e2bb46a787770d620a1c1428c9b1ae600b493e8c61018200540268bbb87fe2bc63ca88268eef02fc160849f15da2bc412c8d971b961da403286350cde106c5dd8d7305c6336c3bb83ff114608f266dc02d150d2eee3b480650ce20f041de81e904512bc624f876900ca18d433786210ece18743528493087901a63b2806895db02fc6cb876900ca18d4338820d0cde1d9c310861d169e35cc21e828503e21f7c919924b09261a92564c46d0d49127e24f863b0c42187401184931553110c1f84a6da466090224fc49f0c3a188421d879f0c1e0b0426887d109c91c7e38f872500f5295613c86a4893f1e7c9c642c1893e0b0451d406994a201a45544a518d621d9456286ad159128ee33e80570912119a4e2c7a90d62108a272c765138a1ac457686ab15e1127e33e87670c6a28ea160c49f0582139431e8b488abb1b5c6f143fba46a4a3c1fd44e5879619f42ae419d805a067224fc63b14a10b06272879f017e019452a820719d6336c24f8bbb0c3a188421d87a9102a0b043568a6c99b71874310843b1b7e376c70a841d19b533ae52a861d0c4210ec33e80bf091233aa67bd31f07fd2eee6cf8dd306322eea675c79f0ece) (ReplayFast.packedGroup 6 0x257650981fc8eef018c12a41fb8c522a243bb81fb03fa02fc48d8d1b13c907f63908dac83f71ddc16b82d90d7e18a43158753046a2a2450983c1075e25744fc81fb0fa2139410082ae83f71da431c81fd03f619e24fcc6210c3a10f24aec62b077a0edc02b800f0f3f008400f82f68eef1c1c30783af0c5218ac3a981ad15120f044ae87770f3e08d415782b3005a017405b846700e6003a3cfc95d0eca188430e86bf017e28dc6c7843d18aa107c3cf8b6293cb18ac314806304aa27e4233495d8c522a2427d8e2b02f2243a48dc06304ad243e6df80ab1c3e02fc6d2890f1ab6097400e8c26921f36fc0558e1f0ece188430e86391c4e10ec6b3872d16cd1dde59d87768f3f2d7c3558b688e6b015c24284668e0f1554410455d84fa020a215c6cd0d52188430b8447085615742518707263618fc4ae89e48e0f28dc05f80ab0ed21d9c1e083b704fa352c12e8acf0dba2b322aec6a9088e188430784d10d9a246a078c0ab0db203c2171c62108da183c26b844f105e21ac17186cd26ae246c3cf42e38c42185c055849707820ebc159860f09ae0edc17186370c7e367c6aa827d04ba01a2171c6210c2e02ac24b846d07820ebc159860f09ae01943b482e3148a0a1c6cf80e90cde28dc20d87dc85c7188430b80ab092e11b41e083af0566183c26b83bd076e01a413e855d0426367c0748b4f146e0b8c6b2455d93620a1c5a78d9e87f711b46d28cab042619ac4d841798d7e3802051c06b0cae20240518179085615741fd873508da1c1a39ac7350fba1b5c65947dd894a4bc239ac76500ca1b243b482a90dae362c9cc86fd0a6a0be457287b887f71574051880900d6195c24c870708da0fea383c0230c421874554455d8aba05e2215c6210c1e13440bc80a310122c6c03586570ed21d9c3b2861d0046110c1f8846d144a1f7461b83fb09361294250870708562f145e1872d0d1a2ae403c890f141e1e74998870a8857195c310861d088630dc01183f108da0fec24d84a10e0e1d9c1e083bd0cb61b742158a708e0f1da43b3875b00ee2efc5de872d0e6a1c1c54a870a944b02ac3b48767149a2efc36e8bbc93cb02ac3b48767149a49c248dc76912350fee03287690eca0fea48dc9e517ed05e632b86210c3a110c0518809163601ac48d817908da2f5248dcddf0c42183c2688e270fbb1b342518ba282f302fc6d48ddf00ca1da43b2817909320fee22783fb105d05e63b286c904fe38b4390871f1449028e571806b1636188430b80ab092e187432b843b101202fc3ee80a302f21b5c40a417981561da43b383c1076e2e6c5cf8b9d15761bac32d8ab702f22c92051c3cd0c3a188432b843b017e02ac3b483c1076e377c6e1847317362e7455d891b0cb62adc6578a6504fa01440ce80a2963702ac57ace2101561b5c7124ae380ca1da43b2928e95a711cc55dc76717361a345cf417982f2299248ec535080101ae035891c953b19ac6c5406b80d6325a549c035082d2a361338aba88bb195c22e842294ff26c46554a6181560f041de83b7075e3894991825d1b5928ae01383f09413332c0878c5c93cb1d9c93c491d80d6378c2128c7891ab1afc91248978dbe3002415c6bf254637f222ec06507820ef422e48159bee11cc6e3445d979e1052035c06b00ee1c6422e4813805e10523a5c9e51a4511760358657083611744a6465d8e3201da035c0ab0cb201ac32e8a8d0cb21a34396868b083602ac3b487650c42185c1db83af0e421c7c38c8b95102a2354569819b183e0d3424b807f010201e40368163112e24749a08a2b195e024458d465d80ca1da43b280bf0792197434687210e3218cc5ca824915a5197605f80ab0db603c635f8dfc80d701ac32c841b0cba03c428cc0ab151903c63b487670cae02ac03287650c42185c0788be1092e319438f8c1d1c621bea078c46d08e60b0407883f087472bd4130c765047a098422942c18dae370a0bcc1d504f903c61e083bd0a3103b635f80be815702ac68f8df71a3e01ac055c0ab1dfa03b2055c0f10e9620ac1d183c1077a02ac409822b0cba106c40a891901d902ae078841b12aa03b4055882b0c4205e468f860f09ae0b0414e83a30e9603c41e083bd0456197420d881512331c6464b48c9842207c23a5c0ed07462b7a055c0ed0582346c0bc86211a3e183c26b80ab0792003c07682c11a361d2c54981790c42347c30784d70166232445fc30f024d1d2e16080ed00ca03c420d8d1b082e14d40bc86211a3e183c26b80ab07920e8c1e083bd001e008400f82331b360be445f874b01e231e42138cef021e331a45fcc6919f6043c66a474b81da05e424c80f108360b0413f88150cba2cfc6c7842718a9197620d87690ece253432e8659153905e6078841b058201943a58d1b082903b61d180f101da18ec3e840ed82f2378c0768179917e24643a5817909464e2c9d14179858209fc3b3817914121a84571869e94130e8c078841b14121a646c987d094131d9c35283a301e2124c3e84179874603c420d817912ab124c6c949199a3e188430784d109a619ec48c48bf817e0e8c07882c104fe1d9c1e083af055e19ec3a5939f0d42126423682590426124c0bc43a381e2106c03287690c6a19ba078c767117e18ec0788a08848b0b840e840f18ed201943b288bf0c7603c433882c1078203a405f83af0cf6))) (q (ReplayFast.packedGroup 6 0x11cc5ed87bd063e158c61c899a80f71ac424c80650ed21d9c03d81fb0d56346c6118bdd26fe11cc2248dc318321f6444b48418432212c54b47f580ca105468d89c48e3f1aac598442380fa235403341798db21afc6f3406781e20edc1e080ab017e09f403e86210c1e1344215938d075e019c6a78d9704ba391c034406781e20edc1e080ab017e09f4215938d0ece019c25193a3146e352c12e817900f61aac567417980fa10ac9c687f502f220ea033c0f1076e0f0405580bf04fa01f4310860f09a210ac9c686170e3e29445298a610d221cb4033849707da0f7c1f4842310811c7e07883b7078202ac05f827d00fa188430784d108561d9c38f8a611b5a2b1c562868b04251c7e05f83c1077a0edc1d7871f0e424adc51b840d1a2510ae055807d271a188430783c1075e37b421580bf09a22a846d0895d1c4a391c5aa495d81563684032827f050e4e94653802d040d254e00e882b88360f62383c50f07b1178601a8208885702ac41540f1815601f431f86390856388407880ab1c2637b4310861d0c1e134421d8aa1084510ae310807d0c2e4c6c31c863f271a1da42158df31bd61b342f087070d221b743728acd03ba2cda383cdeb1be636d43b386210c3a185c4a6843b0d7e379c294850f180117863b4926f0e0d10ae31c863f271a10ac289ce191b7611cc289862100fa185c98d86391c321da43b3860f09a220ec5e686dd179510ae31f807d0ece185c30786cd0bc211cc6e1842b12a61afc6db8dc70b4a163460c495388e618fc6e1807d0e5a20522f0c6cd00ee188403e8617263618e431f80650ed21d943ad861d0e0e2f6c53a831f0cbe2e6c21d884d1872243c5e885630b6e1b5437d888d240e2f242f0849d10ad243e30e86170d7e14a2426c76924dd1ef63b48bdb0dd22f42383c7690ece2f7453b865b17c11ab6029817f011519de1e083bd0ced197605589bd1c250f0e346865c83f701ec3b38b0315fd01f603e81fb0786165222cc01f02fe03fa1e1c6db03f507f603b868b00f507ee03e8b5c81db063c0ac87bd022101f60558af50c52187430b8459031a0f0c03e87070d9a03b40fe890f03f61ab436689530dae38646d48d5f0c6e09044268dc292a718e44e341fb80fa03b438386cd03fa243c1d783b7069a11640c681fb0eca01ec345868d0e5a066c55a84550102221c69b490f875e0edc1a680ab0eca0f0470e890f0c721ab413e8a61156907f6076807d03fa1c1c3668721121e0a1454e470788b2063407681fb076e0ebc383834d12ba11544a9872103f603b403e81fd0d7e126403287690eca378c37d866b0a6a362c1428adc92a702ac3b487670c4218741e083b7171e2e345b68691156209f40eb863f0c72077459186eb1c5a38644a986bf087525760c687070d7e142431483af01da0edc1a6807d0d5207ec31580ab0c42187430b860f0782136402e846907d20b5c29982f1003e4a54079827d014a020a383c6290c3a185c1e1c0610b460f0c0b3850907d2057a22cc1fb0e0e18a430e86170c1e0ebc4ae84591322275c0d881ad015e168c1e18c130a120fb455e49d781da01f43148767144e275c2d18a1f0e3619ac6d68d8b050a27924ebc767144e0edc1d7834d1a761c74501499192ba03b403e86a901561d9c1e083b713ba275c69d8d17132218e469b827d1a1e1cb412e89de93af116403e86ad13ba03b4314876700c2168c1e181670cd6350c04089ed0d1a275a4eec1fb0e0e18ac314861d0c2e183c1d781b1035a02bc2d189e1078511664ae80ed00fa1aa40fd87070c56187430b860f075e01dc03d868b0336115422c89dd036206b405789e1982614241f6811d0a65277603b807b0d16066c34680ab0eca0f041db89e104fa020431c816713212576076870701561d9430783c1076e0ebc0a581ad069a257403b807b0d1a29344f0495d8c520ebc07683b702960d34383860f035a01f405583c112ba280c0fe82d713ca08dc4ee81dd04f927966ab89ea92bb0ebc1db814b069a183c0d687670d5a1b34487895d075e0edc1a6876703fa281c3968da892bb0cfc38c8a06921f36b470e86370c72371c5308d63047a213600e92ba82f31b3432e407d83f618a40bc895d03f605e4314807d078602ac03287670eca0f041db83af069a21343628e1f1c5636946558a130986243c31f827d1ab6389c12e8a64909b18a46ab417983f62134230862900fa0f0c05583c1076e0ebc0478179069a27945128a4d84fa077416b4a258c420f04069808693cb02ac30b83c1076e007c01082e5031609f404441798c5213ec05f8d2702f1257605f8d27098632aa426c62900fa110602b8468878701842d1846880fb07ec38380650ed21d94236845508b2257428585090a6a14341f4807d011e13245128dbf0dfa0be41e1818d015e305400883db1702205a1e1c61707d218740b3815f82fe14ca03ec62103f6115428584590e0e18ac31480650ed21d941e1860f075e06c4220816700fa057c20780bf109a1bf41008d4292bb18a44f280bf12ba293254acbb1013d257603287650cd6350c362895c949b27945268485121d29963968ab2949b18a405f81fb0992355c15d490f875e0edc05f834d121e38aa512cd03099231fa4fcc9ff13ea041c49649e58c52349c27d817883f718a431583b7075e1d4c0fd80ed069907ee314873503f5) (q (ReplayFast.packedGroup 6 0xbc01580a302f2078c0f3820d033a2b8c337841b0dfa0bc417c831e82f3019c032876907820ef432e82290ce101a6034802f00ce01943b4800302f2078c0ce866f083600ac016820d03ce1d9437e86fb05e20be429a831f863e1ee45048cf2863f0f041de83b7075e339c628810f26250b066c1825b95c61ee417c890283fb07c46c1406980ce000c0bc81e3001202ac310861707820ef4034803503b7034c11880e9092e021a0bcc23500ce01943b4817903b601a46438035272619dc69f8c4d0ce20a0c6aa8215145d076e03380650ed20f041de802d005e028c11486711aa905e603380650ed21d9c1e083bd02f200b401780a3045219c441c8a33169a28c20bcc23500ce01943b486210c1e0f041d78069006a00cc9c986770362034c3388839139e23d45178091191630fc058caef0153005491f4069846a01943b4876507820ebc03482bb055a080437e406980060024404806919560fe417283fb010d01f65c4814d1385019e03e80671011029e12e8ae080cf029c02a807d0c52188430b80672636008413380a904a9019e314876500ca019c05380bf0d861da40ed86290eca019403386c5014e0a9405882e5003e05e412d81fd05ad096e30b83b704860d2c122c18b011107f61de80b1003e1df2058c0b1014d02a605386290eca019403386c50d86090c054807682f318a43b2806500ce029c05f86c30ed205e40edc40f0df505e6053862100fa185c055849707da02c602a83de814f18a43b2806500ce1b1413f86c3093201f43108617122e029c236931b02f1029e48b86290eca019403386c309321b1413f80a7016205e6109844f16322982058c0a7122e18a43b2806500ce1b0c24c86c504fe02c403e83c1077a0edc1d781db264629840cd823d004605e43f987eb1c5a0f9c69d9273250a114c91b858f19c24b6c70841db8eca18a403280670d861264362827f122e051c05380b10c5602ac3b3861d0c2e0ef41db81db0c6e07f46de8e211a5e04743c2853319ae0bdc28a8b2d167e2cba0fec7650c52019403386c309321b1413f8917028e0edc1e080ab04fa02c403e862b0ece0ef423981fd0e96351c6e18b3f023a097466382f705c22aaa0edc7650c52019403386c309321b1413f8917028e02ac053864102f21b5c69b41478b260cfc95b40a7922e18a43b2806500ce1b0c24c86c504fe02c403e80ab0c7e18e401083e7014e066c1228147256e164c2c68d2f182a37f20a3c0ab0c72384c19b814703b60b5a122c07d033611cc160419b8156205471240a78c521d9403280670d861264362827f0d5202ac3b4875b0426113c0cd8259105a20dc432878104820d3c1bc82451c4a30ec70e8e2d04b6029c2eb874d1156136c384831f17b5091619b8abf04890f9e03e862b0c2e183c27385aa87bf18ac00740b18c521d9403280670d8a1b0c03e86210c1e4e4c05884d2848b1d9c0cd8bd70e3a285a0bcc3b7078202ac31f827d004618a43b2806500ce1b1436180a926ed03c629683ee814f1d9c053407780aa021a033c06700fa02ac1e083b700ee03c40eb827d11aa02fa078c0f1017e01dc34840f180fa02ac03b8ded1bde019c078863903b637cc6f586cd048903c603e80771b2e02ac03e80771bda353c12e8def0ed21d9c0788deb0d9a2b3c0bc8acc80d3188430783c1075e135c159806882f301f436e8df281e302ac03e80771bda353c12e8067041a18dc6da8df324f61f54919817900fa37bc310860f09a2294411d87211bed01de03b863900ce0f041de853a80ef02ac078863f00ee144c709431f8ed21d9c5f0868d158101de03380f103b6188403e8617263618fc0558767271a0c7c7108dc30d9a11cc03b86b117b90c7e05586d7048a1b3471242458ed21d9c2538b390dc2308a078cb4900cd01ee00c824480cf10ac18f807b271a1b34033842315be11cc31b8d0b1b8501ee078807b00ce01943b487670eca0f9c1ef8cd117990f7e03e80ab0c42185c1ef849687cf1da433c938d08560c7c3668adf00cd0c7e078807b00ce0fdc215807d00ca1da43b387650c42183c6118bf91532135c18f808f005e1bec2028679177e25342b38deb0e1a222c414842907ce2f72214c4e308e610a21f3c07d0156188430b849707be18dc4a6849c81e301ec033842b01e201f405587690c42185c1f384970846190433c871f00ca1da43b2861d0c2e1bec35f84050a522fdc5e48be708e61ba46e1471f8d16188403e86170156125c48c819a8d2301f446a43e787ce01dc34886b18e3238b2348c42b00ce1cb464d44a78ed2220a1f3c63700ce10ac9c686cd15bd01ee033842b271a019424c8423095601ec31b83e7094e1b3438f8ca307be204a253c07b00ce129c0178a86894f0f9c03d8637271a108c255849900ce03c43b48c87194632bc3fa83e3108230fa1f3c07b271a1ac424c80670c5201941e083af03f6346c20a83e711a6015402882b2893b2a1c651407b815603c403d8640889300741eb407b8c4201f430b80ab092e108c033842b01e24e3432b807b0e3e188403e86170156125c255849d094e1ac424c83c1077a0edc1d784492656357c239884c8893188403e86170156125c487844914ea2a0c2398b5a889302ac310861d0c2e183c1e083b708922f4441a84730d22312462c8acb041e09f414e8d6a88931da43ad85b716b6) (ReplayFast.packedGroup 6 0x194505431980ca4dba17dc0650c490b9603283c485c72dbc1ec42c18a6a0ff215dc46d03f7126423341db80fa288a055cb2d1286036c4ca4069829e26aa033d285039d0196055876900ca1d9437e82f90e421b6c36b80690796019c335863314be1a0434285191c1236a46c38e270d7e0a146ef81f5081a1f7c24c923303f60f0c11d40ab83b638740558e2500d20f2c03380650ed21d9c33586331b16297c34086851c5636b43668285162e1e6c58a41db80ce01943b487650ce219bc106841b192e378c33586fb0dfa076c6c54261803a1ce41ec425b898611aa0fec5e507024dd20fcc7b1021506762f28381102105e64d98a11029a2daa074c96313b605444ec406b8a06169a034c06b192e01a205fc5bf02f9028e01481e280d701a435f86db0b2901a603380650ed21d9405f80a300d607a40748d9f1ba6067413f83190d921264034882f246a07f2034c19d04fe1d9403581e900ce028c05f80e91b3e0c643648499101205e4034844e833b01ac0ce8067014603a405f8d9f162638720cec0652549066e19f824081d303a40bc417b8b260faa0bcc06b03d202fc40480670eca188430783c1075e134c15686c902f205ec0cd8a551b49066e05f81e907820ebc156806701561d9c18f880515f62bfc6eb868d07cd05ee4048c6107f232aa0bcc0bf00d607a41e083af055a188430784d300ce028c40480ab1b3e384c41d8319148a07e2035c06700ca1da40bd866f0c42183c0bc806b09a505ee03380a30cd635ea034c0ab1c2601a44048473150e36ea0bcc067014605ec6bd819d02f2066a0fcce150156384c6cf83c1075e328c15982870745066e05580670146384c40486210c3a185c24b843b1b7611cc3e88b9882f306740cd80ab00ce028c70980bf1b3e01a4404876707820edc0bc827d158e2b14345821304fe294454382bb1c29067603380a31ba620243b2883b094a1b241548ca282f3066c01480670146374c05f8d9f00d22024310861d08860fc42368a87194605e4252827f0425066e03380a31ba602fc6cf8069101219740cd83c7150e2b4465181791a56129413f81471c39066e310861d088602ac03380a31c26202430b84971b761f44569417b80d2202403380650ed2188430e866f0cd610f40bd8a871ade02ac6bf80bf07820ebc1568c8b057612944d88a4482f719ac6b780ab1afe0ebc1de83b7078202fc6b2880901d20ab464582bb094a26c41d140e98ed2019403386210cde01ae30e843d150e01a64048067015601943b483c1077a0edc1d78009000601a40bd806b017e028c51b8da11aca367c0168671169e0b9464781f904fa129415d8da505c6021a035c17b00d2019c032876907820ef41db83af006a3594410840f081619bc6bd806b033603a20bdc06700ca1da40bd866f033a019c032876902f619bc20d8671041a01a412d8a3683b714d417c87b882f701a4033817b017e028c6cf417b82f60676205882083371a0c544417b8d7e12b40f48821081e0f04017800b00ce01943b283af00d618cc07486c90d060ab2074c45d07820ef4118802f0c1e0ebc01981b11a361fd43d48c711956025c4e940698eca08d40ce817b272600bc034831f0d92103c410406982f608d49c9819d00d2096440483c1077a08f43f992bd033631440748d7b0462076a074c0ab1afe019c03287690cde03a420d8b0b1ad5066e0bd8235272606741e083bd033608c456f81db95c60f7a0cdc06904b208f43f6921d00ce01943b481da82f706740348067014605ec13f819a83b719c410681f08337096411e87ed243a01943b48765033649246bd419b84b208f43f6921d00ce01943b48671041a07c4412417b83b6067403482590eca0b040bd86c9015e02940cd882305f601943b4876503fb4a3c201419b876e01a412c8809000600240338617246620c411f8261089e0cdc2c18abf08da4e840cd83f5010a062c07982d682f70b044048067014607f403287690c42183c26883a3063205ec338866f041a106c12d83ff104648cc418823f08a62afc6c543a38ece0f9c57f42c180ce028c40480650ed21d9424c86c9107619c4337820d08360b046b7817b25a10b0625182c083fb02ac3b28e131bae07f424c86c9154107f603380650ed219bc20d80ab1afe08d440283ff274a208c9198831074638920edc19d00d2096440482350006019c05580650ed2188430783c1075e0ab426982bb063e08f43f687f3246a487493981db0ce219bc106841b03fa07ec63083e707fe375a1f3c2130d162bea0edc067014620240558dd31946384c41d889908ea113a0cec235076e0f04055806904fa096440480670c42187401a802d169e028c6e984431946384c252817904fe084c2368473190636ea0bcc0670146374c4048ca3094a02ac70986210c3a110c30784d30576385427282e319061f42034c00300ce02ac310860f00d206740bc80350146134c0ed81e3169e07e46518e1305760fe470a82871489076e0338179006a028c03480650ed21d9432e88590ce105e657181db033a01a403383e7014605e21f3c23507820ebc1568765006619dc0bc83df063e1b24207933708950f7e3d4840b14690c7e11a8aed14fd076e0ce83c10006002403380ab0c42185c1de81e303b601943b487650df6067401b812512050676034800300ce01943b48765005a)))) (q (q (ReplayFast.packedGroup 6 0x2962485c68108d50fce1e383f292130c3416c48e988ea17a423448df8c8a2dca45fc1c3037e0ed43118619077e125c044827d1087070c0df802101091f2636d8de08f8f186431186110c3e31242228c3d084e03723e2c6db19611f0e0e181bd077e0eb405d80b7005a0aba3dcc53502511bbe0de81c1006222fa32ec1c3037a00bc26180b68c2f32742d18c808c0734e436b8d3481571cb417080aa8857083c46543979a3a107c6234239883e037210bc5510a0d067e0de81c11369066600592fc82fb37d436b8df08273364420f8c52826b070c0de81bf016a02ec001935481d7187c30886230c3231242888c9c81bf0eec1df823281bb187c0e181bf0c320704011801f01ba23a446f80df01b6271206fc1c301ba070446f81bf11d2007c01080230006001400883bb076a0efc1d68c41185a331465d80df03321f1409a89090b7215940be81c30382237c0df88e90366067c3dc831d042e0d5c09c84dd01d505f61cb8399085605f20ccc1c3037a23c40df88e902ce24340a78cb6826b000c1dd801f076a0eb41df802119763104008800501ba008c6628603041e4c4c106821919a61924103827f042e070c0de88f10382237c09a80df185a06fc47481b30f8a24242dc87730f7248cc1ab81c702fa1f2c1d2819906ee31ec11c86171981037e0e181bd11e2070446f81291216041465a40dd803e037462080df00820ed41dd8021077e0eb465d8023198a00440cf4603876a0eec1df83ad1976067e0e181bf00022f04942846d0cba073a06fc01f01ba008c66281c1037e249c0de892f01be052c0a68947000a000c0cf83b5075a00440e1834d048602242368bc0833f07040de892f038602d449d809118f505de998874e81bf07040df8927003e0374011801102ee16e406f417785c6331206fc01f00420eec1da86190382037c17b8745127e1bbc4a840df81ba07040df892702ee1f242b087c710861f0c5e980df09f6007c65b81bd125e001400885170bfa180c4a7819f0736031a4a7c1bd037e059c2d18ccd0b0607044978093258d037e06e801f199e1b6c66f40dd81ba008c010801f038206fc493861f0c32261406f8533129d26161dd83b503820bdc49f47b980024a140e181bf1782074c236865d84b2022206ec01f0042008c00181bd0382037462b8133008233b4094812705f2197429a8c57026633b430f83bb037e18641df8d6904521ee44c28daf01b6154c2958a6881bb00440028003004226340e181bf0efe00045e0881d250a11b41ec808901ba09640e9498d8776070c0de81bf077e070462581330082338c09389cf12da261411481f7016a275c4c649cf838206f4625813319c6049c02083bb03860efc06c89cf148e27c411481f7016a2b5c4ebc0911909273e0e081bd024e0eec0df83bf0cba0b44114816514ae274c0a68d0c938f495494283d901ba07423e2c61f0c321f124e2c533121126f63c8876e9367109c20e8c5a93630cac1918208817b008496e406b8b82179c03540bb8176002405e499b85aa26561b082d8932318d460d4981894a2c7a4b1c2c309da1b4a3c4c3210ad604ec3c480c892bb02441bf81a0929b0c9416381f70461250e2fc81b0926b250c16c81ab83560e1c0d7854f1269250e1c68123035e24d62f6850a923f121454d49198aea15b420b49178b8e16a213bc27704e20b92137c26f04ea0b92487c36d11ad240e02e84c308cd23d6324867291ab194c31948d38d02132423347ad8f5a207244bc469111713cc441c5e909b12166010848904f2021a426c3950bf206ba425c38f0eb1076600181d9040d210612980050012081c31381e29077099c1298255081a202241cc68507260e2448d48358d0a0e2c1c1891a90530d9c12a4825805218fc5488469190615d42f485c109e20bea410c6850f52290c20a937f0e73179c39c48098042099c54687f51012079a40ac27f04a520261b0880890271a0c1294809858e0b92402c42707ad1fd61338021151a0cac0f344e9806a13a23ecc5c905f51f462ac812c8f7f088432481e3000608223dec03526fd1ea603184668f3713bc26b47978dfa1c0c3c2c5710e2d1df62fa87588eef1e5440e4769883e0f5a3b3c09100911d9632a8c7c8eb704cc027474b8bd21cfe2f7850a8e7315bc1d747218956114a384c655006a1c2238fc3290e2d1c2610386c504ad10be240842f05f51b161298383064a1a4235fc2570d22094a091c38d024617cc0d846b188a61e5c04f46a78d0a1dda348c2cb06c60b9233bc51507b119ae01686168cbb06f40e088be8c4b06f40df834b02c918860e181bd0c2d187601281bf03824c2a30bc29d0169183e28883da8b9f11b40424595804e03e22b3c1bf038203e229dc6a10d460db428cc5cf0e89144e964886089d3195420a44e78ada13962f782fa89c70e1c2f68163035912b600e84e886df0dbc0c544a78aaa141a24ec33325cd0c6e18d86eb0da911d6241873e88bb15fc19a8148889708543318dcf03e510ee00f80f688571a9c09c44298afe1c5a211c9351492036c4c0440d80aa094c1c2825487f7190c36343f98b86172428443ed811602141f3c2cd01a50f7e30981890a420f1607f80f9065a4c1a1e1c68100ae121c23343c1a55a1ebc04f8aeb022101960328c0e877b01945bb43b780ca2ed21d7c065123d0e8e03287be863f) (q (ReplayFast.packedGroup 6 0xf520ddc56b03750e060df83b50c3216cc3a389aa8377070c0df88e709da0b0c3b1861f0366188c42b880d10fa20fc36984b30cae19641fb8443133906460e181bf00fa053c4738925018606f41cd8381032606441bf837b110e262c4cb86f3134e26a42768789008200e495c89830fc607dc0f68d8880fb06ec03e8b848b172214387407d838206ec4a5807d170e18140df89a5038624140de8a0103660ed430c87a1032f0b0c190835f0b16065c0ca83a50f4a283a2c5c35f0b7e13b4161856b0642204430381930f16283a03ec605037607044a581bf134a070c48281bd1402030c30f81b3076a18642c5831d062e296c5a086f3170a221c2768747093a01f45b085bf0ad207f2302c1bb037a28040df83b50c321d7c3d0458b83761f9c3dd858b0382252c0e1890503660e943d2860514b601043658b848c0b06ec3f387bb0b1618123f3c1bd140206fc1c0837b110e1bcc5a047bb837e06ec4d281bd14020ed430c835f0f431d1c03e46058382252c0e189050c3e06cc1d284eb093a2d82275c7a509d5162e0e1890506830b0c5c241bb8186070c0de81b3037e24cc0dd814d06a223cc1a085fd0c0a157c2b4856b143a283451085870de2221c399873b0b16136a39dc61f037a0c7424e89d48e6722ac3a74587837a06fc1b9837913ee1bcc4434341837a06ec0a681c311e60d4449983bb036606fc1da834113aa010415f831d0b0e221c50f876309da1ccc1b989f70de6288432d87b50196035406c87a113e61f9c40081c505ed1cce18e82bf00820e94398c7a50195161e499831d038606f40a688f3057e01041a881b30eba0de41d287a5019613b450f4341837a06ec0a681c311e624cc06181b3037e0ed430c858706820e6418b832113ee288450f84ed0de6221c37a8a1d0bba1d3c45488570e8e29221a0c1bb029a06f406181bf06820dcc1bc89f7110e1ba451181bd0de6288436e87fe8e4718441d687588dd30ed430c8746868306ec0a681c3037a23cc1a0858b8586287a1a0c1bb029a161c0e181bd11e60d44499861f03660e943d284eb141a0d0424e8a20868306ec0a681bd0366161c1a88a1f100e200c26d88a1076a18643a381bb06a2053406181bd037e0ed41df8a4914461d4439d86eb0d1a27cc07481d504fa08d41a044eb808613ac0654587837a1d8c50f41bb837e0ed430c81bb0e8e270a0ddc1bd037e25dc1bb893306a6161c4e083210ad61d7c0df81c311d606cc0dd86570e1a223c26d82c3137d06ee0618e230ebe06fc0e188eb0c3e06f40d986191c3626fc36682c30cb21a2c26d89af02f222ac44781bb0dd2221c4dc83dd0a520b6437b850a8b0f24cc30f83bb0e2e030c0df81c311d631dc0218041135e19b44c3453d808231da19cc12b02063422061c1bd037e0ed430c81c10e8e291419c86f30de204ac061858b126614f40a6807d1376161c4cc453d837a07040958619076a1d1c51189f7143a041c29e458b837a07040958619076a1d1c5008b8916fa2d042c3c1090a7b33f43968d04818718641da8747037a06cc0e085870b22162c1ce892500d21d7c061814f14a627e44ff855f109e211c29e40c38ebe06f40e0812b038606cc0df896b11ce265c4d18103062e0dec2af853d19fa212496a87330f76201c40680c302750e760de81bf0e450ce65228619076a1d1c0de81bf06720e74391c15302a21c8c4be439d838606fc4d4839d14be24942b583210c320ed43a380690ebe162c2c381c3036606fc42b888d0daa1cc44088a61029e239c16189a694c3070c0de88ef0586280a1cec619076a1d1c03489250c220eb43ac86a914c20e724d4c1bd037e28140a789a880d306f40df806894c3070c0df8a5f94a6053c4738a5789da269a529c1c3037a23bc528c4ed140524960de81bf038224940a7892c873b0e6c1cc839d0b16161c0de81b3037e15ac42b888d10fa1b5439686d11406053c4d343398c220eb452287590d5218641da8747038606f40d981c114aa0ce450089051712252c5c38b850ebe0d7c190856b058613b4528878b09b6064c5074339838606f40d98339067a24cc0a68a21144623cc5298a1e94ab070c0d981bf038226944e189c111d624a44df8339067a294e3af83210ad60b0c27684db14a3223c43f86d50e5a1b42526c9c1029a2882524c14d0b7e288a499c1bd037e0704499814d125129160de81bf110e18641da8747146a1c6c5314a3782060c5c5bf81a0946b06f40df87290e3a076a38dc1bd037e1c6c034c069140d28ce0e181bf076a0efc13e805500460212518c31105b115761df83b5037e070c2ae4a2f8b8e062a1b7c5c706dd289e1a282d6944b39ec50bc6d91d05284e1a182d694170cb407785790291282614e820693e31a0c36346e98ac61ba436a47a98d0a1ea24f6c32f0e2d27ae2bc852893cb120c23449e18d060a9412b49dfa7361ce460646b189560a2c35849dd882e13c49bf49dba53208fa4ecc18f0215273e9db83fc938b2a5412049b588d213bc23549ad8e8a0d9c4c6c2ed05ad2616213821915ee19844a8c8550fa51da600b8768929f12ac9634947906e114a49fc34b0d4d24ee2d1850a85230a8414882e4925f008c58e492785ae0c8c16c4825890a1192230c60b0c1a4dfc4d6841288bf117c22a8461104905ee251817b2435139e27783f90a16139c284490d8a36) (ReplayFast.packedGroup 6 0x157c2b58569143a196450686f10e76221c26d87330e8a28d21adc1bd096605c40a6893300fa1a240df835b062e0c844fb86590de6221c1ab81db149228d43a8889526621d3c2ee86f514390d6e0e181bd096605c40a688f306a224cc03e86890c3e06cc0df86230ed60e9455684eb141a0d6c1af83a1102216f42dc817914360f7434584450cae1aaa1d0c4b302e205340de8a0d00fa1a241d086d10d150e8604781bd096605c40a68611037e188c1d686a90962285426c8405143a17741cfc759110d0d7e0d9817106a20d6c0e181bd096605340cb88f286b7070c0de84b302e20534479834189da1a2a0cbc76b0ac2031a0b8c1c3120a0d041ab81db170a16fc3af8171038624140e0894b037a2804259807d0d12187c1dd81b3037e065c27686590e2e1f9c32b8a8110fa21fc55687a509b619b418b8a5b0c0a12743798b61110e15a42f2885086af0ed430c874482e312cc1cf83a106b60d5c0b8835f16422e245c286bd0386241427681c1129601f4344861f01961ed43d2856b10fa19640dc865713d91af6557807d0d2e2c840e189050382252c46083bb077e01040218a5b16c207549b282328d570b0c27689108d1b13b442e8a808d1706f40df89bf029a287a336c0410195196e33d92fc8cb312cc32c8b8683b712cc0de81bf03b519660de81bf1499181625981bd037e2d044fa814f132d180e3218b728bb7070c0de8a15122a024457c458b93221c5a2b2c67b132114f6264890a896706f40df81690c05115e1df83ad055a193c15943d585861b421cdc2c309da217a1c0c56b172d0c6e33e8057091211a2115c6230c320f2c1e38496836f346430f8623072e10f406e4191a502113a03ec1bf037a05a403e86028207348469681c3037e11b4239808905fa28cc68c40c3894a0a0c10940bf89560a1c109407d8c3e0eec0e181bd036606fc1da86190382030c03e80bf02a6054449088e312f21d8c16184ed02060e043548191110e0de43a3874d12fa229c99885b3155a2034369856b0cae1c5c4bd419187021aa408181bf00fa02fc0a981c3037a0544471897909da1d8c0d983b50c3206dc115896310fa064442b422b80fa02fc0a98151036e040c0df81c3037a238c4bc84ed05861d8c0e089210186187c1dd81b3076a18641df86570e8e388c4be85b306a61a34427885701d24d2438b897b0642196c18d83a512c2259c1b981d512d20c4411541918b6606421c0c381037e01f405f8153037a05444bc80c31c4638a436686451c350e0608181bf00fa02fc0a981c3037a0544471897909da1d8c45781c11242030c1da86230c321d1c4be85b30e46221c1bc8e231c521a2c35586cd12de25c470d81bb0aca15a42b5897312da25ec1ee8667092e115c31941bb83664dd20dbc1bf037a0704490855f0ad625d4378897a820701f40df81bd0c220eb42eb88870eb206fc03e80bf02a2054c0de83b50c32040c1a981918e8e25f2081c0bf00fa054c0a881bd037e175c44385d512e21b044b283750d52070449085d312ea1bc44bd83210386238c4bc84ed0586187c0d9862325c2195c32c896d080a110a05fc1c3037a040c4778a5100fa24940dd89a90ad606cc0de81bf020625ac2da8191017e221c2eb8857111a22a419080c30e1a06dc354870a836f06f40e1810311de01f449281bf12d606ec4d4856b032216d40d980bf110e175c501885701860ed430c8747037a06fc4438069036e1b3471440bf80fa24940dd89a90ad60c840c881bd037e040c4b585b503660ed430c80bf10ae223436a87470dba01a219cc78b019502fe03e81bb135206f40df8103116a030c1da8619077e16242ea89fd140602fc39186b70d821af43a38e231bea386c034868d1236196c074863313a2075c13e428d837a101426089fb0cb237a205fc611075a1d6432b810314c206f4501807d124a06ec4d4856b064206fc4b585b5038623bc06186a90dd2258c034887d10ea0d7c3d287cb250e162c3a886eb0d1a27bc05f80e8837706440de810300fa06fc529828d0376174c2eb89ff0de2221a0c8c1bd02060ed430c875f03210a360de810300fa2494061861f077615a44fd8717037a070c477866d0a7a27420ddc07d037a06fc081896b0b6a06cc42b880f0c0e227c971878b140601f40de81bf020625ac2da81c311de249406183b50c320b0c3a380690ea21a3407480bf0bb627ba05fc1bd037e25ac1af81c311de0eec1da80bf0196035402082f703aa27420c8c747140d040e1da86190e8e06ec0e181bf00fa053c47389a709da0b0c0de8103110e1d740c885d9124a030c0d980690b66388c71486cd1c360a344d483210ad6204442b8737111a1c3a146c1c3037e239c63b80430082267433689828377070c0df807d029e239c4d384ed058606f408188870eba06442ec89250186187c1dd81b3076a1864354874d114e22a455686d30cae1d1c03485b310ae15ac38b89a8820706fc03e814f134e06440df807d029e249406181bd038206ec391810313521bcc3788339132d040e35481c3037e053c473898b012213b416187630bb224940d9856b0702215c40686070ffa21f45e9878b051a1b4c4ae80c90cb6040c0f980390ef506ee0c8807d0c220eb43ac81c3037e053c47384ed0ec6176449281b30d521b044d08093070206ec4d486f30de2265c4d181030abe))) (q (ReplayFast.packedGroup 6 0x6cc39485d7019225f42d983530e7a227c0348856819301041bc80390bae1ca406284b302a206f40e081bf02a6248419081c311c61d8403e81b3019216c44b7869d12f203a4161834f266503262598039008205440a980c906f2175c39480c5037a07040df89210ad61d840dd40c9837e070c0de88e300d313b44bc4041818a12cc01c8925064215ac3b0807d038606cc0df80cb0bb2053c47389a7058613b409e8989008203242d985b100d21a744cf4041837e00e425980cb029e04f44c481c311ce269c45885d9018a24942b5876100fa1a2430f83bb0366188c1df80410086260c4ce813b00d21a5c34e899f0b621a3432b8104827700e425980cb029e06fc49281c311ce01044c1813d1312269c27682c30bb20314190856b0ec201f434483bb03660efc2d9868d0c0e04ec32b84db04660d640ea8992827b12cc01c813d0b660d5c034413d838606fc01c84b30196053c47389a709da0b0c2ec80c5124a15ac3b0807d0d1206cc1da861907361aa409e814c827703142598039124a15ac0e181bf0196053c47389a709da1d842ec81b300fa1a243468657064204ec4c1837f06f6262c4a68604827b03142b581b30ec20c842598611037a06fc1d6835d033a0e7a09dc041057e032609d86070f160322065ca61037a070c47780cb14a212cc01c81bd037e221c09e85d712d616d406289250ad61d8403e868903660ed430c8857113e1d440a6c74500d104f61da86190e8a1c6a065c039037a06fc4b585b5018a12cc492856b0ec201f406581bd038623bc50186890c2206cc1d681378abe0e6a065c1bd096600e449280c500fa1a2430883ad0bfe16242ea85d313fa27fc0658a030eb206f40e188ef0c3e188c354828d07aa21f4275844313f5032e0de85ff0d12195c09b8657124a0c842b5887726921c32062c039096601f4344861f0776070c0de81c1018a053c0a888ef125a2814065849d0e2e27ec32b8a0314c20532065c039096603140a781bd02a227442598039018a05440e081bd029e24b40e188ef00820afc502807d0d12294406581bd038623bc1dd861f0e2e294432b82bf0f4a21f409bc1b91405031601c84b300fa1a240e181bf018a05c409e892511ce04dc52b81c3037e239c4c18041057e05dc0644137838606fc473898300820afc18e81bd12d60eec30f87170cae1a240d983b5031e064c4d3876315021aac43e887f09be1fa409b821b01aa071416f82f7132505de0e181bf11ce260c15f83bb0c3e1c5c32b87a510fa06e44d3413d8776187c01c87170cae12cc0de81bf02a625844bc81bd038206fc259803902a624840e188e300820afc03e868909da04f45404171896600e406283bb0c3e1c5c32b807d0d1212740bb81c3037e249447389a702e226720bbc3bb0c3e00e438b8657096601f434481c3037a06fc0e0815311c624844bc896d02e30b0c0a6c4ed1502010c09ec73110f903160de81bf1352054c4bd40398966070c0df80c5134a23ac1af80388277063c0ca89cb0275041622182310466195467f403986ae04f40df80c5134a12cc0de897706ee070c47581db029a17ec2dd85b702f226e40b88105110e065c01c80c902ee1e7201cc1c1037e24a40e188eb008600e44d78bc107ba37120cbc1bf018a06f44bb81c311d602444c7808f09660414443814d02e217ec4d281db06a61d7c1bb81c1125222cc03e861f077606cc1df83ad0e9e22ac26d831d062e0c844c389990cb207dc38b8565056904160df81bd018a25dc0e188eb032e26dc0828091131e1b043914105818a06fc0cb89b703b605342db89b9037a12cc2dd81790bf626941a9875f027a25dc1bb81c11252070c47581b3146e2664379865906421dac1d285610f9e03240d08043020a26bc4dd840514b9065e0df80c503b605340de85fb134a0d4c3af813d12ee0ddc0e08929038623ac0d98093146e266437986590642065a0b8c1db037a06fc0628977038623ac4d284b30c220eb419f871d0e5e05c444389b70eb2024c6568da7054a02ea0a6c1bf018a26940ed83530ebe04f40de897706ee070449481c311d612cc0d9814d0e3a221c0b889b70126178c51b838113321bcc32c41718c220eb40de81bf0966076c06289a50e3a221c3ac86a9116601f430f83bb0d6e162c52a414d837e03144d283530ebe06f44bb8377038224a4259807d0d1206cc39e889511424cc426d83170642266432c86f3110e17943a7413d837e03144d281c311d60d0425940c5896601f434481c3037a05c4499814d11e60e84258835b07320cf41ba85870cb215ac12f81db14921d4444d889d114213742b0833b027a0ce409d80d709c21e64062433b896605c40a681bd038623cc49983a109620d6c03e8689067a097c52481db0ea22274556837513d20dcc4fb804113aa253432b8a810d15097e2598171126605341d084b106b6161c32c856b037a06fc1bc888706ea27a41b989f70676070c479835100fa1a2430881b30c461a2c276825f01d21a7450885bd0ad221f43d2883d10ae031c23c84a9011e111c50a86c109ad15a60e181bd11e613b430883ad07aa157e354875884bf13b412f87fb268a1e9443a80cb0372010432b894d13a912c625981710ec61a2a1d0c1c3037a12cc0b8814d11e60d7e161868a86b706f42598171029a0d4449981b3037e0ed430c835b0bfa) (q (ReplayFast.packedGroup 6 0x106c28683d8892b123424a48a984ba08f2453c2870f3122868b7863522d5227e7ae86351eb122764a88bb6913711b42244895850e0902447c55126fd13363bd8d06897b133425e82fa911b12ac8dd488784ba0a1c60548858f8205622fec46b0bfa11a2274c46b09d2119a1c7c701071e1df2274c45509d21ce4020487f884a04cc10a804e90fb08540f8474f8e9e430a43bc01b0a2a2f8a43ac4a5258d1c7e381871f0df5217e1c381ac87d70fac365485d894a497a09bc6cd026d1e263c486370c7647ea42dc60b03610426084809e90b312943cc4847908e18f431a90da90af40d431c907090a3408c31a901e909f44c431a912c8d5b1074356484ba2de18f48504849854a33aa423d0df0c7247ea41fcfb70c6a3eca41ed1db0c6a478228bc5171c0e380c99e4825a1be18ec8584815a1aa18f48f8480fa1aa18e48f5480da32a18dc8f54809a0e218d483b4807a3d618d48f84803a00218fc7ed447788ee1c0a400c0191f311ffe81580191ed91ff698283fe8ff711b45f247e99f3a006485847e78462077a3e7c4af0f970a2c3cc47c7803a006c7c147bf8dae3ec23dec4af050e063c4e2476b883e1daa3ddc0150e111ed612e89da83f711b40fd83fe8f5b4ae43f98b568f4b12bc58f47a184ba2d5a3cec7050cc51e2e2e3808a8f13468431a919c8e93073c1ee88c88d8b0b8491e44778e921ad21a0c0c101390a7616d81d084d318a4313829d04d20d0436284768ed733dc3b44763883a39f2289c3ff0a262eda3b0d1c50c6a472a3afc6d91d791d4e009841f0ced1af620f85110d791d4636c90348e9f1b64865474d883e0ffa39ec42517761b4239dc58f258d1cde36c8fda8e671b6485047318a722242397c01905c2145407287ad147d1ca68df86d72379174e10c86d10ba601ea391c33f184d1c6e20f8868826f1acc09b88c88e1f1b5c8ca470d8dae3eba385c6d723e91c2691f8b088deb0c4413446eb8a221ba600e82190266109c0ca8777009d1b5600a80191c951b4e18887008da3006421282190eb51b2e29c84028d832dbc0ca46bd87b24c7c356c53908011aae78886d91e191a7614f820a8d2f0b84211468d8ada14aa345c6090c26156a2e8c083010e17440c5466d85ca4d9c30f855a892b125417d466b8bd2327a333c41b0a6a075232ec211041e38fa32cc17f01f1189602b837905f612d4233462188e62c02303c629068e0b641c582568c0b0d0c1b482548bff11ac23385e70b8616a22fec4bf06f117ee0418b290115179612e923c8bc70cb42b993068bbb11cc5e04261884e086413045d7837e070c04145ad86d60da42d685d68bb30bfc10245d787660dac1b480d3010517562b685328ba71e4c3eb45bf88ce17a42d445bd844a08122ddc311040916e610681d08b6f0da41b086a68b6b074c34a885b0fa916ce00f84950313062404545b1883e2f022d7c16106c916b604584f701050de623f83788b170e0c2c545878c4e161a2c5c3850ec90d961b2818a8b0f150448c85068ad70d9c3a244e588d626d427245698c12182c29945618c2a186c299455f864e0512297c5070a5e142a2a4c391036103de0e081bf01ed14c616480d28a5f170429944ed89ea19e2275c5c50e8109ee13d827305c9139e260846b13be119a270c6670e01137e18882d489bb0a1446444db867e4852259c84b0e0112c601984350a92105a254c5c10b9211a224ec2590d4911e63148627086a0bec2f586c2885f107420044298f2a218a202c057096e11fc23343fb8262013a1efc27f19d50f7612c881487ab139c23543b78b820bea1d2cb7b0a150e8695a81f2873f163c941439d906e11421cdc34b05ad0e662ac83818066105a1bfc5310c2614ba1bdc41f041e09821bcc48705f50dde39c846a86eb15cc208437381ee4c3407f435f84ca0a4c12941fd850a30ca0dac1b503f901be001806e86bb014c1db435b80461f1a1acc01d138d0d5e1c2880886a710b421743518e121d92161c01f07bd03c627780f0818f0b0c063434f890623a209ac05702690d060168a08845f19f44f2422d845e0ee4116433d8872243219dc01f0d590ce602b88248643015c42c431d8cf60fea18bc6390f7d0c1602d862085bf016c33542bf879a1d4a0c9c6850325032631e80c880d30e24034428d8aee27b212fc05b13c1067e019819e8437017432e40bd8c7a02f20edc3951285075632a8a928377017c31241b98af612720d9c33508510686342891a833b18fc641419780620c120cac017084e0f620c9c06308d105e61e4932482ef1074224417193620b520a9c2d902a30d8417b40f18c2a186c27880f0829b12bc1458ae6827b0d0c14840c789da031c51483d4827716bc30485ac826f21b43ef410586260b52074c5c50e89032e16282ac8193008413c81e2818b3ce47ab84a31e8901f6316862708fa0fc4278846680d317ac3ac40418ca21ef201cc611037a06fc1d6807d0d1212cc01c804102a2054c0348887019203142fd85ff06ae25f41a9873d113a2ab43ac81bf038606f447186a907aa25e2064c3b50c321d141ce40c580fa03143b084b3007201040a88153037a07040df89210ad601a444380c90386238c344861103660eb409b8978819306f40df83b50c3216cc3a2897c80d303142598039008205440de81c1037e054c490856b0386238c3b0807d0d12) (ReplayFast.packedGroup 6 0x9fc3e186730faa22dc45688c51186024c06347d5827226cc1098ca1094a37423e1c01d041a07dc4658aa502710ace22386110c460efc1d684d10f860acc103820d24f6232c3eb87d5027249cc91986e788a208fc065c583066e00e2061c6190c460f3c223806d092e1a6c34c826d04f209642368611075a28e447580cb0186134c1e4930081870c74363864d0186007453a8a95047e0cdc01c858308a24964416928524aa074c37383d6952b00743f987eb257a4a141eb83db03a61b9e37389b31c2d030e69e8d41190a030c6a448eb8c32188c1e7844700da125c136827904b211b40e181bd152a02ec05b827f005e2a6c6a08c4b11d608f254dc01d181629d254ac46d0c4618641e78447092e09e4136806d1472133c24c846d152a312c6a48a97883e4bc254ac49908da00740c84a39888e18440e181bd0c460efc1d682af14722a4e05a80bb005e134251cc25907760efc05f8229147102fe6a08d59017e321251cc6110c46111c26b83bf075a0abc1dd83b51526368c6298d65191a12ac145820f14712a4e54980bf18de3604577929716ad2a4e6548c3d19120a145ba8aee94eb0eec1da83bf075a314c6b28139085523d612c8d4d14ea05e462f83cf0c3e188c21e8dc9083e232c106821911ea37a253acc5f1a9a0eec1df82291ae210ac20d8427083e37a453a8dc89523149429382fa8fa300cc3e84a8987120d32541c5c90a59283e6178a0e95030ba416a4a7f8b9a0d9253bc41d27890516532814494eb191c3394a6990f615e409549958622265426f45bb8ca616ea3c2c4df051a1e14283420984120b1c1054a658ae615e42834a63a41a27ec530c57113d9172e2b685cb05f50db61b68744835f06b40d78a5f805604b252ed2cd0eb125c652e905712e246aa52eca5d237e164c82c4a5d8b1e16348314a5b85921b2252bc36b05ad295602a826704a1294e2e6852c94a314d4283416985a2142c28480f302d205ac02c8122949b04640074a4b803a292620e8c428313015c2eb82fb06f20622522c28503e114ee33d853a942718a402a8605142528de18182eb05a903f628680fc946b0c54018820894670cdc16b4a298db2479a511c6470c6528860878bb905f21eac16a82db13bd287e31b84370ce528762e085eb05f5286e00a820f25810a8e14b822304090a4e15182928b23286c50e858f0b22464250ed1970b26461a50dd055209e16348264a15942a40dc818858d205d285699785930b22430a508c68500c60d1c9934a0f8062049a506c5d50a1128262a6850a940f0c2410149d58952275222fca0708be327c5474a078b8611542d54a0580c61a141294a0385d20c0c16a4a0186261c0a4ffc4a70aaa0c4c0828a0b025527c632589f093eb27d409d49fd85fe00c44fb82d483b30a3c0ec49fb8622194c38149f9893211d24fbc301065a049a4fac5a90b861ea24f9c165071a0b620ecc21d03b121062e6818a83b3098c420862d0c5207624f7c031061e080a4f2c34b00be0942420c263051e21021acc01b0f1e083c1ac804e93c3021427980a507d9277e099801301c9235e351869f06e2235a1eac62d07aa11a24eac56d09c927462128c42939717042b685e705f50e763bf8473073927064e0935c938f05fc04249c382fe059a4e0c3f50e7214223ecd35d07e215b43ec49bf890a0fc24ddd141051643a24dcc283050e448a4dbc591110926be36d8f6487bb083c57783dd03e123be31c916a90ff014c47745fd80a617f23aec01310fd1af600d86bc836b1d740da475b80261d6a41dc05510751fa63e387e886b7195c1ad46f58ca61bd234ec64f0d390d7e02a835e869f19f41a744b18c8e12c2202c68108090e6632883989357006c95c49a9838206fc07c8cbc8c4b0f2c0178c928bfb18942d085fc934f01e405d43758afa0dd24d2c435075d268e0bf8164813f027c2c18337031a05b2312c5fd0b3618924d0c3cb1741267e1e4924685270a4c172499d9686065244dc41b11352666108895c932f189c15284c913e10c16098850d05b610620f0c4c1273507660f081d903c509a6016830504d1264e91f8aee84d3016c1344991802e3a121bbc05d098600bc1bb42bd87960af226ac4c309a9263e84e872d2141262e9ab8a4b07fd2626251873a930f0b6c91e4967a46a48741ff896703e1260e12c929e8b730b6c2dc497d831e0a2c3fe497b8ada1c024bcc979213a1a1486349798cfe19f484b497785f224b21f5c58f09460faa3a4c7d70fc61d224bac6450fc925ce95a874892e316448da496f89561cea4b6d26d0edd25ae2c7845292d313e42224967841a30d24b2c77b25190f060c783c092c7005c95c4961831e05624aed2bf039d252e36c915a8e9308443a44943867e4b0a499c5f10eb124b60c7892d06f90dde20a837726fd22160c7888506f90e3e1c786fa925b1ec408849298b9a0fb248ac28525721f8c3f9891486ef086c261837712051dde00d8427042a06543bb875a924b1b6c490c6d91f7d246e1428915847a2d440f8491184ce079a486c6db21c9241619f88c091df0de417d859b08c920ee341883a89cf1a04273470d8e1a3ec2385c70b23ed23ae9198bf291d3459436b916291cf406c36b901891c7475c36b91d4919312ac45348c1a576485245ac211099922ce31385590e0122c6145809e915f005c2138bc09157)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2862376c69b1b72109462b46c596ae197e90f8b788c1f184430c8601042505f60be8009000a3054295423b8626049a0bec17d0476197c2c1852b0d8a314c30e8cc1166a20dc30784508d8b06f40df8165066e160c11d82590c1e2862360c27f12251af60de81bf02c9197e0de81bf02ce14aa307c46d108507be0f787ec8bb7184430c85a50425108e30886190b4908ee0e181bf04760374011842281bb08ec0e181bf01ba108e04280530a55091e0e181bd1202176a06ec247077e0ed406e8213003e187c30883bb0c46186417b86450b4a14bc2a884df087a08a433940dd803e183c12c861f0c46111406e8423084e312c620865f05c231ca32fc0112479108e1dd83bf0466319c6698d530c3e0eec0df83b50c32070429982f70846385a123c60f04760efc1da827d0c3e0eec0e181bf0c4618640e086350e2e091c042801f0466111429982f701ba197c6a98e1718ce334c211c2e10a2a250402384228cbf0eec1da82f7037e07042138c4b18e6310437682e11656197c2114247877e0ed413e86350c1e09641dd81bf075a070400286bd0d821f0c6d3824701f21b1466142478c6a367428682470fae4af40ca8c528f8709641df83b50c1e09f431a80050d7a2b843604771a46628cc11f46ed8a2a310410c8427148e1bb453746e79aea1b646c246c19aa635740df81c10dce03e465c85150d811b9e28686c18d82312a35ec60f002e0074625460f84b2183c6c642478c3e18640e982470a65183e6a28ae11a8a005462b452b8c2218642d58212847702641df83b504fa124c6a28c57002a08ea22bc611037a06fc30c82a98b4a059a11ec3b5077e122413e423b8132096423683b5077e09f42498db31b1a1dfc95c88370fe61b9a03fc07f276108ae2578402813308ec115845500da1a1403183cb04ce0964236807f001e08f401a802f0066026435e80630796003c01a8017055248fc57781bb1a210aa60dd8d0c81330efc1dd82290b060aa400b8457190a338c442818f066e2f043b9825725ee09fc04c8043008a4c4222bc017038606f40e08bc100024a14577927b191233940228047031e236a154c583189630f4622801d110a0cdc295423d84b2070c0de823d05be04d412182a91896007429542a9802e183c154423d88ae08f235ec1bb188d115e03183cb001e07a401b825908ae005c307c60f002e264a307c5b11a91115e12c8c4b003a261c082423d80c60f2c00785830d0a115c6258c3d18b6313c00e8031188a06ec623823d110a31bc19b84af17e2095a22bc1bb08ae344468e8c81072e08f43b48d31102e12bc3b84457802e018c1e5800f0b060aa4018823d08ae068419b85b1192a221467844578062005c12c827f0486115c295c8792479115e6a48c851ab2279c671423d853e08f2154c0170b6235b2123c2db01ed08f6342864b0d8d08ee03683cf0c4618641368496845701b401c824704ce096403f826d0456312c00e8c73247a0b6c17080f7188108ae23681bd037e059c1e5800f0456290c24c8039066e005c11d803500661304207850b047a10ac1548cf90db63422215cd390db63492154c017055232743e58dfe8553005c3e287cb136e38a211ecc8919ca34446ba89b71b1108ee24c823b002e12641e7861f077606fc1da8619038208f420f83d7102e48d41fe85350a1614a407c82f705aa04141888036847b37546b68d491bba3784188872d05aa0b6c2da422b948612640e181bd04360b7c115823b0ed635b211dc23b0ed6352211dc42b083e377436b8de0845731cc36b8c768403086410a8d3c83af184431186470c861362061c1c3037a030a063c6510c6502fe26482ae80db02fc063806d079e09e445f82a9045601fc12c846d0c3e18640eb8201047614cc28442138072187c30881bd076a188c1d6821284770f3c13c88bf0c3e0ed41d685a3069a0b5c16c81dd0c661be429742018c3a02fa0ebc3cf03ae0804159823b047a35d43d68c9c847b1dfc3b9881d2466183c1dd83b5077e0eb463d8b57262508ee1dd83b5077e0eb46cc8cc30a222f8a0ebc3cf117e070c0de821b03ae132405d80b704fe00ac10082b325721fcc11e823b1b31080630f81bf0c32070429480f883af0f3c45f821b0c3e070c0de8619077e0eb4157853f026a00e419b861d056614ac0eb823b08ae08041428d6d1352313c35e8ce488af37646378cd90d7a340211dc3bb076a0efc1d68d9118a633a435e8cc284034aec11d41d79aea36644608dfe818f01b41e780bf04f222fc03f82bd018e02fc13c822b00fe01b41e788bf08ae003c10081d70d33077416a41d7855218ca063c0bf00da0f3c13c88bf0552031c32a8035040e075c0bc40c7817e01b41e78279117e0aa403f80c70c72077407b846d0d321a6e4d98c67083e374234ccbc10567005c00d8c408553187c30881bd076a188c1d6845b0072084e1ae834c818f02fc13c822b11a9030e4f180c311f6025c47840c3838606f448340bf817e11b41da83bf04fa122434c869b11e902fe1e7825908da18443118619088e125c344827904da1a6434d806d018605e40638d411a920aa405f8c8509a61294109827f0c9e1b1a154c611038606f4311802d016a02dc15484d0818f05e40e181bd11aa18bc00582b3018e0aa405a40c78d52188c1e7861f087a002c31784470c22070c0de84d30d8e) (q (ReplayFast.packedGroup 6 0xb5c0e78243041a04d461e835b15de328464481d7040d084e30881c3037e0ed430c83ad069a23e404482130c02179416b8259130e35020dbc8ed1326248c4c9891311da1f2c0368611038606fc1d6869b1a2a13ec044805505fa183c0c987a904b200440db85830436130430b8759089a08ea4c9c913038606fc45f81bb1a42022402a826d0c1e040c0088003188e06dc4578b010c8e34a24a0c941128f01b44a38de5125638324a3c06d110a26dc2c78df4928332c436d8c9c927b164c941492b8b262212491c1bb01f636ac36d8d988d3718441da8619075a1e7c2d4869a91a70174469491d846616ea489cdc50dae3702483c53513f5240620f8c4291db1f2c11a88f911d923f66428c4b043608e46a448f98c22070c0df86190022084c300808491db070c0df808911cb096461348e1850e4b1245fc1c3037e22fa46ec6470aca376a3e5c6110c320cdc01c86010f95236633d9300918b4a645ab47d5831e30423e5c33705ae070c0df853f01091e7e01c8611037a06fc30c85a90faa1692377c6110c3213ec2c685a5048d1b0628692588d37064c1a6460f838606fc360406d807a01b46824007801a001c2eb40dd87921a0c980406d807a0eec0e181bf076a037429f806d00aa0bf404285d705ee026434d8cec80db037429f860f00d914fe1dd83b50f3d01b601e81c3037e01b42eb853f19d91b9e19b89da8d371654373444d8aa227ea1cbc6351aed03ee0de81bf0d35037622680fb01ba11b401e8ced038606fc1cb8057011232d42f2825919c648dc4d587d681bb11b401e8ced038606fc67a847319fa022405e826d01b903ee1cb80fb007a11346768cb500360f6c40e803d196a11344658cec8dcf1b6467c40fb807a113467681bf0382143428a80fb19691b0604280990bad17960e181bf00420bf403645b58e5a16d2226c03d089a32d42f282e10d82338a2f2c03d089a32d43608ce3003200f40df81c3004648f412c85d7011201542498ce90bca33f2360c023037e070c332863f03ce0bf40be469b8b4601840b343f388360fca29fc66502f9113601380f6872f007c07b423b910a4ae46888c471a1a1f5c577419f87760efc118414f8efe160c4a34127a5721d2206cc5230a0d00f601e81bd13fe1a6c63140b785a203da01ec03d0a7e1bbc05b81bb0c22070c0de81bf0c3207040938d1101b2011402388c511b2236c0cf814f1ada238420f8d69039719942d540d98dde00f409380d90dce14fc377819f0b2a0e5a06cc53f077e1bbc1dd823b0452072c01e81271a7a32f422680d92481113629f81cb0dde02dc0dd8d110c22070c0de81bf0c320704495814f127216a42d5819f0cca0e5e6b6841f1ad108ee05b81c3037e0bf201ec53f0dde02dc1dd81c3077e070400a803d002600ec01f88dd0f9618741144127824e08ec29f86ef016e06ec30881c30c460efc1d681c1033e34741cb84250d8234646948c810f7234c426c82b5095e0a2c49e804311f908ee093853f016e06ec0de81c1047634741cb84250d8234646948c81078e18dc4728313025614d44ba86451aee3484081844c91cb02dc0dd8d25038606fc69c858d0cca34820e5c1c3037e070447280431245049e0e5819f118a06f40e08033024d231629f80b7037618440e181bd037e18640e08045008e236446d814f0b5223820e5c53f016e06ec30881c3037a06fc30c81c10396011402388d911b6053c48088e083971bbc05b83bb038606fc1df81cb05fa08a20cec46d0339072e0e580b7037618440e181bd037e186446288e511da053c47c890193fe16a2462c53f016e070c0de81bf0382010c49582fd1a9225b436089d6839714fc10783bf0dde0eec0e28229016e06ec30881c3037a06fc30c88c50086239447692b9029e072c47c48c5816e06ec30881bd037e18640e0892312564ae40a78939039716ac342806303951b060de81c10d81072e05b87d70fc607cc0f882f904fe094c12c8ba90395049e47d81268a7f14fc11d88c491f70be424f48c5837a27fc3e4c7c91b9908ee019823a8f97070c0df82fd19711ee634186028d8300ac3dc80b7037a0704015805b0d820be4093453f837a0704189812b0a7e1f2c34dc6db18ed14fe0de89ff016e14fc41381c3037e1a6c3bf801505fa354234dc0b70a7e209c0e181bf0db61dfc00a82fd1ac114fe0de83130382247409542c189320b02156d2b103e90806107849e8187004c48a40b7816e00e40de81bf076a0eb411d800902ce0d3205fc0bf040235e205fc20f042a354a05bc1c3037a0efc1d686ef118a030c015805d0a7e02fc05b423da576066a061c0c3000608ea061c3bf075a1bbc15688c503820c4c082823b0fa200241e5861f038606fc311866507da175c036843d047a115422d81dd1922030c31986450d3523163088619118a1692360c02b038606f429f86c1016d23d64178837243a23c63c088eb96f24b3c96148cb80361dfa462c1bd13fd197e32f92c2918700740e842398c3e188c1fb823880db070c0df85d700da021211cc43d047122fe0be80888b2b06fc0e085230b291136252886724b61132422c483108922de3248b72915b00541079240908710c452c47d580c205923e5c55518c51f16325866e847706f40e0823a8ddb317c0998ccc8d371bb434d8dae8bb70884324820482fb05f42ed47c388da) (ReplayFast.packedGroup 6 0x4dfc2f489dd0a0e161c1db40f788fa03dc002846681ef10b423e846707e200245fa40eb86260b6206fc05d0a7900e61938148800f001c0df81c30cca00e40298023010606ec0be40db88da2a2a065c77f104e0ff2063c767021502fe9b683f48147191c96b409b8ca21bea04cc63f014501b631d8b9280871dcc4188af2807b129422740398086001c1e38611076a188c1d6809900721e7c19b834d25fe00f431987e5049a093c06584d7128234e46928d210dde320201ec007078e02641d683b500721e7c1a692ff0ca2191421583ad076a0d3430886190b52010c3e4876f0efe48d441b803d1bf237fc70680451bca290c24c89d118c501162518b0e807b01b4365853909321b6c5218e29243637d201cc099000e0f1c30883bb038606fc1da83ad0b2a011401c850b069a4bfc3ac803d0df20b5417e82f6807b00e400380bf078e4bfc2858551007a18cc3f2824d049e032c01b809a817f001c2ca83c707760ed4329831109be18cc17b8a63049a176a05bc64b267d02ae241867d0d3d026600381c3037e199430886190b56026400380db000600240e181bf0a120fa404240998c2218642d580390a56001c31f863701b6037c00180090c3e0eec38b863b0c4e00f40e181bd076a0efc1d680c705be00bc33686fb0e021d6417c80b705a20a94296881304b202641da86190e8e010c1dd81bf077e0eb40e080bf133235f46c28d8901564c4a05fc1bf0382385c6338cd3017e1a5a063c6110c3216ac01c83370a56001c31d80430efe20dc0638d211a723494081858d08a1036e1d683b5008a00e404d834c818f010c4a0409b800e0f1c0e181bf0cca008c02a85d700fe084a04cd3230dae357204ac27f15a901160038611038606fc30c81ca808702640228007037e070c33280110c2206f431180fb01b600e4021805505be175c04d824301d61d942698247018e165450a8015012903ae07d80db0072004416880f701d503ee0228007002206fc0e186650426124c02981bb0ab9036e00381bf0386199430886190b4e16540754099813203aa063c045000e06fc0e1866507760ed41df83ad018e00646a68d0d0b264c8a063cccd196e164c66f40958c22186400381bf038619942d38039066e01b40de8c5f18c6311c0c7858f13d223cc04a87788133010c00880550bae184430c8007037e070c33281350b2a169c01c82490132023c10983c7007a159c03f83e9018e00da021c011008a001c0df81c30cca084c24983bf076a09f40214099808a036c07d8098826b001c2ca845681f7004400381bf0386199410981c1008a124c028855d01d603e41f483c725fd03ae02280eb1896006462040eb808a0eec1da83bf075a00540098cba81b701140038011037e070c33282130926184430c809b00a2175c2ae80cb048600e435e85aa819718440e181bd0c462a4a04dc0450133321400a8c3c808b001c0df81c30cca0bf4008817d00874d3c2954007800e194411c4007800e010c03080fb026a244c04c846d0c3e18440de81bf0c4606ec3cf8167066e115424481890bae179415980031782106c20a823b0272107c6138c6b04ba312a021c007026a244c04c846d0c3e18443118189008632dc43b8d348087244c0038623026a015c30f80990c2206241598239043611b45e0841b0ede1ebc3b992f717c6175c001806d019622bc06d8cd318f6191c0c78415008a1264021809a81b7106c0368133008a063c06d4045883601b40e181bd0382043446d8535008a105c0ea93110c8e067a06dc50d000e086c09a80eb1942142432384550829032e09a846d000e187c48980990c22188c0c482b30472086c5f1850d0ede1ebc0368c41187a14440c780cb18c6036c528810c8473001c09a8913013211b430f86110c46015c0c485d70bca0acc11d823917c6310428a8c728477332462d823b1a9103860998bb90f56038214ec6350cfa0f2c3c6423b922604d4236806d026608e43978ddc8313007c0c44007873a08ec30f8619000e14cc48982b3026a11b4308887717c6143c66785ab0a1108ee0df8619026a08ec0e1891301324d3c29f8583073a187c29982b308da01b4211850705aa14d417c829d021e4a0c62f429d873a001c36b8cde800f0a7430c8623026a014c24b835b037a06fc0b283370386244c04c934f00060e74159800708da18443078c5f1b2a08e44578bc1258a37246f4841b04fe1132307c29d0476160c09a846d08a2244c1ce82b32501113605a88dc86b706ec14ec135073a244c159846d0ee620c41ad850d1be234d414e839f0b061424702435b873a244c159835b02690e76489839d003a005c30e8c4a873b04d4489801f038206fc3fd80f886b711b45f1429d88a237c211dc61f0c2206f4311835c819701b41be87c10195084e0e181bf0112021402a817c83af2304142876f066e49920aac3372589032e0c7815501961f520e7c337146106de953829c826b18440e181bd037e18643e58913036e052c09a88bf0b5600e4044805504da183c12180110006007c05a86110c32052c2d5806d039e075c0c789470ede142c28487af0a6a14340868be30dda11cc2c98e2283af32642c98cb0839f01b44428c99073a329209ac8ed122606dc0a5806d0426064c2c187a900c61f2c0e181bf01120bf43078011110a23f4001801104b248f400082db250a))) (q (ReplayFast.packedGroup 6 0x341c14587df10da1aca07ec0170f1e4a1492a804f026203f24e8c01313a1067620d819c90d71fb443587258e4a1ad2556c3cd0cb52aae305861315d12aa685486c38db642ca25ec3c70792139425e44c5898a1b0a25ecaa5097a109c20f90b8954b39d4855821521050e361c681349543083c1088e9e953b423c74a82192259139654e84e51d252a7610782111dad2a6e018830f14f12a56306861b0ab52a4e40c883118612a460cf83f0837b008c0de4a8b88fa04e233bc41d0ced0dbe1b78c2495030b6438086ff0c9601a253cc56705a929d61d6845e81ef12d407b49b18e021bf41c489328417082410589b106c129be31b845e852f0a5c1b0443b82fe10ea534c0390a0d28ce5198ea694b3152c523c51f02712906013863f06df0bc4109c21305a905b6042836f010d048e091816c9473163c43a4a338dae3a92511c0191c91287620e8747085d286625c84668bef17dc059854887fb107c00b83fd08a614d42c183d90a1a1412086c7b1021928562b7850693d34a84242805713cf18a423349e38b3e2822025c9bd0095277634b84668f3b00ac54344cb8f3a1c02258c4cb096107be14181ef2585276e16b82d5066e0be432f49d7831e4ce24eac017139526ae00b801d1356272e74289c18dae3a0a4dcc383071a05924d9cebf0dae3af24d5c94705e2137a4d4c13501a2020a4c5c4af1315251e00d8017128d250633d8940934b063c358499380a22f1a4c3c46d0c3925ee5018246928f395c00d8017128d254672b89478dae39524a2c6d71cad250631e848904f21a8a491c135048e244e11381e291fb0c3409a439386220e4a47cc8f923521b6c8ca48f98dae1b648cb48dda30a1b4e36b91828727236c5188393052e0d8416a43938ca623741c988db0eb224cc30583110da60c5c38b48f3895e229a476c6d922a123761c9824711b70bfc54048c185d2019245fc5ed117e16a409d805d0166170c23348bf8bda31d244ec30105d60b4a12dc05d04b521fe001887b8ca21544421c50b1077141c9bf89dd0bd2170448c8138906b19449bf87030bea0e2435b87589053154429744178bd213bc09c41298862191c31b8551082e104400188430252142a192c3c91445084e1c181e703ca0c94109455f8aee25ea101c295040505160a285790abe4dea410c41d262d19de00d86768fc30b5c3f082d887e700a431f8a4103c60b6c10689df0eb614341f9481b8a12141c2cb854302711fee18d8a3b0bd2122401188450c7603c43fc857514d604e23f0c32303421a9c41a80648bc319542f047d98836013a3e5caf1009d1f263e4841d18051f265a2905a8f3f4afc0e847798c522f7c1d1438782ce0e1c0b54775803e05fc34f84588ecf109c10c88c30ec7254433147478a6a30841ec46c18a0e160c3604743824205b239cd2030c7a439a397c41f041e206a38dc4730fb906360c681668df3084446146efa5924af415dc3ff05760f5a34bc0030d2d0eb62d183ad0a151bb606780848d23154c34846bf8b322f7a10bc523042d03ee07d850a8d7b15442aa90048d3f178c07c43ad8c52168c03083ac8d3715cc07c469782fe2782348c50b006603ea336c5e9000625141f784f109a619ae2838597033d190e28583ad875a1422311c163126a27fa30fc2d7124e019222ec4f901a5047e08f8b10866b014422e8335003e490a227c3930d72113c157461d8012000c04546198bd2135a30bc74306e220a2308c51f0a11183e23184650c5200141fa436786ce04d22fec3cd079617ac2d243338c5618bc339866f058e0ccc09a45e58056175e00f923a866b0cd42bf9306870f0e1c0d845cb8b9213d409c45a7a2964534366914e8b2b3c5c4dc90ee8b170a2c1428f2e8acf082c10489b105b20d861b08385026903f600181d107b20b6c07e455d88ea18ec117817d108914fe28d81388a7b086444e8b088a5b101c27884428a57128c14292b689d30ecc1d3825504a21a0c15a44e78c8618d433944e5a256086484644bd9cee1d8c73a44bb886604e2258c4bb02711256107801512d911e636c909888c341dc12e904682830cb40a0445f804e148c00342918bd21182020c655008227742f48138825317a42e0851b052204e40be8b8a807304a409785790071058e4ff855501d6058c28544578c8e00cc53c895b0aa612c42f483d513ba166409c44558bda17cc285411183ea1f84088444f8bf20e54226c6830eb110ae02880551c69108e21b83f0876f17bc1f884ef076d0f56283866b0a150efe3ba823e837b18dc1f8848b0379001e003850683e34acc0f843bd85b20b542c5836102690eee00b871a800f001c4e04293800e0a4a1dbc0070fb10ed60038a90875f001c2e543ad800e27521d1c00709c90e7600383d486f3001c22f435b800e28721abc00713950d4e0038a6886a3001c4d2431f800e17f217dc00709290b96003887e85bf001c41d42b3800e13a2148c007097909ee003837884ef001c23c426f800e139a126c00704f504f6003813c848f001c1374243800e09da11dc007052108e600387388437001c35f4213800e1a420e5c00706ad070e00383528383001c41041bf800e0d42032c00700c906f600383bc8377001c1d7419f800e0e8a0c4c00710f505f6003831e8273001c17d4135800e0b92085d0a10dae428a081c195002e2dba07dc0070c4e) (q (ReplayFast.packedGroup 6 0x3ec13481588ccf228414183d1a5724b143eb833710f2074215dc8470c520aec450805516762e0c3eb87e307a22cba15dc1c7113e211c3c4801d07a2213c15d8b3a87a3043441e88470f1200743138035160109a62c7880683db4a1444041d58012211c3c4801d006a2cec42792b90fae07b20e3c1c70d22213c0168b3b021a20f44238789003a189c2d88b010ec1071e59d81d50ec21e2420f8691109e00b43158051001e007c41f82691142211c00e8b3710a2012c0008ae10f1e071c3ad41d58d22213c016862b00a2003c00f883f167609a445088470f12007431381d510a200043c7804b02e22b8417c81c7021e199c3ad404b88da007491e89bb01c209641e8816f0096030404441d583aa1a463488b3a83db211c1078789003a18a457781d104b20b6c129827f05aa0be43bd81ec8f47007495c4691908e1e242c3c20f003a0f76000876f250a4874160cb3f03a1075659b884e83830cdc3f0410d83aa228459c881d108e1e2400e862b16760f7442781c1100e04343b0841f0b620f6423685110f5220fc24c847b10a200c43d9410d83aa2284134889f0c5600d408687b3107d07060ea88a104d2227c59c881d104e211c3c4801d05821d8401a810d0b0e070441f42c1883e16c41ec846d0a1a1ea4160850687bb2cec42381d51142018c3c4801d0c520dde000876f250a48741ee41fb8fae1f8c1ee415585064ae43f181f505f2055416c41d59676015c0fd889f108e1e2400e81d5109e0aee10787c283ab07ec44f862b05761d8401a800f021a007c41f410d806a2ce440e88470f12007408688070a220f6420d87a31662075417c88510a6a043a086c3ad0d2203ec40488510a6a043215dcb39103a209c4238789003a18a420f82ba83f72ce440e8827108e1e24314862706ee01743b0841f03f6112255bd2b5254e2ada59fcdb103e52cee76c86351dbd2ce64238789003a1dfa59bc03116630c3c3d14b2f87ba213a596c6db24052cae314805f0c0e0952105c02d04152ca600e8b258ee61dfc4188add903a30aa4f8c02309160fba3d1c62714f115ce2b98adc86cf0e141b346758ae213dc56e4065865a01920a4c32d0f460522112c06913e22a220cbc6290c5a065c11287130e0217c433a856f0ab5036e18e80db164719ec31a86a2964312244694b1d80c6037c46984c904be0a9427189a710252c6e34b811c9347014c4d147c3850625b2041c083010a09643e14b19963242e431a90ba963318f431c91c090bf12ac14392b6877b0d1c51b813482b749f405d802b0006217c0ad80848413189c5764171806a08240b883bc962f12a42ba8b15898e04e2589c21514892c0e0098e70821b063c099810d17712bfe24288d295f747c436b91f289233d4436b8f5282af12441f740d781ae055a57cc0151cb52bde0548ae492e74a9c4b949dfa47e01ea23bd28d05160be423b49bb97721eac4ef4839830a125a1e0c3c10edd1de641c87588d3f43ec36d910485e700a431f8a0b02820bcc984935c872b1a7c1ca8f148d3f26ec1418287220103fe34f80fe838303ec2a5862700c607043bc84b515eb165c09c4af38a8e1042578c65115db00d4575c4df15d30c442b34ae7802a083c3cf4919858a0b242e840418b822464020421384260b5a572c219002a07423e2c6290f892af63418abc89cb071427245b1802e16c234bc0530d2d298e1888a628f0f00bc3c349e180122782020c035008127ce1a489f28f0b236c3c243798bd20de2477c8ef21412aae5558416955f007c55740ab8c7602aa05bc3cb016d26fe01189be85471924151498d8686263255dc4cf1575105e2e184168b9715d42e5456b8b8a15aa1afc68306bd09de21982768be31c042f886fc921f124c13c80bd00521fe448786a4952b04d4123822701311f2e21282150f962d4a025c01b0266012a47fc3c711fd05d61e5817486af2a541ab45f38e061bf43458a950be615c409c4ae38d0a1cd256fd0550dae414a4afc2b10592103620682b4870319341c0407389ee125c039935c91a3097476a48cd8766062a34dc56d0d351bce2468086872b3cc41428f1e835f0e542bf86f3035d0abe1d982ae8e5f007439748c78506125245ec38500c906d60da895e91730f1c1e484f5087912f6005862f040e231c46888cd117a22e435784bc95bb170c2f3813895b72a9475682111d112b5e328855108212b5641b8781105a4a1412e8ada95a70c4c075855500d2181230fc4df0622194c2b3460585aa142c2838a810e06191414642578d060c8c16886050526095a12ac05f069624dc30f8254906b00cc1e4831301d6194441a86328407107c20040b5861e00c402c81a313fa060416c8349026a080c14a82cf016906060c0834502c92b4618381348d3f1a7c2834acf802e2b3620f87478efe224440e8746911f00bc328888e9597120c31d88450aea0fd2563c4ab17d61c821a7c63b090611d41a783b4897f12fc25a81390aee206a562c05d005e09ba1daca7b145613c41da4ac1883e128c62141cb8c7a1e0c0e58cea957f0d2c3f04abd854a016c129807901712aee0178c0c898b1a042624ab9903a4a9c40b921d156f07cc6d888c2956b1d4c9d9807a83ef0b1c1c581f7055d038600980e0956700d432a82069563168419c4aaf82fe4d3a436d21f25251ace32384310c6e1c443374131895e) (ReplayFast.packedGroup 6 0x17c44ce46918ab21a4441a4b398e260bda59bc653094e0c5428589ff0e052cc616d89ba86df00941b74b2f8a16141c30289ff8bd6327a3a0c50b0a0e1d044ff47d186221f4416c45db883e1fda18bc5db117a0c5a58ac50901fe2c262e385aa8f97004c09987ca837b153423184370379267637e8389089a2a224adc99d149d06560ca8b4310f920ee2a980331076256a580c5070ad2327a57ad0650dae419a579c4270a952ba6145898a95bb107438d4adb88e6151a568d0350dae40da346c5030d1903160628ad123b212948e14ad1895e12ac8d64ac58bd61c0a23cc47921412ae695981f2956f3bcc7f684a51fdd2a4625192c693cf1094954887c8cd319a453045678622194c01885670495235e53281428e83115464f44eb8e8213ac30844b5a6be23020d4c8a9252e2c2207bc42d096a03dc0d488d69037206c2ce85088eb7008c0b642af870a0abc1a646a380ae05b21b8c3890eb1067e013819e845f008c045419f81b2148c0cf83ee815718ec33e80ab045e0dc435143a380ae147c3ad8523074615040b684f909e6279c1f843a38a36147c28583a30672067c46bc62907e11d6e2d183ad0a162a4419c466b87de0fd4278866a897319f446b442989722c521b8c37101d110565db84290eb506a6001800508ce18b420a40398a9e00ac0d48038942b15d450a455d8046015c2ae4ab38b2e1842552c7a902fa064a52cc68108ce11a425b88b2948f18fc5464381870218644ad49d9805600e2450c5c30b92141229fc50b0a0e167c29f41ad817202ec015935b0359183e01784128a6313dc298454b8d9a22822a0c51b116512fe32884bf071d118e2b68a46881f15042a584810c1e103c31484628c1f150425a8a5911661422231c54b0a821204207862d08c610b44ec8b9088c7152c2a0848114b222cc307440f81ee22cc231440b80ae008c007840f08161cd431489be95171a2c24280230e6a11040cf835707dd2a0e0cf89be943b008c0ba4a19804205d2254c1390952206a4ecc00307e124be09c890b02ae18dc22141578046147c0ab424587660b2c122490b8a3e24ba478c25d25a5228643e88779b9e1982240c4811515202e19b88948fe30cfc0cd87f112c11c3e02e8a1881af063c06b89d889ff20dc40e845109fe48e2360cc3124b6486a2d4c83715b9151e2a886c125d9076e0ed85f28083195428380410a15131632992ed0aa2010428344c1a56a23c21e1c0610b460e721a8c6d90db645da137c4c515b5070e0e184c10d021cd41e1826f06a1131655288a1043243f218fceeb002638da137c26f0c9a1304340831f18da0dd432c805708ce11b4260864d0a8e104420d894717810f0e260805712160f0c0e184fb0c9a13142d445a18db641521a8c4fb11f10b7e36c907e83c31b647b241c389821c3c02b81c309821a0423381e105be130434084670b86202a16fc4c10c9a1a042d0831f06a22bca159c63905bd070e50e84c10d02119c2e1846d0566070c0f0864d158a0f2c541911f1e9647a455987f310ee457c2628abf0b5113162f584c490ef0a0c45492c3219e0cdc3198c25101e21dc7d44ab3838607844b18eca950707845418aa39da61b5c7684a8383861a04260846708da22ba50ec4c1147525fe551887c9227005c5a188049167167457a41c38386078626086811166119c004855103c122ce260864d0aa20784208800909ea242c2ce85cb1035070e26081c30e1f015c48541c39166130432686810b86244c2d0870f01ee070a387c70f232d244e26088b30b861a04405c5a90bd6202a459c4c10d02015c23341c383862bcc09c48a5803a005c73d48a1841e2a92330c2150cc1227e48981349103083c461426f800a000c137421f850621f210ec21d043e04d23b8c3db2776206416d877090f3002457448518916008c9bb484fa6ba2a0c1f84847868e04d2088c18f050604423a5cb2b0b5119ae314874b09a220fc3358508907f12a42ba8138839b09740e6428f851e0d0c09a4041806a0102225c2db248106de00a844b0cc60be443181b705a920f62ce85970a7e141a348c3130d212026572897f16a51dee96492bd0ef61002403c6e10cc51f464ca850313f62a2413480688f63018c3214789956e209a265c53509951dee29a8c210fed1d8610692408d3b0be44ae46918fa206cc4594667842200741e0cab715720aee4138a1c84d30c4413492ff00161a72134c29f0c520c442dd869d05aa0b641958009068e086a11bc2ef144d07561d680b6838f12bc4528894837f14d42c1885c82e34be469941598db2012a086c6290c4e0a9436340fb8dae012a063c77f106e114c5ec8b1e8097043441e81c7113e012c3b084a5108e1e2400e92c70b06071c44f804b0ec2043441e84a5108e1e2400e8b1f0a6a140428588068097071c44f88470f12007402580351676213c107866703aa012e31486270d22213c02588a100aa06fc14d828f14262b440b8404b818e2cec348884f038e227c4238789003a18ac3138171166e0be4428804b107e04741e0880880970aec4238789003a012c56c92c4818f2cec348884f038e227c4238789003a18ac13f876515660be41068b3710a203ec404811d107e04cc5dc80010f621e3c06340fb8d22213c59b885104fe1d9417c810d107a071c44f88470f120074496818f06fa2b8429a87c1046e)))) (q (q (ReplayFast.packedGroup 6 0x6400a8e5096ef0a0c2ac84af03fe34ca5bac057090a1cd42208a87014a1d6a5b9c0191f2123361f688cd01a51b5600e86d496db09340434b3f9ffa1e8477a45598fe61f8c1428559242922063eb87e3167e22025b5c20f1db12da616d8a1a96cf00545b2c20f16c74ae43f181f305f20b5416d88ac96c3080c98f85da96ab1fcc3f188ea92bf257c1294b4f8db2390a58bc01f02e907f610883dc82fb07f4456407d80fa05f248fc2110f8505f6313891f0046121439a817d088101f602b8627123e4a8439a807d162d089611286c883fb0b6c0fe4ad5802a133610784cc9153016c15288128e930b7c2048b428e7b128c280cb1f0a024b1a204c0490ca61d2456887410092192c3288b490c4e2bd41088b471152117c2048b5509462d3c39e8ad50032277c83f48a995be2d2456880490c962bd45b088a908112d863288b46969322645a44b5b8ca6194481c4b419706201a59cc583066e217a44cc64500911d462608b39104e2d02111c5070ea214220f8c41f0d990126024822304d201240f8822311322d6c2bdc31115d60b5416c8b4d0012000c197828d068e0a3c2dd821b0c524d741fa84f50af6110a44cc049168a088a41ad2c924e62262111c2df03e201241118b428f9308342dd47638a46141c96d87518a6a160c93046dd8b064b6a2d0c01515c1088e18888351239082617089ba83e307c42d0820883e3082402486dd07ee1d445b0831104d20b5416c899b169a0b6c1a38705065e0a3c09a85bb041a088c46187c90ec607c25b0c751003a2d740244b5f8b1a4b1a5aec31105aa0b644cd82db069a0e143b0c7610b7513fe23984fe8ea31d441044aed95d6002c46a46dd8092082457686dc83d711b40f54b5b95da0122553c58d129d0f0612c8aa684130f045a14179841205e248ec311132a0b6448e834c87830f0456f4a93952605da1e0c3c100920c4426f8995165e0b6448e834d04d22d5e5308b4c923b0ea41d5838512390f061e08049168b0c444ca826905b22d341a38713150b04d414789cf844616ea1e0c049098a273c54283c096832f6490d4b158946031a542caf50622137c30f8995165e0b6416d802d0a6a0d341c285bb041a230c3e9923510ce301c20049cf939e40b21e0caf5207e00741e683110c3e0f0416c802d0aca0cdc77f88e120bd273e0248a8515ea0c4426f861f132a2cbc16c8003005a14d42a6834d1cc626ac77d83a9083e129417b89cf0a1a2c5259bcbd9258d2c2690d8a9997b2114a542c555166d223e29a8b52900f08643eb8861100e2b92434c21924811e4e00c92b8809301243a4d03d0dae40ea36fc41d0d9b0ffc43488230a1a20c45bd850882631b34098404985be012236ec6db20c507c636d9072836f009c29192db094e141c07f854d1611036629a80d880932b443c98049168503ee2f5871e80932bd407d8049045a2d240f8872b09d6223c2048b45078e4bfc1088b47084a06dc3a486dd0dbe29c41f18a848e930054341805509c21d2451b8b0d1ee5223e44782110d9a2d047378e6d0e5a2a625a0c211168e144e212851283e32d240f88b41081201b444787bb16892d2683986d720e107c63548b49168207c45a34b39894a23d647a84528a27128c289479381f601245a184618aa24bb4283851b13fe1c7a1d2cbd910cd012616f8048849f016c921404981f62b4459c8b4315ea0f1c31b863308be1d0441a82f9074a11845a78b55168a0064107813315ce07cc4ae82db0fc6096416b87930686093c02480c100461742230cb41169e0064570825d08c21b5c83c4b559f961b5c7e44b4f9eea1b5c7b943a58c6e01b439583a500322d0495c87e303ea07cc142820f1cd52d364d882d8967304a45a148358c6e117c16a82d913362ce21d2cf6f1ee20e947b540fb81f60b7e36d82de8ab30cdc93140fb95be03ec5a144e180aa0d7c509860702690e6618985590732138441a40fb81f62b4400e8af5164a223a5a2ce6f15ab1b5c736488fa0f21b5c83b4359883e0d621e0d05d0ee240fa07dc3c1111e2d0c1e68d7716762b4400e868901f5223e3938b428f1303ac18989b087832b444478b45168600743448789155a03ee5a380fb04220f0207dc0fb20e51e2657a8b490f122b542044b49a0e6410c83786b520b52d165a18b3b8aa22cea447cad1111e18d45a28aad16852d1657a8b4515ea2d045a383a5081341f436b907a874b0a141d284a30fda20bc22982410b060cdc285840905b12d1e83186d720c12d16836904120d21ad482c488f879218d432d8b41111e2d0e83686d720d5223e2a88b2f0a0e0f5417c850d111e2b5c20d87f7102e206490e923303ea23ac1428f009683412436b90469677142c28383d5193e2b5c636860d0889137600f899e874b0a14251896683e3084414284a309ba07c43f1853524e60e923a0c5550e812b561428211003a0f423c4c211207e411420e84a30f120ffa454c4a3149521b643684dc9137107c59d888090e3097414188a9252e2bba435c25d01611cae1e3863b1aed01b61e3806c8dcf266417c86e68d3b1a743734727879a0e5a35ac285094621ac393872b0d6a21c4229486b89460a14295886b0481139e12c84e711362c8a3b8c25d08e6007456a8c290ee12cee3bd87d68dcf0b5416c82db0dcd0fee096820d07f529065208c249673237c3228b39133b) (q (ReplayFast.packedGroup 6 0x1dfc40e82168b8b010c25d40678252188c32880a3088e019c30c8b3f0b8a400436b90028b8b0f24328855110f6111c2a3846d08e62d2444c8b2f07aa0be410b881710324874919928d0b8a250c8134b498d2e12ea59fc5510252111c03392ed0b06254c59f92c7093212ac25d9141234e133c44c4b3f8aa2141c09484470ca21864976887b0012188c0518411165e0be44b28b31a34a1b5c8d344118b3e2c42033c1290c46028c22383c907ee1aa42b2841111422cc47f58b3f1cb62e443f5820f04ba019a598c44711420f242b286230ca2154409484f525da141c2e0887b001221fc051854708e640947f88283168a15a42998561166216aa5a2c507168a147440c84b1246612ec0cd8898914315441e492ff11560f5445044118ca2154409492ed0a0e17042c18411169214ca5cacf110dae3c4a421c3d5042d1f568a186d7228910461e485650c8e111c2858507108613d42c185c10a3a002400184b10976104444c84330faa05bc1f6445d84e611725b6c473175d0f8e2a892ed0a0e11842cc851b07c62e52450d2ed0aa2141c2e08b9889eb228424b84f509de1042392c4ab106e21cc3928720840f0b2c10341d983b2263409a40a3898a028a5acc46d04e61a925a4c04318d92d163268507042e2d0e28e84b08967141c51b851d0e2e12cc38f4b3b8ac22cc62af83ed060605840c18cbe95db21fc2a883c91636053c56b4adb8c9a142c283882b0b82146c258482b8a16141c20885c10b3e31b4415813891571a0c12a42178a0e22ac20840a38c46028c22382170ca211862308b3a842f194410b855110f64bb428380090b06167c963849915ae31b427e882b885a14ba35bc6d721ed17d62868b30889b09541cd93a9051a0c34226809a842f17d410b91050dae440a2fac55125da141c2c1850d258e1dfc24c881d10562b5a26bc5f50d6e135a560c0211829254e2a892ed0a0e160c28692c70efe126440e895315ad028e0518447154b04a421a494f8b06253a21ac3c90f6e18e4323836f1052186438884350f8925de01a804114f214d44bb40a38cae028a1c0c553070112fe0e184be82b701440ad4a8b80462db2540c6491689091616782448de32a941f843a380460e8a1dec40b151502ae24180aa860f0d0c1de4197860e065a0d7c6f1035d24661d98918875f18241d74a3585be2d0a25ac65315d90c7e25a82d68537251c18f428f85360a3a4f0ca810a150a462f3829092d3000c4f0407d804601f2393c6450e4d1a362e0868c8e83058c3a0440b8792102a43cc65310f120161e6800e8f631a143d84787802e20121abc50306ad17e62be8b5881ef11f407b45af8b8e16ba282c653146906be2fc81ae89d3005c56040718d0601c222bc593258d0c9679682578dae3cba051c0a3088e095c26290f11e3244bc22b8b490b260c9487e894f225619342304325864a0cdc311850488af0d2c02f839b1656249c19290fd08be0e5e17b836909d109569d48255071624da192c54708e61e0c89442578252095a13bc593129d095e05184c50c8e111c1e683970aca095c22b83250aa2142c28383d50822160c2e0841b04ee49dc97f90f288af0f342b28b2521150c9622b868316560c9222bc3cd0aca2c948794257872e028c262844708ae43a47ef91051e2a1a0c1928b2b169224ac19b82d705b2015412b43978146131432383cd0f0e4204841839715b6422a3c3c4c5088e191c2a886190a16141c2c1850d17960f544b4878708212f2e22383cd0976167c3cd8b1a96230d2c1cd93a901e62c440b24969a202253c78a47f785f24ea22e2cff3072e4082051c4c5014644bc36b912c829f014c50a8969138e14ba051c4c5088e115c0518f0321223f34267814f1691028e22384570c8e13140a78b490aa2141c1ea850d014610442e2878788362dbc3fb45c59fbe44142678f14829f171424c8551029e142a2e2c5510977191c283850b082215d42cf859909750ebe2e283af0a1114167f28f19125644ba27ec1390b3214142e68386899f0cfc49542a58c1206142cc838681731dfc40e84fd07b101c61e48787099e016c152802f017201c41294bb7948a373c5db4b6d89262db25e4c87f133d2f1e12c8ae0978b1f8c4bf48d9879223625e1cfeb0d2244ea5dfc019002a393a5dec9a301422aba1dfc337077d2eee4f98bb5849a2ec64c98134975b0f249354b919fee0f245c84bab96ce3a72584c4a30ab24b249398b08973f4b2495e8b9f0405220610788809753141c29a820296ff2d9c5bf44e78efe207491e84e724812e9e02d83768d3b097434e4ba5802a1d7a1e0cb671d550c7618e83c116452e8e4aa8493086e0fb20c6c58303190e66323839882e312ac14581711a0d25ae251896a9743107c00a877f112220745cfc5351842176a366c4a30d992e7600c8e2e973700640fe4b9984ee2b5a5cbc63b08bd2e562588ad68c33154497688290a0e186c30c8c6c967f2cfc7f54b93841e01ea5c8cfff0aca3ff20dfc52325b606fc2834b8f894a031a5c6cd3326061b2a5c5c015003a3aaa273c20d09cd2e26132813492cf12bc1458966970f15948be4b858c6e10e44df4b7d8aaa142a224c449147e106c2868580963b00745be414d829a4b3c0e34abd963a00ac2648abd11a52e0620f86ee96ff029c7664b7d92021264233846d0b612dee03c895e96f3) (ReplayFast.packedGroup 6 0x218c21a44458cfa1bba21ac6af0cc110ce36d9088885b10a4232440f884a2242203c55515a6142a1bad09104c31b5c847409f8e4212ac143809f112907be13790ab215a42bc5db909280832f2402041878c5a09520b6c913149d053e0108910825309641f940ed8a2a0822020c04103de070c328855101da4bb428385970b3a12fc2598c6d105101060208433025205b421a814e82870dd40a1414f80820fdc0a786bd030e194497684610a0e167c226418787ee01040a786bd04c2194441d8ff920263fbc14185070a1a065472f414f829e19340c388ab08c1061e0a7864d020209840b680410aa221fc50192ed08c2141c458850d1052157c17c818707a2251c0aa43d1a3220e0636b918e829f053c0b6426180822bc487c91150aa2141c28681031d1905b60b6812903df03dc207883d0a1506ee19f889482db07bc13081ef038619442a8887f10f64bb407685070012165c2ce84bf09662b5c636844509f206ec0b640ed8c8e154497685070b2e12fc56b8c6d01d909862d192ec8453168c030864283df01041c0864d107608a47858fd5214e4334578908704c2154497688a10a0e160c84b85c11cf20a0c00b87f1168a07bc204426195e2421c853864d218a154423085071156143473c8547212d08a6020843300820e04578826107a2007426b842d11561ac432a81ef8c9a154443d92ed0a0e12ec2cc84070962157c2bb82f9060619e4106822903de0ecc19b8cbe8cab1a5c8ae442d8c9a10b226bc3c90aca0104450879a87a30f242b290f92316228489e88711d550986326883b0caa007441588ab09ae0984141891f1d86083c1e84261a2ae1544283850d1d3a061c6d8826089af3f8c88a855110fe4bb4283850d1d1a098437482db1f160b5c51b84d69057193423046558c9a43e48c4846111562e2c32a479ba22e029c87646b18d7e15442838b4309750e0631183808cab247c89e438180820e0430cd0cd0dae432a1c0c04108660e04328855110f64bb428380090caa104430c4655808219547628af12232231c8ac465595e20e0402086551fc60a2c72f8a1b118e0b6c1cd8fee8cab0e0457886b100821954328855110f64bb428380090b3e18645888697118e1c7e36b8ec68d2f1b5c8ad465580820e0457886550ca2154443d92ed0b3e3a3438f84bb0c321e6c34b471f8a0e143425991150dd23e2a358c041223a194443f92ed05163b2450d82db05aa0b5c30c830309ad195687c828b1d56231c50d913d09eb0b6c1cd4381808210241c090c91e163f5485384f5210e154459782f91cf2005c4b244f5a14e19544d5897687030104578838108673d2436b8f4687030e04328842d803a1dfc40e855110850e068c690f915aa3aaa0c3d13d1d3a256c8ab40ed886622ca020c041088e04a204dcf6900323f72021c2d513360bdc1d4834c8083010c2238187011a0a6c1c0871f09ea1934020842d0aa2280c976809b160220ac2c184e1093223d427e40418c9a02340088035008229e446d8c150a6a0be418481d916a213f45a48593067e03b227ac043030e0234223814e898b063c2c986b0830f1314326883b0586010c00884470792154443d8b3b0a0e002428e84b115ae11844508565086613d41f680f3030e4ba2262c447029e13140218447154a154c43d803325da2cec2c184091722007400a8af9134a3aba5c8cb07134a2dca580cb010a152dc619f8f9e95db2bb45b84b73a15e005c7404b7196e6424a57ccaf9160d2d464a38e6500263db25a4c9471d66004c7cf471f928e396c0098f6689fb251c74c80131f2110b64a38e8900263e1a094c651025211843288551025220ec43d92ed0a0e00242cc859f0a3613f438f842d15ae12c43ac838f07521c5a046c6d501192cfe85980151d652cee43d80090aa2141c28e92ed0ca220ec0218011088e0f240bf859f09fa2cec58d808509f22b5a59dc5510a0e147432882fb09e92bb600e801b1ef12b6e74c80152125154e5b88552954b2a94719801d1c6d2a9600a80171e0d254e4a98b9d1c65254e00a80131dd1154e5fd90828827164c3f843e38c7e117a033c7e30fe6246a021c067088e010c0a7caa5029d0e062a980330a0e14bc2b085750702104a021c067088e193441d855110fe280c976858307c610d423088b1008620aa458c2f1184a135e0b0837287c704a41f1409b886a118421a887f0aa2141c1e4863306de084c2b0882b051a135c04d47ad8dae40022e2c7ad16a21f0a2a3c2830329085e25588b080cf111c2e2814f088e19442e2846100ce15444a98547042e3c1a2a3c5c50a8d254e2e2844700ce254c1f180a28b8b019c2e28b948efb1b5c78845c580ce04a44a980a39e6a1b5c7994067888e019c051814f8aa24bb432884610b3e12cc28386191056146c1c7871f0e2e0ea43be40a380ce111c05183e30a8e0f52051c0670aa2141c223865108c24bb42cf844d0c46028c1fb83e3029e151c5e1891f1ff5151e22383e30ca2118497685510a0e170443d800910fe151c2368aed167614ca0a7c44700ce0f8c0518953029d0f8e32884610aa2085e1f1845f15b5053e2a88507088e194423092ed0b3e113428687d5123e3ab48ce814f04123e6a0a7c5510a0e4bb42e0887f0a3a12c456b9319029d019e0338129042e0f5685886d72165085e2a884470ca24bb42c185c507aa))) (q (ReplayFast.packedGroup 6 0x425c2518e7301b242643b18f790026031a06cc0310e6500ee78186b51e2500c6172815301b20d5c58480311ce21d8c3358f7680631d8c20484a3044600c423085350a16160c229882f106e48d495683ff0efe336c4a98287013a34cc01d8e5888c3486c41192f7106229f466d8953050e2b1c0e34031849600c41878a0b05b2266c096833705ee14d49a1921b13de208c13f8a6c86af39e41ab84090e823f5430f831105b200b419b87bd1e150d5e1fb869681b30b940a980d908c21d8c3a087890b06142c02983568f13128c22988370e4239c459a8f768e43128c229882f243a14ac967921286af088c1fb853506ae1c8419b82d7124e05ac0c182f68e43088c286921b104648cc12082851ce23f345108f7688c30b9406c876308c10366172815307ee39e406c8697a10e024453786971ef9036617281530c3e137c4ca8653062200b45a682d91e160cbc19b82f701b2071a35ec0130cc902d605a86bc8e33075c7e646ef829a3c4a374c053013d1af618781a3153e27f450746b1895e0a1c5c646af895e0a142608b55104e07fc1ff803b01391a5e00981d68cd7004c58a46658322224c621456b80263e1225dc057069e1fea1dac4c7076910ce2918ac282a7054c013843309760af4188891d05b2266c5378337151227ec29a810b0cca071c5ca44bb82a60fdc223809114de0b92219c15314ea0b9622284b282a70b942b583c707ee12ec31b831109be23540cb815285cb15ac22383f7012218dc172815108f226fc20d866508663e1486b8fdd1d0a14e40098890886719ac14284328cd71b6c7bf90311cf6004c11e42e587ee111c048856b02a20b92332c90d21a50b9631b8485170a28744df92a1006e10dc33282e514a625a2332c4c7156105463228789020a03ac38981508ad70fdc20c45318ca615ea25dc461123a009c15e84b780c2009c1e5848502fe2c6c33283ed0e6a13e43148a2a88c3194c18884df169a266c216c32f05ed106602b866a8087010c16c4225844a1e0a1f3ca650a3a0bac20c40918122135a0d6c3cb0c46129c082805d00564a52048c1ad0c321114048422589120c6c136856b0d49024625d809106e9087e20286431166025e28e881a81270d7c183409188c21abc11680912152229473d864b084a1a0404980570ddd024e21287e312fe1264621409181221a0404b805d01be234c264846d1396109404990b3002e05b437782f9043e0b62049c6d70125087e3f18a4f10fa0be413f899b0449024e2128681012642c204bcf07154a151a049c0170dde192c5e24091887e023c49a821f0d2e018c4e58425042a274c04989e714ce09fc04884b710260f9c47b4093842a10940478499012e024c3d4842d0a6223da10fcad11396085410f936b243a0cfc3b7801721651a5e8498e73083a1a5a230c6af09661184340810b0d623a1435e8aff1e251af614189e709321cd2358c10b0dae3a0c10a8ad1067e4dac78880df11a611f42a0881a88c32af403187e1066e118486b90371e261ec42c186230d623f72230c7e1066e2af403183cf08c21b5c3d8858315a23c4431180b710061ac601b888500222012357c681045212ca25fc4af188506b60d684458db21b6c873442d884a28f20d6c1ad0c3107be43b8a4e835b06b41ba84450b4614243d8850d03de42e485e9095050a12fc21690a5032a39da25fc5a30f62425414280610c8619f485d8a0902c61424285856d1e120a94260813910e611fc9ab849901e907be2d1850b0a6a018432187b103de1abc25f90d91e1e053484d44bf972a1ac4857909f097e10ba358c14d1e0a424c4bc841d15d11abe030866a83df168c28585350a12143421681ef215639f420f8017278907be21685a30a1614d4284850d03de42bc5b98a7683df10b403085a30c8619f428585350a1214343d886af050a07bc0ca89ca83df39d421281ee8d5f424c739801714ed10b62d185090a1615b4030851f090a10b2222d0b72186434c03090cf0d5e42a420e8e7b114a085455f909916262edc3f1844521a11abe0308e7b0d5e2afc84c46af842a10941428bb713ce27e486841ad835a186234bc0170e8d06b60d684d68cd7121401183a30cd627a226bd0c10dae42fa0d6c1ad0967435c230c6d721a910d6342807d0fc906b61ba81ad143a06b423084350966436221ac43520663c3c26b86231fb1135e14584af0d2d12fe9648b54886b2b4431184bf00ae10d225fcef1097e396221ac3cb001e00443e784351c6511860d683cb00ba118486c90af083a135a230c4610975135e00780110e8d11861e581ad00ba003c0088435139506b626b8461045a193425d81ad139511d6001800908ea2b2c2968844835b000c0048425042a2b4421a80130d5e285429681ad08ea1ac2357c215084a211435786b196262edc3ef90e12466136a357c215084a13ac53886af21463e142428ae302ae067a357c98f042a10943f087b100d21c64539454b8dae3f6a0d6c009142a14b4221860d08fa13e40d6870f04fe152c4bc46978aa22ddc84d464da1ca1b5c8714647895e25f22a8c7e10f620cdc2c192ae8a8f10743a344d78c4600da25fc4af0516279a230c4610977437436b90da88c31184259ce81215e2dcc212874688c311844e544b1827a04d41328a0488c310d400b8b3f089b1b5c8584435842a10943bf8c4312da) (q (ReplayFast.packedGroup 6 0x1d320cdc4250a7905a638884390cdd051620e841f1d85041e420850880230b9402086a90022135a06bc08d03ad02e61cc86908137016c01786850986096c48185ff13ea183c14883e10c4900fe1e687b306964ea41cd81691346167c08f403b8c9a004604d8011088e00fc01d82e50062035c23d8107081202e4022817b105e14d490e8b2f05f20984946877c8173128c7899091216602e47ee410781ae088c02f93a90736179409740d78446111c06b8423020e10240bd85350fa2142a083c05f06960234208888881af111c187842305b24ea40d585df0811026e01d82e500221d8c1fb803f088e0adc111803108f60514282812f126a102404d80450b2605ec41788330a6a1ebc90e87c1165e0be408380d7098a1df206bcf0301ae3dda083cef1251a3f3204dc4a31e26026c848818f0516085c49883e525ee041c411921a802300ec1fb80110336024423d86190cae00fc17280310d0a1ec43f082550b060cdc15e89750a6209843be84af051615442a543e78dae1f1a15ecf131fba424481b84af05164aba0cdc9ab07a9004601f803b00220b9401883f70336024419e86370c321ec42ce84810de1066e172803b00620fdc0cd8618807f00ec00882e5079a00c415e83e7088e128c1fe84090826154c01f8423932242ca209c44707fa102425183cd00220af43b18423082600fe022817b105e14d491a921d165e0ffc17c81f3007e2702209c56b1d090ff6008805b100a0f3415e834b2752249c1fe808d046e2ef413288fc87fb095433f8b2b082611e21f3c03105ca0f3400882bd07ee02441fe86850f621f841a383430832023421b88b307ce12c21fece79002e004c1fe90a68bcb10440b445df8bbe14d40bd444da5020112037c05b079a490c1a5839b0346249c0b2836b047601ba01dc03b089a0b92295c5770df51136295844d0dae2b3474145318dae215a295d0b30e8e107c742451386224ea21cbc7b10fc201a43298a810622137c5ab89fa86af22147ee412f80be0d2c1cd8927072d00ee1ab812f00760b92097c3f70a0a024431b8357006219144ba9087025e3c2a282c03107ee2a04298447b880e0b92209c3f707f61b5c86d908f21be104c741447987ee3a14870909107f64374209c2150a250d5e1ab8b1505c90d5e1ab83f70122186431b897500610d5e37a8030857b016c5a5419b80221a1403182bd03360d5c20940b98516191c05c8d3288cb164c43a443788fe1c3a211cb031eed0d961b2822e8827018c008848515c6064c35184f30b2e23320d7c3cd035d0ff65378f7c87f7008c003851b037a142c2cf892f07a7122c21143a58b3e134201dc4a3088e2cdc01d435780c6148c47f92db0cda2b8a15fc0230f4d066e2d182bf136a1cfc26c418d93ea290a097c9670edd027e3bc86fe80771e9458f84a31e1500c6018809f00762dcc8578747083e3a02096c4c111ea209c1d24123904e20dc40e83fc807700ec08540b9a55a0f4c05c403b833604bc091809f00620634096803b0ea209820c6c3fb06ae0a1c111850d0946111c7e890b30826102430f84df062239d400482db05b226ec19b8f7b10be2714079818c87f73c1c4d581491c6504b6848812d17b21c821abc9ab1629066e091809f00620f345848b150aa600b4008923a8293107c366412f8246111c0cd41238292048c09780171cf104be0978f0b0bca39e2097c1d702a6421a091c14913aa04bc1fd8149013e048c1ab843708ca12bc45389011cc511965668e32886f39647e08ef1095e06ec451874c86af40dc78988f31fb9048e03085a30a12142c286853506ae071c19b812305b10d5e1ab8e3287f7027c0a4815303ae2b347384357883e4f1218acc1708c906be02e924283371d0404f41218b46015c1e6811d02fe059c090893a829300c41ea412f880e027a096c6ef212102e64178c30816b107c05c8890813f027c01890af1d02107c5b990d30efe207438390e2813f11e401880b5013e04b425190a91fa214e423d86cb24c21b0404688230b06163c236923320560cec5938888813f027c05a812d89d2289204fc0b50946111c01890a91cea027c3a4896b0e7620bc91a921d07fe00fc5228696813f00c473a80b5025a3c1c2b390830d5e04b478392b90efe1dbc02987f3106e4ab404f412d825a420c85480eb21660cdc2c6852a825b068c02c84a3025a498458f858313860232096c5350bbd02d601880b5025a2aa40978e7b114a40c420f84bf1e1a054c844890521ad04be0a4812f002e2c1c55286b11cc504be097866b0e621ac420f8e32825f04bc731414982a6285c00b841f0e621c62097c41f0e623f02096c0b5006204b48538e79002e107c25f88910ede3c2c29a879100560c540eb9086825b0d5c1e5805d0056003c008812d1cc6159c73892b9050a1fcc0cd8e84825b10dc1e5805d0056003c00883f7083e159c04888910a6a041418986450e0604bc0968701035e052218ac31507f6141221bc3cb00ba00ac007801120564ae43f984370d2f159c841443789b642ca05ac74f006202d421b466b960e396477885e5883e12fa21bc4b30d86285c39b8017083e1cc205ac031016a0d5e1ab8437144a118600b8900886f12bc35543579cea3c1c2b390830d5e075a05ac3cb07ee02d404885e502a1054e016861e806300c432640d9886e118a018c1530062) (ReplayFast.packedGroup 6 0x12c40dd8159090112c61e185a300c2142426f899506222d34504832f070e03cc17b44818082412c26f831105b621e416c80ab066e1ed482e4475808211968a983b78dae45420bcc0410f621f842c1833702f222140ddc419098505e63f087b100d2168c3428041209622dc53184de82b3029c0208159083246020acd2b90fe6229c0dd849914764732022c475008a05e400e83b7062205647a782691e4a137c30f82d905b6002c71e8337083e1ed47a685651ea22d047a54159808a11d40bc81591e860edc2748e3c876f011423a8af11e6d06ae00e8464808b11d40bc801d008a0c4426f82d905b60cdc21c86b0808b056423a8179079e0074240804503561d2418882d9066e137c16d93a9087223a20d5c4a50efe4b1c4138593035501168eb91d3062212bc1db915527521d243bf8c43106e107c022448188ea05640bc801d15e20c4424082690bc24522240d1ab237e0c448dd827720b2137c9d482d905b615ec8a4447588ea120436d8694890312c4240847502f2007436c877f0e7a209c27f86ad0db63d7c0258f630cf612d2258c47502b21b6c7a444818d5e11d40bc8159003a1b0c32983110c3e0b5416c899b006a0b6c71c8f2104d24ea41a38b4d0e920cbc39d828f026a2bdc4e780c488eb05e400e84750a0205e43558179003a056423a83cf09021b6c25844818db647942b584be88eb1abc240826908ea187a361c1590db21aee57891b2896309a48ae448182b205e400e848115e2451c8a78aa722a512060ac8179003a1aec57886c10ace0c4424084b08d83159c80246bb82f2056400e8af10d760c4416c93a9066e22644b888848d772bc43af86db06220b548e382db15ed05660ac86af8d5605e20acc1590d5e1ac613488e88d5f05640bc801d0d2e086c47441b9865e06e234ac5671df10566357869502f21ac436c81590db6159c814415982b2183a35cc5671f851ac636c86950db609a48bb46af82f21aac34a81c304d223b20acc01d0efe029c41386ad02b11a560bc86950d57007434bc3110bc11a5610d83508cdf052c54489070f4911d601a88ec8373284434281b8853f0a7c341893686c326043d2918c84b70a8c09a417982f223e210dc3110ca6018c5088685169a0b5416c832f03730a3c10d85ba82f305e40dc8015154506e600a81978db6096a0bcc66f02f206e4134829507ee065c474836115461c242128b4123e10d8618891e909be076e16c82db066e1ed20dcc66f02f2076c1b081b90c7611d47a78f430946187c001866488eb23a43858311076f0b6419b88e083731a1c0dc8f4f1c7a3c947a6819b116e3d2a1b0c66f09220f1c1b0863b0cfa23521b0c66f03b606e618884df05b20b6c19b81b922c21ed48f741b991c223a20cbc3110c6e237c0cb82a308ea000c16a82d913360d8409a85bb071227ec90681b9076e1b22337c1db06220d442f0c2d505b20b6c2bdc3370871076e0bc83f70622076c46f819705b2266c1a38a8489634ea43a4417982f22bc400a8ba51d6d076e32982690af505e60bc8af11e6e1b6c7a041a98bda06c20bcc179035209a40ed913b00024a1426f861f014e0b6c754800b22fe2b945c341db8622076c46f82a3032e0b5416c82db06c21d8223ac64f15d5076e134831105aa0b6416d833703b610e6962924104fe1f220edd14b10d23a6a0bcc1a9006a05e418887650bc21ae435d920d037230320e0c6d922ed06a657881a90382076c23a91bf22f646ec8d59149078e18dc2588287028e1d2446a84390d0d11d657881db038211d20edcaf103820adc0d486490cde46ac25885670622401c0ed93a9113204ec4b889cc8cdf07040d48af106224ea444c86db239e25bc8da41c183522bc414e81c10d2a46ec33791488d2b2bc40d486950383159c3428abf116e412c8c2917b1fee07044db41a995e2194c18881a90d2e15ec23a91bf237646ac8a482870e4a1e0440582d888eb159c36d9153239e46d4808877f0ede232495c8837255a418c3f986e883532bc4355869522f646ec8db9149050e187c75b8475035246e234ac6db22a646148e788870d291aae329857b0d2f461436d917a8d2b15748e64691851e0b62337c887237114062528500832300ec3bf8c27258a064441b812304b209fc2398e7d01b639fa15dc81d057519b61d6860e81fb107c07e466b9eb615947af464d90123c9a1fdc63707f5191e2528b5e8c4b469c8d1919f09122c8a308c4a5083e2db2219c4830865183e1e5864f267d103e29c840e80fb18b403e45e58c52117a2efced1083e46522dcc3cd0f6515ae764841f2321154676d841f233d152e2528b0e8a7b0f1c15f453180ae2772282c5a3075a24ec3088a83067113164b485e9122d10e6011805312aa124c5d184390ff205fc52944c3803a0054754401180223e02258c88d1e6d12064b7900c88f7006458a4479a4361004751841f2281108e00890bc8827010419e892e882311b45d743fd819a17421f2cb83084a201a1f0c4a30cc90e668ab88091d39092e12585b913dd073612e8bed03990bfe12e8694857b004486942958c9e01b2148c01121c9098636c91d0808b3b040228ece84b71b6477342079d361e1c8a5405980b200b408e801f02fe18bc4f98a79046e0bfc09a8295040e264a111c1a70b4907e609981f91771085e00e8800835747dc8cb8ed30946))))) (q (q (q (ReplayFast.packedGroup 6 0x188c1258101019626c2080c6530622011416c89b109be092c4ca832f020216ec1068047039a2a94225414780323bb2023c22b008e007400a8b3f01f31b5c7584047828e011402380f904562e3c11a81cf06220b6419b84df05b62e2c21c425b8a461dd2115c04509be0c44023864f01f208d44ca81cf038e05ec0d58535052a051c0af822b002a08ce38f8ec8845706e48f186d723c1071e16c8a89165e073437e40f9808a0c4416c899509be011c07c8349038e14d410dc50713c20cbc12d828c840b0a942858509070e03cc2ea41c7828e011402384df04d2073c07c81c7040a193c43c8a9b10ba160c2848a09070e03cc5768980840b09a432a41c7808a0c4407c804704d2073c26f864f028e0a540bd865502be14d40d5c507051a27820bdc99509be193c537863705ee4d0c389867082bf129426f899510ce2174411858325ee142c2848a0925b6118c17b83b902b209f413f834110a103e6022804704d2073c18882d909be0b6c4ca864f15122cbc1a686fd054e07342dd820d2482007456d4047808a188c022804709be265430f86530622092c5a6887900060b64065c5e3065e07340af850302c20a5a023c047028e011431184df132a194c188824b05b60b6429a83370196071c7e38e61002a20240dc901d20420a7480a8b4d204e07340d58ffe81970114125853506220b6426f82db0ca626543118047028e032c3a48b4d065e073408085bb041a03e47f98e611502202480e40f9845603e440f9285118504061c2828f069903e67fc817b2005032e18882d9132a09dc00e821b0d7219bc7f94047808a040402384df132a187c329831104960b6c43c85e300060b6419b80cb169a07340af850302c203e436a8438839b0cbc17b8a6f14c1032e022824b0a6a011c0a3831105b20cdc0e381cd0e92032c1028019002a394c0db8eae840b01140a38047049614d418882d9066e071c0e6874901960a1a0e6c31105b20cdc125853509be0b6c3298995046a2d341a6832f07560e142dd820d0466073414e90751dba00541024287814e26041b0889123be106c4aa4205925a0be416a82d913360b6c19b834d248222141c2820d0b06281c10280090739011e0808147008a137c4ca861f0ca60c4443c800305b20a1c12585e3008e0f3c065840902be2d340b08503065e0a5e07c82f681970074125853506220b6419b84df05b622143bf92410f4a160c40e820d0a1216ec286827f0bb621647624047808a092c29a82870202032c023424b86220b64285806913f5032e02284df0ca60c445a6832f27520b6c4ca814701960a5c8a08ea31012092c17b429789be194c1888b4d065e21e44ca92610b06057c96d82f681970b6c89e839914de0bda023c04500820a1c15b84df05b60c440808147126a1d24597818f0a6a178c14b830f22b23a8c25280151262032c0239240861f1e9400c801515b63a743b18e48852f153418882d909be2a041b88a62850f011418882d909be0b6c4ca8101028e086c1438a89069a09dc4fd83850a6a16ec10688c30fa61f5c91a822b17063a8a143c4df10f201042d1841902bd09de26f865306222d34197821b05b22654544834d13f60e142dd8669096a0bdc2f287d4849729bc8b440ab830e1caa002c0ab0c76120c00284b90ff1073e18882d9132a137c336860f069a2a2415389fb241a19a42dd4147828e011402081cf03b6092c00a84c3052a3ae2125c045028e1a5c0e741db86220b6419b84df05b6193c02081b9039a006400a820d1c9a081451b8296839f01040e78269076d073e13491528373076c16a417980a616b45134159a68617620a3c045008206e42808045039e06e4240847502f20f3c0ac844709560a1c0a384090c4615ea0dcc1cf02f20f3c0ac8447008a010408081b90812092c8a784df0c3e194c1888b4d0ee221e400182d9065e47240af8349049a01a40b0934f0c3a19d44fd424b820200741e784df10f2253c0af41cf82f205640228041039e144c12584ab0a01092e0228475088e010449a8409161e20b4942824b09be2a0416d8e5d15ca4022125c01d061e27f4348824a839f05e400e8159088e01140208513081209dc8e781cf125509de25580410efe09dc3cc85a904fe33ac8e6417982b2111c022804102f20f0c1cb848109621406311900c8963137c4ca865306222d3416c832f066e0bdc36e885e88eb01043119010872f144c1cb43c3808212c20bcc04500820f0c0bc9180878705642238045078606e4204810108ea14042bdc4df062221e416c8b3902bd14060bc8044837301040dc91cf229e133c00a8eba8373010425581b90956229c13b91528787144c223839789be194c1888b4d1502298459741b9802a06e40e789d68373010475f4159808a01040ac81b90d820f3c1cb83c30b46018454d815e872f0e5c240801d0082188c26f865306222d348088fc505b63974382833f0ece1ed4804829d2015120602086231fd906e60228041037246d436b86ba837304040ac801d079e01140dc85a300c2057e28585090ada0a94504815f070d06e65ae81e90f621f8403185830b460cdc4428b5b09be0c440dc8b4c82b3011402081590d821204258c6231fed120602281bb808210620acc045008205648bc817989be26543298311169a0cbc17b852314de2984283415982020114020817908ea) (q (ReplayFast.packedGroup 6 0x2eb2058c0b101e709dc47140b1849e03cc1728047004e0a1c38588e7008e009c551801502e2124402d8bad01621b5c8de84a30446115c51a40b1808e2a8c0b88491004e016c5d6801523f2382c70791bf0946088c51a80b1115a4b1c58f849518860d5416e85850b1214dc144828108422042111c04716560d2c1114171841e0a2c0b88a1b09ea28d2143c6db0db240a49028ee70db21b6c1078ad51eca016c5d691d1094614e41f58ab90fee28d213bc6db1451093e13b83c7004e011c12780f305ca1c2c248810505162da4551412d8db604b213bc3c7004e011c12780f305ca1b6c36c8105240a3d9477382db0516286a079c047078e0132023ca4104d20a5414382e5008e07a4249829f01e609dc12584910e16276c436836d093903ce3b68525092625540138051150e0a5c296860d09f202140bf80f305ae0abc0ad4277853e09dc172429f851e0a1a14bc99f08850a56134828705ca0a5413b8aa302fa1c2a14ac3c70ac90a3e31d83c70cb50a1e5208286851b1cb417f42618db60982143c26905ca0a1c551820f002a1a7457d42878db61b64901886b1dcd088e0138889134629ac11142778db21b6c902817d1dcd09a61a888e8849747ac36b91ec84831b64596422b8d921a1a10dc4991789081617c81db8c96085421284cb16a50766340860282d319140b4409b8082026a0e9c0230825073e02083fa839b18b44ce41c7808224ba0d5c1ab05a906b646d81d8832312141d1418f835a1d020bdc615075d058600f865882a742240a9800282bf0074273415980aa257a096c6d92401048e465881c808b01145ca40478c76011a080c955092605fc029808508ba0cea026c04d25fd011e247852714f501161728045008d032e1e686810c9618cc065881b0c3611f452c40cb8a360fa452c4045807604043408447008a010400180ca8203000c022810100820f343118037057d04060808619006a042a080c00306e9032e3018090812728241c34045808a011e02084d6808b0f5401d80470d02111c02080030122195c02280630c86160c1e6864b0d0218cc1d686230fc20cdc065801b012601347c2409381260f9a065c0cb0dae0d5c81b40cb9fb6221442b4045808e111c00180410122195c1e6803b0c961a04319804521461b5c4774047808e0114085861900760f3497f88ab0812032c29a8b2f06061382065cb3d10ba11cc2c990e0809b28dc2704047879a00ec32d8689008e42cc36b8824808f000c1e6803b0aca010402384470121011e022803b079a196c0018565008e01043118b2b01221024252804d21ba3f7420e818f07be1ff2026c54b0dae20bc86d92351041011e34490a30dae212a022c00306ea2d5402290b312c63a12022c6d72162258c7414035894a04b2001c003008a2e52001c003008a11140654003808a0104001800b8076108a001c003008a002c02382690069011e14f810a8017000c11a800b006b193c18884df132a073c0e3400b808a010426b80450cda186400184df062205ec0d58535052a08d4327815e8007073402280031e1a3c1c0208f09159e38ca001c567039a01140018035001642a402090a4806b3f5c0208fd28017000c0e68045001600d402084228017000c0e6804504d2002c84c80412129002e1348003039a011400580350082073c860902d216a26ac267403595e242da005c3110ace073402284df0c3e0b6443c8035069242dc152861f006a09a40e790b506220b6419b89ab1cee002c4cd8653258a2c9413f90bb02b2196c09a8b190e8a2d6445740038622159c0e68045007609a40238fd71fa23f3c30f82d9039e00240018b071cb20cdc7ea841f094a048c3ca8781048208fc13f82590b76083402680c10822021a023c04507aa011401d8269039a011c84c83cd039e425c4d58e73094a184436f909d0aca426a023c311039a01140b084a5008e040416c833713560642080c03b07ee0402023c045039a0584252831105b226ac19b8047032329240c8404793560c4416c8161094a00ec32992b914921fcc02390ce82c300ec13483f702c2074c0e7810083a705848668af50c3e0cfc0c789ab1cf21c8c15c85b104b205bc4c341618076074c34081d51cf6107c18882d91356137c43c861f178211b4234846702c225a20e9d0c31cf2107c4d58746839b011422241018622266c16c82690ace194c544834d0dfa27ec15385710ab617bc36440478546011a065c0450965011e19b83450692090409a827f0b79011602284df132a0c4416c80cb02020d2410d804501960c4416c81010692073426f88790c460a94134861f000626541e6854d0a8604e40238565054604d413e9343146e1c4c10284ed0b5e022a023c04509be21e43118101054a153429a8277008e032c18882d9039a076c5528269039e0cdc30f800305b6194c4ca822b0372092c1b682050b06140c0b080ff05ee056413f82410fe61fac939928508a22b240e94277808a011c020825b9e821b5c79f41db84d20c920e6c04506220b6408080cb04d20cdc26f82db0ca6188c023804100da05ec0d58535039a076c12587b504b6254a125ce4110123d52115ce3b10123d120edc04103b63cea0e6cf210c9a38d2080c047019609a402281cf06220b6426f82db0ca626540e3834d154a0a9c3b040cb808a0c4416c861f0006137c43c8653132a) (ReplayFast.packedGroup 6 0x240128021061a0b641a48b010a6a18e410982ed070a2a24083c107128e0512083c10701d2004c0a2cb1f09321b22083cf9f0dae3e72074ceb10dae3aca073ca2f020d01ae1e6804100120084012806b17fa039c31386290c7a03a414d81250b0616645018247055a0be4164846d263613dc277861b269e14bc0c181dd0dee09fc0a2939d03ea1f8c9398451235e02c48bc8eb515e646c2164c61d26ee060c0668134855b0b644cd85af1761051614d8a03048e0094004806b01ce189c07481250b32167c2c1863d00a200843cb82f9058e141c29a85430272033c043934f08da060c0ee827f055a07d43f1927308a215ac0a28380858f1a34295853285370094004806b01ce189c08880e882bb010417f830f13763aa475a8eb9128e3022074c05100422c0407481250bce280c2d5824707f21e2a092c3cd17fa142412283f90b9a25ec30e40e996020ea418683210a8603a2073c06b00a200240108041004a084c17682e901ce0494123813503c603344c982c7030a077429d86f3048a05741d280ba848b283428541dd830a01440438245092e1424277817982ba02ea092c0e702230d2448440e78042084c17482ed00d60104004802503d22c0429a80c5075608c40f18259061a0c8416c8337047e1fb43f9923501ce4ae44a386d31691039e200840301ce1b5c2b5855109462d4c77240e781ce3ac45868f9c81cf051421784a323fd03160288021048e0ff409a406b8012008401281e900d603141798b010752189c07385090bce16ac309830d064203a638b8b4c81cf0eac1d3863d004215840698245061a1a62062c06b0042010401281e901ce142428385e7018a014c60a81790b3200dc092854505aa0b6409c82e903ba16bc4d440c58e82039c28385090bce01042d5861509a6171c1fc86130a6a01ac31486270012009450182470e2e022406982c90d8e2d3417c80c501d20a6c0eb8f3c81d3010432f8b47067e044480840e7808200840f48351046a00840f480e705ae0d341d882a681cf00240128021160214d42b480410ac2134c035863d0c52189c11a82ed05d20774122834d026a0b2416c86c705f2031418780e70e820bfa073c10f1365031602080c5104e130414d877e80d701040048021004a07a410982ed05ea032413c8bff059e039c284850701d2179c352806b05f630542a2803681cf01040f480e706a330543a0803685eb008410982e9001200940f482f507562ffc0f1825903d20bcc580853500820c3419082d9066e08fc3f687f30f0248d4062825b061e2c341418ebf1d6a1c9475d40c58802100c062841d16a638dc1448eaa85eb008410982e905da010409a824703c60b3c12285090a0e179c0358c15269e00dc2d7812505b101ae2d58a2f00d509162b080e7269e20e49bb40e7960221042ea806b87f20222004c235004218fc10982e905da0b6c003851b0a1a242c01281e905ea01d40738135048e026410682cf058e0c2c49a834d0ba2091416c800908da122c17c81c703e628243f187df0b060de4035835b24e648cc3648a6908a22bd41a886d71286136c7b043519f4e405c4dd8ec88617010460a8851006e071c2a7853e81cf07a401282f500ea039c31f8021000e146c10983ab26b62ffc04c825906a20c2c16c8353066e14d42a7823f038e1fb42458bee86a307a41798259000e146c02083cd006e01fc1f8841b0886183464f850b0a6a0c3420082d91766208a179c041182a0d24179803680eb008431f821305d20bb4003851b1216014403a8135048e033404c85d110a20b1c0e3853f08aa17bc05d4075804218fc10982ed000e146c1d58bff013201d44208239038e0c7e186854d035501d69ad80510c7e0084003851b13e60d241a0807501020c7c0e380bb09e20fc21a0d35b0692167c9d04325a04a26ec77043218c960c343ab879681cf0094020830f01ce004c4d9430f9f461b5c7d042ffa0221b5c80740e78082008417a863f04260b6c003851b0a1a17143bf837d03ae20dc3d5825b01ce05bc11c8443038e0fc4504846d0b0603ec228864b23610bd648780210c7e084c17482ed000e08d454a82b991be0ae434342f386160b6216ec05124850afe8da86d723650ae60de830d0eae1812143c34905b109d67f78ab7018d00961788025029e309417882d507060dbc31c81e904ea0a1a157c6d7238d0a9e1d983630fcd0a9634082a3879a4bf214fc4c912fd0a5e2398769102e206491a883104062f6422841998d02066214ac3cd0f6d0a2625284ab23010946178814e83bf098c0f182c704a1053e0a7826700aa18a431c81df04a6253416a40fb8c16179c07d428785020d3213ac02507660ec417a82750fcd0a0617882d50c5600940bf8053087629349b98372849f09e429d80bc814b093c50c8a3b014a0c82127c94114760c84445831a84870bec045423980a2122c376419d8c7e128c03392c924e60ffc0ce8c308447090c44f419f82c20bcc22c4047833e011c22f86370a46141c28485e70082009c1118a150472110c30a84f90b5618044e342238bce148c01383ef13e2055c2b981610b55067e023817195661794242819f0e6902c68ed86d723b9011e52080b1008e05c402380b10d0a12145718441143a12dc2624171804e2684342848515c611040b88969098e171c3a54171890a0ed4571405b80b6))) (q (ReplayFast.packedGroup 6 0x6548f68639018a00240128fb1003600844cf80c881ef01d4004802f018a47e48df8ed3004a002407b8fb0818b0024012810f03860312087c6d700121ca455180250e1a006c0e28057021e002401280c58e1a006c062410f8d0202dc3258b81101e1f8c5aa829f092103de091875280eb00bc03a8009004a23e402b80210c7e4a8407b840b00fa12144df936d09aa24a203ac02f001223e40108009004a18fc95092f5137e4db42ba8615088601d47d88ed3018647da03ac009004a1c340048aa3002601d2064c5c51ea503160eb870a80eb18e41e588f90dae01d4014891523e900be01781ae80cf1b6436d81551ec900be01780c5001203cc0948067017b00944924067803600840e286d915fa1b6c95c87392406019c1279204805f0024012870d018a02f400480f3025200840648639003600242e28491005e006c1e480090ca218843b9876f2466487457d863d12360612064c0090036092c0648aa30172145410a8427272a4062064c24b154602e43bb88e6817b002406280f300120094386800902f246f400491950bbe002405e8639003647e435a91f5049e17748f840bd801247e435a91f523d607a4768810f038a20548f880c9017a05745ff410f883a11cc585816d021e205a0bcc1290036002436b91bf1da62dbc3a94129801223e2087c2f9246a21540ed40c5801209a4094810f018a02e41304129825200a431f8009004a05e421886b3109d05e608786db004a2484487810f02521b6c31f83c70db204b432886331dce40a410a8687002604cc3e1876f1eca1e443ec8aba82530314130810f80120314014863f004a1c343948aa3002617144cf849081c32ee43b78c270f561e4409440c5835e031400480f3004a1b6c49086db0052067436c92050c963b9c014863f078e002401280130b8a3d9416e90290a721cc4087841b05f24d742af884e818b00240798009004a1c34070800900520674385864b07ee18fc012817b04261e7416d82ed05d22a8c47389bb018a004c5dc850d05561d5c18686650ede1eac1fa85f309321e444d383f281c30024012870d001205e402980290c7e1244109879d05b60ba455188e700262ee4070876f0f5605bc3c8819907e507364a59154835f002413441858cb61c2a0bcc0290c7e05e20bdc49102f320d45aa417582ea3ebc36d8fbe82eb1b643df41638dae3b820aec2710a7503ee07d8a08824b0ba409a40f58dae3d02075c6d71f3d02663a081af0c4501d63408c1a801300940f480eb014a0024010863f04260ba417680070a36242c03a82f3026a091c04c82cf061501d6010863f04260ba41768075152a0f4c1a081d2814b014c0108b2b069626343fa93a914aa077c1c58134801303ac0b1802101d63054020802503d200dc00480bd05da03249a182790082029431e8021182a0f34088865b024a0ab416481350b3e07dc24680cd132613440bc4009801200840f480eb182a010401b802509fa280c0888247024a0b242d18599055a11b424b82f90c36033c297934f0a6a060c0ee806b026a09fc14c815d03ea1f8c96492bd02ea081a075c021004a03ac31f821305da0ba407380f504ce015452382fd059e04d42fd83470542295207ac0eb028a1d0401080eb0c7e084c16d80070a1a0024020802501ea3e4c74d89bb1fd903d60758025121e00240f480210c7e084c16d80070a1a051407a804102f628cc4dd801304e903d6010863f04260ba41768145000e01d415c80c481d7008401281e901ea015c075814f0fc2099c50285b705d20d1c11d829312320ad2075c0f5004a07a4075417b9f2e1b5c7ca417587b60f5c2868a51083e11e474e415da2763e4489f8e990f963faa07ac741140601040048021004a07a458085350a86153407a82d905ae0c341768247026a03140738037100a01540c280c905f60b3c04440f59406057401080251602150c38b81e901ea053c1a3834304ce01541688135018a039c2e8808b039a0d7c5bd40f5804a00840ae8a03001207a427e817b075608c406480f482bb1d040208009004200940f4863904260bb4073806b061a2c0416c85350a8615341a38175006e20140ae818589fa1f540c280410caa119459e84a508e607c47504185808210ac7908f23052e3ca20bac02500a2090c27e80f58faa010432a8465164a2b3c750400980420094004817500ae051407a85a3075a09141098487030a0ba430e819993e6091a0a2c0210c7e064400340f5804a07a411a800901d700840ba8041140603d40a2817b05ae03ac17680c5006d05ee1a682ed054d051602b83a7061a0c7c07382d505b206ac2a18a6104f607344b4846681eb015c0108175008218e4322821303320bb420380e700d600dc18682d9169a2a2438886050a9a09ec4b4808501ea033c45941079dde1b5c776406b804218e410982e912450026010806b0c72084c17682e912460084035863904260bb41e68009046a00943db830d05b20d245448385039a2c04388854d028a041c0aec27905f61a940bd89ac820f18e411a8041004a1a1c08388dd128e171412d4107804a2c0429a8106828b0094010806b0c72084c176830d05b20d240738009160215341e687b7039a1c4419b874105b601040288bfd0486051446e894702ba143428485ab07f2239430e4243804209e4121414580d60f343db82350d0e) (q (ReplayFast.packedGroup 6 0x532033c15500ce12420a6c175003a00041ac810f832e2a8a07bc14d01ee2e844a840f7803a0f3c58a877f1742207415d81630dae0b8407b815f021d058e344804b155a3b8a0a6c01d029a2dfc1208afd124905363b88131974204260b18ede80fb01f400740d9803e01440bf89f3036901f602e8009159e272a017c02f1395003e06288dd001e01f406280a301b223e433e8009008a08a4098829d021104c600480450506276c16d8a1b0cfa08a456f862302462cc45bb87ad1d6504265aa81090f263e6a084c009123e084400c87ff16e24daa06cc8f90012011408480d902e6130443987a10fda48745988645095e053429a847681b3195c1418009008a1aa4340822915be0364098825904ba072411e862482631a04114823500121b1417c80430247015c0bd410996aa07fc1418009008a048c09891992336188c12e84af029a3fec08486c48263084409888f10dae4682091c68104520364108919f0dae467206cc8f126d6468c19f9050818b01f400780c501b200240228b55030612ec023812283070024022828313b60b6c50d804704ba23140bec0191cae006436b86db1f5d048e3c98fb90db63eaa06cc0d90d0206ea06cc9db008e08d4004822900860be419186c505ee09641b5929a818b031405fc0bf01b1031606281bb0012011c4a98045046a1a040ec82291eb6010c10888fa818b1b5c0028f5d00120114023814704ba06ec004804503b21b9c7ac407d801e01f4062800907820112062c0a311ba00d447c407d801e01f412d8047001201145aa80c50f263e8a062c6d70f263e8203ec00f00fa002402280c501b22d543c98047124a3ec206cc1e11ea5031600480450db602fc5aa8793008e1c3205fc6d701171b6c7a8407d80fa002402281d7014e4ae45aa808b051e3d8c36b8f6081173d7c36b8f5c80fb011c0048045003201f436b8eef006a3e9a03ecfa5006a3bb2007c00f11f2011c007800901162bfc2428a870f3a01f405f862916ea0ef421b8735088225a41c781830b5e0c6438a8cbe817f121403e8023078e4a8431980bf018a17344b483388117011c007805d02fa03640118051008e048c31d8493017e1fe42e68bc70115048e02380d7024505f6325806d008e048c0ca80d682472de45bf40e99cf6004c7bf40d7814e090202ec00905c9003e007819900ba002411a80d702f6048c02e817b166205f4074415b946e0f342eb805d0b46044411b817f0a162224504813502ce150c06680ad015e09ec0ad417b8d02087a06bc00f033205ec0ce8b310012035a0cecb210339066602e8185819606ea043c01516c5003e0078087001208d409188dd16620a1424a8eab0d6a3aca091c0312149021e011800f010e011c06c81d700a2124c3fc8009008e002c0f4812315c2096411780e714fe295a091c05109261fe44aa8575039e044422184e5019e1bcc5458259077e249a06cc0090016005400c8bbf1cae393435a8e52810f011c11a868711be00e400481990015003e00780230d520f340438565003e00e40914087801e008c0d74039894e15545be803913b2068c64f402f8012061436b8f851fba036486e400f805e01441e6800f0056192c036856501f61aa40918a3705860c8412681b50b56142c2a182fb0272033c043412380120234074812311b906d651b823702fe2ed2091c1230dae3e7c80180d9233d00be01781af82f60676074820f002a1a740b9d1a10dae468a017c79d02e6011c0ca8009033218dc003850d005e0be40ce80a71f72480c1708324833b065436b80a704023b7a0ccc19503321b5c05391fd1dc20f948e64199833247ec8e58fb72046036476f419984ba06e417c899916d625720cac015003225420b9c05109d61e740b9418580123e0c7ed8e8301b2436a0b9c04711ae192c00481851d0a3e148738fdd219a430400980d902662ee486e87ab018e18dc1e981cf0936001c0e980490a1a00bc3aa89bb1442038c17c86e50a6e05cc0da81f8830b011c00486d71f063f6c74190cb217e03640998bb90026436c3d58637039e001c024850d0e4624f4071825908da05bc117417b80120f52017c64b05aa266c216802e82f3004c0704131a33e469c09891a282db19ac7b1414f894a209c41b8a9910cd04a6950851b0a0a2acc24284290672150406786a2824b0f340158bfc82474694064919c81b3004c4de875c819308543bf849f104e218c102402f91be1f1438085f101b100961a5898d005d00260048025014900be493802f04762792061c98d140a06841318846814b00841338055131a02943148b2b0c0e094c0a789190249029602a898d04ce00843fa8a8d014a17441678135068e4d7c52a40bd86964ea4493838c80eb0d2c02f816a805f098c124890902690026004826900ea00bc0618021133e00944a38066805f00bc03a80c9024602f2061c02f00ea030c09441238186002401288f90db6251c09140c980ea009436d8921005e01d436d80c300ae00240128b490d020f2c47c86d90a22192c3db8ee723a20eec9008b810435030e01080250c7e4bd436d892101921b640618ee682bb1dbc90e8773246623ac0f041238efe075c40e810f9dca473c8d38753240903de7738eb30cee3b6a064c6d92409031622d8a6b017f02fc1f84075805e01d407b80c50012070c8fb8285004a3ec48fc85151da6) (ReplayFast.packedGroup 6 0x3aa045c041011502c605f8e43032602c452080230c7e084c16d80070a1a3bb44dd86231ded02c60c98003008a3c6c1088047028e0f72007c1931e8e15740c98f470372000c78d89af1ea20104022800f1e5a02c40dd41b9935e3d4431181930c7e3d744d78f511dee065c7ac81b908be0a947768f611c8607041068414838300240b68f1a8373064c31f81af883626fa0cbc009033a3c6a0c9c1931e7e010405f4193817e3ccc0c980031e36065c721419380123c6c0c984de833b08840b6419780122e8402241939462000c17688db05a20c5c0c1ca6302fb0e4c1c4821d0b7505ee37193ba82e73c7436b8f1a82db236c18884df0b760b641c9831714c505a61e6856482c7190c45980d90e2a0c0c4f0412b8a8a0c0409540f181e2043204dcabf0135057e502813d0d4d05761e6878c81af1bd4001409382aa0f3c049815d02ae006402080d682bb024c0aa804102be05748f688b523ed057e0a6809282bb055409681fd01250556218815d02aa053600c814c82bb00240498abb008905560ae83cf008205540af807d0381057e004815f012601c4022415f82be07f4900415f80820f3c36c81558012435c8f6815523f208444ef415d808e010431b843102d2008c42741579dde011c79a41559f62011c8cb414d803a00540a4ceb3008e395a098c6db21ed04862518a96812f206c04b852101f604e2086c4691106119a07ec47f012e09ec07dc8b3141103ce2df846881a73c6c88d8aa72271032e3b1847b1f1902c63258009016202dc065840509c20c0c16a82250c820cbc19587010cf215bc21e40cb816e018c4558047132e0d7c20284850326034c3ad40c986be032a058c2770d06192c05880c9016e018c079840509c20c0c16a832f0e0217c406c806681e702dc03183cb0d0622ac325840509c2013418182d5065e1c042f8853501b2085c4e485fe81b3150c25440c9857e02c406440cb9152097c1358846819303cc1e886830546138418182d505b6226c11940b1808e1ee405880630196092c5cd817481631ee402380b117360362024c049019201f423280fb175609a420280570d0200240ea864302f6206c021859d11662bb441f82f90aee1f54333810d22d603f41ee410d8dae45b47cb82e10f3e03f6106867881f72eac02b80cb04d1021e03e86548093021c06480fb01fa09843258447001222ac02484fb11f200743bf8a3909fe02fc424824081fb032404380eb00ce1a0c07582a309c20c0c16a82db115a26ca075c0fb00aa1a0c00480eb2572049c1ee81fb01fa083408786831156111c1e682a3009a138458087130a6a224420d867881d70d7c02a86831156111c00e801901d604ec10b8591009a0c1c3c19197232a185c8c9872d119d03ae1e6804d01d61fa207ec6830d52092c15180c70c821264252810d029903ee07e868311be03ec1ee8211025903f634188df008e015407e830f0032049c15791c481fb0f1c97f84e10606192c16a832f0e0214d42f8868311be22ac16d8a1300aa011c07d8127247a224412582590836039c2a18157045e122c09c40fb808e0652043c0fb010e032403e80fd04d21f5400e8b2522e21b5c8b740fd8c6a2ab413440fb80fa032402380fb07ba083c51940fb802a288a043c07d010e032207bc01907b9021e043826908ca03dc07d8ba1227d03ee33387d481ef3a7c3338e98810f011c550808681d345b436b916a810f0f740438a228193032427d805c819301f40648009008a042c55e86188193002402280f7019203a484c88ab06be22a43dc825f20620c1c13690a9011a434486b8473127903a61e68009088e03f445587b9009a0234580877f0a6a209c00484d704060f52064c0f70012011407d9099216e433c1af825f060e03a406440fb8012011432583cd01fa22ac454804d25fe09ac13684e101ce0c0c07d86410356008c11c8543038d03f6004810a81ef00244e5407d80fa03f4007801d01ed04267d691f517263b3a07ec07d001e03f40208047021203de5b280f681af19745b180d6821300540be40fd808223e207bc041021d024e004829080fb003c004804105c9019e1308728801f003c0338b671365019e007800909ad0186107841f15de12b43e9850d246a2ea201ac0570b4605fc0908092801f01f401a800f00ce018206bcb4f1c79019e033801d021e2c5c06b800081b71b6c772406780ae1e8c440817b003a156405381311db90186007803500fa018400e806702ea043c1078359156a1f6c0f98a4505f20b5416d872f06f611b428888d323e901863d187e3003a002411a806100860be40f9820f014e04c40844061879e29f403085a30a16091429a83f9062900d6007807d006a03cc5d0823281b33e9c36b8fa4806b003c03e803501ed035e10780fc806b007406b80350db6057439e86db0db2481427d80d905be0e7c95c873b08da1fcc24c831d021e0324096403581ae007406d8067003a00d4333814d0d6a0524722414d879a1a240b686d71ec2012c55640db81ae03540988a37003a4ae43bf8ae103ae1f5c4308837103a0964385867b029a092c31a815f01b61a8416d829906ce0b5a0a6c01d083a08445168a4b0df2198c1ec846f08e2128437085630a2d04c633383cd003a0f3c0eb87471742058c36b8ee50aca154206bc01d01ae0074053813116fd03de007807d01ee)))) (q (q (ReplayFast.packedGroup 6 0x11402f805902e614340bf8053003e112492c88190b0620c41c3803d10de013c884405f80be01f4223806104d1034e00f83c4819f05fc029801f010a0b3419d40cb80a605fc02380bd02ce11642e080c393d610ea05ec2d508760c9c22c8579022a4c1a055c17f003e22244d185ed0b4a184c2e0816102260f12030c17f069601d44d185ed0b4a17042e1845906760bbc13280bc80bf011c03e803f0faa007c60a805f02c21164283811b0bc5017e0c9803f00fa02ac02f801f182a010402c818f006d017e28e86bf007e010403e819302fe014c00f805f0a16167c09c80cf269e021412c848d213a3a84030914c80bf007c029850d02fe27cc01f804100fa064c29a81b5213a3a845b0914c807f014c0bf89f3079a047402f803e80b3064c02c8002806b056c01a40ab9652042a045c6d70095020636c90ee80df082c001406d8db2012a02fc23707360d2c1758b891779015e09a826502bd013e2c1910d0636444c2c68182809706a4000c00100bd00ce56e8172800306a474a803321ea015c0c1804f2076012c8478029078e2b04029806d02e61f347f3808b1f1a004c5dc813301c200043bf87ab066e1e3c41b83f300de05ac0b285830142173c228406f82de020458280e280db06a4027903b039e012c84781a9009e40ec5608041011e00dc01980570306444425280531d2a43d40369131225a109460287dd103e208c429923310621a3c229823f0b060cdc3a1850a809f00cc02780ab0305013e0d484470096423c014863f006643d489c833f0b26013c7c6806f106620dc3e08781047e096459982db000e1434061817312c21d047f340c38096423c0928fe713763a52037c04b211e00cc87a9139009e3e3419f80412222152c0b981251d2a05e47f3406d8096423c31f83c700de196c89a404f80960f8c847404b9d2a01bc89a864b0186012c888806d220644e436d8ba12249012e061806f226a192c0369103003a1a240e283c9008223642b29125009602e43b78fe70f223a5454e84270dd62bdc081804f060a3e32061d131006643d412e85a11d2901be0d4804d80824444037908f0066013488180570196060a026c06f211e3a5400a8041009a4442055c057035101be019818b224a0104888806f00ae18fc014818309463a543b186bd1f1901be0c5912500bf3a5402091112206005c026c41f00821d1c8884033a2720664019903b22720d2c02f8b2b014a030c0c1804d220606a416b845f04aa02ac45589271f1a04bc17b84eb226a01bc1d9836906d6128c7f388d71d2a27940b28133089e17dc4ab89590e3a2522026d139032200cc81d81871656030c0c183cd1aee22ac898913508e6128c3b58e948067013488880a5211e00cc881801d0186060c89c85930186060c43a81731d2a16c42748473226a2124898404d808206a2019c0c3014a423c1e3813d224a3a5400a80d5222200cc7c684dd01a6013206ac0a5211e3a5400a813d224a008c1e380c3030604ac4c48173226a0b743dc8fe7081e44b2019c0d5006614f206ac0d5014a423c74a8015027a449406181830b1e008c0a58fe702664b1c1cf849908da19445f48a9d045a04ec0a18938827b3a5406181832272164c011804122220f1c0a580a5211e00540db8f8d000221d4226878f02e644d416e87b91fce1b44896412b8186060c3239138814b008412880a4818706a40209111030a440c342812b211e0a54896841d044a44c44c68a030fc2030c09e827f052605cc4c59134825744e40958199a22201040c8412b8352067c7c6801900c61a1411486430fc204ac81d8583066e3f9c44281730332440c5d08e94833f067c0d4c18b2249067e34280410b7204ac01b8437012d04ae20387e106860d1c34280630c8608a4202835f157a22cc09a893514ca04aa0c8c6db22490136026913483171b6c89c4057a1ea05c4559819d227244c402b84850a0a40ec19f8191184e096412e822f211e062c1b58b32832312140b88f8d0032423c0c88a8e830b018c0c2419d886618ec01181290ab9065e28882e283270084029817f05e20a040f2843b03ce0cc4123834913720b4a0c1d11d0dae446a0bec16b03520592006c00d138505b60b691070956443a0b6c4af094a44620abc2b107920f2c15b8173078e43e41ca82891175051e01d9084826304c487740f5860604d2058c2ed033a298c0be82d881472c5c0bf8459087615e429486090c2a166c1ae8113070d022e291819e801f003c04580b102e601f412b808b01461c9c36b8f5e8147010407a808b014618dc0b68975028e02c40b983cf0012011436b815708f63d220b6c08b016205cc03e8256828f010404580b102e601f40a380491e55051e04580a30f721b5c7b140a38116028c058c19d0005028e0b986d700120114020807d1e823cbc79a801d164a3d240318685163a3912045c0a302e60024022865d01620be405181730012011404583cf03e61f6c942800f00f61b5c0ab40b1814605cc00480450116011c16a82db0cba254c92040a38116000c3c280290c7e084c176865302da298c1888b4d0eae0872045c08b02e6000c05182d505b2266c0c140a381160c440b9408b8146003c004804500821b5c12d86671eb5003e0588f59032e064c011804500063c6c0238eed003202c47ac8637001e3d940458f3f07c23d8403e8f2d0db6) (q (ReplayFast.packedGroup 6 0x412043c0b9010b01947f4808f006e287488280ed00950196020807480c301d401ec0651f1e129401e912f13a23a5a01ec023067a18dc48583d30272012c0328f8f088e15344f18b2f061a01841819091007a084a032c1bf00c9018600c84a50efe209c41b886708a62f640304083833a060c02091130c762ab404184a3226d020e0369127033a031c0c1408180ca18dc040845f1f1d0206011833d0c6e0f4c0e38e970082444c0408183002628243dc8583152244da040c63712e901d603691268067060c8898033226e020400e80a5028d00ce0c180752122099c0e582b3115244cc019912e8103012c25186d9018e449a03ac183003a012c36c9127164a44cc36c877f224e0aec897863502b901ce34280b3117e290a032c04b00c31b6436b912680bf444c36b911080b3012c10489bb210a0b6c014821280a71b5c889404f82a601048424003805a000a01fc009008e0bda01ec029067a237c322863f05da001c09a82230a3e089c0f188c104c6287c09c80fb141217ac2cf8379045500d60e88aa10422083c468400d80b2003401e803f006a021c0c14035806a00f60bf803d069601d403089a30bda24fc0d08b1704ca09ac05685490722227409a403d801a01640c9817f00a600f4027805f05b60bac1778065030601f44f99097227a45548ad81351d3a143c067820f03d5019602f82eb007a122419d81110499017e01e805f0cfa12242988b1680bf016400680cb0305013e023834f030500f602782370079013e0068059009e060c03e81cc809f013c03e8268809f01640c98053009e268c19b805f008a028c02582db00e6019412e86b680e7020411f87eb250a1fbc36b910480bf014c0bf81670b36017c4d1834900a605fc0b38181003e0bac09a80cf1326033455588bd0175017e0618458809f2c5c0bf8053003e013c22c843b0af2028c29480a1090e0212027cb1705d60bbc0398161009e2abc19d80a1090e14a4305811f00be0a1c09a405f962e013c55780a100e6058419d84870a52182c08f857702fe007c34d83ab14ba1bfa027c07302c2143402c804b05de0b6c0068193003e096413e805f019e0b2c2cd85ed08da14a42e585770cf2154c0278091133e0112039c0590096064c17782eb162e0f2c006817f00a6044c2fc807304fa017c1d580cf0596138c22d817d09ba0cd433c8641012218cc325808280e7044c0bf8053003e2abc05085fb260e0eac42d40658db2448202fcb1711120d140c9827d07720d24029817f02ce007c02f84dd034602bc0d380df06e611ac3ac82d10c5a17ca02fc889068a064c13e80cf08da096401e833700b2011402f82db0096020411f87eb250a21943f790ff051a441202fc193008a016422c850d026208fc3f992bd147e1a7a01ec00d00b2064c0bf8053008e060c24280d4801b003401e843b02fe014c11b89f305aa0c9c09a400d807a10ec0bf8053003e0ee400683cd05aa29341b9400d888e018401e8459019e172423683b9075610ec2bc850d00be01640c9817f00a6007c03288ff05ce154c05e800d0b06105c2d285fd0c1a125c1268aaf1326296c92c815680cb00f416a83b9087605fc00f811906e500f60bf805305d60bbc4f98135019e0eac055803d01de111c0bf8053003e01cc309861b0c1604fc2be857f018206c426e899304e6019416584970cf21a4c9ae80af0c4e18a4363809c8183182c30982a8813b017c0c98059088e02ac030804b028e020e36c90ef22423a3c88491230336447a039c03d01de05fc029801f0106059c03981a3078901ce02c805f007a03bc055844700c2020c029817f02ce222416882ef0a320eac0258193003e045c04e886f02260694173862f0c6222e4039861509a6030406883330d8d03461b88a00818306cc3804073917218ac318862f05f601141d5846d05b604e403984ef269e096403282cb0d8e19cc0ab817b097902760bf80d2810711b422380ab0b06105c06885ed0bd6268c19b80e3088e02ac030803d01de016402f804b05b6064c0bf8053003e0f143ce886f008a1144417882d255a4a1404e934f010609643678e86813b05cc22380c114b605b404e40e3888e00f405580d10bd6183420b85c30b060eac236806101de016402f804b05d605fc00f8497049a0f14557899310de030452d817302da114441792ad013b027436c859481a3170c2d240ab807a03bc0bf801f182a141c08d80fe807b0bbc175817f00a6058401e851d13e604d406780ab05f611542cf816681570bbc175805302fe00f44f98135019e11b400f81610a42148c286805900be012c16d84470326125c068934f04b2154c02790831812422a027d3bb21fe16d4882403d82c2111c01e806105de0bac0c9817f00a6172419d80cf13e6093413e403d82c20bbc175844702fe014c00f803d01562eec02740ab85de0bac0bf8053003e1a4c29282390272069c0558167069217a409a80cd13260b1405d404f85de0bac0bf80530a5227cc30d8135092e033a01ec161003e00f429486930202013a06ac22f019e09f2027c193008a017c02c844700c2012c16d80ab066e1b6487791211d1e00543da403d80b2017c0c98045088e058417782eb05b605fc029801f0c3614942bb857507da154c236849713e61a241268135155e0b3c33c803d1d122bdc87e403d82c215dc2b6860b0326) (ReplayFast.packedGroup 6 0x2c020803900aa0b844568ebf007200ac00f8b151dc90156015801f0082481458a91d0807300ac01e800b003e010427d87b903fa03ac8e3402f807a011c01c86d7005d00e601e80470022002c00f804109f600e2015c03d0016007c02084fb003200ac0238011005e1b5c01cc0eb1f4100be008803d0016007c02084fb01d63e8a015c00b007a05340058015003a03e2005c03d001201040058041007a002426b803d001201140648a37007a002400f84471156272c0158b01011a14d4448841f07a900ae01e8009008a1a0c02386030f3a00ba00fc0390d0a018c321859d003e0a8c202816309c1007e01c87e100560c1c132801e807300f4004861904662d9c01e40378fae1f8c160403380aa00f48df91cd0cfe1c9c09391c6805700f4004802b013601140158041006600f401b810901523b3a01bc0330022036c01e801900c61a141bb4033802200ac04d803d0032010408784cd017d00ae015806700661a1421b87b10b3a1f840318685006d00ce01e802b0066002400591cf1e820a2c00891d105c2286c75f4033802200f4004800b003200ac34286d70fc2095419b825b00ce2d1c3d884070b062214807402b957e01b403186850fc200ac3d8859d006610dc01bc16300ad00ce01587b10b3a165c3f0834301ce101c01e8065068e0044004803b00320fdc031868503d2003c01b803301b2206c0b184a9021a181403082c70aee04d423682f90c8a0994502827f03ea1f8c3ed92bd250a1124137807b200246943e7905280671f841a1861b08fe14bc3d480890a6a126412c8265080600cc0f6881e806f018c342803d03d2056403c88970f5100ae01b87e1002200f4004803b0032015c18182d500d20b6c197832d005600e452f89f7093214d40398403140a260c40f405786860d1c02b406986fe1f841a18011007a002401d801907ee018c34282d505ee0504035832f00ee10fc01c84990852160429a8403104e25cc050403980c61a1452185ff00d21bfa01bc03d0d0a018c04087e106860044004803b00320fdc0868083010e00e401b82d480731f841a18347007a0be4181813504ca0254502403780c61a141e5803d001207a417b83b9007200dc03f40878c16041418981510aae27b40c4884d0dfd020e26c818c8103185423f80f280ef0b5419786090d16027a036c3f700ee06ec0364077965610d2036c0630d0a1214571802316ea03c2035c64506061c4c5a6401182ea01ac0088e5480d72514008c06b007a0104004801100da1b5c7d18f9f00eb107c3bd888080db01047d0806b1f3a00f40048ba1002101ae03b807500da00f4035808f001214f402081e902a200da035c107007a002400880750082008c0368637032a028c0358e4d1cae393c2518457039e1d22035c6370046028c485833d010e04e401e80090022083c0038645039e06f4504806b13fe0be437d879f12ba0ca416d825905ae0c341a18a7f176101d601e80090022065401e80090022084403a849e80ef3ef436b8fba80eb05d401e8009002236c410881d1254e0be43e99235008201d436b8fa1007a002400882f9042236c40e892a70fa648d403a86d70cae06ac29a88091ca901d602086571f460aec0a4888f035501b67da86d71f65019603483891266142a01ec03d00ca0092035ca090a9a2b12032c1ad06120d1c16c406194ca14ba01ec0d7004900e62068252803f007c07e80970f5213cc03b40338fc20d1c07a82d4804f1b5c00940258116004e03a8041222600340c18e970066441401c90f70026424400a80830139004e03a800d030601048898e970066441431f8029007243dc01280271fd206dc7c78007002604cc5dc850d01c21eac56c80e4807300340c18025004e3fa403a804122263a5c019910500960f34040912f036e3e3c2e989d12122128c31f92ff226d00960138fe900ea00340c1804122263a5c0199105009600f40b980391f1e018487b808104aa009489785d3212101860138fe900ea00340c1804122263a5c019910500723e3c00980832266029c84880290c7e084c2fa8006807301d400681830082444c74b8033220a012c5208a6f21220f94897402780ea00340c1804122263a5c0199105007a05cc1e680610f9a009c01c4061801a060c03a804122263a5c0199105007a05cc0db8038801b0194006806b2209003674b800d00da449c0b88f8f00c202640b9406b80d63a5a006c075212200340a29104813301b457f81bb224d01ae006806d1742449a006d09100da003200dc30d00d50036893804122260084052809921ee3fa40569137003630941b78097001a0cdc3148437207a1ef40b9401b804202647f4804b1f1e145400d80ab04260b6c4dd8e96815701048898639015502b60209113024602dc7c78639003602ae2a3912e814705c409440a1825a092a043c02307a5021600481828067021489b803321ee005c20f92b90efe1fcc40e8b0b2266118424c8087224e16c4236831d057644ba043c0170169021600b84a30e7a021a019c03309d244da019c3f7088e1a0c019406180c20196032911280c302140c1801900c2129488280a3010f07c48934085810e444c042912f0142449c05191050c6e00640d784bf016e44da051c019083e065a050c08722260214897801917424414040819d21ee02760539132810b021410c80190896))) (q (ReplayFast.packedGroup 5 0x2d9c5194007800218e4010821305da006a001c06f05d20c5a000c0410002004c00b807d003a00a431f8a41000e14340018f89080e3f8402c8e8a803b005c03e804100020074001910a803b005c03e80050082000400e80032219007600b807d008200040098003005e1eec74540178082000400584648027000c0098001008201f4887804d0082014a009c0010082002c89d80050b4e004c00190ea8027002c020914b1d36109c00b8005001219840f7909510c60be44c292a705aa0b6c01a40018006004c00080268027012c000c07d0016004c01880090006009c000401380ae0074001800b002600048a1821101ee00aa009c00b006e004c01386d700163cbc2c58033095e04da009c00b0faa002c3ce86d70026011c7cb8ff50ba63a9a00ec01d005a002c00190f10012013c01d401d805a007403e8003225600340c1847302423a42006c00d009500b601680390012012c4d58546807300ec0018667009500b600e802d007600e40018667001a060a01cc41d08e605dc54992bd100e199c0018e92805b0074001802d001210740b9871b010a003636b800c805b0f340168009004d007600e8009001d0076002800b003a459c03e80032251007601d801d0a8d00de36b9174806700140059170800b001403e800e800b0014007c003004900160078009003e002c00287d50cce042a002c0050016003c00f80090c762e5c4aa8aad083600c41088195006e4b241ff84a300650016005800f0cae00240f4801f0082024432a8667000a1f52007c00b008603a4005816905f2003c028806b061a09345198009003e002c0b48031002a083c573803705b64b2416b803900aa017c3ea8b970926073c1b2405f8012007c0058b9f006101560b48635003e002c309890b0b6614bc29a8478801f0be40078009003e002c0b48031053a01547519159041e0e840a74055803e002c94692b5029e00e2021c009001601545cb8043039e015e00580e880ab002c02a87d502d2002400f800b00622e845194055803e0024005909b227e013e5d08e9e80730a7432a4033a2ea1b5c8b9401f803e0104005807d08c9007e00f80038c3e0c4426f80b1000500be1e7800b008213ec84a80c5009d00b60168bfc8057002c0238f94803f010402f400b801600cc017802b003e010402a9185162a469a005c033005e00f4005801f008213ec07588dc8067015c00f802b0016010427d8b2500721b5c0194057807a002c3338ba100ae3b6436b8eda80af00f40058ba1003e00ac02084fb0e4e2c9458a80eb1db900be01780558dae00e6005803d00560f74107801f008213ec75e8b1501d63b8a017c02f007a) (q (ReplayFast.packedGroup 3 0xf40048047057a004400c8b6500022a8a001c00d000a000c01e800916ce0112001c003000a003401e8009000e1a0c5b3803a800f001c01e8015174d004e47c800b80160036000810e8017001400385870079001e000805d0079001600082688007019c000c00100160104024800e8003000400382d905aa00143248002800b003400f8001000a002c1e6868711be1edc01d802500fa004c3ea400d801a01f400b801f001200ec003899b05aa0004005806b007e45145d08ea6802f007c03e80090076001c4cd82d50002002c36b806b007e450c5d08ea4802701f400f800b00ea28ca003c01f000e00ec005800f00fa) (ReplayFast.packedGroup 2 0x7807d0002004c0018005000e00240058003000a008c02d400b807a1b6c0494009800a000c0038001007a002403880450db605540a681fd0141001e0008005007a011c0ba8005007a0024001800700e2011400c81fd0002000c002800701ba1ee401e800900e20114005880d05c222b476540078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41909 : (runProg 6 (evenMask 217) (s41909,get4 s41909 0) p41909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h68 h70 h73 h89 h120 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41909 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3566,(R Z7359 u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z979,Z5263,(R (R Z7841 u122 122) u125 125),Z979⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5848 u120 120),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6640,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R u70 Z293 70),Z3854,Z7489,(R u70 Z293 70)⟩,⟨Z1155,Z5395,Z1155,Z1155⟩,⟨Z1955,Z6110,Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R Z6802 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z4821,Z7593,Z512⟩,⟨(R u89 Z1389 89),Z5565,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u57 Z2095 57),Z6278,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7078,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z703,Z5075,Z7737,Z703⟩,⟨(R u32 Z1582 32),Z5741,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2292,Z6434,Z2292,Z2292⟩,⟨Z3328,Z7211,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3644,Z7388,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z5304,Z1019,Z1019⟩,⟨Z1825,Z5868,Z1825,Z1825⟩,⟨(R u112 Z2484 112),(R Z6680 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z331,Z3879,(R Z7509 u122 122),Z331⟩,⟨Z1188,Z5417,Z1188,Z1188⟩,⟨Z1988,Z6146,Z1988,Z1988⟩,⟨(R Z2782 u120 120),(R Z6824 u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z556,Z4904,Z7613,Z556⟩,⟨(R u32 Z1432 32),Z5603,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2169,Z6318,Z2169,Z2169⟩,⟨(R u57 Z3112 57),Z7109,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z749,Z5140,(R Z7760 u122 122),Z749⟩,⟨(R u32 Z1633 32),Z5760,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2336,Z6476,Z2336,Z2336⟩,⟨Z3394,(R Z7262 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z158,Z3708,Z7427,Z158⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5337,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1868 u68 68),(R Z5962 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2574 u122 122),(R Z6743 u68 68),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z353,Z4536,(R Z7538 u125 125),Z353⟩,⟨(R u32 Z1219 32),Z5478,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2015,Z6186,Z2015,Z2015⟩,⟨Z2833,(R Z6856 u68 68),Z2833,Z2833⟩⟩,⟨⟨(R Z612 u68 68),Z4984,Z7648,(R Z612 u68 68)⟩,⟨(R Z1488 u25 25),Z5658,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2217,Z6354,Z2217,Z2217⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7144 u125 125),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5184,Z7782,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),(R Z5785 u120 120),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),(R Z6558 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3446,Z7293,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3799,(R Z7458 u122 122),(R u65 Z238 65)⟩,⟨(R Z1121 u6 6),Z5371,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1912,(R Z6000 u68 68),Z1912,Z1912⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6775 u68 68),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z480 u9 9),Z4746,(R Z7560 u125 125),(R Z480 u9 9)⟩,⟨Z1327,Z5537,Z1327,Z1327⟩,⟨(R u48 Z2039 48),(R Z6232 u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2950 57),(R (R Z6877 u68 68) u125 125),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z654,Z5057,Z7669,Z654⟩,⟨(R u96 Z1546 96),Z5712,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),(R Z6398 u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7167 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z931 u81 81),Z5221,(R Z7809 u122 122),(R Z931 u81 81)⟩,⟨Z1751,Z5814,Z1751,Z1751⟩,⟨(R u48 Z2409 48),(R Z6598 u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3503,Z7323,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z7364,(R u65 Z24 65)⟩,⟨(R Z986 u81 81),Z5267,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1799,(R Z5853 u120 120),Z1799,Z1799⟩,⟨(R u112 Z2472 112),(R Z6644 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u70 Z297 70),Z3861,Z7494,(R u70 Z297 70)⟩,⟨Z1166,(R Z5404 u120 120),Z1166,Z1166⟩,⟨(R u70 Z1960 70),Z6118,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2734,(R Z6808 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z531,Z4861,Z7598,Z531⟩,⟨(R u89 Z1397 89),(R Z5573 u120 120),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6290 u125 125),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3067,Z7086,Z3067,Z3067⟩⟩,⟨⟨(R u70 Z715 70),Z5091,Z7742,(R u70 Z715 70)⟩,⟨(R u96 Z1602 96),Z5745,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2310,(R Z6446 u125 125),Z2310,Z2310⟩,⟨Z3337,Z7218,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R (R Z7396 u122 122) u125 125),(R u65 Z71 65)⟩,⟨(R Z1036 u68 68),(R Z5309 u120 120),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1839,Z5872,Z1839,Z1839⟩,⟨(R u113 Z2507 113),(R Z6698 u125 125),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z336,Z3885,Z7524,Z336⟩,⟨Z1193,Z5430,Z1193,Z1193⟩,⟨Z1992,Z6154,Z1992,Z1992⟩,⟨Z2787,(R Z6839 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R Z560 u73 73),Z4916,Z7618,(R Z560 u73 73)⟩,⟨(R u96 Z1446 96),Z5624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2183 u122 122),Z6326,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3121,Z7113,Z3121,Z3121⟩⟩,⟨⟨Z768,Z5145,(R (R Z7767 u122 122) u125 125),Z768⟩,⟨(R u96 Z1644 96),Z5767,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2344 u125 125),(R Z6484 u122 122),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,Z7272,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3724,(R Z7433 u125 125),(R Z162 u3 3)⟩,⟨Z1077,Z5345,Z1077,Z1077⟩,⟨Z1873,(R Z5972 u68 68),Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z6752 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z378,Z4588,Z7542,Z378⟩,⟨(R u96 Z1235 96),Z5487,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2019,Z6198,Z2019,Z2019⟩,⟨(R Z2837 u120 120),(R (R Z6862 u68 68) u125 125),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z617 u68 68),Z5004,Z7653,(R Z617 u68 68)⟩,⟨(R u89 Z1504 89),Z5679,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨Z3211,(R Z7151 u125 125),Z3211,Z3211⟩⟩,⟨⟨Z895,(R Z5189 u120 120),Z7787,Z895⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5792 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),Z6570,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3455,(R Z7304 u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3817,Z7470,(R u70 Z281 70)⟩,⟨Z1128,Z5375,Z1128,Z1128⟩,⟨Z1922,(R Z6008 u68 68),Z1922,Z1922⟩,⟨Z2669,(R Z6787 u68 68),Z2669,Z2669⟩⟩,⟨⟨Z497,Z4758,Z7568,Z497⟩,⟨(R u89 Z1335 89),Z5541,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2047 48),Z6246,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z7039,Z2958,Z2958⟩⟩,⟨⟨(R Z667 u73 73),Z5061,Z7674,(R Z667 u73 73)⟩,⟨(R u96 Z1556 96),Z5716,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z6410,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7187 u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z936,Z5230,Z7818,Z936⟩,⟨Z1755,Z5823,Z1755,Z1755⟩,⟨(R u112 Z2429 112),Z6606,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3515,(R Z7331 u125 125),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,(R Z7369 u125 125),Z35⟩,⟨Z993,Z5280,Z993,Z993⟩,⟨Z1812,(R Z5859 u120 120),Z1812,Z1812⟩,⟨(R u112 Z2476 112),(R Z6652 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z308,Z3866,(R Z7500 u125 125),Z308⟩,⟨Z1177,Z5409,Z1177,Z1177⟩,⟨(R u70 Z1968 70),Z6130,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2754,(R Z6812 u68 68),Z2754,Z2754⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4867,(R Z7602 u122 122),(R (R Z538 u3 3) u9 9)⟩,⟨(R u123 (R u89 Z1401 89) 123),(R Z5577 u120 120),(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2145,Z6298,Z2145,Z2145⟩,⟨(R u123 Z3086 123),(R Z7092 u122 122),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z736,Z5114,(R Z7747 u125 125),Z736⟩,⟨(R u96 Z1606 96),(R Z5749 u120 120),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2314,Z6458,Z2314,Z2314⟩,⟨Z3352,Z7228,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,Z7404,(R u65 Z128 65)⟩,⟨(R Z1040 u68 68),Z5324,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1847,Z5922,Z1847,Z1847⟩,⟨(R u113 Z2516 113),(R Z6733 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z345,Z4148,(R Z7528 u122 122),Z345⟩,⟨Z1197,(R Z5460 u120 120),Z1197,Z1197⟩,⟨Z1997,(R Z6166 u125 125),Z1997,Z1997⟩,⟨Z2807,(R (R Z6845 u68 68) u122 122),Z2807,Z2807⟩⟩,⟨⟨Z565,Z4929,(R Z7624 u122 122),Z565⟩,⟨(R u96 Z1456 96),Z5642,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2187 u122 122),Z6334,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3165,Z7133,Z3165,Z3165⟩⟩,⟨⟨Z775,Z5156,Z7772,Z775⟩,⟨(R u96 Z1648 96),Z5774,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),Z6536,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,(R Z7277 u125 125),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3759,Z7448,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1089 u81 81),(R Z5359 u120 120),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5980 u68 68),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z6757 u68 68),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4716 u120 120),Z7547,(R u70 Z395 70)⟩,⟨(R u89 Z1281 89),(R Z5505 u120 120),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2024,Z6208,Z2024,Z2024⟩,⟨Z2864,(R (R Z6866 u68 68) u122 122),Z2864,Z2864⟩⟩,⟨⟨Z628,Z5019,(R Z7657 u122 122),Z628⟩,⟨(R u32 Z1522 32),(R Z5698 u120 120),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u123 Z2229 123),Z6374,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R Z3234 u59 59),(R Z7155 u122 122),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5197,(R (R Z7795 u122 122) u125 125),(R (R Z907 u17 17) u50 50)⟩,⟨Z1723,(R Z5798 u120 120),Z1723,Z1723⟩,⟨(R u112 Z2389 112),Z6578,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3488,Z7310,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3824,(R Z7476 u122 122),(R u70 Z285 70)⟩,⟨Z1134,Z5380,Z1134,Z1134⟩,⟨Z1929,(R Z6016 u68 68),Z1929,Z1929⟩,⟨(R Z2676 u120 120),(R Z6793 u68 68),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z502,Z4774,Z7572,Z502⟩,⟨(R u89 Z1341 89),Z5550,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2061 112),Z6258,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 Z3031 123),Z7054,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z677,Z5065,(R Z7681 u125 125),Z677⟩,⟨(R u96 Z1560 96),Z5724,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),Z6418,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3320,Z7198,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5237,(R Z7824 u122 122),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1761,(R Z5828 u120 120),Z1761,Z1761⟩,⟨(R u112 Z2433 112),(R Z6618 u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3522,Z7338,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7380 u122 122),(R u1 Z43 1)⟩,⟨Z1005,Z5291,Z1005,Z1005⟩,⟨Z1817,(R Z5864 u120 120),Z1817,Z1817⟩,⟨(R u112 Z2480 112),(R Z6664 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3875,Z7505,(R (R Z321 u3 3) u5 5)⟩,⟨Z1184,(R Z5413 u120 120),Z1184,Z1184⟩,⟨Z1977,Z6138,Z1977,Z1977⟩,⟨Z2770,(R Z6819 u68 68),Z2770,Z2770⟩⟩,⟨⟨Z546,Z4882,Z7608,Z546⟩,⟨(R u32 Z1420 32),(R Z5583 u120 120),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2162,Z6310,Z2162,Z2162⟩,⟨(R u57 Z3106 57),Z7101,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z741,Z5133,Z7754,Z741⟩,⟨(R u32 Z1628 32),Z5753,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2328,Z6466,Z2328,Z2328⟩,⟨Z3385,Z7250,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z152,Z3672,Z7414,Z152⟩,⟨(R (R Z1063 u5 5) u17 17),Z5332,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1858,(R Z5942 u122 122),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z6739 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z349,Z4308,Z7533,Z349⟩,⟨(R u32 Z1209 32),Z5470,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z6178,Z2007,Z2007⟩,⟨Z2828,(R Z6851 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z588,Z4947,(R (R Z7631 u122 122) u125 125),Z588⟩,⟨Z1476,(R Z5648 u120 120),Z1476,Z1476⟩,⟨Z2204,(R Z6346 u125 125),Z2204,Z2204⟩,⟨Z3177,Z7139,Z3177,Z3177⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5173,Z7777,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5778,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),Z6546,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3437,(R Z7286 u125 125),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3763,Z7454,(R u65 Z231 65)⟩,⟨Z1095,Z5365,Z1095,Z1095⟩,⟨Z1901,(R Z5992 u68 68),Z1901,Z1901⟩,⟨Z2645,(R Z6765 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z471,Z4733,Z7553,Z471⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5513,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2028,Z6218,Z2028,Z2028⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z6871 u68 68) u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5035,Z7663,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),(R Z5704 u120 120),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u123 Z2235 123),Z6386,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R Z3261 u125 125),(R Z7160 u122 122),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z923,Z5211,Z7804,Z923⟩,⟨(R (R Z1736 u33 33) u50 50),Z5810,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6586,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,Z7314,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3829,(R Z7482 u125 125),(R u70 Z289 70)⟩,⟨(R u70 Z1140 70),Z5389,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1948 u6 6),(R (R Z6028 u68 68) u125 125),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2680 u120 120),(R Z6798 u68 68),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z507 u73 73),Z4794,Z7589,(R Z507 u73 73)⟩,⟨Z1360,Z5561,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6266,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3045 123),(R Z7067 u125 125),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z694,(R Z5069 u120 120),Z7733,Z694⟩,⟨(R u32 Z1576 32),Z5730,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2281 112),Z6426,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3324,Z7203,Z3324,Z3324⟩⟩,⟨⟨Z968,Z5257,(R (R Z7831 u122 122) u125 125),Z968⟩,⟨Z1770,(R Z5833 u120 120),Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z6630,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3531,Z7354,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7361 u125 125),(R u65 Z19 65)⟩,⟨(R Z983 u81 81),(R Z5264 u120 120),(R (R Z7847 u122 122) u125 125),(R Z983 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5849 u120 120),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6641 u122 122),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u70 Z294 70),Z3858,Z7491,(R u70 Z294 70)⟩,⟨Z1160,(R Z5399 u120 120),Z1160,Z1160⟩,⟨Z1956,Z6112,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R (R Z6803 u68 68) u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z518,Z4848,(R Z7594 u122 122),Z518⟩,⟨(R u123 (R u89 Z1390 89) 123),(R Z5568 u120 120),(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2110,Z6280,Z2110,Z2110⟩,⟨(R u123 (R Z3051 u121 121) 123),Z7082,(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨(R u70 Z705 70),Z5077,(R Z7738 u122 122),(R u70 Z705 70)⟩,⟨(R u96 Z1599 96),Z5742,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z6436,Z2295,Z2295⟩,⟨Z3331,(R Z7212 u122 122),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3645,(R Z7389 u122 122),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z5305,Z1022,Z1022⟩,⟨Z1826,(R Z5869 u120 120),Z1826,Z1826⟩,⟨(R u112 Z2485 112),(R Z6686 u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z332,Z3880,(R Z7511 u125 125),Z332⟩,⟨Z1189,Z5423,Z1189,Z1189⟩,⟨Z1989,Z6148,Z1989,Z1989⟩,⟨(R Z2783 u120 120),(R Z6825 u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z557,Z4905,Z7614,Z557⟩,⟨(R u96 Z1440 96),(R Z5604 u120 120),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2171,Z6320,Z2171,Z2171⟩,⟨Z3115,Z7110,Z3115,Z3115⟩⟩,⟨⟨Z761,Z5142,(R Z7762 u125 125),Z761⟩,⟨(R u32 Z1639 32),(R Z5764 u120 120),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2339,Z6478,Z2339,Z2339⟩,⟨Z3395,(R Z7264 u125 125),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3710,Z7428,Z159⟩,⟨Z1070,Z5338,Z1070,Z1070⟩,⟨(R Z1869 u68 68),(R Z5964 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2602 113),(R (R Z6745 u68 68) u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,Z4560,Z7539,Z372⟩,⟨(R u32 Z1221 32),Z5480,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z6188,Z2016,Z2016⟩,⟨(R Z2834 u120 120),(R Z6857 u68 68),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z613 u68 68),Z4989,(R Z7649 u122 122),(R Z613 u68 68)⟩,⟨(R u89 Z1497 89),(R Z5668 u120 120),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u123 Z2218 123),Z6356,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R (R Z3206 u122 122) u125 125),Z7145,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5185,Z7783,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5786,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),(R Z6560 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,Z7295,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3800,(R Z7460 u125 125),(R u65 Z239 65)⟩,⟨Z1122,Z5372,Z1122,Z1122⟩,⟨Z1918,(R Z6002 u68 68),Z1918,Z1918⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6779 u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z481 u9 9),Z4751,(R Z7561 u122 122),(R Z481 u9 9)⟩,⟨(R Z1329 u25 25),(R Z5538 u120 120),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2041 48),Z6238,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2952 57),(R (R Z6878 u68 68) u122 122),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z660,Z5058,(R Z7670 u122 122),Z660⟩,⟨(R u96 Z1547 96),(R Z5713 u120 120),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R Z6400 u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7169 u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z932 u81 81),Z5225,(R Z7811 u125 125),(R Z932 u81 81)⟩,⟨Z1752,Z5815,Z1752,Z1752⟩,⟨(R u48 Z2410 48),(R Z6600 u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3505,Z7324,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7365,(R u65 Z27 65)⟩,⟨(R Z988 u81 81),Z5269,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1800,Z5855,Z1800,Z1800⟩,⟨(R u112 Z2473 112),(R Z6649 u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u70 Z298 70),Z3862,Z7496,(R u70 Z298 70)⟩,⟨Z1167,Z5405,Z1167,Z1167⟩,⟨(R u70 Z1963 70),Z6120,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2748,(R Z6809 u68 68),Z2748,Z2748⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4862,Z7599,(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1398 89),Z5574,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6292 u125 125),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3075 u59 59),Z7087,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z720,Z5104,Z7743,Z720⟩,⟨(R u96 Z1603 96),Z5746,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2311,(R Z6448 u125 125),Z2311,Z2311⟩,⟨Z3339,Z7219,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3660,Z7401,(R u65 Z125 65)⟩,⟨Z1037,Z5311,Z1037,Z1037⟩,⟨Z1844,(R Z5874 u68 68),Z1844,Z1844⟩,⟨(R u113 Z2509 113),(R Z6700 u125 125),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z342,Z3886,Z7525,Z342⟩,⟨Z1194,Z5441,Z1194,Z1194⟩,⟨Z1993,Z6156,Z1993,Z1993⟩,⟨Z2795,(R Z6840 u68 68),Z2795,Z2795⟩⟩,⟨⟨(R Z561 u73 73),Z4921,Z7619,(R Z561 u73 73)⟩,⟨(R u96 Z1450 96),Z5635,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2184,Z6328,Z2184,Z2184⟩,⟨(R u57 Z3124 57),Z7114,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z771,Z5146,Z7769,Z771⟩,⟨(R u96 Z1645 96),(R Z5770 u120 120),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2345 u125 125),(R Z6490 u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3417,Z7273,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3739,Z7444,(R Z163 u3 3)⟩,⟨Z1082,(R Z5348 u120 120),Z1082,Z1082⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5974 u68 68),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z6754 u68 68),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨(R Z379 u6 6),Z4620,(R Z7543 u122 122),(R Z379 u6 6)⟩,⟨(R u96 Z1238 96),(R Z5490 u120 120),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2020,Z6200,Z2020,Z2020⟩,⟨(R Z2838 u120 120),(R Z6863 u68 68),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z618,Z5007,Z7654,Z618⟩,⟨(R u89 Z1509 89),Z5686,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2226,Z6368,Z2226,Z2226⟩,⟨Z3226,Z7152,Z3226,Z3226⟩⟩,⟨⟨(R Z904 u17 17),Z5191,(R Z7788 u122 122),(R Z904 u17 17)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5793,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),Z6572,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3456,(R Z7306 u125 125),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3820,(R Z7471 u122 122),(R u70 Z282 70)⟩,⟨(R u70 Z1129 70),Z5376,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1923,(R Z6010 u68 68),Z1923,Z1923⟩,⟨Z2670,(R Z6789 u68 68),Z2670,Z2670⟩⟩,⟨⟨Z498,Z4763,Z7569,Z498⟩,⟨(R u89 Z1336 89),Z5543,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u48 Z2048 48),Z6248,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z7043,Z2959,Z2959⟩⟩,⟨⟨(R Z669 u73 73),Z5062,(R Z7675 u122 122),(R Z669 u73 73)⟩,⟨(R u96 Z1557 96),Z5720,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z6412,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3317,Z7190,Z3317,Z3317⟩⟩,⟨⟨Z941,(R Z5231 u120 120),(R Z7820 u122 122),Z941⟩,⟨Z1756,(R Z5824 u120 120),Z1756,Z1756⟩,⟨(R u112 Z2430 112),Z6608,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3517,Z7333,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3620,Z7371,(R u1 Z37 1)⟩,⟨Z996,Z5284,Z996,Z996⟩,⟨Z1813,Z5861,Z1813,Z1813⟩,⟨(R u112 Z2477 112),Z6656,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z309,Z3868,Z7502,Z309⟩,⟨Z1178,Z5410,Z1178,Z1178⟩,⟨(R u70 Z1969 70),Z6132,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6814 u68 68),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z543,Z4875,(R Z7604 u125 125),Z543⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5580,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2146,Z6300,Z2146,Z2146⟩,⟨(R u123 Z3087 123),(R Z7094 u125 125),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z738,Z5116,Z7749,Z738⟩,⟨(R u96 Z1607 96),Z5750,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2315,Z6460,Z2315,Z2315⟩,⟨Z3357,Z7229,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,Z7405,(R u65 Z129 65)⟩,⟨(R Z1041 u68 68),Z5325,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1850,Z5930,Z1850,Z1850⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6734 u68 68),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z346,Z4172,(R Z7530 u125 125),Z346⟩,⟨Z1198,Z5462,Z1198,Z1198⟩,⟨Z2002,(R Z6168 u125 125),Z2002,Z2002⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6847 u68 68) u125 125),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z567,Z4932,(R Z7626 u125 125),Z567⟩,⟨(R u96 Z1457 96),(R Z5643 u120 120),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2188 u122 122),Z6336,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3167,(R Z7134 u122 122),Z3167,Z3167⟩⟩,⟨⟨Z777,Z5160,(R Z7773 u122 122),Z777⟩,⟨(R u96 Z1649 96),(R Z5775 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),Z6538,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,(R Z7280 u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3760,(R Z7450 u122 122),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1091 u81 81),Z5360,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5982 u68 68),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z6760 u68 68),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨(R Z404 u68 68),(R Z4720 u120 120),Z7548,(R Z404 u68 68)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5507,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2025,Z6210,Z2025,Z2025⟩,⟨Z2865,(R (R Z6868 u68 68) u125 125),Z2865,Z2865⟩⟩,⟨⟨Z634,Z5020,(R Z7659 u125 125),Z634⟩,⟨(R u32 Z1523 32),Z5699,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨Z3235,(R Z7157 u125 125),Z3235,Z3235⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5198,Z7799,(R (R Z908 u17 17) u50 50)⟩,⟨Z1725,Z5801,Z1725,Z1725⟩,⟨(R u48 Z2402 48),Z6580,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3489,Z7311,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3825,(R Z7478 u125 125),(R u70 Z286 70)⟩,⟨(R u70 Z1137 70),Z5381,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1930,(R (R Z6018 u68 68) u122 122),Z1930,Z1930⟩,⟨(R Z2677 u120 120),(R Z6794 u68 68),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z504,Z4779,Z7573,Z504⟩,⟨Z1347,Z5558,Z1347,Z1347⟩,⟨(R u112 Z2065 112),Z6260,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 Z3032 123),Z7056,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z678,Z5066,(R Z7682 u122 122),Z678⟩,⟨(R u32 Z1573 32),Z5727,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2275 112),Z6420,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3321,(R Z7199 u122 122),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5242,(R Z7826 u125 125),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1762,Z5830,Z1762,Z1762⟩,⟨(R u112 Z2434 112),(R Z6620 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3524,Z7339,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3639,(R Z7382 u125 125),(R u1 Z44 1)⟩,⟨Z1015,Z5293,Z1015,Z1015⟩,⟨Z1818,(R Z5865 u120 120),Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R Z6670 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3876,Z7506,(R (R Z322 u3 3) u5 5)⟩,⟨Z1185,(R Z5414 u120 120),Z1185,Z1185⟩,⟨Z1978,Z6140,Z1978,Z1978⟩,⟨Z2779,(R Z6820 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z547,(R Z4900 u120 120),(R Z7609 u122 122),Z547⟩,⟨(R u32 Z1426 32),Z5585,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,Z6312,Z2164,Z2164⟩,⟨Z3108,(R Z7104 u122 122),Z3108,Z3108⟩⟩,⟨⟨Z742,Z5137,Z7755,Z742⟩,⟨(R u32 Z1629 32),(R Z5757 u120 120),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2330,Z6468,Z2330,Z2330⟩,⟨Z3388,Z7251,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z154,Z3675,(R Z7420 u122 122),Z154⟩,⟨(R (R Z1064 u17 17) u53 53),Z5334,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1865,(R Z5950 u125 125),Z1865,Z1865⟩,⟨(R u113 Z2554 113),(R Z6740 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z350,Z4392,Z7534,Z350⟩,⟨(R u32 Z1215 32),Z5472,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2009,Z6180,Z2009,Z2009⟩,⟨Z2829,(R Z6852 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z590,Z4969,Z7643,Z590⟩,⟨Z1480,(R Z5649 u120 120),Z1480,Z1480⟩,⟨Z2211,(R Z6348 u125 125),Z2211,Z2211⟩,⟨Z3181,Z7140,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5178,Z7778,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),(R Z5779 u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),Z6548,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3439,(R Z7287 u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3764,Z7455,(R u65 Z232 65)⟩,⟨Z1099,Z5368,Z1099,Z1099⟩,⟨Z1905,(R Z5994 u68 68),Z1905,Z1905⟩,⟨Z2646,(R Z6769 u68 68),Z2646,Z2646⟩⟩,⟨⟨Z472,Z4734,(R Z7554 u122 122),Z472⟩,⟨Z1307,Z5531,Z1307,Z1307⟩,⟨Z2029,Z6220,Z2029,Z2029⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z6873 u68 68) u125 125),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z647,(R Z5053 u120 120),(R Z7664 u122 122),Z647⟩,⟨(R u32 Z1533 32),Z5706,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2237,Z6388,Z2237,Z2237⟩,⟨Z3264,(R Z7162 u125 125),Z3264,Z3264⟩⟩,⟨⟨Z924,Z5217,(R Z7805 u122 122),Z924⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5811 u120 120),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6588,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3498,(R Z7317 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3830,(R Z7483 u122 122),(R u70 Z290 70)⟩,⟨(R u70 Z1141 70),Z5392,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1950 u6 6),Z6102,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2708 113),(R Z6799 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z508 u73 73),Z4816,Z7590,(R Z508 u73 73)⟩,⟨Z1368,(R Z5562 u120 120),Z1368,Z1368⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7068,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R Z695 u6 6),Z5070,Z7734,(R Z695 u6 6)⟩,⟨(R u32 Z1578 32),Z5731,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),Z6428,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3325,Z7205,Z3325,Z3325⟩⟩,⟨⟨Z970,Z5258,(R Z7834 u122 122),Z970⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5834 u120 120),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z6632,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3533,Z7356,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7362,(R u65 Z20 65)⟩,⟨(R Z984 u81 81),Z5265,(R (R Z7850 u122 122) u125 125),(R Z984 u81 81)⟩,⟨Z1796,Z5851,Z1796,Z1796⟩,⟨(R u48 Z2466 48),(R Z6642 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u70 Z295 70),Z3859,Z7492,(R u70 Z295 70)⟩,⟨Z1161,Z5401,Z1161,Z1161⟩,⟨(R u70 Z1957 70),Z6114,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2726 113),(R (R Z6805 u68 68) u125 125),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z519,Z4854,(R Z7596 u125 125),Z519⟩,⟨Z1394,Z5571,Z1394,Z1394⟩,⟨(R Z2130 u121 121),(R Z6282 u122 122),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3052,Z7083,Z3052,Z3052⟩⟩,⟨⟨(R u70 Z706 70),Z5078,(R Z7740 u125 125),(R u70 Z706 70)⟩,⟨(R u96 Z1600 96),(R Z5743 u120 120),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2304,(R Z6438 u122 122),Z2304,Z2304⟩,⟨Z3333,(R Z7214 u125 125),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z7391 u125 125),(R u65 Z69 65)⟩,⟨Z1024,Z5306,Z1024,Z1024⟩,⟨Z1828,(R Z5870 u120 120),Z1828,Z1828⟩,⟨(R u112 Z2487 112),(R Z6688 u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z333,Z3881,Z7522,Z333⟩,⟨Z1190,(R Z5427 u120 120),Z1190,Z1190⟩,⟨Z1990,Z6150,Z1990,Z1990⟩,⟨(R Z2784 u120 120),(R (R Z6826 u68 68) u122 122),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z558,Z4910,(R Z7615 u122 122),Z558⟩,⟨(R u96 Z1444 96),Z5608,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2177,Z6322,Z2177,Z2177⟩,⟨(R u57 Z3117 57),Z7111,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z763,Z5143,(R Z7763 u122 122),Z763⟩,⟨(R u32 Z1642 32),Z5765,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2342 u125 125),Z6480,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3397,(R Z7269 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z160,Z3716,Z7430,Z160⟩,⟨Z1071,Z5339,Z1071,Z1071⟩,⟨(R Z1870 u68 68),(R Z5966 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u123 (R u113 Z2603 113) 123),(R (R Z6747 u68 68) u125 125),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R Z374 u6 6),(R Z4576 u120 120),Z7540,(R Z374 u6 6)⟩,⟨(R u96 Z1229 96),(R Z5484 u120 120),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2017,Z6194,Z2017,Z2017⟩,⟨(R Z2835 u120 120),(R Z6859 u68 68),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z614,Z5001,(R Z7651 u125 125),Z614⟩,⟨(R u89 Z1498 89),Z5669,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2219,Z6362,Z2219,Z2219⟩,⟨(R (R Z3207 u122 122) u125 125),Z7146,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z883,Z5186,(R Z7784 u122 122),Z883⟩,⟨(R u96 Z1658 96),Z5787,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),(R Z6566 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,Z7298,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3810,(R Z7465 u122 122),(R u70 Z276 70)⟩,⟨(R u70 Z1124 70),Z5373,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1919,(R Z6004 u68 68),Z1919,Z1919⟩,⟨Z2664,(R Z6783 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R Z483 u9 9),Z4752,(R Z7563 u125 125),(R Z483 u9 9)⟩,⟨(R Z1330 u25 25),Z5539,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2044 48),Z6242,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2953 57),(R (R Z6880 u68 68) u125 125),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z665 u73 73),Z5059,(R Z7672 u125 125),(R Z665 u73 73)⟩,⟨(R u96 Z1548 96),Z5714,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6402,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7171 u122 122) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z933 u81 81),Z5227,(R Z7814 u125 125),(R Z933 u81 81)⟩,⟨Z1753,Z5816,Z1753,Z1753⟩,⟨(R u48 Z2411 48),Z6602,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3506,Z7326,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,Z7366,(R u65 Z30 65)⟩,⟨Z989,Z5272,Z989,Z989⟩,⟨Z1801,Z5856,Z1801,Z1801⟩,⟨(R u112 Z2474 112),(R Z6650 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u70 Z299 70),Z3863,Z7497,(R u70 Z299 70)⟩,⟨Z1173,Z5406,Z1173,Z1173⟩,⟨(R u70 Z1966 70),Z6122,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2749,(R Z6810 u68 68),Z2749,Z2749⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4863,Z7600,(R (R Z534 u3 3) u9 9)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5575,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2136,Z6294,Z2136,Z2136⟩,⟨(R Z3077 u59 59),Z7088,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z724,Z5105,Z7744,Z724⟩,⟨(R u96 Z1604 96),(R Z5747 u120 120),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2312,Z6454,Z2312,Z2312⟩,⟨Z3341,(R Z7224 u122 122),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z7402,(R u65 Z126 65)⟩,⟨(R Z1038 u68 68),Z5312,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1845,Z5887,Z1845,Z1845⟩,⟨(R u113 Z2511 113),(R (R Z6708 u122 122) u125 125),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z4012,Z7526,Z343⟩,⟨Z1195,Z5453,Z1195,Z1195⟩,⟨Z1994,(R Z6158 u122 122),Z1994,Z1994⟩,⟨Z2796,(R Z6842 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R Z562 u73 73),Z4926,(R Z7620 u122 122),(R Z562 u73 73)⟩,⟨(R u96 Z1451 96),Z5636,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2185 u122 122),Z6330,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3163,(R Z7115 u122 122),Z3163,Z3163⟩⟩,⟨⟨Z773,Z5147,Z7770,Z773⟩,⟨(R u96 Z1646 96),Z5771,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2346 u125 125),(R Z6492 u125 125),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3420,Z7274,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3756,Z7445,(R Z164 u3 3)⟩,⟨Z1083,Z5353,Z1083,Z1083⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5976 u68 68),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2613 113),(R Z6755 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u70 Z382 70),Z4644,(R Z7545 u125 125),(R u70 Z382 70)⟩,⟨(R u96 Z1241 96),(R Z5503 u120 120),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z6202,Z2021,Z2021⟩,⟨Z2841,(R Z6864 u68 68),Z2841,Z2841⟩⟩,⟨⟨Z621,(R Z5008 u120 120),Z7655,Z621⟩,⟨(R Z1516 u125 125),Z5692,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u123 Z2227 123),Z6370,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R Z3232 u59 59),Z7153,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5192,(R Z7790 u125 125),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5794,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),Z6574,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3460,Z7307,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3821,(R Z7473 u125 125),(R u70 Z283 70)⟩,⟨(R u70 Z1131 70),(R Z5378 u120 120),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1924,(R Z6012 u68 68),Z1924,Z1924⟩,⟨Z2674,(R (R Z6790 u68 68) u122 122),Z2674,Z2674⟩⟩,⟨⟨Z499,Z4768,Z7570,Z499⟩,⟨(R u89 Z1338 89),(R Z5547 u120 120),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2050 48),Z6254,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,(R Z7050 u122 122),Z2962,Z2962⟩⟩,⟨⟨(R Z670 u73 73),Z5063,(R Z7677 u125 125),(R Z670 u73 73)⟩,⟨(R u96 Z1558 96),(R Z5721 u120 120),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z6414,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3318,Z7192,Z3318,Z3318⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5233,(R Z7822 u125 125),(R (R Z957 u3 3) u17 17)⟩,⟨Z1757,Z5826,Z1757,Z1757⟩,⟨(R u112 Z2431 112),Z6612,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3519,Z7334,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3632,Z7373,(R u1 Z38 1)⟩,⟨Z999,Z5287,Z999,Z999⟩,⟨Z1814,Z5862,Z1814,Z1814⟩,⟨(R u112 Z2478 112),Z6660,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z310,Z3873,Z7503,Z310⟩,⟨Z1180,Z5411,Z1180,Z1180⟩,⟨(R u70 Z1970 70),Z6134,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6815 u68 68) u122 122),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z544,Z4878,Z7606,Z544⟩,⟨(R u123 Z1406 123),(R Z5581 u120 120),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2156,Z6302,Z2156,Z2156⟩,⟨(R u123 Z3088 123),Z7097,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z739,Z5125,(R Z7751 u122 122),Z739⟩,⟨(R u96 Z1608 96),Z5751,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2316,Z6462,Z2316,Z2316⟩,⟨Z3359,(R Z7235 u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R Z7408 u122 122),(R u65 Z130 65)⟩,⟨Z1042,Z5329,Z1042,Z1042⟩,⟨Z1852,Z5934,Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z6736 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z347,Z4212,Z7531,Z347⟩,⟨Z1199,Z5463,Z1199,Z1199⟩,⟨Z2004,Z6170,Z2004,Z2004⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6848 u68 68),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z573,Z4939,(R Z7627 u122 122),Z573⟩,⟨(R u96 Z1458 96),Z5646,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,(R Z6338 u122 122),Z2189,Z2189⟩,⟨Z3175,(R Z7136 u125 125),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5164,(R Z7775 u125 125),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5776,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),Z6540,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R Z7282 u125 125),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3761,(R Z7452 u125 125),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1093 u81 81),Z5362,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1899,(R Z5984 u68 68),Z1899,Z1899⟩,⟨(R u113 Z2617 113),(R (R Z6761 u68 68) u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z4728,(R Z7549 u122 122),Z459⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5508,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2026,Z6212,Z2026,Z2026⟩,⟨Z2866,(R Z6869 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5028,Z7660,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5701,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u123 Z2231 123),Z6380,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3254 123),Z7158,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z920,Z5203,(R Z7800 u122 122),Z920⟩,⟨Z1730,(R Z5807 u120 120),Z1730,Z1730⟩,⟨(R u48 Z2403 48),Z6582,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3491,Z7312,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3827,Z7479,(R u70 Z287 70)⟩,⟨(R u70 Z1138 70),(R Z5386 u120 120),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1936,(R (R Z6020 u68 68) u122 122),Z1936,Z1936⟩,⟨Z2678,(R Z6796 u68 68),Z2678,Z2678⟩⟩,⟨⟨Z505,Z4784,(R Z7575 u122 122),Z505⟩,⟨Z1350,Z5559,Z1350,Z1350⟩,⟨(R u112 Z2067 112),Z6262,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 Z3035 123),Z7058,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z692 u6 6),Z5067,(R Z7684 u125 125),(R Z692 u6 6)⟩,⟨(R u32 Z1574 32),(R Z5728 u120 120),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2279 112),Z6422,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3322,(R Z7201 u125 125),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5247,(R Z7827 u122 122),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1763,Z5831,Z1763,Z1763⟩,⟨(R u112 Z2435 112),(R Z6626 u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3525,(R Z7342 u125 125),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3641,Z7384,(R u1 Z45 1)⟩,⟨Z1016,Z5298,Z1016,Z1016⟩,⟨Z1821,Z5866,Z1821,Z1821⟩,⟨(R u112 Z2482 112),(R Z6672 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3877,Z7507,(R (R Z323 u3 3) u5 5)⟩,⟨Z1186,Z5415,Z1186,Z1186⟩,⟨Z1980,Z6142,Z1980,Z1980⟩,⟨Z2780,(R Z6821 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z548,Z4902,(R Z7611 u125 125),Z548⟩,⟨(R u32 Z1430 32),Z5586,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2166,Z6314,Z2166,Z2166⟩,⟨Z3109,(R Z7106 u125 125),Z3109,Z3109⟩⟩,⟨⟨Z743,Z5138,(R Z7756 u122 122),Z743⟩,⟨(R u32 Z1631 32),Z5758,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2332,Z6470,Z2332,Z2332⟩,⟨Z3392,(R Z7254 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z156,Z3677,(R Z7422 u125 125),Z156⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5335,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1866 u68 68),(R Z5958 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2555 113),(R Z6741 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z351,Z4416,Z7535,Z351⟩,⟨(R u32 Z1216 32),Z5473,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z6182,Z2010,Z2010⟩,⟨Z2830,(R (R Z6853 u68 68) u122 122),Z2830,Z2830⟩⟩,⟨⟨Z591,Z4971,Z7644,Z591⟩,⟨Z1482,Z5651,Z1482,Z1482⟩,⟨(R Z2212 u59 59),Z6350,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3182,Z7141,Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5182,(R Z7779 u122 122),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),(R Z5783 u120 120),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),Z6552,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3443,(R Z7289 u125 125),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3793,Z7456,(R u65 Z233 65)⟩,⟨Z1102,(R Z5369 u120 120),Z1102,Z1102⟩,⟨Z1906,(R Z5996 u68 68),Z1906,Z1906⟩,⟨Z2647,(R Z6770 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z475,Z4735,(R Z7556 u125 125),Z475⟩,⟨Z1322,Z5533,Z1322,Z1322⟩,⟨(R u48 Z2032 48),(R Z6224 u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2947 57),(R Z6874 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z648,Z5055,(R Z7666 u125 125),Z648⟩,⟨(R u32 Z1534 32),Z5707,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),(R Z6390 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7164 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z927,(R Z5218 u120 120),(R Z7807 u125 125),Z927⟩,⟨Z1749,(R Z5812 u120 120),Z1749,Z1749⟩,⟨(R u48 Z2407 48),(R Z6590 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3500,(R Z7319 u125 125),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3831,(R Z7485 u125 125),(R u70 Z291 70)⟩,⟨Z1143,(R Z5393 u120 120),Z1143,Z1143⟩,⟨Z1951,Z6104,Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R Z6800 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z509 u73 73),Z4818,Z7591,(R Z509 u73 73)⟩,⟨Z1377,Z5563,Z1377,Z1377⟩,⟨(R u57 Z2086 57),Z6274,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7072,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R Z697 u6 6),Z5071,Z7735,(R Z697 u6 6)⟩,⟨(R u32 Z1579 32),Z5738,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2286 112),Z6430,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3326,Z7207,Z3326,Z3326⟩⟩,⟨⟨Z971,Z5260,(R Z7836 u125 125),Z971⟩,⟨(R (R Z1787 u3 3) u33 33),Z5836,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2457 48),Z6636,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3542,Z7357,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3614,Z7363,(R u65 Z23 65)⟩,⟨(R Z985 u81 81),Z5266,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1798,Z5852,Z1798,Z1798⟩,⟨(R u48 Z2471 48),(R Z6643 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u70 Z296 70),Z3860,Z7493,(R u70 Z296 70)⟩,⟨Z1164,Z5403,Z1164,Z1164⟩,⟨(R u70 Z1959 70),Z6116,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R Z2731 u125 125),(R Z6806 u68 68),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z522,Z4860,Z7597,Z522⟩,⟨(R u123 Z1395 123),Z5572,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6284 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3066,Z7085,Z3066,Z3066⟩⟩,⟨⟨(R u70 Z714 70),Z5083,Z7741,(R u70 Z714 70)⟩,⟨(R u96 Z1601 96),Z5744,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2305,(R Z6440 u122 122),Z2305,Z2305⟩,⟨Z3335,Z7217,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7394 u125 125),(R u65 Z70 65)⟩,⟨Z1028,(R Z5308 u120 120),Z1028,Z1028⟩,⟨Z1834,(R Z5871 u120 120),Z1834,Z1834⟩,⟨(R u113 Z2506 113),(R Z6692 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z334,Z3884,Z7523,Z334⟩,⟨Z1192,Z5429,Z1192,Z1192⟩,⟨Z1991,Z6152,Z1991,Z1991⟩,⟨(R Z2786 u120 120),(R (R Z6828 u68 68) u125 125),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z559 u73 73),Z4911,(R Z7617 u125 125),(R Z559 u73 73)⟩,⟨(R u96 Z1445 96),Z5616,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2180,Z6324,Z2180,Z2180⟩,⟨(R u57 Z3118 57),Z7112,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z765,(R Z5144 u120 120),(R Z7765 u125 125),Z765⟩,⟨(R u96 Z1643 96),Z5766,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2343,(R Z6482 u122 122),Z2343,Z2343⟩,⟨Z3399,(R Z7271 u125 125),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z161,Z3719,(R Z7431 u122 122),Z161⟩,⟨Z1076,Z5342,Z1076,Z1076⟩,⟨Z1871,(R Z5970 u68 68),Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R Z6750 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z377 u6 6),Z4584,Z7541,(R Z377 u6 6)⟩,⟨(R u96 Z1232 96),Z5486,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z6196,Z2018,Z2018⟩,⟨(R Z2836 u120 120),(R (R Z6860 u68 68) u122 122),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z616 u68 68),Z5002,Z7652,(R Z616 u68 68)⟩,⟨(R u89 Z1503 89),Z5671,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u123 Z2223 123),Z6364,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R Z3208 u125 125),(R Z7149 u122 122),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z894,(R Z5188 u120 120),(R Z7786 u125 125),Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5788,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),(R Z6568 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3454,Z7303,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3813,(R Z7467 u125 125),(R u70 Z277 70)⟩,⟨(R u70 Z1127 70),Z5374,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1920,(R Z6006 u68 68),Z1920,Z1920⟩,⟨Z2668,(R Z6784 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R Z484 u9 9),Z4757,(R (R Z7565 u122 122) u125 125),(R Z484 u9 9)⟩,⟨Z1333,Z5540,Z1333,Z1333⟩,⟨(R u48 Z2045 48),Z6244,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2956 57),(R (R (R Z6882 u68 68) u122 122) u125 125),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z666 u73 73),Z5060,Z7673,(R Z666 u73 73)⟩,⟨(R u96 Z1549 96),Z5715,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6404,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7178,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z934 u81 81),Z5229,(R (R Z7816 u122 122) u125 125),(R Z934 u81 81)⟩,⟨Z1754,(R Z5819 u120 120),Z1754,Z1754⟩,⟨(R u112 Z2428 112),Z6604,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3510,(R Z7329 u122 122),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3618,(R Z7367 u122 122),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z992,Z5276,Z992,Z992⟩,⟨Z1809,(R Z5857 u120 120),Z1809,Z1809⟩,⟨(R u112 Z2475 112),(R Z6651 u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z300,Z3864,(R Z7498 u122 122),Z300⟩,⟨Z1175,(R Z5408 u120 120),Z1175,Z1175⟩,⟨Z1967,Z6124,Z1967,Z1967⟩,⟨Z2750,(R Z6811 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4865,Z7601,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1400 89),Z5576,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2144,Z6296,Z2144,Z2144⟩,⟨Z3078,Z7089,Z3078,Z3078⟩⟩,⟨⟨Z735,Z5110,(R Z7745 u122 122),Z735⟩,⟨(R u96 Z1605 96),(R Z5748 u120 120),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2313,Z6456,Z2313,Z2313⟩,⟨Z3351,(R Z7226 u125 125),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,Z7403,(R u65 Z127 65)⟩,⟨(R Z1039 u68 68),Z5313,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1846,Z5918,Z1846,Z1846⟩,⟨(R u113 Z2513 113),(R Z6731 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z344,Z4124,Z7527,Z344⟩,⟨Z1196,Z5459,Z1196,Z1196⟩,⟨Z1996,(R Z6160 u122 122),Z1996,Z1996⟩,⟨Z2797,(R Z6844 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R Z564 u73 73),Z4927,(R Z7622 u125 125),(R Z564 u73 73)⟩,⟨(R u96 Z1452 96),Z5637,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2186 u122 122),Z6332,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3164,(R Z7117 u125 125),Z3164,Z3164⟩⟩,⟨⟨Z774,Z5152,Z7771,Z774⟩,⟨(R u96 Z1647 96),Z5773,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2347 u125 125),Z6534,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,(R Z7275 u122 122),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3758,Z7446,(R Z165 u3 3)⟩,⟨Z1088,Z5358,Z1088,Z1088⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5978 u68 68),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2614 113),(R Z6756 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 Z383 70),Z4704,Z7546,(R u70 Z383 70)⟩,⟨(R u96 Z1244 96),(R Z5504 u120 120),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2022,Z6206,Z2022,Z2022⟩,⟨Z2853,(R Z6865 u68 68),Z2853,Z2853⟩⟩,⟨⟨Z622,Z5014,Z7656,Z622⟩,⟨(R u32 Z1521 32),Z5697,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2228,Z6372,Z2228,Z2228⟩,⟨(R Z3233 u59 59),Z7154,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5193,(R Z7793 u125 125),(R (R Z906 u17 17) u50 50)⟩,⟨Z1712,Z5795,Z1712,Z1712⟩,⟨(R u112 Z2388 112),Z6576,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3465,Z7308,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3823,Z7475,(R u70 Z284 70)⟩,⟨(R u70 Z1133 70),Z5379,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1925,(R Z6014 u68 68),Z1925,Z1925⟩,⟨(R Z2675 u120 120),(R (R Z6792 u68 68) u125 125),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z501,Z4773,Z7571,Z501⟩,⟨(R u89 Z1339 89),Z5548,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2058 112),Z6256,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,(R Z7052 u125 125),Z2965,Z2965⟩⟩,⟨⟨Z671,Z5064,(R Z7679 u122 122),Z671⟩,⟨(R u96 Z1559 96),Z5723,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z6416,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3319,Z7193,Z3319,Z3319⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5236,Z7823,(R (R Z958 u17 17) u51 51)⟩,⟨Z1760,Z5827,Z1760,Z1760⟩,⟨(R u112 Z2432 112),Z6616,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3521,Z7335,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7376 u125 125),(R u1 Z39 1)⟩,⟨Z1001,(R Z5288 u120 120),Z1001,Z1001⟩,⟨Z1815,(R Z5863 u120 120),Z1815,Z1815⟩,⟨(R u112 Z2479 112),(R Z6662 u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z320,Z3874,Z7504,Z320⟩,⟨Z1181,(R Z5412 u120 120),Z1181,Z1181⟩,⟨Z1971,Z6136,Z1971,Z1971⟩,⟨Z2769,(R (R Z6817 u68 68) u125 125),Z2769,Z2769⟩⟩,⟨⟨Z545,(R Z4879 u120 120),Z7607,Z545⟩,⟨(R u32 Z1419 32),(R Z5582 u120 120),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2159,Z6304,Z2159,Z2159⟩,⟨(R Z3104 u122 122),Z7100,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z740,Z5127,(R Z7753 u125 125),Z740⟩,⟨(R u32 Z1627 32),Z5752,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2326,Z6464,Z2326,Z2326⟩,⟨Z3384,(R Z7237 u125 125),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3670,(R Z7410 u125 125),(R Z139 u68 68)⟩,⟨Z1044,Z5330,Z1044,Z1044⟩,⟨Z1856,Z5938,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z6738 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z348,Z4216,Z7532,Z348⟩,⟨Z1200,Z5464,Z1200,Z1200⟩,⟨Z2006,Z6174,Z2006,Z2006⟩,⟨Z2827,(R Z6849 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z586,Z4942,(R Z7629 u125 125),Z586⟩,⟨Z1466,(R Z5647 u120 120),Z1466,Z1466⟩,⟨Z2198,(R Z6340 u122 122),Z2198,Z2198⟩,⟨Z3176,Z7138,Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5167,Z7776,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5777,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),Z6544,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3434,(R Z7284 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3762,Z7453,(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1094 u81 81),Z5363,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1900,(R Z5990 u68 68),Z1900,Z1900⟩,⟨Z2628,(R (R Z6763 u68 68) u125 125),Z2628,Z2628⟩⟩,⟨⟨Z470,Z4732,(R Z7551 u125 125),Z470⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5511,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2027,Z6216,Z2027,Z2027⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z6870 u68 68),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5034,Z7661,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),(R Z5702 u120 120),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u123 Z2234 123),Z6384,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u123 Z3255 123),Z7159,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z922,Z5208,(R Z7802 u125 125),Z922⟩,⟨(R (R Z1735 u33 33) u50 50),Z5809,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6584,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,Z7313,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3828,(R Z7480 u122 122),(R u70 Z288 70)⟩,⟨Z1139,Z5388,Z1139,Z1139⟩,⟨(R Z1946 u6 6),(R (R Z6026 u68 68) u125 125),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R Z2679 u120 120),(R Z6797 u68 68),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z506 u73 73),Z4789,(R Z7577 u125 125),(R Z506 u73 73)⟩,⟨(R Z1359 u122 122),Z5560,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2071 112),Z6264,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3044 123),(R Z7065 u122 122),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z693 u6 6),Z5068,(R (R Z7686 u122 122) u125 125),(R Z693 u6 6)⟩,⟨(R u32 Z1575 32),Z5729,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2280 112),Z6424,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3323,Z7202,Z3323,Z3323⟩⟩,⟨⟨Z967,Z5253,(R Z7829 u125 125),Z967⟩,⟨Z1765,(R Z5832 u120 120),Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R Z6628 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3528,Z7353,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3642,(R Z7385 u122 122),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1017,(R Z5303 u120 120),Z1017,Z1017⟩,⟨Z1822,Z5867,Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z6676,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3878,Z7508,(R (R Z326 u3 3) u5 5)⟩,⟨Z1187,Z5416,Z1187,Z1187⟩,⟨Z1983,Z6144,Z1983,Z1983⟩,⟨(R Z2781 u120 120),(R Z6823 u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z555,Z4903,Z7612,Z555⟩,⟨(R u32 Z1431 32),Z5597,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2167,Z6316,Z2167,Z2167⟩,⟨(R u57 Z3111 57),Z7108,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z748,Z5139,(R Z7758 u125 125),Z748⟩,⟨(R u32 Z1632 32),Z5759,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2334,Z6472,Z2334,Z2334⟩,⟨Z3393,(R Z7256 u125 125),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z157,Z3680,Z7425,Z157⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z5336 u120 120),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1867 u68 68),(R Z5960 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2558 113),(R Z6742 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z352,Z4512,(R Z7536 u122 122),Z352⟩,⟨(R u32 Z1218 32),Z5476,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z6184,Z2014,Z2014⟩,⟨Z2832,(R (R Z6855 u68 68) u125 125),Z2832,Z2832⟩⟩,⟨⟨Z595,Z4981,Z7646,Z595⟩,⟨Z1486,Z5652,Z1486,Z1486⟩,⟨(R Z2214 u59 59),Z6352,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3184,(R Z7142 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5183 u120 120),(R Z7781 u125 125),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),(R Z5784 u120 120),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),Z6556,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3445,(R (R Z7291 u122 122) u125 125),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3794,Z7457,(R u65 Z237 65)⟩,⟨(R Z1119 u6 6),Z5370,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1911,(R Z5998 u68 68),Z1911,Z1911⟩,⟨Z2648,(R Z6771 u68 68),Z2648,Z2648⟩⟩,⟨⟨Z478,Z4741,(R Z7558 u122 122),Z478⟩,⟨Z1324,Z5534,Z1324,Z1324⟩,⟨(R u48 Z2038 48),(R Z6230 u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2949 57),(R (R Z6875 u68 68) u122 122),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z652,Z5056,Z7667,Z652⟩,⟨(R u32 Z1535 32),Z5709,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),(R Z6392 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7166 u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z930 u81 81),Z5220,Z7808,(R Z930 u81 81)⟩,⟨Z1750,(R Z5813 u120 120),Z1750,Z1750⟩,⟨(R u48 Z2408 48),(R Z6592 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3501,Z7322,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3832,(R (R Z7487 u122 122) u125 125),(R u70 Z292 70)⟩,⟨Z1148,Z5394,Z1148,Z1148⟩,⟨(R u70 Z1954 70),Z6108,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u113 Z2714 113),(R Z6801 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z510 u73 73),Z4820,Z7592,(R Z510 u73 73)⟩,⟨(R u89 Z1388 89),Z5564,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u57 Z2089 57),Z6276,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u123 (R Z3048 u121 121) 123),Z7073,(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R u70 Z702 70),Z5072,Z7736,(R u70 Z702 70)⟩,⟨(R u32 Z1580 32),(R Z5739 u120 120),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),Z6432,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3327,Z7208,Z3327,Z3327⟩⟩,⟨⟨Z972,Z5262,(R Z7837 u122 122),Z972⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5837,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6638,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3564,Z7358,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41909 ok41909)
