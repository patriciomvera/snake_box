import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s20138 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7822347307946563190800) (lf 2113540) (lf 2113540)) (node (lf 130304812884133) (lf 9298059819944828796958) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448521) (lf 129751499767816) (lf 14027448521) (lf 14027448521)) (lf 8523800663)) (node (node (lf 1171471) (lf 7600842268271616311320) (lf 1171471) (lf 1171471)) (node (lf 12416639143) (lf 9372080988917983051816) (lf 12416639143) (lf 12416639143)) (node (lf 8120901657) (lf 7748524301755060109326) (lf 8120901657) (lf 8120901657)) (lf 3244301)) (node (node (lf 31337759285257) (lf 7600770212876601507868) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 1319041) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 7748380198661611896868) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 8191210140627843072142) (lf 8855401011470265925660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512009) (lf 909818394999078950) (lf 13490512009) (lf 13490512009)) (lf 68726792233005) (lf 3383707))) (node (node (node (lf 1220741) (lf 6862891440528599253016) (lf 1220741) (lf 1220741)) (node (lf 855780697969049742) (lf 9371909846634584522782) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14631485651) (lf 1062930883167813644) (lf 14631485651) (lf 14631485651)) (lf 17114554555)) (node (node (lf 9346855575561) (lf 7822239225953552613400) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 9298086850338686091310) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 693635714394570772) (lf 121510733439179) (lf 121510733439179)) (lf 3408153)) (node (node (lf 1270064574955225115) (lf 8043537106642709839900) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1056817) (lf 88521021014028) (lf 1056817) (lf 1056817)) (node (lf 1827033) (lf 111061815083046) (lf 1827033) (lf 1827033)) (lf 3359055)) (node (node (lf 99517413499013) (lf 7600815249972386922526) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 1071965573770756166) (lf 120410416455883) (lf 120410416455883)) (lf 132507192090799) (lf 6198808649475800924176))) (node (node (node (lf 40133315338245) (lf 7600770210677578252312) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879702697) (lf 8043591156435308150824) (lf 11879702697) (lf 11879702697)) (node (lf 14832803989) (lf 1071972167417741324) (lf 14832803989) (lf 14832803989)) (lf 17114718431)) (node (node (lf 10182836931263069331460) (lf 8855337958876459368472) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1532059) (lf 9150548930943806783542) (lf 1532059) (lf 1532059)) (node (lf 6241820749) (lf 7748542319452104507412) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 1286173) (lf 6863008536317934354460) (lf 1286173) (lf 1286173)) (node (lf 14295834757) (lf 891801246435426318) (lf 14295834757) (lf 14295834757)) (node (lf 16040911047) (lf 127557442535506) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 100617059360903) (lf 7600842271570151194654) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906513101) (lf 945830694041518088) (lf 15906513101) (lf 15906513101)) (lf 9372026984762365821102) (lf 7895918111459421437968))) (node (node (node (lf 7379454317793767399558) (lf 7822176175558769311768) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11363464596172608667668) (lf 8043681228427855724584) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 122609976533143) (lf 7748371179367729233934) (lf 122609976533143) (lf 122609976533143)) (lf 3227907)) (node (node (lf 1252030385236410391) (lf 8855401009271242670104) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685058221) (lf 9298113886230101524552) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 90170288537626) (lf 6376087639) (lf 6376087639)) (lf 3359023)) (node (node (lf 17044242358287) (lf 7822320292945868685340) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023060679) (lf 891801246972297238) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 1044950570190569554) (lf 136905372803273) (lf 136905372803273)) (lf 3375481)) (node (node (lf 92919941079177) (lf 9371765731446508404766) (lf 92919941079177) (lf 92919941079177)) (node (lf 122609439662223) (lf 6051207670890045292552) (lf 122609439662223) (lf 122609439662223)) (lf 974931) (lf 7600842263873569800208)))) (node (node (node (node (lf 9262121092) (lf 9298086833846011674640) (lf 9262121092) (lf 9262121092)) (node (lf 129754989961380) (lf 7822347315643144585246) (lf 129754989961380) (lf 129754989961380)) (node (lf 14027432081) (lf 1044909888260341768) (lf 14027432081) (lf 14027432081)) (lf 2039929)) (node (node (lf 43433863667727) (lf 8855220865286147522584) (lf 43433863667727) (lf 43433863667727)) (node (lf 855785096552431766) (lf 9298122878036193493036) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384921) (lf 8560235084195285319694) (lf 14564384921) (lf 14564384921)) (lf 3244303)) (node (node (lf 84122774184073) (lf 8855148809891132719132) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325179) (lf 725162012505718792) (lf 17114325179) (lf 17114325179)) (node (lf 778333) (lf 115459727441956) (lf 778333) (lf 778333)) (lf 3457353)) (node (node (lf 270361) (lf 9150566931048665137180) (lf 270361) (lf 270361)) (node (lf 119310502125705) (lf 1071947981584711718) (lf 119310502125705) (lf 119310502125705)) (lf 139104127393965) (lf 5829855753602429288464))) (node (node (node (lf 11208302727) (lf 7895909108658213191704) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 9371927861033094037534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531274456545771540) (lf 1062939679260966924) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 139654889947322)) (node (node (lf 82209907429036952849072136) (lf 9150404799263056248856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 9298122879135705120814) (lf 12416622745) (lf 12416622745)) (node (lf 14967070923) (lf 8560027921910960783380) (lf 14967070923) (lf 14967070923)) (lf 3522841)) (node (node (lf 102815008792731) (lf 7600833263271384809500) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 1318924) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 8781541983078813581350) (lf 1810641) (lf 1810641)) (lf 3424597)) (node (node (lf 98967590576260) (lf 8855193846986918133790) (lf 98967590576260) (lf 98967590576260)) (node (lf 981897982156300426) (lf 1071967772794011722) (lf 981897982156300426) (lf 981897982156300426)) (lf 140203907735759) (lf 7600761199080276983824))) (node (node (node (lf 40134926016521) (lf 8855148807692109463576) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686289) (lf 7822239234749645635624) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 7748299121773691174926) (lf 52232641470487) (lf 52232641470487)) (lf 2105473)) (node (node (lf 99516339626117) (lf 7600977376260437671960) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124061) (lf 8855337977568157040698) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 7453223278585886048278) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 33537051025421) (lf 8043600157037493141532) (lf 33537051025421) (lf 33537051025421)) (node (lf 13691846788) (lf 1071945231530573838) (lf 13691846788) (lf 13691846788)) (node (lf 66528037642313) (lf 129757942218856) (lf 66528037642313) (lf 66528037642313)) (lf 3342697)) (node (node (lf 1035923583082487942) (lf 9297942726354516951070) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 43435743043599) (lf 6124958618387998687240) (lf 43435743043599) (lf 43435743043599)) (lf 111225898279995991998988336) (lf 7379454313390888255504))) (node (node (node (lf 13624369291) (lf 9150341748868272947224) (lf 13624369291) (lf 13624369291)) (node (lf 12685058213) (lf 9371846801737359360040) (lf 12685058213) (lf 12685058213)) (node (lf 972895731106496662) (lf 7305658328797149446158) (lf 972895731106496662) (lf 972895731106496662)) (lf 3293443)) (node (node (lf 118208171548823) (lf 9298140881439586730008) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 8855392031758801862734) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 108861986488346) (lf 6376054863) (lf 6376054863)) (lf 3359031)) (node (node (lf 52228882915343) (lf 9298059818845317169180) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350214) (lf 10805788698) (lf 963883583378350214) (lf 963883583378350214)) (lf 1117024664621465800) (lf 3506553)) (node (node (lf 128104447402121) (lf 7822257243650597011486) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781587041621250719886) (lf 6125012661583527231496) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980287669) (lf 9297942718657935556624)))) (node (node (node (node (lf 2483101701) (lf 9371900831738748370960) (lf 2483101701) (lf 2483101701)) (node (lf 34637770711055) (lf 9150512888952648220702) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 9529573388) (lf 1728595) (lf 1728595)) (lf 13872528070709319761976)) (node (node (lf 113811198697611) (lf 6715425574329711493144) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655833) (lf 7600959373956556062766) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1044913186795225102) (lf 16711885001) (lf 16711885001)) (lf 3522833)) (node (node (lf 7969822190145161576584) (lf 6420223628153316507676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819226783) (lf 891801246032773128) (lf 12819226783) (lf 12819226783)) (node (lf 1056861) (lf 7748524313849688014884) (lf 1056861) (lf 1056861)) (lf 3195211)) (node (node (lf 1319065) (lf 9372026939125384740892) (lf 1319065) (lf 1319065)) (node (lf 14564270217) (lf 17248698450) (lf 14564270217) (lf 14564270217)) (lf 1135037413930401964) (lf 7379382255796850196496))) (node (node (node (lf 13355835527) (lf 6198817661073102192664) (lf 13355835527) (lf 13355835527)) (node (lf 3288719401) (lf 7600842277067709333544) (lf 3288719401) (lf 3288719401)) (node (lf 14832804051) (lf 15972810764) (lf 14832804051) (lf 14832804051)) (lf 1711438235534458972)) (node (node (lf 936836693155233928) (lf 7600896311467144855576) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16711622809) (lf 8043618185729653817398) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 8560036929110215540756) (lf 14698569883) (lf 14698569883)) (lf 3375389)) (node (node (lf 120409073885339) (lf 7600842270470639566876) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548465) (lf 141301337702412) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 129755660517446) (lf 1777825) (lf 1777825)) (lf 3359067)) (node (node (lf 161631833489447) (lf 7379472335485979164702) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 1071984265468428392) (lf 1679437) (lf 1679437)) (lf 140203773485231) (lf 8855139796094808195088))) (node (node (node (lf 9740205152083657170948) (lf 6346436649659320827928) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174686353) (lf 9297978760649094119464) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907479) (lf 82472901722126) (lf 65427317907479) (lf 65427317907479)) (lf 1056881)) (node (node (lf 954862087519273109) (lf 8043708241229526974488) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8389107765) (lf 9150566947541339553850) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 747680009434742806) (lf 16980353243) (lf 16980353243)) (lf 3326247)) (node (node (lf 85837127537679366701088780) (lf 7527109337371195686940) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834058006599) (lf 10805739540) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621357445551554600) (lf 15838658668) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342703)) (node (node (lf 22542605918217) (lf 7379517371482252951582) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300615) (lf 8781289765007005958152) (lf 114912858300615) (lf 114912858300615)) (lf 132507192107185) (lf 8043537100045640073232))) (node (node (node (lf 24740957921293) (lf 7379472332187444281368) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482917) (lf 9298086847040151207976) (lf 1482917) (lf 1482917)) (node (lf 5973401685) (lf 8781397854696597929998) (lf 5973401685) (lf 5973401685)) (lf 3416479)) (node (node (lf 118209782210711) (lf 6198817663272125448220) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341807) (lf 9371909876321398472788) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 129752707727386) (lf 6375989279) (lf 6375989279)) (lf 3375425)) (node (node (lf 86441664369572614550798358) (lf 7896134290838605381660) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 747687708901818404) (lf 1646665) (lf 1646665)) (lf 1941739) (lf 3375485)) (node (node (lf 8560081976655523119240) (lf 9297996769550045495326) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712209) (lf 7748371176069194350600) (lf 1712209) (lf 1712209)) (lf 16913170612) (lf 8043618164838932889616)))) (node (node (node (node (lf 10000343173) (lf 6198808653873847435288) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221927) (lf 8043735266125826129950) (lf 131403519221927) (lf 131403519221927)) (node (lf 120410953392339) (lf 747678904554258444) (lf 120410953392339) (lf 120410953392339)) (lf 17114833083)) (node (node (lf 7600842263877932630150) (lf 6863008534118911098904) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825541145) (lf 7822347324439237607470) (lf 3825541145) (lf 3825541145)) (node (lf 51133398278171) (lf 82473304375316) (lf 51133398278171) (lf 51133398278171)) (lf 3227927)) (node (node (lf 50029859676187) (lf 7379454319987958022172) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 88520215609356) (lf 516145) (lf 516145)) (node (lf 1056849) (lf 8560199067492894195748) (lf 1056849) (lf 1056849)) (lf 3375437)) (node (node (lf 1315075283132653572) (lf 6715371534432717832222) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1486237360290627659) (lf 1319030) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 62129856700463) (lf 7895891089861657165840))) (node (node (node (lf 7305658333200028598407) (lf 6715326495137909162008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288670225) (lf 7379508369780556333096) (lf 3288670225) (lf 3288670225)) (node (lf 14295916693) (lf 108859570569228) (lf 14295916693) (lf 14295916693)) (lf 2072813)) (node (node (lf 15944596496389) (lf 7600959361861928157208) (lf 15944596496389) (lf 15944596496389)) (node (lf 1548475) (lf 7896161326730020814902) (lf 1548475) (lf 1548475)) (node (lf 6241869909) (lf 130851816718356) (lf 6241869909) (lf 6241869909)) (lf 3359007)) (node (node (lf 981871590655615114) (lf 8855220867485170778140) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2105529) (lf 725160913396727822) (lf 2105529) (lf 2105529)) (node (lf 1917158) (lf 127556905664586) (lf 1917158) (lf 1917158)) (lf 3408225)) (node (node (lf 127005338443943) (lf 8855211861385427648542) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027432139) (lf 666607512983797768) (lf 14027432139) (lf 14027432139)) (lf 131407143362735) (lf 6862900443329807499280))) (node (node (node (lf 6198790635083801870468) (lf 6862945483724127797272) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1491124) (lf 7527172394363048755240) (lf 1491124) (lf 1491124)) (node (lf 119311441649815) (lf 7453178238191565750286) (lf 119311441649815) (lf 119311441649815)) (lf 2105585)) (node (node (lf 30238650343447) (lf 9371873814539030609944) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 9298086864632337252424) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 127553416003606) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 8117414157133615939732) (lf 9150422815860589019164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 179226167328839) (lf 1071945231933227028) (lf 179226167328839) (lf 179226167328839)) (node (lf 132506789404841) (lf 1071965570885075014) (lf 132506789404841) (lf 132506789404841)) (lf 3482023)) (node (node (lf 89464347826477860678582280) (lf 8043600158137004769310) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 122609439695047) (lf 81372987424776) (lf 122609439695047) (lf 122609439695047)) (lf 9445818464107210014896) (lf 7600833256674315042832))) (node (node (node (lf 42334217805837) (lf 6715398552731947221016) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161687) (lf 8855401018067335692328) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973385289) (lf 127552879132686) (lf 5973385289) (lf 5973385289)) (lf 3547567)) (node (node (lf 963870386017198214) (lf 6715326497336932417564) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228309023) (lf 9372081014206750490710) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 945840592062660634) (lf 17114587355) (lf 17114587355)) (lf 3506497)) (node (node (lf 7010483411371519295630) (lf 8043735265026314502172) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12101532535098593320968) (lf 1044925284308811812) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1925323) (lf 3473789)) (node (node (lf 1417261) (lf 7896107270340352737310) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 108860778528776) (lf 7583965257) (lf 7583965257)) (lf 8121147447) (lf 8855337954478412857360))))) (node (node (node (node (node (lf 1106053) (lf 7896134284241535614992) (lf 1106053) (lf 1106053)) (node (lf 103365905588388) (lf 7600977379558972555294) (lf 103365905588388) (lf 103365905588388)) (node (lf 16174948559) (lf 130851011411976) (lf 16174948559) (lf 16174948559)) (lf 8523800631)) (node (node (lf 25840603766799) (lf 7822203197156533583896) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639127) (lf 8043618180232095678508) (lf 12416639127) (lf 12416639127)) (node (lf 14564384981) (lf 891790799464349710) (lf 14564384981) (lf 14564384981)) (lf 3293453)) (node (node (lf 84628054252200188107210772) (lf 7822131141761518780444) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 88519812939784) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 747687706016137252) (lf 17114587343) (lf 17114587343)) (lf 3260743)) (node (node (lf 1318945) (lf 9298122869240100470812) (lf 1318945) (lf 1318945)) (node (lf 128107132035271) (lf 945847192018108454) (lf 128107132035271) (lf 128107132035271)) (lf 1639371844329504812) (lf 3441023))) (node (node (node (lf 1351813) (lf 7379400274593406222360) (lf 1351813) (lf 1351813)) (node (lf 1071961176731410598) (lf 8855419026968287068190) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 81371779465228) (lf 1744981) (lf 1744981)) (lf 15772377275)) (node (node (lf 26939175854089) (lf 7896026202248525037592) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639129) (lf 7896161322331974303790) (lf 12416639129) (lf 12416639129)) (node (lf 14832853203) (lf 6125057704176870785044) (lf 14832853203) (lf 14832853203)) (lf 3424537)) (node (node (lf 1270064576834273307) (lf 9150341751067296202780) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 96718788214909369626001440) (lf 90170758299660) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 115459861659686) (lf 1827025) (lf 1827025)) (lf 3277139)) (node (node (lf 98967590600869) (lf 7822176178857304195102) (lf 98967590600869) (lf 98967590600869)) (node (lf 113813212455051) (lf 108862456643654) (lf 113813212455051) (lf 113813212455051)) (lf 140203907735783) (lf 6420169578360718196752))) (node (node (node (lf 40133852209157) (lf 7822131139562495524888) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879702673) (lf 9150395800859894513704) (lf 11879702673) (lf 11879702673)) (node (lf 1745045) (lf 130849803452428) (lf 1745045) (lf 1745045)) (lf 17114718399)) (node (node (lf 10182981059645553156100) (lf 9150485864056349065240) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1548349) (lf 9371909859828724056118) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1044916485330108436) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 15944730714125) (lf 7600878299267658596380) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867525) (lf 909815644944941070) (lf 14295867525) (lf 14295867525)) (node (lf 16040911015) (lf 129756465823826) (lf 16040911015) (lf 16040911015)) (lf 3539297)) (node (node (lf 127005875364007) (lf 7822203200455068467230) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472298815690) (lf 1044909887320064008) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 9372026984762097385646) (lf 8043492064049366286352))) (node (node (node (lf 7379454317793767399556) (lf 7895963151853741735960) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11363464596172608667668) (lf 8855337967672552390696) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 999917878962176198) (lf 8560027918612425900046) (lf 999917878962176198) (lf 999917878962176198)) (lf 3252619)) (node (node (lf 1252047977422454807) (lf 9150548914451132366872) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685058205) (lf 9298122893429356281928) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 7748371185964799000602) (lf 6376087631) (lf 6376087631)) (lf 3506479)) (node (node (lf 34636696870935) (lf 7896107269240841109532) (lf 34636696870935) (lf 34636696870935)) (node (lf 127007083520135) (lf 909815645481811990) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803241) (lf 1062964968700084306) (lf 136905372803241) (lf 136905372803241)) (lf 3408249)) (node (node (lf 128104447402149) (lf 7379535385880762466334) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532684431) (lf 6124994647185017716744) (lf 131405532684431) (lf 131405532684431)) (lf 16980582613) (lf 7822203192758487072784)))) (node (node (node (node (lf 1089541) (lf 7896161305839299887120) (lf 1089541) (lf 1089541)) (node (lf 1062952877965025444) (lf 7896134291938117009438) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948553) (lf 1071931486024613896) (lf 16174948553) (lf 16174948553)) (lf 66528440295481)) (node (node (lf 1216014783430770703) (lf 9150368770466037219352) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515577) (lf 7896026214343152943150) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 8707809036785230168078) (lf 14564368585) (lf 14564368585)) (lf 3440913)) (node (node (lf 6789122479188201341064) (lf 9150296715071022415900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819292335) (lf 738678858701897736) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 130852890460196) (lf 778329) (lf 778329)) (lf 3490121)) (node (node (lf 270353) (lf 9298140883638609985564) (lf 270353) (lf 270353)) (node (lf 128106595147913) (lf 13288874054) (lf 128106595147913) (lf 128106595147913)) (lf 1135039063399416012) (lf 6198790635077291409424))) (node (node (node (lf 13355786375) (lf 8043483061248158040088) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 9298239963929923944478) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1531274456747122708) (lf 891803990382395404) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 138554170359994)) (node (node (lf 82209907429036952849055752) (lf 9297978751853001097240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 9298239972726016966702) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 738671710668357652) (lf 14967070875) (lf 14967070875)) (lf 3195163)) (node (node (lf 120407194837147) (lf 7895981168451274506268) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564833) (lf 108862456250380) (lf 1564833) (lf 1564833)) (node (lf 1810593) (lf 111063962566726) (lf 1810593) (lf 1810593)) (lf 3473749)) (node (node (lf 1368103) (lf 9150341752166807830558) (lf 1368103) (lf 1368103)) (node (lf 1053955576194228362) (lf 111061479899210) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 140203907735727) (lf 7822122127965194256400))) (node (node (node (lf 40134926082057) (lf 9150296712871999160344) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686381) (lf 7896026211044618059816) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003847) (lf 8781316789903305113614) (lf 65426781003847) (lf 65426781003847)) (lf 1056895)) (node (node (lf 117110136348821) (lf 7896125281440327368728) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107771) (lf 8043699252721969889338) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 7305658333195195957270) (lf 8389369885) (lf 8389369885)) (lf 3227943)) (node (node (lf 51129237069837) (lf 8855256896282189807644) (lf 51129237069837) (lf 51129237069837)) (node (lf 14228717700) (lf 88520216461326) (lf 14228717700) (lf 14228717700)) (node (lf 66528037642281) (lf 130857453863016) (lf 66528037642281) (lf 66528037642281)) (lf 3244397)) (node (node (lf 1035927981128999046) (lf 9371729702649489375262) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 61028197556239) (lf 7305550239107557474312) (lf 61028197556239) (lf 61028197556239)) (lf 111225898279995991730552880) (lf 7600815242275805528080))) (node (node (node (lf 111061010333835) (lf 9297915701458217795608) (lf 111061010333835) (lf 111061010333835)) (node (lf 12685058197) (lf 7822347321140702724136) (lf 12685058197) (lf 12685058197)) (node (lf 999917878962077846) (lf 7453232281387094294542) (lf 999917878962077846) (lf 999917878962077846)) (lf 3318163)) (node (node (lf 100615582834823) (lf 9298239960631389061144) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091037) (lf 9298239990318203011150) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 111061009776666) (lf 8523604055) (lf 8523604055)) (lf 3522871)) (node (node (lf 52231030431771) (lf 7600977378459460927516) (lf 52231030431771) (lf 52231030431771)) (node (lf 1035941177416278150) (lf 891801247240732698) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1117024664621465768) (lf 3539321)) (node (node (lf 128104447385737) (lf 8043618172535514284062) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 84671522357256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16913465556) (lf 7822239221555506102288)))) (node (node (node (node (lf 1409392645) (lf 9298122862643030704144) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 9298086841542593069086) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033618231379) (lf 945833992576417804) (lf 50033618231379) (lf 50033618231379)) (lf 16712016089)) (node (node (lf 113810124955783) (lf 7379508360984463310872) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639543) (lf 8855337970971087274030) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 1071934784559497230) (lf 14564270233) (lf 14564270233)) (lf 3178773)) (node (node (lf 7969822190145161560200) (lf 6641584557038233780252) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325167) (lf 909815644542287880) (lf 17114325167) (lf 17114325167)) (node (lf 729169) (lf 8781541981979301953572) (lf 729169) (lf 729169)) (lf 3244363)) (node (node (lf 1319057) (lf 9372080982320913285148) (lf 1319057) (lf 1319057)) (node (lf 15638012041) (lf 15570575464) (lf 15638012041) (lf 15638012041)) (lf 1957999) (lf 7526956208386795044880))) (node (node (node (lf 11208417415) (lf 6346391613663047041048) (lf 11208417415) (lf 11208417415)) (node (lf 3288719377) (lf 7822203205952626606120) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 966668) (lf 14832804051) (lf 14832804051)) (lf 1711438235534327868)) (node (node (lf 936845490254913678) (lf 7896044216647034552344) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1531963) (lf 9298059833138968330294) (lf 1531963) (lf 1531963)) (node (lf 14698504347) (lf 115458653700116) (lf 14698504347) (lf 14698504347)) (lf 3391773)) (node (node (lf 102815008776331) (lf 7822203199355556839452) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548449) (lf 127554154201100) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 130855172161606) (lf 1712289) (lf 1712289)) (lf 3473755)) (node (node (lf 161631833538599) (lf 7527046288075924013086) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928551710733) (lf 127554154315880) (lf 59928551710733) (lf 59928551710733)) (lf 131407411798191) (lf 9297861653864642740240))) (node (node (node (lf 110511187370119) (lf 6420223625954293252120) (lf 110511187370119) (lf 110511187370119)) (node (lf 8855234388183685070992) (lf 7822257249148155150376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65426780905495) (lf 7748308128972945932302) (lf 65426780905495) (lf 65426780905495)) (lf 2105599)) (node (node (lf 954862087250813060) (lf 8855364980474223640600) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4094009373) (lf 9298140900131284402234) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 108861718052886) (lf 14832853149) (lf 14832853149)) (lf 3424553)) (node (node (lf 85837127663781805736280084) (lf 7822257242551085383708) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468220762757857351) (lf 891801246838079508) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361843598065704) (lf 15972876398) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375473)) (node (node (lf 57727112241189) (lf 7600878300367170224158) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 5534689829625983565832) (lf 114912858300559) (lf 114912858300559)) (lf 132507191877809) (lf 8855193839290336739344))) (node (node (node (lf 42333143965709) (lf 7527046284777389129752) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482901) (lf 7896161319033439420456) (lf 1482901) (lf 1482901)) (node (lf 5973401673) (lf 108861181181966) (lf 5973401673) (lf 5973401673)) (lf 3449251)) (node (node (lf 819742003801809030) (lf 6346391615862070296604) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4228341791) (lf 8855419056655101018196) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 130852219371546) (lf 8523603999) (lf 8523603999)) (lf 3408193)) (node (node (lf 86441664369572614550765582) (lf 8043708243428550230044) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259986953) (lf 11007172644) (lf 57729259986953) (lf 57729259986953)) (lf 15906726091) (lf 3391869)) (node (node (lf 8560118005452542083208) (lf 9371783745845017919518) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465225) (lf 738665113598590984) (lf 5436465225) (lf 5436465225)) (lf 138555109834932) (lf 7600959357463881646096)))) (node (node (node (node (lf 11074084997) (lf 6346382606463792283672) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221903) (lf 8855392005370522796062) (lf 131403519221903) (lf 131403519221903)) (node (lf 119861130461395) (lf 9932275724) (lf 119861130461395) (lf 119861130461395)) (lf 16980467931)) (node (node (lf 7600842271574581174410) (lf 7379517368183718068248) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8120639529) (lf 7896134300734210031662) (lf 8120639529) (lf 8120639529)) (node (lf 51133398212635) (lf 7305586274501646270484) (lf 51133398212635) (lf 51133398212635)) (lf 3277079)) (node (node (lf 50031738724379) (lf 7600815248872875294748) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056829) (lf 88520618311692) (lf 1056829) (lf 1056829)) (node (lf 663585) (lf 909817292601770020) (lf 663585) (lf 663585)) (lf 3391821)) (node (node (lf 1315079681179164676) (lf 6862945487022662680606) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 181424653697099) (lf 2105462) (lf 181424653697099) (lf 181424653697099)) (lf 69826438094895) (lf 8855121781696298680336))) (node (node (node (lf 1122313) (lf 6862900447727854010392) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 7600869298665473605672) (lf 7583703081) (lf 7583703081)) (node (lf 1777877) (lf 1071967769371164684) (lf 1777877) (lf 1777877)) (lf 14093889002893308837950)) (node (node (lf 29139004497941) (lf 7822320290746845429784) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107355) (lf 8855392018564662329398) (lf 12685107355) (lf 12685107355)) (node (lf 6241869901) (lf 9933078548) (lf 6241869901) (lf 6241869901)) (lf 3490079)) (node (node (lf 981886983952629915) (lf 9297942725255005323292) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1450145) (lf 725162012908371982) (lf 1450145) (lf 1450145)) (node (lf 16040927463) (lf 129755928952906) (lf 16040927463) (lf 16040927463)) (lf 3440993)) (node (node (lf 100616656707719) (lf 6715398556030482104350) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306155323595) (lf 675614712372756488) (lf 130306155323595) (lf 130306155323595)) (lf 140203773255855) (lf 7379409277394614468624))) (node (node (node (lf 7379382255801213173892) (lf 7379454317788934766616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1523892) (lf 7600959370658021179432) (lf 1523892) (lf 1523892)) (node (lf 122609976631495) (lf 8781343811501069385742) (lf 122609976631495) (lf 122609976631495)) (lf 3162371)) (node (node (lf 47830836387863) (lf 7896161310237346398232) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 9371873840927309676616) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 130851950936086) (lf 14832738461) (lf 14832738461)) (lf 3440941)) (node (node (lf 990895282853224602) (lf 9297996768450533867548) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393167559) (lf 88520619114516) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 8781596046065551425610) (lf 136904835915977) (lf 136904835915977)) (lf 3506545)) (node (node (lf 89464347826477860678565896) (lf 8855256897381701435422) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 131405532717255) (lf 8559955857719852957704) (lf 131405532717255) (lf 131405532717255)) (lf 9445818464107209818288) (lf 7895981161854204739600))) (node (node (node (lf 9887652997286160605188) (lf 6862972505321892069400) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 65424633159703) (lf 9298122875837170237480) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 129751902421006) (lf 8120901717) (lf 8120901717)) (lf 3383707)) (node (node (lf 963870386419851398) (lf 6862900449926877265948) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341879) (lf 9372081028500401651824) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 1071941381629263898) (lf 14967070879) (lf 14967070879)) (lf 3522881)) (node (node (lf 8191075032088930599054) (lf 8855392004271011168284) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14027399367) (lf 11141390374) (lf 14027399367) (lf 14027399367)) (lf 1941613) (lf 3506557)) (node (node (lf 59926403915789) (lf 8043681222930297585694) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 111059801817096) (lf 5436416017) (lf 5436416017)) (lf 69827109511255) (lf 9298059812248247402512))))) (node (node (node (node (node (lf 1138821) (lf 8043708236831480463376) (lf 1138821) (lf 1138821)) (node (lf 129754184655012) (lf 7896125284738862252062) (lf 129754184655012) (lf 129754184655012)) (node (lf 14027432137) (lf 9127772168) (lf 14027432137) (lf 14027432137)) (lf 7986667575)) (node (node (lf 43432789811215) (lf 7895990173451506008088) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292327) (lf 7600977387255553949740) (lf 12819292327) (lf 12819292327)) (node (lf 14564384969) (lf 7748542316153569624078) (lf 14564384969) (lf 14564384969)) (lf 3326221)) (node (node (lf 84628054252200188107210760) (lf 7895918118056491204636) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 725157614459142152) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 108862657576996) (lf 14966972575) (lf 14966972575)) (lf 3293511)) (node (node (lf 270367) (lf 9371909845535072895004) (lf 270367) (lf 270367)) (node (lf 114912455614601) (lf 1044926383820439590) (lf 114912455614601) (lf 114912455614601)) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 9597689991) (lf 7526974227183351070744) (lf 9597689991) (lf 9597689991)) (node (lf 1071953480082833550) (lf 9150566932148176764958) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544200349672429731860) (lf 10066509836) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 139654890078426)) (node (node (lf 44531361898505) (lf 8043600154838469885976) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622839) (lf 8855392014166615818286) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 7305649324896429572116) (lf 122610245066955) (lf 122610245066955)) (lf 3473689)) (node (node (lf 1270064576834289691) (lf 9297915703657241051164) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564861) (lf 141298250317836) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 11141038118) (lf 1826977) (lf 1826977)) (lf 3375445)) (node (node (lf 94569275629700) (lf 7895963155152276619294) (lf 94569275629700) (lf 94569275629700)) (node (lf 120410416439435) (lf 945866983227408458) (lf 120410416439435) (lf 120410416439435)) (lf 132507192058063) (lf 6862891436130552741904))) (node (node (node (lf 22541666230281) (lf 7895918115857467949080) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686383) (lf 9371756729744811786280) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 81373390077966) (lf 1761367) (lf 1761367)) (lf 17114587327)) (node (node (lf 99516339658901) (lf 9298059816646293913624) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124085) (lf 9372026953419035902006) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 1071938083094380564) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 33537051025429) (lf 7822239228152575868956) (lf 33537051025429) (lf 33537051025429)) (node (lf 14228750536) (lf 945844441963970574) (lf 14228750536) (lf 14228750536)) (node (lf 15503777959) (lf 130855977467986) (lf 15503777959) (lf 15503777959)) (lf 3178857)) (node (node (lf 819750800968704134) (lf 7895990176750040891422) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1695823) (lf 74774709633032) (lf 1695823) (lf 1695823)) (lf 9372022478413690945710) (lf 6346436645261274316816))) (node (node (node (lf 10403045515) (lf 8043537104443686584344) (lf 10403045515) (lf 10403045515)) (node (lf 12416622757) (lf 9150485872852442087464) (lf 12416622757) (lf 12416622757)) (node (lf 8191327264458147414166) (lf 8781388847497343172622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260675)) (node (node (lf 1252047979033067543) (lf 9298122867041077215256) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091061) (lf 9298239987019668127816) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 738675009203240986) (lf 8523604059) (lf 8523604059)) (lf 3391797)) (node (node (lf 52228882915351) (lf 8043681221830785957916) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023109831) (lf 945844442500841494) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789159081) (lf 1071972167954841682) (lf 132506789159081) (lf 132506789159081)) (lf 3424633)) (node (node (lf 97318121824393) (lf 7527109338470707314718) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 8559964864919107715080) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980582581) (lf 7895990169053459496976)))) (node (node (node (node (lf 872488965) (lf 8855391997673941401616) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 8043708244528061857822) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 666610811518697484) (lf 14027399313) (lf 14027399313)) (lf 13872528070710259286072)) (node (node (lf 96216999387275) (lf 9297942723055982067736) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825655861) (lf 8855256906177794457646) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 8781596013080202592270) (lf 16711885013) (lf 16711885013)) (lf 3457297)) (node (node (lf 7969714099905612644488) (lf 9297870667660967264284) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819292319) (lf 747686057956655112) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 11006820388) (lf 778321) (lf 778321)) (lf 3539273)) (node (node (lf 1319071) (lf 9371927859933582409756) (lf 1319071) (lf 1319071)) (node (lf 15638077641) (lf 13557309514) (lf 15638077641) (lf 15638077641)) (lf 1135039063399415980) (lf 6346364587667236257808))) (node (node (node (lf 10134610055) (lf 8855139800492854706200) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 6641611585233067819048) (lf 1450033) (lf 1450033)) (node (lf 14564368595) (lf 13288128524) (lf 14564368595) (lf 14564368595)) (lf 139653681987770)) (node (node (lf 97316511015049) (lf 9371765728147973521432) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416524441) (lf 9372026949020989390894) (lf 12416524441) (lf 12416524441)) (node (lf 14698569931) (lf 91269397528596) (lf 14698569931) (lf 14698569931)) (lf 3244315)) (node (node (lf 102814874558603) (lf 8043555121041219354652) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105535) (lf 111061479538700) (lf 2105535) (lf 2105535)) (node (lf 1777873) (lf 115462009143366) (lf 1777873) (lf 1777873)) (lf 3490133)) (node (node (lf 30239724216359) (lf 9297915704756752678942) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173263995018) (lf 1044950573076250706) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 132507191861423) (lf 7895909104260166680592))) (node (node (node (lf 9740205143287027277828) (lf 9297870665461944008728) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879653521) (lf 8043600163634562908200) (lf 11879653521) (lf 11879653521)) (node (lf 47834326425623) (lf 666610818095415310) (lf 47834326425623) (lf 47834326425623)) (lf 1056893)) (node (node (lf 810733705035423876) (lf 7822347312344609701912) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4094074925) (lf 8043735281518988918842) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 7453232285785140805654) (lf 14832853205) (lf 14832853205)) (lf 3260711)) (node (node (lf 33537050976269) (lf 9297978754052024352796) (lf 33537050976269) (lf 33537050976269)) (node (lf 14228750468) (lf 725162013311025172) (lf 14228750468) (lf 14228750468)) (node (lf 62129453998121) (lf 15570223208) (lf 62129453998121) (lf 62129453998121)) (lf 3244399)) (node (node (lf 1035927981531652230) (lf 7379508364282998194206) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 61028197523471) (lf 7748272096877392019464) (lf 61028197523471) (lf 61028197523471)) (lf 111225898279994892218925104) (lf 7822176171160722800656))) (node (node (node (lf 15944059559941) (lf 9371702677753190219800) (lf 15944059559941) (lf 15944059559941)) (node (lf 1548469) (lf 7896134297435675148328) (lf 1548469) (lf 1548469)) (node (lf 999917328870719638) (lf 8560036925811680657422) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326211)) (node (node (lf 118209782161559) (lf 9372062965723380514840) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 8855401042256591503444) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 115459056353306) (lf 6376054815) (lf 6376054815)) (lf 3359035)) (node (node (lf 34636696838159) (lf 8043699236229295472668) (lf 34636696838159) (lf 34636696838159)) (node (lf 1035945575462789254) (lf 945844442769276954) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1080992019110232232) (lf 3187075)) (node (node (lf 6789194545579406164104) (lf 8855274911780210950174) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092566125265038) (lf 8559982879317617229832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16913465524) (lf 7896026197850478526480)))) (node (node (node (node (lf 2483134469) (lf 9298239956233342550032) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122137102) (lf 9371873817837565493278) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 78073244532748) (lf 6107619411) (lf 6107619411)) (lf 1153058409375531192)) (node (node (lf 6420178585566483398790) (lf 7600869289869380583448) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825639449) (lf 9298059828740921819182) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 6051207677487115059220) (lf 16711884953) (lf 16711884953)) (lf 3277077)) (node (node (lf 1269787) (lf 6715371533333206204444) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 945844441561317384) (lf 17114325151) (lf 17114325151)) (node (lf 1056857) (lf 891802894092255268) (lf 1056857) (lf 1056857)) (lf 3293515)) (node (node (lf 1351717) (lf 6420223629252828135454) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 15839010924) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 69826572574799) (lf 7600743184681767469072))) (node (node (node (lf 13355901063) (lf 6420178589958019465240) (lf 13355901063) (lf 13355901063)) (node (lf 7583703087) (lf 9297942731852075089960) (lf 7583703087) (lf 7583703087)) (node (lf 1745107) (lf 945864778902454284) (lf 1745107) (lf 1745107)) (lf 14020102025498287898684)) (node (node (lf 936845490254913672) (lf 8043618169236979400728) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 172627486801979) (lf 8855364996966898057270) (lf 172627486801979) (lf 172627486801979)) (node (lf 8191345281055680184474) (lf 127553281785876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3440925)) (node (node (lf 120409073901723) (lf 7895990175650529263644) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515697) (lf 10805493772) (lf 1515697) (lf 1515697)) (node (lf 9445732885817342951584) (lf 13288521798) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3318163)) (node (node (lf 100617059377319) (lf 7895981169550786134046) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249052440094493458444) (lf 130852689199214) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 140203773452495) (lf 6198817656675055681552))) (node (node (node (lf 110512261111943) (lf 6641584554839210524696) (lf 110512261111943) (lf 110512261111943)) (node (lf 12550856885) (lf 7896044225443127574568) (lf 12550856885) (lf 12550856885)) (node (lf 119311441748167) (lf 8559964868217642598414) (lf 119311441748167) (lf 119311441748167)) (lf 2105597)) (node (node (lf 954862087519248516) (lf 9150512885654113337368) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107757) (lf 9371927876426256826426) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 111060741341206) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 85837127663781805736230924) (lf 8043618171436002656284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179225630408775) (lf 909815645347594260) (lf 179225630408775) (lf 179225630408775)) (node (lf 136905372803303) (lf 909835984299442246) (lf 136905372803303) (lf 136905372803303)) (lf 3408241)) (node (node (lf 57727112241161) (lf 7822239229252087496734) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967751) (lf 6051198663690790535176) (lf 131405666967751) (lf 131405666967751)) (lf 132507057856689) (lf 9297915697060171284496))) (node (node (node (lf 42334217707533) (lf 7895981166252251250712) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148056213) (lf 8855392010868080934952) (lf 12148056213) (lf 12148056213)) (node (lf 8120901719) (lf 111060204470286) (lf 8120901719) (lf 8120901719)) (lf 3482023)) (node (node (lf 963857191877664902) (lf 6420178592157042720796) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341883) (lf 9298239993616737894484) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 10335731738) (lf 14967070935) (lf 14967070935)) (lf 3440961)) (node (node (lf 122608365592731) (lf 8855364982673246896156) (lf 122608365592731) (lf 122608365592731)) (node (lf 12101460473106039095304) (lf 891802896977936420) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1958123) (lf 3416479)) (node (node (lf 8560118009301034123400) (lf 7600959365160463040542) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583965263) (lf 7305658325498614562824) (lf 7583965263) (lf 7583965263)) (lf 8523817079) (lf 7822320286348798918672)))) (node (node (node (node (lf 1122437) (lf 6420169582758764707864) (lf 1122437) (lf 1122437)) (node (lf 131404458746023) (lf 8855401012569777553438) (lf 131404458746023) (lf 131404458746023)) (node (lf 14363033811) (lf 891794094777597964) (lf 14363033811) (lf 14363033811)) (lf 16980467899)) (node (node (lf 7600842271574581174406) (lf 7527091320773662916632) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8120639513) (lf 8043708253324154880046) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 7748308132271480815636) (lf 50033349713947) (lf 50033349713947)) (lf 3326231)) (node (node (lf 50031738740763) (lf 7822176177757792567324) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 81372517662732) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 8781596025174830497828) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457357)) (node (node (lf 1315079681447600132) (lf 7379454321087469649950) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 181425459003467) (lf 909835987185123398) (lf 181425459003467) (lf 181425459003467)) (lf 1648379043718479918) (lf 9297843639466133225488))) (node (node (node (lf 13745036271621) (lf 7379409281792660979736) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583703057) (lf 7822230227550390878248) (lf 7583703057) (lf 7583703057)) (node (lf 14564368533) (lf 1044950569250865164) (lf 14564368533) (lf 14564368533)) (lf 14093889002892771967038)) (node (node (lf 46731190542357) (lf 7896107267041817853976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564859) (lf 9298113876334496874550) (lf 1564859) (lf 1564859)) (node (lf 8389369947) (lf 7748524305053594992660) (lf 8389369947) (lf 8389369947)) (lf 3522847)) (node (node (lf 981886983818403978) (lf 6862999529118679597084) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 9445588753034933305504) (lf 747686058359308302) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15638257863) (lf 130855440597066) (lf 15638257863) (lf 15638257863)) (lf 3473761)) (node (node (lf 127005875314855) (lf 6862972508620426952734) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832738507) (lf 738665108095467528) (lf 14832738507) (lf 14832738507)) (lf 9372026984762366017710) (lf 7526983229984559317008))) (node (node (node (lf 7379454313395251101828) (lf 7527028270378879615000) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1523894) (lf 7822320299542938452008) (lf 1523894) (lf 1523894)) (node (lf 122609976631447) (lf 7305649321597894688782) (lf 122609976631447) (lf 122609976631447)) (lf 3195139)) (node (node (lf 47832447000599) (lf 8855392002071987912728) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 7896161336625625464904) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 10067296278) (lf 16980353181) (lf 16980353181)) (lf 3457325)) (node (node (lf 990895282853224596) (lf 9371783744745506291740) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 127007486189767) (lf 738678859641421846) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915945) (lf 945866980341727306) (lf 136904835915945) (lf 136904835915945)) (lf 3539313)) (node (node (lf 97318121824421) (lf 9150404802561591132190) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813078204559) (lf 666607519560531976) (lf 113813078204559) (lf 113813078204559)) (lf 9445818464106941382832) (lf 7379481334988652527632))) (node (node (node (lf 9887797121270329483268) (lf 7379481339386699038744) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11437260579666835849238) (lf 9298239969427482083368) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973385241) (lf 130851414065166) (lf 5973385241) (lf 5973385241)) (lf 3211529)) (node (node (lf 1253401) (lf 7379409283991684235292) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 88520216551438) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 7305658340891777351716) (lf 14967038159) (lf 14967038159)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 9371900838335818137628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564270279) (lf 17248337958) (lf 14564270279) (lf 14564270279)) (lf 68727060930605) (lf 3539325)) (node (node (lf 90673421238059478307602444) (lf 8855337962174994251806) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965201) (lf 115457848393736) (lf 7583965201) (lf 7583965201)) (lf 69827109511223) (lf 7600977371862391160848))))) (node (node (node (node (node (lf 1138823) (lf 9150512881256066826256) (lf 1138823) (lf 1138823)) (node (lf 129754989985965) (lf 8043699237328807100446) (lf 129754989985965) (lf 129754989985965)) (node (lf 16174948557) (lf 8560181037701221892104) (lf 16174948557) (lf 16174948557)) (lf 69826975031351)) (node (node (lf 43433863553039) (lf 8043564126041450856472) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282290327) (lf 7896161321232462676012) (lf 12282290327) (lf 12282290327)) (node (lf 16711885015) (lf 909805197973864462) (lf 16711885015) (lf 16711885015)) (lf 3211535)) (node (node (lf 84628054252200188107194376) (lf 8043492070646436053020) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 725160912994074632) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 111061680865316) (lf 17114587295) (lf 17114587295)) (lf 3342663)) (node (node (lf 270365) (lf 8855419025868775440412) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 1062940782329954342) (lf 128107668906183) (lf 128107668906183)) (lf 132507057627309) (lf 5756068777307456864272))) (node (node (node (lf 10134560903) (lf 7600761203478323494936) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410574) (lf 9298140884738121613342) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544200349672429731860) (lf 10334978060) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 139654890078394)) (node (node (lf 82209907429036952849072140) (lf 8855256894083166552088) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9298113871936450363438) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 7453223277486374420500) (lf 14967070931) (lf 14967070931)) (lf 3490073)) (node (node (lf 87421711769739) (lf 9371702679952213475356) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564857) (lf 91270269943820) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 8707755006783841157158) (lf 1810649) (lf 1810649)) (lf 3391829)) (node (node (lf 98967322140804) (lf 8043537107742221467678) (lf 98967322140804) (lf 98967322140804)) (node (lf 1053962173398221003) (lf 1044946175029739594) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 132507192058031) (lf 7379400270195359711248))) (node (node (node (lf 40133852274697) (lf 8043492068447412797464) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 7379517376979811090472) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587159) (lf 7305577264003856629774) (lf 48934106587159) (lf 48934106587159)) (lf 1153061708313116862)) (node (node (lf 117108525703317) (lf 9371846792941266337816) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124077) (lf 9372080996614564446262) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 7305649325995941199894) (lf 8389369933) (lf 8389369933)) (lf 3162407)) (node (node (lf 51129237069845) (lf 7896026204447548293148) (lf 51129237069845) (lf 51129237069845)) (node (lf 116561924391044) (lf 1044923633766301710) (lf 116561924391044) (lf 116561924391044)) (node (lf 1908841) (lf 14093828178) (lf 1908841) (lf 1908841)) (lf 3309929)) (node (node (lf 1035927981531660455) (lf 8043564129339985739806) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 61028197556295) (lf 6051171642093026263048) (lf 61028197556295) (lf 61028197556295)) (lf 62129856946281) (lf 6420223621556246741008))) (node (node (node (lf 13624270987) (lf 8855193843688383250456) (lf 13624270987) (lf 13624270987)) (node (lf 1515701) (lf 9298059825442386935848) (lf 1515701) (lf 1515701)) (node (lf 999917878962176150) (lf 738668412133474318) (lf 999917878962176150) (lf 999917878962176150)) (lf 3285391)) (node (node (lf 1252047979033116695) (lf 9371909843336049639448) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12684992669) (lf 7896161339924160348238) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 91269800181786) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 34636696870927) (lf 8855337961075482624028) (lf 34636696870927) (lf 34636696870927)) (node (lf 1035945575865450695) (lf 88520753332246) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136904835670185) (lf 1071986461606002796) (lf 136904835670185) (lf 136904835670185)) (lf 3449251)) (node (node (lf 128104984289447) (lf 7600896314765679738910) (lf 128104984289447) (lf 128104984289447)) (node (lf 8191291231262545068174) (lf 675614718815289352) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16711852213) (lf 8043564121643404345360)))) (node (node (node (node (lf 1409359877) (lf 9298113855443775946768) (lf 1409359877) (lf 1409359877)) (node (lf 26941189316623) (lf 8855364983772758523934) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948497) (lf 747675606019325964) (lf 16174948497) (lf 16174948497)) (lf 113643749955258445145505848)) (node (node (lf 113809185431691) (lf 9371729699350954491928) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655849) (lf 8043618181331607306286) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 945833994992893966) (lf 14564368537) (lf 14564368537)) (lf 3490065)) (node (node (lf 7969822190145161576596) (lf 9371657643955939688476) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325175) (lf 10805641224) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 7453376408669798318116) (lf 761945) (lf 761945)) (lf 3162443)) (node (node (lf 1319069) (lf 9298239962830412316700) (lf 1319069) (lf 1319069)) (node (lf 14027399305) (lf 14094180434) (lf 14027399305) (lf 14027399305)) (lf 1080994218401956012) (lf 6420151563962208682000))) (node (node (node (lf 11208351879) (lf 9297861658262689251352) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 7379481348182792060968) (lf 3288719405) (lf 3288719405)) (node (lf 14564368595) (lf 14093533196) (lf 14564368595) (lf 14564368595)) (lf 2072701)) (node (node (lf 114910844559503) (lf 7379535382582227583000) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622825) (lf 8043618184630142189620) (lf 16711622825) (lf 16711622825)) (node (lf 120410684874907) (lf 7305658332095684329492) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 120407060603019) (lf 6862972507520915324956) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548473) (lf 115459526115340) (lf 1548473) (lf 1548473)) (node (lf 2105561) (lf 127556637229126) (lf 2105561) (lf 2105561)) (lf 3539285)) (node (node (lf 161631296618535) (lf 6862963501421172195358) (lf 161631296618535) (lf 161631296618535)) (node (lf 1053962173398212746) (lf 115459526410322) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140203773485263) (lf 8043483056850111528976))) (node (node (node (lf 9740205152083120300036) (lf 9371657641756916432920) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174686377) (lf 8855256902879259574312) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003799) (lf 6124994650483552600078) (lf 65426781003799) (lf 65426781003799)) (lf 1056889)) (node (node (lf 954848893111279748) (lf 7896134288639582126104) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4094074909) (lf 8855419042361449857082) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 7748380190965030502422) (lf 14832853197) (lf 14832853197)) (lf 3309863)) (node (node (lf 85835946946058649289785356) (lf 7379535384781250838556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 738678859507204116) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098088) (lf 130857722298476) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3285391)) (node (node (lf 1384489) (lf 8043591150937750011934) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 8559928836122088685576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192107241) (lf 7895963147455695224848))) (node (node (node (lf 42332338626565) (lf 6420241640352802766872) (lf 42332338626565) (lf 42332338626565)) (node (lf 12148056213) (lf 8855364989270316662824) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 8707610878401625505806) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 100615985488007) (lf 9372080980121890029592) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228341815) (lf 9298122900026426048596) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 127553684439066) (lf 8523604047) (lf 8523604047)) (lf 3350935)) (node (node (lf 52228882882575) (lf 7822347314543632957468) (lf 52228882882575) (lf 52228882882575)) (node (lf 1035945575865442438) (lf 88521021767706) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16040960235) (lf 3219847)) (node (node (lf 8560118009301034123428) (lf 9150422816960100646942) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092016033906830) (lf 7453223270889304653832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16644735156) (lf 9297978747454954586128)))) (node (node (node (node (lf 2483200005) (lf 5829873772398985314328) (lf 2483200005) (lf 2483200005)) (node (lf 97318524477583) (lf 7896161313535881281566) (lf 97318524477583) (lf 97318524477583)) (node (lf 1522266157846528083) (lf 738671705165299724) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 17114833131)) (node (node (lf 7600770206283894702214) (lf 7896017195049270280216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639541) (lf 7600977388355065577518) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 6124994653782087483412) (lf 1794139) (lf 1794139)) (lf 3211543)) (node (node (lf 32437673631771) (lf 6862945485923151052828) (lf 32437673631771) (lf 32437673631771)) (node (lf 516157) (lf 88519813808136) (lf 516157) (lf 516157)) (node (lf 729121) (lf 7748542328248197529636) (lf 729121) (lf 729121)) (lf 3342667)) (node (node (lf 10773132750418941878276) (lf 6641584558137745408030) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1663051) (lf 15973228654) (lf 1663051) (lf 1663051)) (lf 69826572574767) (lf 7822104113566684741648))) (node (node (node (lf 13356032135) (lf 6641539518842936737816) (lf 13356032135) (lf 13356032135)) (node (lf 3288702993) (lf 6715425583125804515368) (lf 3288702993) (lf 3288702993)) (node (lf 14295916693) (lf 1071965570347876364) (lf 14295916693) (lf 14295916693)) (lf 14020102025498287898684)) (node (node (lf 1220629) (lf 7527172385566955733016) (lf 1220629) (lf 1220629)) (node (lf 1414164371881811994) (lf 9298086854736732602422) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1810525) (lf 129752305074196) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 837756402579759242) (lf 8043564128240474112028) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1515681) (lf 17247944716) (lf 1515681) (lf 1515681)) (node (lf 1925351) (lf 115462277578826) (lf 1925351) (lf 1925351)) (lf 3375457)) (node (node (lf 96218610196615) (lf 8043555122140730982430) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249124504285802504204) (lf 639585914816921608) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 140203773452463) (lf 6346391609265000529936))) (node (node (node (lf 110512261177481) (lf 6715371531134182948888) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483739828) (lf 8043618178033072422952) (lf 12483739828) (lf 12483739828)) (node (lf 119311441748119) (lf 7305604285601620901902) (lf 119311441748119) (lf 119311441748119)) (lf 2105593)) (node (node (lf 1237015) (lf 9298086838244058185752) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 8855365006862502707272) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 115458787917846) (lf 16980353237) (lf 16980353237)) (lf 3522857)) (node (node (lf 121506572230805) (lf 8855274910680699322396) (lf 121506572230805) (lf 121506572230805)) (node (lf 179226167279687) (lf 945844442366623764) (lf 179226167279687) (lf 179226167279687)) (node (lf 132506789404873) (lf 8781713137456840015942) (lf 132506789404873) (lf 132506789404873)) (lf 3457393)) (node (node (lf 57727112224777) (lf 7896026205547059920926) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858267791) (lf 6124985639985762959368) (lf 114912858267791) (lf 114912858267791)) (lf 9445818464107210014928) (lf 6420241635954756255760))) (node (node (node (lf 42333143932933) (lf 6641611576436974796824) (lf 42333143932933) (lf 42333143932933)) (node (lf 1499191) (lf 9298113868637915480104) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 115458251046926) (lf 5973401625) (lf 5973401625)) (lf 3514795)) (node (node (lf 963870386419859607) (lf 6641539521041959993372) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309039) (lf 9298239994716249522262) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 891797396534116378) (lf 14967070927) (lf 14967070927)) (lf 3473729)) (node (node (lf 105014031999119) (lf 7896161312436369653788) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527527676485877768) (lf 945846092506480676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943819) (lf 3441021)) (node (node (lf 8560118009301034107016) (lf 7822320294045380313118) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465169) (lf 8781397851398063046664) (lf 5436465169) (lf 5436465169)) (lf 8121147479) (lf 7896107262643771342864)))) (node (node (node (node (lf 11074183301) (lf 6715317487938654404632) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 9298122870339612098590) (lf 131403384938639) (lf 131403384938639)) (node (lf 14631469267) (lf 945837291111350284) (lf 14631469267) (lf 14631469267)) (lf 16980336827)) (node (node (lf 7600842271574514024582) (lf 7600878297068635340824) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639157) (lf 8855364992568851546158) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287955625000986) (lf 675621315885056020) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3375385)) (node (node (lf 1270046982769180699) (lf 7895963154052764991516) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1056825) (lf 141297176444940) (lf 1056825) (lf 1056825)) (node (lf 1827037) (lf 1071946879187402788) (lf 1827037) (lf 1827037)) (lf 3490125)) (node (node (lf 99517413531813) (lf 7527028273677414498334) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459019851) (lf 945864784204152902) (lf 181425459019851) (lf 181425459019851)) (lf 1648386740299874350) (lf 5829873768000938803216))) (node (node (node (lf 22541129293829) (lf 7526983234382605828120) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879702701) (lf 7896017203845363302440) (lf 11879702701) (lf 11879702701)) (node (lf 1810645) (lf 1062964968028782604) (lf 1810645) (lf 1810645)) (lf 115457138711701987074490430)) (node (node (lf 46732801155093) (lf 8043681219631762702360) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325083) (lf 8855401025763917086774) (lf 12819325083) (lf 12819325083)) (node (lf 6241869853) (lf 891794097999233044) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 981886983952621706) (lf 8043591149838238384156) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14295867593) (lf 10805690382) (lf 14295867593) (lf 14295867593)) (node (lf 15638257831) (lf 13556957258) (lf 15638257831) (lf 15638257831)) (lf 3490145)) (node (node (lf 127004935774343) (lf 7379481342685233922078) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906480331) (lf 9126903816) (lf 15906480331) (lf 15906480331)) (lf 8855513644349823500462) (lf 7822131135164449013776))) (node (node (node (lf 7379454317793297612932) (lf 7600815246673852039192) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482805) (lf 7896107275837910876200) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 7453223274187839537166) (lf 118211661586583) (lf 118211661586583)) (lf 3219847)) (node (node (lf 47832447049751) (lf 8043744270026546003992) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 8855392028460266979400) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 1044917584841736214) (lf 1826911) (lf 1826911)) (lf 3506477)) (node (node (lf 1302559) (lf 7600959364060951412764) (lf 1302559) (lf 1302559)) (node (lf 113812943986823) (lf 10805755926) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108608430249) (lf 1071967769908330570) (lf 128108608430249) (lf 128108608430249)) (lf 3252619)) (node (node (lf 101716168335525) (lf 9297978755151535980574) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532717199) (lf 5682272789415183171592) (lf 131405532717199) (lf 131405532717199)) (lf 9445818463007429755056) (lf 7527055287578597376016))) (node (node (node (lf 9887797121271134789636) (lf 7527055291976643887128) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 93696104730989123407757334) (lf 9372062974519473537064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 9530425358) (lf 5973286937) (lf 5973286937)) (lf 3326217)) (node (node (lf 13745439023113) (lf 7526983236581629083676) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 88520619204628) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 7453232293481722200100) (lf 17114587351) (lf 17114587351)) (lf 3162439)) (node (node (lf 8191210140627843104910) (lf 8043744272225569259548) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15638012103) (lf 891803996489564198) (lf 15638012103) (lf 15638012103)) (lf 62129722466349) (lf 3359103)) (node (node (lf 130304007577765) (lf 9150485867354883948574) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448525) (lf 127552476479496) (lf 14027448525) (lf 14027448525)) (lf 66528440148023) (lf 7896125277042280857616))))))
set_option maxRecDepth 524288 in
private def p20138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7e42684dd02b51c760658115069a0ed60c784db02b50c6e01d800f0316029401e8041022a05840a088fd02f220dc070832502c200f401d800d001e062c0528041022a050447e8179102e063c38f884302b612dc26984db09ba211c41f884d0636193431987770ef219cc33a87290e3a10a424e83b4884b11c4209851d084a1cfe39c87278eea1c9a36ec6770e7e1472275c3050dba20ea18dc4c101c20bb40bc803b001e062c052803d008204540b0814111fa0c6c162883b023e0c0c18486ab1072213c32f869701c611c427586071bd3147439b867b0efe18ea38fc0e1064a058401e803b001e062c0528041022a050447e8179102e1b7e0c784d902b51b76176830b062620e442786db8c963062070c161007a00ec008800d001e062c05280a3007e010408a814111fa05e440b818f1062038417186db02b2136c26e8ddf107e213441982d5098d1b6e13980e08be70d7c01c457d8caa195c32c884d1096212426182d508f615f421581fd0e521d9c36d40e182c200f401d8011001a003c0c580a5014600fc0208115028223f40bc883d1062205c00580e105860cc417382eb10662134263883f067e06a40fb85670be5160623784850922122c422884b10860a5c2618450898f131c2c081fd076e1b7c3a0871e81c3062c051803d02c2050401d8011001a003c052803f0082045447e8179106e038440b818f10620cf4123824f10662124166865102b612dc26d84dd107e21342c081fd0c6e1b743ac87789bcf0c8c3668de58de2378e3c0877e9bc30e8425a40e1801e004432486530caa195c427884d10960b4414b82630dca19c4379832305ea0bec08f80e10d5637463b786969b97192432986550cae213c426884b05fe36b616882970ccd05e601d800f0316029401e8041022a05840a088fd01ae02040c6817902f60c44192851f0a0a056c4134c2990fa021c45c4c218bfa181c4714c19858a0a343334a01911e021c46c49ff90f2021c44f49f9801227dc0fa8037072927de0f1837f1b59273643b80871129209e40e8087104d23f606b80810322042c6da846f0a42149c2478493092a12240bd89f913ee27fc47e80c5139a0a5c22884c314020bac0ad466784c60c8c37287750de51146327842b0e4e19c439c87630a3a114430641dd801603320a0c66702c2045406b8041007a00fc040800f001a004401d800b03ba0c9c6e68141184220c415380cd182e077c60c4c21866e050406b82a9055a2674249810d0886035212bc2bd050a095a58ec5450a710776005803b00220034007818b007a010406b8dcb02820584137883d03ba20cc6f082d318522c746108843098a3742610c833067e17a441f884d0b0230846e7c5710b2130a60a08b2483bb00f401d80d71b96058401f800b00220034007826f106205040ee819f182e2c9622180ce83bb00ec01e80d71b96002c008800d001e062c052803f0082199c0ee826f0282033460c89b1857a0a1412e426f81ae09a66da848f09260d2a0eec161028226c4418883d1b9e37841378b1f182e2c6c60c826903b909be41980cf04de09ac5928b23067a0cfc127883f109215fc61485710b1d378606681a9182d377e12382e1033e37765928b230679373e1238dcf1bb7091c170819f0405373e0668b1f16360cf416d825a9363050406b8db51b9e11bc2478493092a12244d889f913ee27fc16984c50c9e055435986b50ce219cc39c8729088e1092288c2cf0a21376613186b51bab1d9c3734dcf832237540854dcb822a02040c68179022a372c08d8dce8a230bbc130c51104c1375e16f85f09bab06446da852f091e124c06a899d1ba70b84123833c9ba3055435a86b70ce619dc394877b085618cc23d884d0bca212a6e7c32b010205ec188852109f614146da8887010e23426e6c18d02f1372e195808102f60c1c18885210a0a36d46e4c8b1010e21ea6e3c6b7064619dc37c4dc590d604445334dc3831a06444184b7d96f62df419e4db18aea36c26e0c9bf022220d26dfc435083d36f6139825a9b7709bc06641c78a86071a6dcc5750a8614e26dbc27104b107760ee833c8223064424981109b6b06440884db3831a0c1c0bc4db18a8214e2333c03f007a0584333800d186536be14f82888893192c275863e888f1124223851c9b5b00e40044dab8f021bb2333c27b0ccd36a62ba85389b4f192c277863e8d9b192c31f469b886e107a333c0e10d36199c36681b09b4b09c41398c168e431e0439045118dca1b9c33886730de61ad4191851102a9368e3a7869a9b43009c6ca47058e6a1c126cfc713073d198633080008d5b1afc36341238026048c0008d850d5919ae00086698cd619a26cecd7d06a919be33786d09b371b441ac8d998cde1c1a343c76f0d0d365e22f803501f5365600e8008973700745cd4d6f800235bc0ce46938eda1a4a091c1430245364e2cd85971569364601380089b1f009c0fa4d8d8e9e1c8a6c5c2130365030e0a180130185362629e83e48d7f1db435f4d87873a1c4e00087131b0b1d7c33047158e6a1c526c1c3c71b030e7c6bfc3591afb35ac3884d7b886a17aa6bcc435069935de13d81b09aeb07446b9c19b1ae300046b7c6bf0eda196a6b6c01703f60ecc03fc14300fd2e6e01280089723195432b85eb1736178421a8b909ad71dbc3804d6988be1082364c76f0d91) (ReplayFast.packedGroup 6 0xcac26783a10a6a0fac1f38387043a07d22dec6590bbd138604380851b8112de007800d1835124e26684cf0699111e202876309ee0e841f3426f86260c14185826e84d32104041888084c31bcc19141c7860a0c2c12e41bf93ee00240db81f482a3037c44f414f880223b429a41339072020c43c412b8076035c005826882530e841e14127824e021c04289be824f27d40418a90821b038406b8041007a00fc05180a503160204007800d002200ec005818d021a04ac14583271b9a060426f84fb0a02141428381330252049c0a7885b10da219443188590c960bd40a882a5053e21a442a85fb02eb0b1431d81579bca0c8a0a8c86d0c96218c0a0886105ea215c303871f0c7621543bf82ab0cf621a439b8475067e147425d885c829f0cd41938081054e0a8415786ab02ae062c4e689ff0e3e3722099c0d70102063419381810a0e140427d84df031604cc40c886d10ca218c32584bf088e0542099c0d70102063419381810a0e141428085230a42373419a828b03160a9c150814f02ea09bc099815682eb0a9c19a8327019a05d400384b7182d05d619a832702af124c004414f8316280441389cd13fe0b3c17d8260825704340c680d7008200f401f80810076002c270830d0622053c095885b10a6021c42f8505080205ec093876300120fb40e380388257053c270831506220c34183832d06520bb4086818d01ae010401e80a3014a062c040800f001a004401d800b02ae14140bd8127025605d4463887d113609bc45f864b09ca06fc2de853508de1ad446185fd052618ec3bf867b0ec2183235ac48d090e22ec0a088bc8b7b1394325840307fe230445b8597097618f43bf867b0e321d4c1db85cb0afe151c4388325833e07da0dfc4d909b60d1a0bac4010ec60f9c1f6857700120eb42f981bf0b7a15941df85de82af053c2708325031a055c28f817502b5055e01e810d09c20c44008800f0316028c1838dc9061a27fc18a8a010c961c7c4e68041185200ec194814f065a063406b8081001a002c0bd812702ae12142488c211865055e50089ff01020c5c0ab8731080a17f4288cc2301960d320abc53502ae1ad20a7c4e1060e0bb408680e1007a00fc0c5800f001a144440c814f10b114462708311061a0c1c196832905da04340c680e101ae010401e80a303160204007800d0076144437688f10a0a1e0c0bd48f1862a0c44186830706520bb447846ed904622bc0a7c2c9029e1ac433d86ed056d1e0e3c184010a6a100406b800f001a004401d800b11fa100401d800700d21b941bf83e691fb1ad409e84cd019d23c60c589ff185228046e488270c960b240a786b30ce21bcc19182930e62159c13881f68e632354043888a8a23138418a8311061a0c1c194810d008200f4051818b0102003c00680110a2209bc282873084df09bc463473181ae06340bd87310f071e0c200806911db0df41f347838016122c200813d0f061d8c1f3478387420d323b1c35f00111cc606b800f001a004401d800b0e611b9620086e507291cc620080cd0d6a001c03483e706fe1b961ae81cd03e914460c589ff1b92209c4e6828d0a211386086818d01ae00f401f80a503160204007800b1b9a060428f84fb0a02141c27081270252096c17186e510da2194431864b02822184373c0cb02b91b9606b825d051206ec00446b593f2305a270c4e1001e00340088da48d57192c32788ec8d2f19e43a144e180160034007810d019a306a25bc22103c606e41b78394888f1ac4359867b0ce21cc439c8447093d09be325826e862f159c30a426f9136224c38f88ae821b063406b803f014602940c58081001e004401d800b04de0a2c193833505520ab415182b11b9a060426f85210a4613ec28085050a0e043434b83170252031c25b84e10e3e293452581411491138652a8a570282294a25bca41147a050451f4317807e1a5c07080410146062c040800f001a004425b86ab062e28e448c82cf09c2053a355c0070442089c2a181ca8d2f192c3278a7e862f038401f80a3014a062c040800f001a004401d800b096e0c5c270814f123e244c48a89230c7f11d40bc44e1801e004435986b50ce219cc37986e70646098c52282fb146d0c5e18b84e1124e247c48a8923001217f423a8221044e00dc2c983950c7e151c3c1860f0cbf19cc3b244e1859e29045218a3f097e11d40a8851d0d661dd439c44b7831612dc27082cf1bb2053a270c91b010e244225bca2d010e28ea0a0c4b9028110966e3814e863712dc26984d9108e210c0a0c4e1084903860c580a5014600fc01e804102c20504070808101ae04541938dcd063620c4157884b0022003c1538837054220e4327871f023e1aac32f869701c611d414586e502f11c7e1778c188dcb062c05280a3007e00f402081610282038404080d7022a0c9c6e6831b10620a9c41b8817066e0cbc168871e892706dc110431b866e0cbc145811501ae003c008803b05520ab415182b111e226744cc89971356124c08680c7134611ec0bc82c5023e0ed4355899f0cbe130434b845101c505e632782630dca19c43798763064609e430640e18282058408a8041007a02940c5800f0076002c47e8179102e063c0708325063605646f5c4d90e3b136c1a6431b863603841928161007a00ec007818b014a010408a814111fa05e440b800b0e39)) (q (ReplayFast.packedGroup 6 0xabc09988a311ce308418d88df043a1442099c31306161aac12080df055a22b4454821d0bf6144201cc08301ae062c04084b7110a222c44180df0c9e04cc0a08039110d07f6042816f02da035c0c5808103fa0a4c32486550cae032c16886b511aa235c466828d88f60a32168c32d01ae160432b865305a2228c4738c21166d0b4632b865301be22b427588a8855f228406f88da8197032c58f429384820b8c0c780d7067a0c4c18583170d560abc35a88d9113e23542fe82930376233423d831b11a2134c27a8535080a102c46488d30982147439b87390e7619ec33886730efe1c6c3b286cd06be0eda157c2e3031e090419e831306160c5c3558425080205e40dd82ad1146238c47388db11be11ec610831a855b037c4508141114907f60b7808301ae062c25b86b5110a06ec441847103fa192432a888d051b130c28e873f085507f62008179110e0504326864f111a179444541b785c6062c04081fd051a149c24284910916211442588430c9e050442381b702b50a361668839055e210435a8845055a212c2ff8b37051a2112157c2cd1072090415786490ca6195432b8659109e2134425884909de0bec14985fd0b2a1b343bf867b0de21d4c19185cb05aa151c1928832855f0b3441c824105c6063c19e82ed0626213c27782af062e212c2fe81bb108611ec168831b108e134c2ef431b8c9612e46f442af85c6063c120833d0626213c32588450376210c0a0884709a60abc0dbc12f036d0b46277864b080a102c41f88490982165428e86cd1bc61cda0fec18b010212dc0fe85210a4e1214248848b108a212c421864f0282211c1688039807204bc1d2812a85a3212c42288390bfe0abc09784470a210abe171815a83fb100435a8845055e212c32781bb108605044238179065a15f46ef883283770b8c0c781fc80731d8c00481bb00710abe20086570bce05e42f28843108e21343268140851b212c327840105c6063c0bc88470282210c0fec4d90dcd05e60c7847482af002c01d8011001a003c05280a3007a010408680e103ba062c040815702da05bc04281fd04820abc237852f090a1244245831b084a05e4376825a82f309040c782d11146238c146864f0e3e05e445982c30e310b46120818f01be22a4450864f052e0b440a0833d08a22294260821d1139109646782cd02a10abe12080d7084a0abc15686b509c20c2c2c0c1b5051113860c784e11146238c327871f11660b74182833d0ca6239c2fe8b3689c3037c45482d109c2194c45684eb8bf62cda270c18f067a0c4c18288ad113217ec0ba447589a61382168c2970c9e0b0c33342af8482063c166889f051a11d415788d50c9e1c7c45882dd067a195416888d688eb0c4c18288d90db622c2212c0d7112a1ad418dc89701be2244166c30b063507f6041818f01ae062c04084b710ee07f423785210a4e14bc24284910916221444588830c9e0a5c0a08451110e130443f814f8742053a0fec401010605bc0b680d703160ab4445864f052e1ad444280df02660b340fe8655111a0b46168866683fb063c0fe8534859b134c26c88870282220a0fec475052e193c281888f0bf605d443d86ed048e093c4378889059a0c8c37886f30dea19ec33886730efe1b643b286cd03fa0d7e2e3860e82eb0a5c3278174855b195c18b4157801600ec008800f014a028c01e8041021a03840ee818b010220dc156820d048213ac18d883902ae0abc425415781c2063c086803d0146062c00780110c9e0a5c38f81571076022c16e8689067a198c32a8699109a038c168863e863709040da822082af0a5c327818f0e3e20ec16e833d0ca6195432c884f109a212417d85fd05a216540ab8da6855f063c32b8567067a07dc17381a8855b20dc0c780d70316020425b8dc1055a0abc2378527090a12442458581108a212c421884d0c9e0a5c0a082eb08a2211c0ac84c1025e111c41f42af906e372c200818f055e211418d83171096193c212431b855e211441b883906be212c32785ff0e3e20ec18d82dd0802063c0ac812d0ec60e544fb8caa86bf10042b3839506be0d7437281cd048e06a40f94425884a0c6c29a4425852e193c26f8503109e17ec17f84250dda05d441d46ed831e0b74181833c884b0bfc14b864f048e093c4198849059a165c6f342af8802063c27e8deb0a69056e0c7815a855b110c06941dd831e035c0858111018e0d2a095c41d0969038608680e1008200f401f80a30316003c006812b05160774156885b133a246415482b102da28e43b08a64855b0a2c15382ad055e224c41e88230f06230a0eec12b0516043407080d7007a00fc051818b001e00340ee81df10622064041816d010a214c42f8827084a0b3c42a829f0dd9209e2008339066a192c327865110da21a443385bb103b15842ee41df85520a8c12c41dd82560cd4193828b021a038401e80a30102003c0068011054e0a8415682af03ba207460b81df044120760c58133103a020c17b8817106e1d84425481d906a207443b888b0f0705b43b0c2cf0c9e1092398c087010a20d20eec12b055a0a9c0ee4719860a0cf2376c85701be218c24286b589fa0d6c235463b847e081a270c4f70a6912de2708268825712dc095800b1649177e27a8534837f196420585de836f09040df8009036e07b22afc55f0a71087627b8401065a) (q (ReplayFast.packedGroup 6 0x18ca37dc30d030101f6050807c8df3097c2f746f78896113c66346f583ae1bce00881988de3087c0e446ef81420034330868100f91bb6143825c8dd70a1c08646e980460d32373c2c104b51b9601181a88dc30e6c36dc37107620d2236cc6591ad60d5a36bc3810056016a36ac3b307351b4e1e483588da31724329c1dd0d650b0e0c382c2862b194c18a4475830e11d2134c73104d1160623e858089b3193426c42eb8ca20baa360c2a71ba51846327861082a7061c0a9463d8c9618f2306c64f0c1902ae0c580aa8b9b19442e641078312041a081c189020504160c481048c67193431946318c9a18c231ac64d0c69172632885c88d7b1d0438546bb8e821aea32ec6ef0cb91a76377869c8d0b1bbc342467f8dde19fa341c7350d051ae63b387288d5f1d3c35746958e9e1a5235bc75f0e951a063af86808cfb1dbc33e46b58eda1d1228ec7430a391ace39e851c8d5b1cec28e46ab8e721472336c7370a390c8e37c83228cb71bdc19140018cb6000232ec66d0001196632e800082e306140b840a9831602a20b9c18502e515f61fc857c8a5f194c29744eb832613aa32bc023069518ee16d863a814f062c053416d8ca205b2052c035014902d60c980b48163064c0584159831e0562059c193016506060c6818082fb06340be45dd8cb217722edc6590bb5176632c85d88baf19642eb41138322044a087c191021d191e32986468c2b195c30a417b831a05ea0bfc18d02fd1aa617383b484df009c13746a78ece1b4a34bc3230a3a1a5c37d46a38de20c8a1f7c3230dfa1bea1f4c54107c600c41b7422b87de148c1f44225844a0ca411546998f021b82348cd6b0d81195601986548d1f35f41cf46658cca0002346c27704b11a2600c8d908cf7114c1ac467993ae02143f646779422020c403467583aa06c2339c029001119c604380890f8119a63af874c80f7050c03d4667800219a43674663802a066232ac28701f5192622686368c7f114c31bc3590c1f0004380876f0cb917ce6cd81b28bbf1f7c3fe80890f79172e2e187c301121f9a2e1c085010e271a1aec35d069117065488adb0b2e2b5a2ddc1270fe5018e0b0808b00023614344406180c6000c0304581830e02f414c81068afb194411d854d0b9914be27c86468a2313fc2314405880a133c29a45078ca2172a275c40d016505760c7815c89c303ec07b80270552044a26cc2d70c690c5628383150c8d087600e821c8993121427e84010a690abe0168094855b1474157817282ab062c03984c902a90a6e28e82ad0205031606281b083b70a6c0ed44c78d221bf438644c18eb611463a0868e814f08f41fe80a68587132c16184510c6d12de22f80f488f700741c0834888eb132c16b863702a611463bd84478e821ada1dbc3b7131a257408e890e876f0edc4f9811915a9109633c86bc876f046c08b8a28874b1064233435f8eb21b520efc18903bd0ce63b386a2865f1bd4191432d8312041c05583258d461d9c345431b8cee1cb218bc6790dd50c2e3c086e885db1d0435342eb846a1732168c067005e0022161c2d702a90abe1468736855b1a8c3b3873a852f19d434642938ea60a363c086b882830504394428b80420d320efc10703be0552137c10901f108761c9834883fb19e434841df8d661dd435041dd8cea1d5a0ddc7590e1105e633c86d682eb01a4004416f833e082a0b6c23d07fa17320abc7750ee5053e35681b082831d9c3bb41338cf21aa2097c5c30a6e1702086c2c104b9042e00087230e9e1992070c2c1026d032e2a0836e818b1b446cc8356814b117c1b740a380ca002201fc6530a0614d201cc041007a00fc05180a503160204007803b00160434070818f00720a2c19c81df018a20c442d808302da05bc042885310be209c0658861026611bc2908527090a124443188690282053a065c4010672063c06b84d9091614d428184fd10da218c06f8857054a0a7c43488550bf605d442c8157018e1364197815a818f04b400440c585420a9c12c403981c2043406b8041007a00fc05180a503160204007800d002200ec0058039018a20c442d808302da05bc042885310be031c08586490caa195c6e2886901960a34430410b85c6035c08581bb10c204cc293848510c6037c0a0885710ca056c097800902af07042f940c781ae215406386490caa195c6e28dad10d1031e42a885b031e042c0638861026611bc2908527090a1244431886902820a5c0a7c86508a213040a7885c826721842008179026621940a088628217193c0858868826710040c784fd0e3a14d2085c4010c96194443688670b76091440e40c781ae031c26c818f08860572063c85b05860b9c17588511b8a131c19f885c818b063c06b818b0102042c6da8111018a031c23785210a5a14bc24a8489133a28e452e8a6514be020c042864f052e037c0a08a2f14b611445238a61098613041858a6714b20bac1d0833d07d60864144403981c20434020803d0146062c00780110076002c0ee8039107a020c0b6887d02ae04ca0dbc4830695055e0dd834a826709040c7889304de04cc19e86490caa195c4628dad118504ce16e825a8073002c01d8011001a003c05280a3007a010408680e103ba063c06b818b0102055c17181b702da05bc04281fd08de1484293852f090a124424580390482109419e83130616) (ReplayFast.packedGroup 6 0x151c3b786110bb61dac4c3823d07de0b1c162892d127e27bc316853702de15aa4f7c52506562982317c62f0c5218bc292832b0c8e15d4315460d830618324acc193031a1ee411e89ec907706340c789ef02322562410c18d031e064441081191075183636e87690c1929b605381430205211e08b84cb144d20ae0c6818f0322211c08b882a8ac714cc19d85630b79196e05482970cb52996247811294c31dbc32340f181e214040be443f849202d221dc43b087e14d252ec3bf075929661b6840106dd2956174823f040529361d683ff075d29262b886390c55291e2d284030bb921461c08850948b0f2c6cf4a43895e108216dc30303520b6c0d348c987fe228421088c9083d290640e84f7075928fe29e837f0ad91d3e2988525031a06443a7466383f6198a51ec271034d28ee030805b003607ba51cc193031a0cec195809b012e00bc1114a1d831a064455f8a1d01b22382510c18d03222b0c51080d911cd28de2f08b4a945b112c2268b6694532c541b98bac91b3064c0c888d8940f064c0c68a0180620f7404b49ff86e2016a25bc18d032212da358c2710be1054e0a98171051a1ac24fcc337067607dc01481ee93ef0ce419749f585ae18ca4f9c2771b6d275e33e8658939b0954079409d854e0a7c0e5409b8136001c04e49bf871600ac1b549b78f8203643cc4209970209ec5b14205840a0cc410449af879218da4d5c05f00b212142068534933f08f41fe850688db0a742408105064b0c94054446988da14842344997890a118a4c6c08305fa05ca4b6c2a1048206d40fa495d853a1832493c02701f506060c0825d124736cc183817f08ba248a0c0c30d030205fc491c4fb0841245629b81cd0396096412e830504820a9c136833c8917122c241836c8a53147c29483ea840308040ff833c8e97019c1ee83aa8b7f15d42df41bf837e1d2c2de46f1805e150c37845778a7e15b226dc57707be0eaa202c4f50809057626d815c91ab00dc46a4913805e150c10f81cc9223135429a490f806e0dba47ec3ff07d523e61df820a8fbf15143ef48f191ae154a476c56703ed237e27b84fd084121a62568420880b121420247e5877a0df429a42db85420b6a0c0c30d01e214040c042db848e0b6c19e41e196ba2c240e0c193032200a400d81c0838706340c888688383078402c401f803e063c0c88dba826f064c401818d0f8202243f288e301b219e407f80d7066e0cac14481b50382070c1b785e1026d1fde01080ce8683063c0c880ce826f0cdc06b832b0512063c0c88b5b174600841e480cf17562e8c22688e3032606340c781911116237c58b804501fe012c3fb87c116b605841a08b6f019a01a412a813691c7064c0c68191119e1e64042884491bf064c0c8802911b3007402c45ad880616b412285dc91af1c143a348d58a8a0daa468c5370b22163420385dc8baf102c2eb48cd8a0205ea34ec0e706b21a7438348c98906231e27e8534918712b41d645ff8d9235ac1ab85ff036122fe2438614874b120c1d2476f8aea1d9228bc50f0a2a145c17a876e916f055c31a48b3813a026428080f1061a01940be481d877e20722d0c4950562044a087c495021d16162c285a10bb5155e2de85db0aae36a2458c4ad083d229629d85cf0b7d228626784d5083d1d865c88760814b2e44052474397221d0a39ecb910e790aee5c882ba880b2e4420244c997221322360cb910d8114d65c88534867b2e4419e459f8c0e167a44ec3dd075d2266180863c912f13cc1808696912b241406c8828903f23e406d881e912725b450381171595224647989b7023626ba447c45304f60312446c9991496036c42b488b934a29b404287ce910f1bcc441c0111ae121fe5698117131521ee32f86ac90f300dc0e54877879221c66ce839a90df00dc1b646fd8dfa1aaa436c021069106be0e981ae90d30a1c0794865878a17ca430c27704be096242fc2c1096921762b7853890b7074c0d848598d8a066242ac213035d2146015836c909700ac421c019001120fe0ab86aa9073229c06d89da906f199c0d848338ae214e2413c029039120762b983aa854b0a9430a4819848602ca18ec18b0d661ab414b833901520c74083480780ce00223f9c02306911f9e29b838706da121c2b447df806e0732112c225044e00dc12081ca8f0712c420f47818c1e0d523bfc24301691dd61e3839a8ee7113c07246858d0a1c5a3b7c6330edb055c1304767810e02a23b2c53b0a711d8e2588420824319943578120813f05f404f476185c208fc19e475f8a820daa3accb31165e0cf23abc5e90c551d3e23180f48b3b14fc2ce474d8cbe18423a5c40306d516760f181c88aff0e6c2bf859c8e8b14f41b5471f87261c7a052c45f014a0db4200836d08420e1c39e4743883e107422a873c87ab18ac313830f0a5d0e0e1ea838306d51b861e486e106a91d061bf83488e7f125c22284208e7b128c25385348e7710d420e4739801e199239bc5c70aa1086629f821903cf079c0e44735806e1c6a398c27b03651cb600e838106951ca61bd836a8e4714f41bf836a8de70744379471f803a0d2a38dc53d0e351c76008866a8d771aec191471b86fe0db238cc0130cd51c3624b839c8e170dcc1ab4709879235fc1cd40e581fe003c0728da30cc91c0638b839a857f0ae412d42bb85760afc19e46fd82ae)))) (q (q (ReplayFast.packedGroup 6 0x16f2081c18d017e063c05d88210a620cdc23e847f13d2278c11b83b702aa18540818959031a27b40a481930f720cec19585470ace266c022829901561a2c22886a70eb6076428381ab0b26165c11189bc82ab06340c987b9031e23ec039833f13c9040e299833b020505260c681930f7214cc19d83fd07f627b44f181038ac216f2068c0bb031a063c05f88fb097e060c36e86ab0ef61c9c05d818d031e02fc47d84bf104206340c788fb13ea27c42f1876b13d102fe05d8821032606340c1818f0322046427387a502060edc325814512ae0ff40aa862d0af2052441d85e30bca254c49e80d1097211f405f86ab16aa1c9c24e84268293040c31685790a6e064c0c780bb02321e940a2895707fa06341db864b09ce208414e848102ca059c2a4894f02c6063c05d8119028a255c0c68103076e17d40a4416783062e9c308849b10f505963048193031e1e944ab83fd0306151c2b486110ed21b740b1c4bb0972254419f895282ab040c31441478aea18b20a2c53306760512081c18f01760464299833b020605144ab4103820602ec2988525066e0cac0a3814b02aa08cc41d41558b26064c0c781190f4a24bc04183fd047a19442738821030612040aa86dd0cda1474371875b051a07f410a8507131a02a42a580d9036200f43334155831e064c0c684bd097212644ad89530c2e14e42da809b086a2d120a5c5250656191a0a3c5250656051c323414981762084240829d0326063c08c87a507fa1944273860c828f16c455f41038326063c05d81190f4a20840c683190602059c0b182fd05f20edc497894102aa08dc4ab883b07fa11b402281b5122d02ee05d85330676040c56781458bb61dbc2de411789e62262081c191017622d408b8ad109020a74130818f12aa064c3f8818d13d6060c199833b047a0ff40a38103059e0b4c0a28149155e2a0c196804502de295a0a3c191116a064c3f8818d13d6063c180816702c60bf417c83b708da2a3c55889ef007601144b68a56820705941fe823d0d2e0c8c0a3814b08a20bb405381610205059611e816b02d20594191845105da29b208bc2610176064445a818f03261fc40c689eb058e045c14c829514ae2abc2b18237159e0edc1fe84f3032222d40c78955031a27ac0c185e70bca2b3443f84c508fa1bf2130c0bb031a27ac0c7853306761944325864d159e0edc43f86170bb6082e2d18538822f02ec17782c7022e064445a818f12aa064c3f8818d13d6060c191826105da055c1318a57008a16041058acc84c702ec17782c7022e064c3f8856304c60ff456742ef831a27ac0c7830103b50b1e0c780bb12aa06344f582cf05ae2abc2f2887e84c7064445a818f12aa06344f5818306460984176815704162b34262847d017a1a5c0b281028417178c43f84cb0c65045e0c987f1047208f452b8563159d02ee0c9818d030620ac131811705921f0c05d85150a1e11f423f8481143227ec512820b058e0bbc1f78239047a269c3278a2285df063414a85e7139d0b1e0c6877d0bc61a62105c18d031e0bd40edc237076d02ee0c68263022e064c3e182c91056063c05d89a7008a08e414c82c7076e0bbc51183fd046e28942a581db01561d3434541db853208e4022818d031e0ccc19d807102862244083820b0d4a06541af81da85df064c0c687c3030614cc19d85db0b520554506809b138e0fdc2e182f115fa196a163c82b0532064c0c681170f8608e402282c9030614cc19d864b05ea15ac1f7832302861e1422880ab0a1a0ff431e8a230b26176a05dc18d04c6045c41580bb053a0a5451289cf046e179431442378a62149419b832b0467298430a40bb84c6045c0c6818f01760bc417782f5138e27641db81b5836a08cc11b85b10c5508de19d832b044508ce292832b0c2e2afc32341558a660cec2d585da8177098c08b8193031a1f0c0c78533067602ec11b8233047a22444e38a230b0a176c2d5862c8177098c08b818d0176273c4158183058e0b241f7872f0efa1a8c2f48a19098a1daa05dc18304c6045c16382c9065e0ce441580bb02aa041a3b5c0bd08551a8e13182c9022e063442386998c66289a327c533067615942de462f808e0fec223c107028602aa163c18d0ca2193c5118563144905560c68263022e064c3e1882b0a660cec02389fb02aa19442ab8a2282ab098c0c681171056064c3e1804713f602ec1648183031e0fbc191872f088e055444982c7067e2862179c5790a710b1e262842a84c720ac19b8193031a060c0c7833b0322241c3d782f30c5e262c16385e50bc624fc0688979058a0a5405f847d15fe15ac4908563130e08f419783391baa041c131803b008e065447689648ad7011411c89f7020d0b1e199818f0c5e262c0c6890705e620ac299833b13120a74240856b0b7a261c54886170d320b1c162892d127e09c41054699831e064c3d783fd047a120414e864f03060fbc35183230ed60a3434c84510c2225742a48965126e063c0c987af031a241c298853309e213b40b4897312fe02a41ad803b072924de292832b0c8e164c0c781930f5e08f40c68907066e17e44a48abf126e2634041821501ae06ac1444abf8b6e14e2548c18f067614cc4158989053a12042b585bd130e18b42ba8a7f972e2e4c2e38b948ad7063c4c4864f0666063448382f303261ebc0c185330676) (ReplayFast.packedGroup 6 0x2214fc29f060516f631c85711492189c27c84cd0969033606686df01a50806100863a88db00cc079438b871611b20d1c27103450a0e140803305060962282c25d1b5e096a060c14301810a0e14182a901e504be2e2812f0a7616f226ec0950a0a0262207c40f0bb90c5e18b878482b713740ad46c380660a1c0e246b7800609c412c82db85b6096a356c41d00061012351c5f10bd6124415586148d3300d422c811301e511b6241846c8d2f0dcc3c04685899a120c27a8534880b0d2c1a68405083d1a0e27b85348cdb0d2c1a484831221199e2f08c328cbf178460a465b8a7a14e2049c093027d0326064815c8ca714f46a640578a82015a0b2c4c502c9052e0c5814a8207194408140a5806a02921afc06706bd0b1e2bc82c6846b193411a416787ea059a17ac57305e9193e00e86d68b4f01a42d3451780d2145a1c1c53d0705070e01981c2837f093c0df46338ae22c72174c24705d2081a317c6390c49032e1ed80ca86df019c1ee803106dd185e31c8dce8c23178466e460f84be35ba2d3c5790b4d145e2bc85168937097c24d460d84be030a304c6cf10a917fe24e839e8beb18e4524862711a20ca429745cf8b9e15b202bc0570b9e0c622f9c6671b1516fe31c85bf1491126631c85f0833312640cc45e583a620da2ecc1610bb219921b7c36b06be0dba092c161024a19922f1c6090df117666d180e68baf178468d44258d9a05cc212878486bf09841ee835f0e95170e0e78a3c8b7f18942dbc3090c8d0c661f1821f063116c62f885eb0b5f0aac45f45a983a616a22d5c5350e7a10cc20d45a98cce21521f0c3e107ae14d22d3c4b3075916162f08ce48a1f178467a405787d20f8c10f89130de2015c28788b280af0fa41f1821f12261bc4459805706d5049635781248b0707ec377456f87660d9a2b5c5d90bae0944127805c8ad30ecc6b686850739158e1e48d808ac319741e487008ab31c5c3ba45578d061b1228ec1610a391416282817c8a9307ec6b7413382661df20bcc1d902f21d72031c3cd0426018a28ec45301cd145e25983ae885f10bc20d4515879a18da287c24d0541143607180e70522041a150c1c9039a0a840fb450786aa235c39b44998932160a272c49d1b3d138e2f08d1486230c440be44d9893a042e0858416897b183c25dc44d06ad12de22583588937073c0cd4323830a0c8a24cc6b70d8511d6348835482b304c40ac430386060cf20acc2dd02b111b61d78a4d118d111e27d817a879f316462d83c718ad0e1e22a838704650ede46f83e6874b0a1c12c438b899a13541d642c7895a0b1c46483ae870700ac1c5836c86cf12746c3435f880a0eba197cdb5022212241b343238c96225a0b2c47d02c9052e328814a8207062c08140a58a7a029218cc5410b7d0b0e1bd87e4846b0b5c16141b587fe06d20b3c23502cd058e2c9816285eb0efc520407d801a01f2177c64d08e9046e1fe811a85db15cc52e41f38042110c1a541f183e60cd40f842e780ce2802167c56f11490b2e27a83a4858f15e446142c58a820e0a14ec4cb09b103c618680f0852b0b9c0ae4263806a12da130c067140d08fe2a2890e846f14f44df42338a8a21ba087c2b1021d08562ff855283b70efc23d41b588020d220b7c3cd042617ca0b5c23f044105a61278559148d059e2cc850682cb02f4083842b0e4e1a820b1c1ab031a063c19d832b0102084c11488f482ab12f4318414b87fa194c0b640a79492029a0a4c193031a283440280831539051e2b78764828b0cec19582210a86089a08ec53306760cac2d385dd0a7e088a08dc23d0b91040e11e83fd0da1029e053818d031e04ec5b440d183d6069205fc713073502ee2f08b6e814f029c0a380bb017e047408d80a7031e06340a289090aea14e40c78193031a1e7c1fe823d0322205c29883370a7615042a185b70b6a185447a809b1202242c0438b4b16822d1c59e85490a9617fc4478659007a11b2053c0d1031e02ec05f811d0326063408d879f028a24241fe823d0ca2064440b8183014e243425e82cb0c661dec36e847d0902240c48585e7046e23dc1db82950a2d029e068818f017602fc08e8193031a046c3cf814512120ff43288191102e060c05385e50bd2242c481829d090212e4356865f0c22151c53f40a78a560ccc068818f017602fc08e8193031a046c3cf8145121208f43288191102e060c299833b065623dc162829502960edc31682f50af20c8c1f784510f0a18f42cb88f5044e020405383c3040e23fc03a889081a302ec0c7818d0a4a0cac27283b70c8e02fc05d811d023606340c784e5076e138c0818900817f064c0c68533067602fc3dc80d107fa0fec4f6855713c503460c680bf017620840c788fb01a220ec2408155097e060c0a483b709ca1b743b485f512b90526292832b0c8e055405d882101a220ec240818d031e02fc47d84bf0306052436e8769053a14cc19d81630b7a151c3084163831a02fc08189e70b26055405d882101a220ec240818f11f612fc0c181490a3a04cc0fe866d0e420a740c987b90a6214cc4ac876f0c5e058c4f1803b072a0d3c2a083cf010e26f42d8853882c704cc0fe8446829302ec0c680bf09c6279c0a581038b5e16d429c40d182aa063405f80bb031e052408180d109ca076a0aac18d017e063c299833b0ca2192c4f683b713de)) (q (ReplayFast.packedGroup 6 0xb407a80f3088a106413b8587000a0d045948b5100261b641b8834a8b0f00b40c9818d055e161c04b476b832606443d247278e4e2c1a3a7c18f032210dc3fb474d87921b4c6be83988e6f0efc1a44727801a2c6a36fc343083d1a3629f85388cef2d1458a8b83069e14c419b81930a660cec5d68a29072a07d40ea87c901422cba31dc0111ae918d619b8193067606440138a3a8b830f1c43842298a660cec2ee833703ea0cac1148127167a2d245828b470b820754531859514d1058e5bf8ba10a4a064c0c7853306760cac5a083ed0452084c0b187a3010a24c22d9c4450db1083e0108b248343003c0098b0282df064c0c6816f0342083c03c87b701121f5a107c193031a063c3d180890f3d06860c6818f00ea021403988f282df00e4039820e8073064c0c787d900f21ea200dc5b3003600e429885250386068410f846b000a05bc21045b3807214940c6818f0a5616cc25a85b980ca03822d9c01b0a4a0ccc19d8207026e1cda0d0c333067615140d0416b80ca04e201cc01b0a62149419985330676070c01c816b08ce08fc1f58137040d07865a18b130dde2cb20b5c01b0072151401b833306760cac0b581c90ed6089a0b5c16b1b7d00e600d81c30e4e007c0ca85b30072078459d8b63169a2d845b283c9001e28b431b40398e4e007c00d81c30b6614c4292846b0a660f9c0e085b90072182e58b85e1162900e62ef801f0c162d5459c8b57079200e2305c5df13e603922efc44d08a62eba2dccb1116822e8c5a98b9f01fe113c47145b38a62006c0e1852508d61c9c210802302dd06f658980ff16a9067e292853307ce064c0c6833b0656089c2ef8a0b1006020c54d416b80361c9c0cf816a82df006c3938a3d04e205ae12d81bd0293188c29c41378a86217201cc137007218da062c8a9114617ec456401b82922e2c0a4801b000e05ac0028191032605bc02c874f00b60dc40e780c516ca2e0c4478bae818b05bc393801b000a0644003819300b207ac0b58149033e1d3c5bd8b5f089a1a34062416f8e4e006c00f816f000a0cdc19d8a3d03ea14ec2d9416b82d61c9c00f816f0a7614c419b8615086a18ea062c33703260cec0c881cf03ea27fc06243e5858212c4053416f8036052400385b907ca05bc5bd43e587ca16e22efc5df173a1d345d045df87920f345d443e586760cac11185250a660f940c6818f03222e345cb8b8b16be2d441e48769126222044e080b90b87036c31b416f831a064407980f504ee11145cb816f171516e60c9818d0a4a14cc1f2833b0656088c04d8b3e82d71c9c6db85b302d60cdc195801b000e06440c680f5051116ce199833b0ed505ae22282770036001c00281490e4e14940c9853306760cac1f2822311662e2c5bd85c303621b3c3828359167e0f245c640958656141200dc09502d60094001801b0e4e0cdc19d85750a7214ec0fa8a3c812b05ac00d8193031a025404b85b90b1316cc29c4587841a2192167c0dd01be20d2107c18d031e24c4041890082d70524292853307ce0cac0b5801b0e4e0cdc199833b171a2df45c58b3f0f0a161c5c583c9031e064c3d4818d041e0844199833b040e2ca416785df00ee008c1a483710f010b3e1678b930af6063c0c987a9160214c419b818d0306162440482d7099618545cc86770c6a182c3b645878f0a0f242c9818d031e0ccc19d80831202081c594857b00e6280c2c4858714261b7c507478587921e123d2c02700b51e160c987e1031e24c42c983330676081c594857b00e62a5c2c4858715422a7c36fc2d70996046c45b8754803705243938525066e064c0c783330a660cec195819107ca088c51c8b8d172e2df45c58b3f16521d3410989310fc202840398b0f0dbe21dc00d89fe8dbf0cec19582230a4a14cc1f2833703260ccc0c88b8d172e2df45c58b3f0e9a1b7c1098877004e22043f08047161d0526199833b040e05244198541172d1dd62a0885c8ed7217410341498e4e05243b587850326063419d832b0b26088c04d8333040e1e943ba47af973217845c747a5831a064407a836510651e160a48b3e8ed700c459f41a19066081a0a4c7850a4a14cc2c9808107d60cec1958223006a098c0d0825b0ed605241608b8d171e12745b4476b8a4a14ac42f41a18e4e064c0c881a1033e01643b5478586561c9c3bac337051236da3b4c33706660cec195876886c706340c8836106c603d23b5c5250a66164c04083eb06760cac111833706662e345878b7d0796084c2e5476984262df22e5c193032222043f08045146105260c9818d0b9605223a6c3c707962d0239bc5710b7d1c9e199833b04051c86199833b11f11c2619b833b0a7607bc46c470183ae07545b846fd8a4a14cc29e853b07d91be651b8b448b77012c3cb41278326063409385bb0fba02243dd45bb832606342dd421f8a4a064c0c68533005e025404b821f07c91b8e24b82b3014d1b7e5c58337031a0ccc19d832b03222e5c5be8b3f16be0f2c10987091102036c4e04441887a110429a46d7804a201a368c61d0bd9099613282588d9b13f423341bd837a096231dc2710bdd14be210841f090613f4235430d839609040e6417b8c8e14bc27f842081f30c3407c817a82fb05f40bf802d01f1171601380f286ef0d441bb44338a6e162a124c24904050b6e13882da860710cc20f40eb81d6) (q (ReplayFast.packedGroup 6 0x14c4292819303220cb4009800d0cee007c0f78b06865b0154093802d0a6214940c98191035e003c58181ef8c9e11aa0d7c1950745049e0ca818d031e0644482884501720e8a02ac00b042200b42988525066e064c0c6833306760cac0c88699002a005c0088b3316362c0c3a7864f0c6a1d64232812706e2113425d86ff0e061ad46d180550f82039c4228291035e073c0e9805900522c9a0d7c5510aa60ff411e8481065901560c881930d3200540088b030c9e049c195833706660cec00b8b1b0e9e1d645998211001618d41b884bb0e0e19bc3818d8d089a14c4292802d08ca015446c81ef035e028c590832b066e0ccc19d874f0eb2002c0c78191019e1b5c2118417165906be195833706660cec3a787590422049c22685310a4a00b4232800b1632058459081751b72067a02ac19300aa00a40128b271632074c0d780830f9d1a660058337031e0ccc19d832b032237740098b25169d105e24e84168cef064c0c6818f0f8201b448246358326064403089f900b518660c6818f00d203820c1c18d031e060a2e5c18d031e04e22d2c7130731161e4e280d91109160e2af84db00e6159e03c878c89b7064c0c781910abe206c03a8786823f084433286af023d0f7e26d83de8abf063c0c888250326064443980710f25047e0b0811f0dc60482273c1f90c2d136e0c9818d031e136c47f80710f79136e0c9818d031e01e403a879e897f155430a44398a7e20ca1f6c06709b50f7e0c9818d031e26cc47980730f6d0f6e0c9818f0ffa2a14038896a875b063c0c8881b00e621ca1d1cb1b003e2c8a090c16102410abe2ef863684c709c43724229886a22c2108c02d16bd047600d852503260634299852b06760f0c2b886390b1a14e408e809b148e16946c441c3831a063c0e1412f895e04ba0e1c4af030701a409c41719152036c5604043832606340c887bb00861e220b5c02d145a177c5b24163803e2c1a027c9d7009d054e05d8b6c824f2cac00a8b74820310e420e40f396ee007c5ab40d1879617fa016cb2901a2064c0c6833b0656040401681c3024e03cc15782230e1236a2079c263014e04040e18127031a064401680f304aa034419b8193067600143b5805903de157c2b386d0825f06340c7816a824f06340c88101005a03cc13b80d1066e0ccc19d832b16fa2c3c5b981d1001a20da080cb3f025e0344093801b04c6035c19b8193031a060c0c7833306760cac0c881c3044207b45808b7d161e2dcc0e880a10fa21e843c587b50f8e1f1425f82d30232139c117821102a605c408086ba825f034419b819306760644013801d0ed601641c981c303dd0346093801b04c6029c19b818d031e064401181a5035204bc0f180d1003e095407b80f30d32001c01681390ede08a40b1839596d62d4c0a18b2a8453008c093801b025e03440c681910352098c053825501e600b459f8b0f024e006c011818d032206a413180a704aa03dc2228b8d165200344d7412f824e006c01181a9034a098c053818d0322273419b833b0066363a093c263066e0cec1ef81c3024e001c00180270af20ebc11481f5147a04ba1b1c7850e022e12097c3df167e098c1958127000e15e429983df006a14941d783ed05e616d431280030a62009c1148395069617a412c8277086a0cec0e1822107462e2c1ef8263024e001c2bc83af0452009c0e1867708962e62093c1c307be098c053818d032203d4079827704aa0eb40028579024e0e9c097836304520cac2bc83a7088a0cec11083db07462cfa1edc5310a660d6c1ca43a396f60f141d183db0b061e140d886cf0e0a0d645c543a386760cdc0f681930322172c5878785145e1f1c023885286c70cdc19d822903ea069a114c6fd0a7104be13183ad0af2049c1d3818d0322001407a85310a4a1dac1ad812e824f098c0c6819101ea070c29885250452049c31a836308c60cfc20f436383260644327412784c606440c680f5075a0e8c2988525024e0dc41b1875f025d160e5818b11161600542c34363866e070c19d82630322063407a80a701e60eb412a8005045207d41d183b107be069c1df833b0656088459f8337067607d45878363170e2dc42c18b2686c7064c0c6878506c6172c3e380851329172e3b48b9686c7064c0c685cb0f96020c4d042298af214c429285390a7a04be6df8462824f0eb41d18263014e0cac2bc818d032203cc12a80f506760f7c0e182210a62149409785390a7a118c59f841f067e049a097c579014e14c419b8615045204bc31c85ec825f14cc19d812f0c3217b2114c5310a4a14cc195864704520e541b18538875b098c0c6819101ea14c429280090af20eb41d7874d07b61b7c231478583a207545bc474d84c606342bc83af032203d41ef85250a660fb41b2853887bf064c0c6833b065600b403382af012e0f7c0e1822284c7098c25687ae8b0f064c0c681910cd61b6431b86cf036606c40448087161e012c3c444198f5a1f6c03c87fe876f17845a2426384c61eba0b7c49702dd0d562f08b2e82df0e741cf83c502dd0d065d285e11755098e5c682630036070c24b833703260634199853306760cac0c88b8b16fa0d041db8221167e0f2420c83990e9a1c442228d6b0d9203dc07a835504ee009c0d88b0f0092012c3ca441982de2ca21a0c32b066e0ccc0e1833b16fa098c5c5818d0322) (ReplayFast.packedGroup 6 0x33c2d281bc80a300f438980a6809b1114036823f078a08cc1b8801f00ee01a400d81910326193c01e818f00a21e1c3c6865d0cb21c5c33e80a7009a01e41cc8b1280a31494299801f00ca01a411f83eb078a08cc1b8801b0322064c327803d0176073c05c8b03014e014433f8716817306440c9864f0a6614ac05c84db0eea0f0a05dc5250a66007c032806907d615140038589039102e601e807300e216940f0406d803e01dc034801b088a001c38d80050322064c327802d066e0cec19581f5034a0314144806c814f0e7c596406f803e18640374077803e06340c780e080df007c0c6818f0b72063c0c880a7017201bc5a98b9f0042033c211807680df02ec6d8806e817706440c7820e81730f9400f40a78422007c0c9818d031e064407082c107ca043400380a704ee039405c864f0c1502e600d803d173a2d045958b110cba236438b82cd02dd01de01e810a80ab22544a34043877e20740028348803f14c4016852500aa11ac03b886902a62e64298802d0a4a01542358077003e21a40338211032600f419b818d06660cec19580b90bbe010c31b86cf078a026c04b820d005e1cc45be40b98a6200b4292805508d601dc43480f2812b007436b401f8a6200b4292805508d601dc05d811d003e02e404a874f01e502e610881610af200f4229811f0cb218dc36c85d91ba20f1413c8869075e125c09280b902860d5205cc2c9031a064c3e08191108a011c23f82110a1a1a7c6d582b4803f084405d8161032601dc298802d0a4a0154235803d031a2e8c59a811f01721d3c2ef87c100e601c450289b5003e1c8208ec18f0322001408e8b2501710476298802d0a4a0154235807710d203cc298802d0a4a01542358211017605840c9803d031a0cec19584530c6e19c44e281451b52089a05dc0770a6200b4292805508d62d2c43483b6817300f459a8b4b16b6050c08f407780ee10d403b842300aa00f410880b917462e7c5b58b9d089e136205cc2110bbe0d045c7803d09b202ea03bc531005a149402a846b00ee106c05c8ba301e717845cf40b9842200f42ef86591ad602e45cc8211032606341ab867b06e20f141a580050006025a05cc2110bbe1be401e80550cb235ac298802d0a4a11ac19b8193031a0cac0cf8da90a8618dc36982890cf208245d5409580aa00f45b58395023e2d0203bc531005a149402a846b0a5604aa036c06d017101be01e8b59167229145aa405580aa01dc29c806f04c501de02a8023066e06440c9864f0a8a0cec29e81f5034a006c0c9805500460cdc0c8864f0a8a0cec29e81f5034a1504199820700ee0efc1b087f280df14dc179801a80db025410840558a4a00b4298805508ce06440c9864f066e0cec195806d051207b403b857507d21d94110806f017203161b18b0e817308440c68191111901be19d833703da084403780b9012b025406f80dd1b8502e60d6836316190256108818d0322218c06c89a480ef0cdc195802d0512149419d8647044603cc51f8077018a02e404a859700dd031629883370c2a0cac2928647042203145108a8b1582292c2cb854b1761031629883370c2a0cac2928647031a03144dd89e113ba165c2fd8bb4818b14c419b86150422064406d8171018a215c2a58bb280ef08440c6819100ee20e450e40f38a660cec2ed85dd019714f4419406f842206340c8806f0b0d02561088095171102e6108818d0322288406f80dd109d025613d8bb480ef08440c68191143a037c06e884880df08440c68191059d01b6292802d0a62015423381910326193c295833b0656151401b8735054201b405384b504c2032c113406d8a4a00b4298805508ce06440c9864f0a8a00dc19d8735066e07dc0e582550a720cdc292802d0a62119c39a86150da101566df802d0a62149419b8533095a01542ba86230c36025401b84350bd61854391837f07d604741a240558a7214c419b865b0c2a00b419585450a0a187c6bd4043807a19aa020c3bf0ae6162a01ec03d008201540098015001a2d3c0218b0a80ab0104591801700222c6c581804388861c7a020c041003e06843934041832606441c981eb00c100f601685310a4a064c0c88055007a0104009800d003e2c1c327846b0026003458381910326193c5a98211008601b42298b5a80db004c0068b07038200b419b832b0512064c0c7894700da1fb2021c211032606340c7819101be225403689b6808301540208b2b0322064c3278b03001e06ba020c055032a0e8c02a800f16060704593834f042200b42988525066e063c195819105122cd4235845304f6251c05c88a2807b01540c9819100de195c01e804100262c0c327843500ed010601e804102c6195c21a81910326193c108802d0a621494232867701e6110c32b40418326064458d8b030e9e193c03b403d831a0644021803d008220f203bc32b066e0ccc19d8759042200b4298852508ca2cac226812680df01540ca81ef00de0e8c03b8211032606440078b030c9e2cac2268435165d01de22282110326064403b800f1606193c595844d083a2cba03bc211066e0ccc19d832b16361d3c3ac844f166901be009800d00de0cfc03b40f396a611345ab4077888a065410881930322007c20e8b0701e6193c2268b5280df064c0c6818f00ee1e7c03788fe80ef064c0c6807700da1ef20f7c055005a))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc17f8984838302f445e88750f32218c03883fb03810cf6577833d15e22a1c5398aa311b625dc32682d505320bfc3b6829c871b0aac2b880f314920c2416c806d0baa174430a85210b7d0e2e1398498870713142618982822f109c392831b1bc61dec3188a1f022e2be2136c5710c72163431085a30be9099e133826d00d90de625887830dce0b0408685e90eae18a4187857502f50dbe27d817c85eb15e425683a682a70efc40e82f5051621b42008152855b00c43af40bb87b20f440108153055a02ec1a643638c721632188c097062202621aec005033d0cfe0e881d719610c5e45680df109d0b8e64d833f193d09fe30382fb05220374171831704fd0b8e30382e286af0fec355435581b603744ea4341928a25dc303897c867f112c64e433d8316061c3d543358c82185419a85dc867708c4022876683db2f6c0f68bd4856312541588614866f0ccc2dd87f48667012402288ba840320443df87970fd60bfc06c8200865b07440e98bfe85c70bec22440c985c60322019c033050e0272195c579074d0c961eb803106f60da2190c3b900dd0c7e0e9814e863b12342f382a504b103ce2b8862e813b027412c405187a2014201ec03d00ce03cc1e9881c84d709ac15f42df80ce042a16dc45f006a00e420e42cf8842107c166c45b086201ba163c36d0d9a0daa0b1c40702c50b0e21a83450dbe0d2a071cda301c5099608485c48397008413781090396265c1a5423784e609620f4c8cd08410716140826481d707a407541a180ce2272093c2d9024d057627b83ff00dd056e27e8162827300741c1871f08f608dc24184d509fa0684037412d88c20f641b440eb8a7e209c0148393003a087402e84090ce6023440c40d3842e0712063c4af07720ef40348437085a01bc06385011485031e09f813905ba0572029c5ef0be200840f980d304b6096406a82b105be056c09680c701d6014a15dc25507a90ad62a28878855f0dcc23a86f4855b00841a4834b07fe054a0a7c14f033505162108145083d0a8614387de853f0eac1d38069043d0a6e0c484c5017a0a6a0bcc57d009215340bc420189e602242cd842482cf059c04482fd040105ce17c84f102e5011e023829108fe0412149c58b14aa163a13cc3a9000a0d32131c48500dd06be4cf84c1035d006e00d8db6820f0c7418f8321064a041a130c68b052e0ce4359831f0209091e27783f30db9089e0c384cb107e0a72110c54d06f1087e27d817e8387070c670411189e20ab2029c05302210846204843e841f083c108886301be215a108c0d901b6292a107c9a5106203744cc41af87fa06ba0e6cd051a6207ec616412987fe04a204ec1cd061a027412e820d85b20c140364209802a07ec1d981998b8e066209dc4350275081e29d85ce840710040374201852605ca0facbe517c2074c5f141ef9946075465441ed83a62f5a0f5c50108c507860e88bd2839f332c668844b199d072e28085c508d103e607c817e8393091c2c641c3984e07ec67841c1809202aa0dec5270c2906ce1258202835f08f4054416b804210dc0b541a58a8a08fc52c84f700dd04860098143024100e607a80fb091e00e20d0c3ff071a0d220cbc25f032d067e21a816a832731dc0c8c5e118fd063e686818d8bc234220c1c57906dd05ae0b5841c82e30b64036401b80360b6a0b7c01b0d6d05ae00d840482c7006c3364153803611020a2c01b071504ee00d86ac825f006c100412780360a7a08fc01b0b55047600d83e08217006c16340f3803610ea070c01b1355031600d89148177006c16140b980361d82052c01b0149029e00d874280fb006c39e407980360aea03bc01b099101d600d84e0807f006c01f407380361b02037c01b0a6901b600d833c80a30ee40288005075501461bd83b90691013600d803100ce0da434283ae807b019c17a40398546044a00fc01b003a0e0422f836906da0d741a58d6911420ffc21686828037007c03b8069171a007c03b8065167e00f432e87170a56006c299806907860ec41cd83cb07922e5c3ba8b8a805b155c03e401b80a202e401c8b19003601b4582801d1af1006e5a0801f007a084401685310a4a2d14232844d0cba1c5c2d3818f00362d0c03780bb073a01d4039892a80732ca405c8051003e00b42988525032606340c78333067600e403481c3014e119424b804d00f2081c101881d078a03140b58a05120a01cc3e040c58fe60dc40c98191018a05ac3cc818f032220a403988ca818b00f410880db0cba1c1c1a94079809a00f410883df017602142e18078807300b429885250a66006c1f383df0072021423580bb84220f7c05d80db0326063c20c40bb832606442af856709b502e61a7806f0099029e0c1801e80df06340c7801f092e0b0409d406d803e08440c9819103861d3c00d8b3901fe160a028c18d031e007c032813900da125c0c9818d00a20f1404d820d1652006c0c9819107be160c108804d007a19ac367801f00ca0d3c10f80d903662dea028c01b0326064402883df00de160a03cc55f00ea0eb2037c03d009a170c1084039831e0f6c01c807500e624a2036c01f00ca01b424b83ed0422013400f806514720f14097803d055d01b62e5801e809b01bc5c58445003e00f41088193031e06443278077000a01a400d806d046608fc1e2804d01b601441ef83b1067e) (ReplayFast.packedGroup 6 0x5460b2815114fa28d40b389ac82cb268c519816714e905460b2826d048a1dc423c828d133a28bc4c687c88207011431c85eb0ae2040c2ad8538820705440814165830a062c3da4103808a081c0a18639093215c42f58045040e0aec2c580710e3e07cc10885a1041e040a0acc5710415050e31c85710b160c5420e8158820701142b6853d0aee18e42b8858b00e217ac24c82ab0af603dc0b2862701e604c420e80b90206026c62841038102040c0a140b9860a02e2081c1f30205059620e8639008a15dc2b6853d093217ac155807103be026c07b81430ae2162c2bd834b03e603240818c5082a318e4020410381ba222c23b82e302ca040c05e82131465050e62781cf111504ce5ef8bbb02862f4a08dc97515d61604099829c820b1e9c4b3895f12c625a40b88960808b05e424c86390bd60aac038815103be185423785210d4616bc15885710b160b842bd841d04e61ac429c8295020a0c243108255058201cc323817d0492164c2a1854100c2040c0f6811b008a208c3d3896712be258c4b48961031205c61fe84e905a5046e07b811b009605c402a81f482e3012c05e81c10a9a05c45768bf30dee2fc20e0cbc302862fb20b8c54d03a62bcc50d811917d1046e04d822f01ba01245e48bcf03a62f1a082c6390ae2162c038849904e614e435885eb0b5e05e415581510c2a11bc29085270d460ac431580410209011608b864d053a01140de8790822f231405e8ae0808b1ddc3bc833903ba046c4608adf008a1602081c165022e1f245338a5f14c6296c2658102822f045c0e083fb0c9a0a74113877903ba046c53c84e914dd045e3e787cb022e1f520b2c91b12321e8448e891f124a13a41f9818b0489041614a841d03be0b842b8857b096a0454086830f057601cc03685930a860924116828900c2035c08281650316088448d8919123a247c0b889248443070417782d7053a1dc43bc8dab03ba088408d80bd10cd08865298a3305e20ada0e0ca7714f629c453e84c5020505963d0878b0f9a1f5405e80da820b07b41108189020a06ec32881bd0f521e9c3d987ab0f5a13a40b241bd817a202c400880f0fea13a40e041bb8f6202f4406410585320114082869f0d421a946d581570376077408d81bd07f60dd411e897506a2260211ec29d017a2bd20decac9152606f44b34221845e08841998049118a22f446088b90986040e2748102845f1e643c387950f22045c3ce422184422384475882d11ba234c460864d09860a742748157045d08861fe85c90ea61d6c6d586bd044222bc43e8823037b0bc416482b682f3054431c84990bd616bc15585710b1605e431583a1083a14e40de85b507aa04320bcc1510c7217ac24c82ab0c2a148418486470b6a21720b2c3f305a504c609886a882a318e42b8862701e617ac24c82ab0c2a148429385af0582107402084b481bf08f40bc40d9853205941aa8a1701b22ae2044c09b02a2314406e80df05fe02f404482d882a3026c02a815105aa0c4e1e781431821083602a8151841a233c0a88840841b083405e8ae685ff037406f80bd010724043d4808312610b6647a80850f450b5606e80bd01bd022606e80df0112021c05e879e83df2f245fb83cd17e907b60f6833f03dd0b4e238824484db130c31842458c9a130c12241bd8ae218ac31384f9037a12d2134c24b0bb9091635581570c6108be0c5847306ad082e28f84cf0b7d080614781ad05ee09f20efc313017105e614781ad02f105c632684c30c6213a41f9883e82b315c431c862701e6133c27d81350969050626784f500dd049e0798a490c8a05c2038c5710c7216342f580710aaa20ca038c4990c7217ac15580710c29037e06f81271412020c54c4127810a021c4e140df900208043f140dd84d21e543c480890f1d015602a881f01be037440b40db898610ac0a0863080e318e4290861701b603cc26785710c4e01c420882c1077e12d206dc6170ae218e42c684070bd6126406d84cf09f201bc309826d0a71036e30b85710c72163420382ab14920c2416c806d0baa17442df8521066901c62b885390ae218e42c685eb0aaa01c4315826d0c4d01c61c584990c7217ac2b8858d0aaa01c42228617080e0e34267862102b2107412a82c1057a077c105844506de18e42f58499055615ec09380db0c29083605e835481b711bc24880da8417133c27b8de083bf168424a810f124e13ec0374127883a0dbc07b8cd681b7036c06f80dd108220f440b81171099036e40f812709da036c18b889b113e22ac32581c187e6089a093c9d313a2277c08bc4e907e6193411340718ae218e42c685eb09320aac03884bf106501c630b85710c72163420385eb0932184c038833105b21774105862680e3126431c85eb0ae216341c5838d0a7218e42f5848709221254309846f0c2e133c2b8858d080e1264155857b04da189c0ac807100da291c093820d0bba0c1c2c9811715de2bc45438aa315ba236c4bb8ae71572285c16b822f0996077a08bc383022e07044c1898512c620a4495893512e2251c48282d5045e077e1f98291064507060c380bd117a239c47288cf0c9618c4123877a80e308b4127824504a20cf41c181c115c62a244728a7b1026260c14c804b00e20b4c05e81de8383193431887770ef21df435c8297084e0704414892b123e24d40c482d50532)) (q (ReplayFast.packedGroup 6 0xfc05c816d0a72051c15d855b0cb6052c02385470af603cc013806100aa0fc4289806f02f212ac254809b01ee022404080dd045e31441fb820c810303dc28d80b7009601741a080d90265017628d80bd020a0fe41f9811a80970cdc02580bd02090156086857b055602e405b829500ba08ec0558081022e037406d84a90106015407f80d881b701bc1dd812a80bb036c11c823103761e3a013c10f0b42009c02e8005013201d408bc4fb060e04d40bf40db820e036c088c1111271036e14781ad01b626044ba8991105a166c13f40db81b61ddc35381d9066e02f447088eb11a613a40be4107914e2aec05e894a81bf126431c85eb055601c403c80b70ae2162c14a82e1008a184c081803f017205b429c81470576156c32d814b008e151c2bd808701e6050427a83f10776118c235878301ae0af4036822d010603a449180810156037c06d87710616044408388a7017a2aea083c28f020e06b413e4111954a02f4444410785ee0bec55640df92ea263c4c889670f6225ec49c882d098613bc23c818b0092098419d40db847a0a7447540ab8ca2056407d81870eb61d540ab829d02e2059c08b8173017a131412388ee810702dc04d80db030e020c05e84c5020e05c4189811101ba19440a885a10ea61d6c3ae803b0616114409380df051e061c13e81ad07de1fa40a680aa824f2acc5638479048d041e0c3864d05ae0a743b887790efa378c0ee80fb020e0fbc1478ac5156a2a342778d930c79041e06f8ac50602276a06fc2f705f20bec4e5408382ce0a743b88779051a077407d808281b7036c09389690f66263c49d80df1299021e27f85b680f301140a3857100f2021c07984ff0b7d021e03c86390bd61264155807105c215c42c580450c26040c01f80b902da14e429f81470576156c32d814b008e151c2bd814109ea188409883f108c611ac208878301ae041c0a1817102ce131404380e902e6109c397872b03fa077407d881515560cec475417388fa11e446240878136021a0b3cae115ea2af440780df154d021e0c384c5022208ec0a8875b0636109c23c8a95010e1fea088ca2b15ca20545558afb05fa021423c864b0221050e06b857b09960a743b887770ef20a3418586b903ba050c07d8083084e142c23c87f9152626344fe408395d2286c55d80831019050e06b857b01d20c1c036822d0b9a050c55282011575050e213847d08f22302083c0d7028603a4183892300da0204116815912ea263c4c889670f6225ec41684ef08f20124261810682b317343a9875b0eaa378c228815702ce09b40ac817082cf1eac19b80a882b3264c4a682fb09de165431e41438136036c09381710f66263c043893a824f18c4136850912f625bc49981671205036e3b88779051a077406d80fb8476173206dc975129624243d88083810a05ca03cc6390bd6126415580710ae2162c0228103017205b40a382bb0a8e15ec0ac80db07e2148c1dd85bf0c4204c404180fb068209b43bc81dd025601e411685cd1322252c303898081f718e42b8858b008a040c038816d028e036c1dd85230b7e05642bd80fa810718e42b8858b0bd601143098103007e1264038816d028e050c2df85390a7e0aec32d814b008e0ec42bd8d25010603ee17781150255020e04d8083190635546ac8213079624c2041c09b01f6357c64983c9010503ee07d8c87078e17043d489751286037c49840fb84260f3449840db808a1c7c24c827300e218e42b8858b01b604c402281030bd6184c037807d007e126415580b902da05e404d81590a7214fc0a382bb0ab6052c02383b103f215ec2d080f70cae061402a8bd9196608d42f086ef1899036e31c85710b1617ac0228613020600fc24c82ab00e205b4037817902b214e429f81470576156c32d814b008e15ec09381ff06961c7c0f9800b000603242d080fb02aa06143bb80550d72132c6568bd9066e074406d8429194a11e425e4185992e078464a415582aa09b414e897882fb061c326822705a611cc56f4179828e0c5427d80f282db102438f843e82b3126431c85eb055601c405c8571008a14e40a382bb0ab6162c3098103007e052c023857b02b205c2043c599010e05b40d78c7104ea0744632417195b22adc550880901be2baa0acc0450c7217ac2b885390ab6162c3098103007e052c023854702b22b9440a8af715ea2aac23c83f3009208e40438377098e02a20acc639093215c42f580450a7214fc0a382bb0ab6196c2c58613020600fc0a580470a8e15ec11d83f502a21d6c35e816500820d2c0f98143000a000c04b815902db16640438c4a82cb1fec40987ef0fd20d440d685991a5105665538aa9152a11c4024837682a30fd42e6414b8ae2157429c4103828e056201fc3ff02ba00fc07940478c7217ac02286130a8e15c42c5849900e20b84155857b020614e432d81470ab60aec0ac81510c4e03cc05c8131028213d41f8840908d6035c0a580e9060e01b4116804702ca29dc5408a6714a22494435864b08f20a4453884ef05350596136829d1239011e3bb8779067207742e68a6310ce1f4c0238a4e82a3151c2bd831503be13fc288806f08d61e0c1f8840901ae1aa40a5c14b0a1205443aa81570c6229c427889ac82a3054427887cb02da29ba0a8c9a905d626520a5c1511236296c3e58a6f14d629c426584790295) (q (ReplayFast.packedGroup 6 0xfc19680fa80972ffc63c817f1a9500fe0c58119035615e408a802b0096019c3a583dd022e0684254803f00de0e2402683688097062c08c806108f6076c1d8810903a6012c6088c7d028a31ea025c04b03370054333404b83a616a43358c3100962162084c5e10ca5033613582731b7a08dc06682bd054604220ccc5e1187100f601e8026831702ec0304129829634ba074c53b0bc2356205dc5e11a69018617982290252150429e806100ce35046a28c770b5202e600a8c2e80c315042bc8061017203a43a580bb1a8903a66a283b103a630bc0a283bf1a8502ee2d48c76817314f46a04061802a005c0088c1f17821cb41c080bb0d1200ac1b482cb075d00fe01583dd070a102405c82e7062202640748177007e01820c4cc131916051600a81fb033104a61148d2c804b0094421411f895a04a42bc83af149a0d941ec811e8253115421740b5895a108420f84830af2051400283bf025202d2028c4ad00a210820bfc1d10e3a18220a5c1d3029505661e3817e829f143c0468cec8297053c13b85e4811b0564670814b19de10d40cf873b003a11140468bea830f18141ac415999d2056c2a2815919cd06160eb820882b333ac0ad854119c2052c0ac8cee82fb10d4396415999e6074c0448cf10412309a0a5cceb02b614ec29e8159029605f467d8cf719f20f1c0c28173194106161e3801702ff367c20a863682fb05f40accceb02b614ec29e815882af10d40ab417d8bc233b20bcc639057505ce22181f305160dc41d8887082ab10dc20e81550d35041e08386f4824b00bc10b81e680eb00dc03a8319024a1bc20b8c3c702df18dc39f8d9e82db0f1c31f40c5806e0b1432d838700260b34062416783f6221a059c277016505961e3850682bb19742ac40ab803a00ac055415b99ea1784676808119d636a40acc43519d233cc0abc41f083a055624b84451b05020621a8081014d027e04f873a82a30ec4273414f84b2097c6b940b384be02ca02cc9b100b1035601082731b7a110c06a82dd076a0a2a084c109051102a61388db704b6187c05b408583c60714138816f0346096c042859c811b02342f180a88293052420f414d803a067a04fc45b08aa10d404f808100dd052e2c28ce2828f128c181412d872204b20a1c35d00110506383866f0dfe1ad40ea86750bf2154a09ec4f504c5047622a811c81f3111c0f440f581f203d209accb3002e3422098c5730b2104ae201840b0085040621a873b00ee0d12067c021086e04041a38381004204ac21b845b08be0d1c1bd835b06c20b3c03784d3019d04ae216837d068902e6018836880a3014422a83d1059a02e420f405188b6115409580510a6e04d41bd81310e5104d622d845502560b3405c827880a3014405c83a68267007424281b68263000c1a4409f8b6213446df408186f60d2c1a2800307fe1ca2026c57900a200c403381a107ba1d2c1af804d09ea12cc040872d013d04be6b18d650b8e3582096c38f00dd02d6095843105ea080c1a4409f862202d43bf8329013d04ae1de8320825313d427e83a6824f0f041c7801d0691045e3a584cf0341020601a83dd01020ee41b4845900dd022621a802680fb01bc03e845d0841004e2a2841d01121082006c013002a00345ea40cf81aa045c06741258aca06fa08dc1fb185d02e625280b882331504179411785520cba062c037018a0864140828500da099c6eb825a82231c3420f410f8bb21cfc0924089806e0222054c0a9020f1a44385408d83ae0dcc478870a80bf1114434405984ce03da003c007000a017c02c808d048613aa029c27300a5032600282c10dce169c25980c9027904160f2808282071cec6df8445092e158a07dc0010cb21afc36480fb033503fe22280dc81f721840d840db8652036a07bc2bf04b20a0403640e38bc2319a070c5e11a05037e1be845506d903760b080ff01c61ce206dc24d09b9036619381f681a7004c33240bd910602a205cc4a100dd02de2f685f1091a0a92059c01103a2053a044c4cd09160222058c0370a8a0074055c851070202ac0ad836a815706d439440a983ae00440cd409b8b7a009a026c3dd0099014e2218052811300dc0d24085860a04ba02bc02f00ad020e01780d2810300d40964079899e04a200fc02b003d01d61f182ac80e3133c0ae405d83f61bca02dc4090785011e023805a80ab100c1f5404b83f6353a024c485081a01ba023c06f091202cc058824d01c10116128840e807f090411140278c7212642f582ab00e20b84013824b00da0af42b886390c4e190c01f85550a7100fe2ee852d0c29009e24c86390ae201140a382bb04ba18e424c85710bd60aac02285390a7e051c15d855b0cb6162c3098103007e01c40a580470a8e0b842bd80b902da01e405b829501be009c18a83090c42298403684df045a01d4087806100aa012c06e805d03ba012407d879a80bb1de4399815511d2059c417884d11ca12e42098119093d012614b81dd015203ec02488c08097015404d818900960174040817102aa1de40ee80fb02362ba2040c1ef010203ec08381ad022102063ad875508a2055c054833b02aa02144e4405d837603ec3aa815702aa05940b840558a3614642898055045e06f4025805d0f5501561fd83fd07ee2b5a013c0df093218e42f582ab00e201e405b85710b160a5402286130206) (ReplayFast.packedGroup 6 0x1f204dc0cd180501be0128001029e127405d803106fe01bc3a2407d8ede354a037c3c51b3d017e0b88c7c80030094000814f00be0b0400b80151b7a306a02fc05f004a00040a7810d04ee1b9c12f8379063e35040128001029e1b9c12f810d04ee0c7c04540619492021c079405f80be0094000814f00c20de40c94061800200940a786e7021a01843b78025029e043413b86e704be0de40378d4500fa350a037c10d04ee01ba03ec3cb0426362c36786c70d961c5435f86690afe0672037c5e10be6354a030c76f0ae205e202fc0250002053c1bc80251a6e00ee012802c80330f1c2ff4001819a00040b58018807310b403e40198002024c00080190072052c0a68bce807300e400c800100be00ec00a8017181900ee0b8876f029a2f4201cc019000201840b58c7300de045401d8035002207440a5866b18aa1b3c6bb8c90806b00d46b4845f094e107407a803914ca0c9c10f406f810231ca030c01900c200545db800b00320004037802b028501be00b816b188d018600c800100c22f2c0a58081179d018600e819f0001017e0128c750033017c00c806080c7005c0088bb880bf00040b58063000201bc00c805f0002026c08a8181029634bc16d863b04be096412d82770566043c66c409b8cb21b2402f8019000204540c0814b180e0b6c5f28c09065a35da031c02500c6017e04d800100de00643b780251a7a009402f409b8002026c040c53d0101026e3b780191a6605fc5fc401980020064049c00b033d012e1b885b28033000400c806f00960094031c14b1a71012e00c8001009601bc012876f19aa018c69e404b80020064025806f879205ba025c1150002060400c804b0ede009469e404b879a18dc2f9844504ee249a00cc01900de0454012800b009501be00c8017002a00040b58c1c803300640378001022a06040a580931b2e36c413b80fa812733646a6827b1b6203ea037c1290033000421a871e800300040378019002e014c624406f80020064037802501260f240b981348127005c0298cc080df00640008011022a2ff4012806f012634b2037c00b002e32f4025c02b00d6002200cc0010022005c00a8115035617845e28019184500060258c770096000402ec14b1a8100060008025009634dc32e8751135e0f246a3876f1a8a084c2cf85f28097064401280010cba1c5c01683c90bfd00b62f08d3e80030094000804b005a32046428c8b18260ecc02e8bcd00560e0409c8c8903a606243318c8d0d8a1d7c38a83c50da901760b38c12805b012c00080251a5a350c61781151a6e0ecc016806b17fa00ac6ca404b8002012c0128c1118f615bc63a404b8002009402e809b009601bc025866b0d8a02d42b78db11a9d02d669d866303a634e204dc1390cba1c5c6d8809b1862353c2b78d3c8137034402fc17f17f50176000802500ba04a2025c65d0e2e0344025405d8cba1c5c695876f01a2355c2b78c368003000463b80011a5a15ec02e80cb00a6009c31c8cb308460c7406985ed0d2a1832000c0250002197c32e87170332017c068806f9b6230c202fc0cb1b62012c61d400180020094037811500be0ec41b34001804a000404d404b8b5234e2000cdb1019600940008693022a014c013863900be108c18e83430bda01ac004825f0056030c0258cb8813734ac094865d0e2e03442b880e90a71024e035884a80df1784643405f813620cc31c8617057206cc219405d987e15c46d8865b188216a461e402584520174012805f00de024c671405d804a017c03780b519c5009602e80930049017605a8024805b07ec016805c804b009402f822919d9028e04980b480bf03bc02f80938966145c03380c90582024c05140b38dce02cc08640ef80be02d603484b30a2e15e405a405f80be143a05ac0b5058203bc281862c81df043416086fb027d02d603484b301920434160800901de04fa03fc00d177a003c60b406f804a342402fc025007900fe2f08d1e807b17846864025804a01fc3338025807e009416f805f0e321b1404a8bfd00ba00f46a1405f80a632ca012c03f002a19ac3628025012a0cb4331814b007a3522012c067002a178433086810cd61b3c3628025180a074402e81b11aa209dc0a982ed1976125c12e82b30245009600a8067003a08741c980250e6e0ec465d806f1aa100fe01f805f00ff08a4617405f8cce00fe02f803f0212005433586cf0d8a005403f8005003a042c5fe832d1a82351c1b9811680ff005403f80b5033e35046a181d30cc502d605a87371a820dc40e981168213005433586cf0bc201fe00a8d4d03a6216c4308d7280bf01fc02f822918ed017e084807f007e15e43b2805f177e05fc618405f802a19ac362805f1a8a300c05a805d1a9d017e1e6817f0c6e017c5fe410980fe00fc0848015002e30bc0b58c1a821315e438f8765021210d46a241098cba1c1c084407f80fe0134066c01103a219ac36781b104ee096412f863a80ff00fc0c8811500fe005c00a800b0bc2308c0d580cc80ff15e43b285e100fd045e32e86590e92085200cc0190199042603f83cd030e17ca03fc6590d0e19743838d5300c60f342f9821300fe0d6207dc5f31a95022e2f08d4c80ff022c13b844502be249c66e406f83f601fa025c5a9009500fe01f82f2809b1784602403f807e0134030c01500222efa026c18b0a7a)))) (q (q (ReplayFast.packedGroup 6 0xc008819101d600dc00e802902ea178467a834f0cba19ac33287070d8a1a5400a80611b4200cc1d2806304be06e40038d6f01fa01d4060804e802b337422685151aa500166dc8003000a00462f08d5302b234fa002c0030bc231fc02a8011002a01040028cdc802b192425e83c506e2010a008c0110146014c330803f0d0200541d2825f1ade070c6028d51008a30ca00acc2519be00bc5f34011889a028c02985150cc200fc6058d6719f6310c3408044800b0a1c1df8573106626c43768259000a187c36183a702d2376c2c740038006004400a8c35002e17840298cbe802336e4001801100ba007c01340118006017400f80110099000e0018192803f151400f4005877e0a4c09585ad07560e9c021829f000a124c09e8654800736e4036802b00ce14fc0198002805701b40338545106600cc02980b1005609dc0168d411a8a350c66b8d4719662ff42e380e503ae1c742fb87470a9d00b601582770a8a00cc0168cd91a9a32d43b98bfe805b00ac13b8545106600cc016815b0dce097c05e8c010a922efa016c6110bb2111411f802d078a1392036c2f30a8a019e69a85e11a590106020812b011d01462298514809f30c40288c32805f0dcc0174045814207ec03d402f83ae00ba01fccc3198a2f741e68696806f049c31c808e805f0284027402b806e151403887de8043005c0b8401980e6344a009c0190c66008400c803f005e00ac00980671a8235146a18bfd03ae0824617403f804200642a281831a6d00be01080190056022a010c0190042151401581830026019c01685e11aa635346198c05030a3542010c019005601cc01f4019803200bc0104027802a01fa010c027003336e400c80851a8a34b46a180211a6e0f1c6178d470daa1c443878d6b0d7e19ec0228cd680430064042857900da35041688095004230bc0408bfd19661bd438c86c480ff00445e0406780fe0162017c09b0de1006605d8db9004e024401785e11aa634fc1e3801900fa192466e40198dd601140a786c50e2a0062022c059042e0a1c0318237020a0032017c0910af201b42f08d531aa235342e3802f0af201b46a680a300ce26c402c8217010611a466e80c909ba11340568045180a075c53c408385a2002c1438063046e1b1465d87191865018e1d2849b0d85009e2b8806d136201640138639063a17b415d810500c6020a036c02f0a7e01fc036809c80fb005400b807c81230244271409b8aea016431c85d1039102466dc8046811f02d41348040811701cc68e4085808e3442004c00b0011020608d8d4280ff14fc0924075996e07ec60d40738b26011c0c7806f80023412031c2a703ee01cc12780b2800700dc2a2837f0d1a1c6c39182c709fa000c3f3405d8a8a0a1c15081c70449011e6858047007a01746844061850e026c132826f087a07aa02ec1571a0d015e05f86db0f01015629f82f280a30f3425b40479a1a08a40c640398072343c0128cfc807300e402e8cff1a32346c0a6873b17de11141b981410e1500e601280e1004a08a46804035878a1e02018c44506e61b62015c05700e9007e00e838100560004428836b09fa0b1c29684890a4e011a009c01d070200ac000823311aa13f4099800908ce024404787df01da193a000c0010026117c01c841c802702041bc809f000200c41ae8435028e1cec053811d08b60d8418884090689000600984ad0af204640008539023e001443488b100c201bc2f481a705d206a2009c06318ea004c03180a519aa007c00080130a7a36a403180351a7d007e0098001010a018c69040138026018c69f40139b62004c0008063003e335401acd3d0036002c06140138002018c1bc801b04e236dc0658ceb0152002c12d80b704ee108430e8445163a1764666400180a20204031801300aa0002009c05100c600d400981ab003e01fc1bc808d02d605f439d8ca701fe2fba01ac03b0027018c028808b19fe01442a2803301562fbc6648013088a0de401a808d01ba329a045c05100c6033c02a80c50115033e01d8d2080ff332401d8ccc800331ac0008c5e80e30c3415a80d90449018e0498070801b01fc0068062806b151401b80df086e00d405340cd8046067a065c0a5015235a2061c27b0be501b61408285018601b417282ba80e3020432e87170e7610d404f8dbf06c2125c1ce83b1068900d6067869b00e21ca200fc45f003e1d8c0b580348193090406d40c3936203da03ac54500e902d61df8130816715c41b1403b832a00ea04dc287039501562a2809e8007026c00180550e45026e1bf81630e81022e01b87350e46116c29488fd0201021e133825880cb00ec684405d8bae345a01dc05d0126052c02e803b019a05345ff405d80ca02e4032803b00b900e66b484a308be0c9401c40658336019203ec0531845019601d814b011500ee01d8379000200ec0328b9b00fa00ec0598001007601945cd804c80fb02cc5fe403b80fa002c01d819f017101f6012808700fa02d43b78171029a026a05ac14d019a2fea043c07d010205345fc81d10cd61b1436781b104ee022412c81cd032d01f6012803b010e01f410e83b10ede34dc0ae8d44810f0094000803b1a6e1974696871700621c8c06583c51a861b54617407d819a2ff2037c625010e18aa01dc03b002a005c06a8c1a807700ec012814f00de178432e87170032) (ReplayFast.packedGroup 5 0x32bc2b48cfc802b067c1ae82df086a0d140a3808900b604ec6df8079013200341d884970016361c690400d842e0162003c35d086a04ec0b580010356004c3c180890032005c01d80070ede00840a681f1001a36fc20e8147094e0814025834500b60f0c03c8097002a0c440bb80f1010d008601d801300dd007e32e87170221006e00d8d22800b001400ec0cd0005001600b80050ede31c40008c69086a055c4588c6a800b005c636800118d20224066873b029a31bc6078005088a2f240fd81068037178469240198026009200bc0130076001200ac21b0ba602bc12940138046006a008c01300050016002801118c2000462e80470ede318c21a819f029a10740058031178d00460718005800a000c01e80651a0100160378003008e00043b781030071000e0028003000236e4003c047003100160018d09007a000e6dc8007000a000c0088015002e31f40aa8c44802b0014008805f000500460018005000231ca003c005000e31d2002cdb900060de40018181002a0014003801d0022336a00ec01119aa05540108c98802b000c00e8015000a354c69f8155004232ea00ec0d70006000400e8069095e107c29780c707510076001801d088a108424b841d002a33d421b8c33024232ea00ec005002a354c1e6807d0c6d0056002800308a600541cb83c90da61c0c6d180010456114c06b8379136203e40a7817b02c2147450a8a0b04ee17f412c825d142216bc2f3853f029100560028003000e000411580d706f226c407c814f02f6058469e8453079a2854301869c800f08a400140059b7200140018001072e0de40c0822b000e00040088cd2800f001c1cb8379011a05844d8817b000234cc1e58a15012619946d186010c06039a008c14d050e1954141846d02d6115c0894005800a000a003c0011a69001600082291a55000e001819b0171000e0018005000e005409b8011191e03ac00a803700223214646801d02da009c6294011802a04dc00f8011003a335c013cd910dd601aa008c01f003a004200fc0eb002a007402083bf0e6e0d341b884d7025a0efc2548035065500566dc8c77003a005469b83c900ad00560758029003a05d4676856b0102081400a8cd70c1e0e9200ac34f01ae11a40b08d6f04be095c6e689b9136a114c09740118cba1c1c38b86e11ab601446ae40079b720014001801118ee001c21c8bfd1a8a34dc6a083cd06e60abc0a885c0800f31dc003801519ad001e019853f1a6e2ff46a28d43000e3502008c0050022000a00acd4500a2351a008c5790d1a004431c8040802331dc2bc868d010235045fe8d45079a0aba003c37303ae0592002cdb9000a)) (q (ReplayFast.packedGroup 2 0x541d8843502d6000443b8caf17ea003c00f4015801600141148089086a1e0c0b580010e7636fc3748445092e053c0018d21002e0f243478352801b002c114801d1a41002e16f8089086a1e0c1ae813b02d600040cf800b004636fc20e8147029e125c253801500ee012404c800d1a42012c00bcd271856) (q (ReplayFast.packedGroup 1 0x6003814d0452022421a878306ba04ec0b580010016001400683710cae0b0c1a2814f0006002424b83b11a42158400b400d801a002c00e800b000a) (ReplayFast.packedGroup 0 0x10006004c0c7400380020654008803b0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20138 : (runProg 6 (evenMask 217) (s20138,get4 s20138 0) p20138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h70 h73 h85 h89 h98 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u122 (R u113 (R u98 Z2556 98) 113) 122)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s20138 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4876,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1139,Z5275,Z1139,Z1139⟩,⟨(R u112 Z2061 112),(R (R Z6824 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3011 57)⟩,⟨⟨Z300,Z4971,Z300,Z300⟩,⟨(R u89 Z1388 89),Z5417,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2261 48),Z7138,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3375⟩,⟨⟨Z579,Z5065,Z579,Z579⟩,⟨(R u32 Z1582 32),(R (R Z5907 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),Z7494,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3644⟩,⟨⟨Z775,Z5179,Z775,Z775⟩,⟨(R u98 Z1848 98),Z6418,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2754,Z3881⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4910,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1195 u85 85),Z5302,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6912 u70 70),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R u125 Z3147 125)⟩,⟨⟨Z354,Z4995,Z354,Z354⟩,⟨(R u96 Z1444 96),Z5564,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2326,(R Z7200 u123 123),Z2326,Z2326⟩,Z3433⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5083,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1640 32),(R Z6042 u70 70),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2473 112),(R (R Z7570 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3680⟩,⟨⟨Z926,Z5200,Z926,Z926⟩,⟨Z1899,Z6586,Z1899,Z1899⟩,Z2817,Z4752⟩⟩,⟨⟨⟨Z154,Z4929,Z154,Z154⟩,⟨(R u96 Z1232 96),Z5347,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2180 98),(R Z7018 u70 70),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u125 Z3251 125)⟩,⟨⟨(R Z480 u9 9),Z5017,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5695,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u48 Z2359 48),Z7265,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨Z671,Z5127,Z671,Z671⟩,⟨(R u98 Z1753 98),Z6134,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2613 113),(R (R Z7667 u21 21) u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3763⟩,⟨⟨Z979,Z5227,Z979,Z979⟩,⟨(R u98 Z1962 98),(R Z6724 u70 70),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2837,Z4778⟩⟩,⟨⟨⟨Z192,Z4945,Z192,Z192⟩,⟨(R Z1328 u25 25),Z5377,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2233,Z7088,Z2233,Z2233⟩,Z3321⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5043,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5772,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3536⟩,⟨⟨Z735,Z5150,Z735,Z735⟩,⟨Z1799,Z6258,Z1799,Z1799⟩,⟨Z2671,(R Z7821 u123 123),Z2671,Z2671⟩,Z3858⟩,⟨⟨Z1018,Z5257,Z1018,Z1018⟩,⟨Z2021,Z6765,Z2021,Z2021⟩,(R u57 (R u49 Z2907 49) 57),Z4818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z4881,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5285,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u112 Z2071 112),(R Z6872 u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3052⟩,⟨⟨Z320,Z4975,Z320,Z320⟩,⟨(R Z1411 u123 123),Z5497,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2275 112),Z7152,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3385⟩,⟨⟨Z593,Z5069,Z593,Z593⟩,⟨(R u96 Z1602 96),Z5966,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2456 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3656⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5184,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1853,Z6434,Z1853,Z1853⟩,Z2780,Z4734⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4915,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,Z5306,Z1199,Z1199⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z6954 u70 70),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,(R u125 (R Z3154 u121 121) 125)⟩,⟨⟨Z378,Z4999,Z378,Z378⟩,⟨(R u96 Z1451 96),Z5575,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u125 Z2335 125),Z7209,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3439⟩,⟨⟨Z647,Z5094,Z647,Z647⟩,⟨(R u96 Z1645 96),(R (R (R Z6054 u21 21) u70 70) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),Z7601,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3710⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5204,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z1919 u97 97),Z6614,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2821,Z4760⟩⟩,⟨⟨⟨Z160,Z4933,Z160,Z160⟩,⟨(R u96 Z1241 96),Z5356,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2202,Z7046,Z2202,Z2202⟩,Z3264⟩,⟨⟨Z502,Z5021,Z502,Z502⟩,⟨(R u32 Z1522 32),Z5713,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),Z7312,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3500⟩,⟨⟨Z679,Z5133,Z679,Z679⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z6154,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨Z2645,(R (R Z7673 u21 21) u85 85),Z2645,Z2645⟩,Z3800⟩,⟨⟨(R Z985 u81 81),Z5233,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1990,Z6735,Z1990,Z1990⟩,Z2864,Z4789⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4949,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1338 89),Z5381,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2239 u123 123),Z7098,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3325⟩,⟨⟨Z545,Z5049,Z545,Z545⟩,⟨(R u96 Z1560 96),Z5819,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3572⟩,⟨⟨Z739,Z5155,Z739,Z739⟩,⟨(R Z1813 u97 97),(R (R Z6302 u21 21) u85 85),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2675 u114 114),Z3863⟩,⟨⟨Z1025,Z5261,Z1025,Z1025⟩,⟨Z2026,Z6780,Z2026,Z2026⟩,(R u122 Z2991 122),Z4824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4888,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1165,Z5289,Z1165,Z1165⟩,⟨Z2083,(R (R (R Z6889 u21 21) u70 70) u85 85),Z2083,Z2083⟩,(R Z3078 u58 58)⟩,⟨⟨Z342,Z4979,Z342,Z342⟩,⟨(R u32 Z1419 32),Z5543,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z7161 u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3399⟩,⟨⟨Z616,Z5074,Z616,Z616⟩,⟨(R u96 Z1606 96),Z5994,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2463 48),Z7532,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5189,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1859 98),(R (R Z6468 u21 21) u85 85),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2785 u114 114),Z4741⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4921,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1206 32),Z5332,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u98 Z2167 98),(R (R (R Z6978 u21 21) u70 70) u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R Z401 u70 70),Z5004,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1458 96),Z5658,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u125 Z2340 125),Z7221,(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3451⟩,⟨⟨Z654,Z5107,Z654,Z654⟩,⟨(R u96 Z1649 96),(R Z6076 u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R (R Z7655 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3733⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5212,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,Z6658,Z1924,Z1924⟩,Z2828,Z4764⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4937,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1247 96),Z5361,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2208,(R (R Z7056 u21 21) u85 85),Z2208,Z2208⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z508 u73 73),Z5031,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1532 32),Z5744,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R Z7330 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3506⟩,⟨⟨Z693,Z5139,Z693,Z693⟩,⟨Z1770,(R (R Z6186 u21 21) u85 85),Z1770,Z1770⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7680 u21 21) u85 85) u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3825⟩,⟨⟨Z992,Z5248,Z992,Z992⟩,⟨Z2004,Z6744,Z2004,Z2004⟩,Z2870,Z4794⟩⟩,⟨⟨⟨Z261,Z4956,Z261,Z261⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5395,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u48 Z2243 48),Z7103,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3331⟩,⟨⟨Z557,Z5057,Z557,Z557⟩,⟨(R u32 Z1574 32),Z5842,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),(R (R Z7429 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3614⟩,⟨⟨Z747,Z5166,Z747,Z747⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,(R u125 (R u113 Z2712 113) 125),Z3873⟩,⟨⟨Z1038,Z5266,Z1038,Z1038⟩,⟨Z2030,Z6799,Z2030,Z2030⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4905,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1181,Z5293,Z1181,Z1181⟩,⟨Z2110,(R Z6904 u70 70),Z2110,Z2110⟩,(R u125 Z3135 125)⟩,⟨⟨Z349,Z4991,Z349,Z349⟩,⟨(R u32 Z1430 32),Z5559,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2302,(R (R Z7176 u21 21) u85 85),Z2302,Z2302⟩,Z3425⟩,⟨⟨Z622,Z5078,Z622,Z622⟩,⟨(R u32 Z1629 32),(R Z6030 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2468 48),Z7540,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3671⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5196,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R (R Z6486 u21 21) u85 85) u123 123),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2797,Z4745⟩⟩,⟨⟨⟨Z139,Z4925,Z139,Z139⟩,⟨(R u32 Z1218 32),Z5342,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u122 Z2172 122),(R (R Z7007 u70 70) u123 123),(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u125 (R u122 Z3189 122) 125)⟩,⟨⟨Z470,Z5013,Z470,Z470⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5687,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u48 Z2349 48),(R (R Z7234 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3460⟩,⟨⟨(R Z666 u73 73),Z5111,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1654 96),Z6102,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R Z7661 u21 21) u85 85),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3759⟩,⟨⟨Z969,Z5218,Z969,Z969⟩,⟨(R u98 Z1951 98),(R Z6714 u70 70),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2832,Z4773⟩⟩,⟨⟨⟨Z188,Z4941,Z188,Z188⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5373,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2224,Z7074,Z2224,Z2224⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z518,Z5035,Z518,Z518⟩,⟨(R u96 Z1546 96),Z5766,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R (R Z7337 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3528⟩,⟨⟨Z720,Z5145,Z720,Z720⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6218,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2661,(R Z7792 u123 123),Z2661,Z2661⟩,Z3830⟩,⟨⟨Z1014,Z5253,Z1014,Z1014⟩,⟨Z2014,(R (R Z6752 u21 21) u85 85),Z2014,Z2014⟩,Z2888,Z4805⟩⟩,⟨⟨⟨Z267,Z4967,Z267,Z267⟩,⟨Z1379,Z5404,Z1379,Z1379⟩,⟨(R u48 Z2253 48),(R (R Z7112 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3339⟩,⟨⟨(R Z562 u73 73),Z5061,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1578 32),Z5862,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),(R Z7472 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3618⟩,⟨⟨Z771,Z5173,Z771,Z771⟩,⟨(R Z1844 u34 34),Z6378,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u125 (R u113 Z2724 113) 125),Z3877⟩,⟨⟨Z1095,Z5271,Z1095,Z1095⟩,⟨(R u48 Z2047 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 Z3003 57),Z4864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5277,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u112 Z2064 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z3012 57)⟩,⟨⟨Z308,Z4972,Z308,Z308⟩,⟨(R u89 Z1389 89),Z5459,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2269 112),(R Z7143 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3378⟩,⟨⟨Z588,Z5066,Z588,Z588⟩,⟨(R u96 Z1599 96),(R Z5954 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),(R Z7499 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3647⟩,⟨⟨Z777,Z5181,Z777,Z777⟩,⟨Z1850,Z6422,Z1850,Z1850⟩,(R (R Z2757 u50 50) u53 53),Z3883⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4911,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1196 u85 85),Z5303,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2136,(R (R Z6915 u70 70) u123 123),Z2136,Z2136⟩,(R u125 Z3151 125)⟩,⟨⟨Z359,Z4996,Z359,Z359⟩,⟨(R u96 Z1445 96),Z5566,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u125 Z2327 125),Z7202,(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3434⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5085,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),(R Z6046 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),(R (R Z7571 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3703⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5201,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1901,(R Z6594 u123 123),Z1901,Z1901⟩,Z2818,Z4754⟩⟩,⟨⟨⟨Z156,Z4930,Z156,Z156⟩,⟨(R u96 Z1235 96),Z5349,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u122 (R u98 Z2182 98) 122),(R (R Z7032 u70 70) u123 123),(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,(R u125 Z3252 125)⟩,⟨⟨(R Z484 u9 9),Z5018,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1519,Z5697,Z1519,Z1519⟩,⟨(R u48 Z2360 48),(R Z7281 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3491⟩,⟨⟨Z676,Z5130,Z676,Z676⟩,⟨(R u98 Z1756 98),Z6138,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2614 113),(R (R Z7668 u21 21) u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3764⟩,⟨⟨Z980,Z5228,Z980,Z980⟩,⟨(R Z1974 u70 70),(R Z6725 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2838,Z4779⟩⟩,⟨⟨⟨Z193,Z4946,Z193,Z193⟩,⟨(R Z1333 u58 58),Z5378,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2236 u123 123),Z7089,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3322⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5044,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5777,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),Z7404,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3542⟩,⟨⟨Z736,Z5151,Z736,Z736⟩,⟨Z1801,Z6262,Z1801,Z1801⟩,⟨Z2672,(R Z7825 u123 123),Z2672,Z2672⟩,Z3859⟩,⟨⟨Z1019,Z5258,Z1019,Z1019⟩,⟨Z2022,Z6766,Z2022,Z2022⟩,(R u122 Z2984 122),Z4819⟩⟩⟩,⟨⟨⟨⟨Z35,Z4883,Z35,Z35⟩,⟨(R Z1147 u70 70),Z5286,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 Z2073 112),(R Z6879 u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3061⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4976,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1413,Z5526,Z1413,Z1413⟩,⟨(R u112 Z2279 112),Z7153,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3394⟩,⟨⟨Z612,Z5070,Z612,Z612⟩,⟨(R u96 Z1603 96),Z5974,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3658⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5185,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1854,(R (R Z6458 u21 21) u85 85),Z1854,Z1854⟩,(R Z2781 u114 114),Z4735⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4916,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1200 u85 85),Z5308,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6962 u70 70),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,(R u125 (R Z3156 u121 121) 125)⟩,⟨⟨Z379,Z5000,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5582,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u125 Z2337 125),(R Z7213 u123 123),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3443⟩,⟨⟨Z648,Z5096,Z648,Z648⟩,⟨(R u96 Z1646 96),(R Z6066 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2480 112),(R (R Z7652 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3712⟩,⟨⟨Z936,Z5205,Z936,Z936⟩,⟨(R Z1920 u97 97),(R Z6622 u123 123),(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2822,Z4761⟩⟩,⟨⟨⟨Z161,Z4934,Z161,Z161⟩,⟨(R u96 Z1242 96),Z5357,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,Z7049,Z2203,Z2203⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z504,Z5023,Z504,Z504⟩,⟨(R u32 Z1523 32),Z5720,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z7323,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3501⟩,⟨⟨Z680,Z5134,Z680,Z680⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),(R Z6162 u123 123),(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨Z2646,(R (R Z7674 u21 21) u85 85),Z2646,Z2646⟩,Z3813⟩,⟨⟨(R Z986 u81 81),Z5234,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1993,Z6739,Z1993,Z1993⟩,Z2865,Z4791⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4950,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u89 Z1339 89),Z5390,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R Z2240 u123 123),Z7099,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3326⟩,⟨⟨Z546,Z5052,Z546,Z546⟩,⟨(R u96 Z1561 96),Z5833,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3579⟩,⟨⟨Z740,Z5157,Z740,Z740⟩,⟨(R Z1814 u97 97),Z6314,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2676 u114 114),Z3864⟩,⟨⟨Z1031,Z5263,Z1031,Z1031⟩,⟨Z2027,(R (R Z6781 u21 21) u85 85),Z2027,Z2027⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4892,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z5290,Z1167,Z1167⟩,⟨Z2084,(R Z6894 u70 70),Z2084,Z2084⟩,(R u122 Z3092 122)⟩,⟨⟨Z344,Z4981,Z344,Z344⟩,⟨(R u32 Z1420 32),Z5547,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),(R Z7168 u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3412⟩,⟨⟨Z617,Z5075,Z617,Z617⟩,⟨(R u96 Z1607 96),Z5998,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2465 48),Z7535,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5192,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1860 98),(R (R Z6470 u21 21) u85 85),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2787,Z4742⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4922,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1209 32),Z5333,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u122 Z2168 122),(R (R (R (R Z6980 u21 21) u70 70) u85 85) u123 123),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R Z403 u70 70),Z5006,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1466,Z5670,Z1466,Z1466⟩,⟨(R u125 Z2341 125),(R (R Z7231 u21 21) u85 85),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3452⟩,⟨⟨Z658,Z5108,Z658,Z658⟩,⟨(R u96 Z1650 96),(R Z6078 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R (R Z7656 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3738⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5213,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1934,(R Z6666 u123 123),Z1934,Z1934⟩,Z2829,Z4766⟩⟩,⟨⟨⟨Z176,Z4938,Z176,Z176⟩,⟨Z1250,Z5366,Z1250,Z1250⟩,⟨Z2209,Z7061,Z2209,Z2209⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z509 u73 73),Z5032,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1533 32),Z5745,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3510⟩,⟨⟨Z694,Z5141,Z694,Z694⟩,⟨(R (R Z1787 u3 3) u33 33),Z6198,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7683 u21 21) u85 85) u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3826⟩,⟨⟨Z993,Z5250,Z993,Z993⟩,⟨Z2007,Z6748,Z2007,Z2007⟩,Z2876,Z4795⟩⟩,⟨⟨⟨Z262,Z4957,Z262,Z262⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5397,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u48 Z2247 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3333⟩,⟨⟨(R Z559 u73 73),Z5058,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1575 32),Z5843,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3615⟩,⟨⟨Z749,Z5167,Z749,Z749⟩,⟨Z1828,(R (R Z6354 u21 21) u85 85),Z1828,Z1828⟩,(R u113 Z2713 113),Z3874⟩,⟨⟨Z1039,Z5267,Z1039,Z1039⟩,⟨(R u48 Z2035 48),(R Z6804 u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u122 (R Z2998 u114 114) 122),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4906,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,Z5294,Z1184,Z1184⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z6905 u21 21) u70 70) u85 85),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u125 Z3139 125)⟩,⟨⟨Z350,Z4992,Z350,Z350⟩,⟨(R u32 Z1431 32),Z5560,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2304,Z7179,Z2304,Z2304⟩,Z3427⟩,⟨⟨Z628,Z5080,Z628,Z628⟩,⟨(R u32 Z1635 32),(R Z6034 u70 70),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2469 48),(R Z7544 u123 123),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3672⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5197,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z6488 u21 21) u85 85) u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2807,Z4747⟩⟩,⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨(R u32 Z1219 32),Z5344,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u122 (R u98 Z2176 98) 122),(R Z7012 u70 70),(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,(R Z3234 u61 61)⟩,⟨⟨Z471,Z5014,Z471,Z471⟩,⟨(R u125 Z1502 125),Z5689,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u48 Z2350 48),(R (R (R Z7236 u21 21) u85 85) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3465⟩,⟨⟨(R Z667 u73 73),Z5113,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1655 96),Z6106,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2602 113),(R (R Z7662 u21 21) u85 85),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3760⟩,⟨⟨Z970,Z5223,Z970,Z970⟩,⟨Z1953,(R Z6715 u70 70),Z1953,Z1953⟩,Z2833,Z4774⟩⟩,⟨⟨⟨Z189,Z4942,Z189,Z189⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5374,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2226,Z7078,Z2226,Z2226⟩,Z3317⟩,⟨⟨Z519,Z5036,Z519,Z519⟩,⟨(R u96 Z1547 96),Z5767,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),(R (R Z7339 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3530⟩,⟨⟨(R Z721 u70 70),Z5146,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1796,(R Z6226 u123 123),Z1796,Z1796⟩,⟨Z2662,Z7799,Z2662,Z2662⟩,Z3831⟩,⟨⟨Z1015,Z5254,Z1015,Z1015⟩,⟨Z2015,Z6758,Z2015,Z2015⟩,Z2890,Z4807⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4968,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1380,Z5406,Z1380,Z1380⟩,⟨(R u48 Z2254 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3341⟩,⟨⟨(R Z564 u73 73),Z5062,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1579 32),Z5871,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2431 112),(R Z7484 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3619⟩,⟨⟨Z772,Z5174,Z772,Z772⟩,⟨(R u98 Z1845 98),(R (R Z6402 u21 21) u85 85),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2734,Z3878⟩,⟨⟨Z1114,Z5272,Z1114,Z1114⟩,⟨(R u48 Z2048 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3005,Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z5279,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u112 Z2067 112),(R (R (R Z6827 u21 21) u85 85) u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z3015 57)⟩,⟨⟨Z309,Z4973,Z309,Z309⟩,⟨(R u89 Z1397 89),Z5473,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2273 112),Z7145,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3380⟩,⟨⟨Z590,Z5067,Z590,Z590⟩,⟨(R u96 Z1600 96),Z5958,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),(R (R Z7503 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5182,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1851,Z6426,Z1851,Z1851⟩,Z2764,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4912,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u85 85),Z5304,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2158 u34 34),(R (R (R Z6920 u21 21) u70 70) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u125 (R Z3152 u121 121) 125)⟩,⟨⟨Z360,Z4997,Z360,Z360⟩,⟨(R u96 Z1446 96),Z5568,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2332,Z7206,Z2332,Z2332⟩,Z3436⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5086,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),(R Z6048 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7576 u21 21) u85 85) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3707⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5202,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1912,Z6602,Z1912,Z1912⟩,Z2819,Z4757⟩⟩,⟨⟨⟨Z158,Z4931,Z158,Z158⟩,⟨(R u96 Z1236 96),Z5351,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,(R (R Z7041 u21 21) u85 85),Z2189,Z2189⟩,(R u125 Z3253 125)⟩,⟨⟨Z497,Z5019,Z497,Z497⟩,⟨(R u32 Z1520 32),Z5704,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R Z7288 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3495⟩,⟨⟨Z677,Z5131,Z677,Z677⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6142,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2617 113),(R (R Z7669 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩,⟨⟨(R Z983 u81 81),Z5229,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1977,(R (R Z6729 u70 70) u123 123),Z1977,Z1977⟩,Z2839,Z4784⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4947,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1335 89),Z5379,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2237,Z7091,Z2237,Z2237⟩,Z3323⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5045,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5784,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R Z7409 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3564⟩,⟨⟨Z737,Z5152,Z737,Z737⟩,⟨Z1808,Z6266,Z1808,Z1808⟩,⟨Z2673,(R Z7828 u123 123),Z2673,Z2673⟩,Z3860⟩,⟨⟨Z1021,Z5259,Z1021,Z1021⟩,⟨Z2024,Z6773,Z2024,Z2024⟩,(R u122 Z2985 122),Z4820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5287,Z1148,Z1148⟩,⟨(R u112 Z2074 112),(R Z6884 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3075 u58 58)⟩,⟨⟨Z329,Z4977,Z329,Z329⟩,⟨(R u32 Z1414 32),Z5528,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),Z7154,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3395⟩,⟨⟨Z613,Z5071,Z613,Z613⟩,⟨(R u96 Z1604 96),Z5978,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7510 u21 21) u85 85) u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3660⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5186,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1856 98),(R (R Z6462 u21 21) u85 85),(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R Z2782 u114 114),Z4736⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4917,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z5327,Z1201,Z1201⟩,⟨(R u98 Z2164 98),(R (R (R Z6973 u21 21) u70 70) u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u125 (R Z3157 u121 121) 125)⟩,⟨⟨Z385,Z5001,Z385,Z385⟩,⟨(R u96 Z1456 96),Z5583,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u125 Z2338 125),(R (R Z7215 u21 21) u85 85),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3445⟩,⟨⟨Z652,Z5097,Z652,Z652⟩,⟨(R u96 Z1647 96),(R Z6070 u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2481 112),(R (R Z7653 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3713⟩,⟨⟨Z941,Z5206,Z941,Z941⟩,⟨(R Z1922 u97 97),Z6630,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2823,Z4762⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4935,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1244 96),Z5358,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2204,(R Z7051 u123 123),Z2204,Z2204⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z506 u73 73),Z5029,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1530 32),Z5733,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),Z7324,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3503⟩,⟨⟨Z688,Z5136,Z688,Z688⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z6170,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨Z2647,(R (R (R Z7676 u21 21) u85 85) u123 123),Z2647,Z2647⟩,Z3821⟩,⟨⟨(R Z988 u81 81),Z5237,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1996,Z6741,Z1996,Z1996⟩,Z2866,Z4792⟩⟩,⟨⟨⟨Z258,Z4951,Z258,Z258⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5391,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R Z2241 u123 123),Z7101,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3327⟩,⟨⟨Z548,Z5055,Z548,Z548⟩,⟨Z1572,Z5839,Z1572,Z1572⟩,⟨(R u48 Z2408 48),(R (R Z7427 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3589⟩,⟨⟨Z741,Z5160,Z741,Z741⟩,⟨(R Z1815 u97 97),Z6322,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2677 u114 114),Z3866⟩,⟨⟨Z1036,Z5264,Z1036,Z1036⟩,⟨Z2028,Z6787,Z2028,Z2028⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4899,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1173,Z5291,Z1173,Z1173⟩,⟨(R u57 Z2095 57),(R (R Z6899 u70 70) u123 123),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3103 u123 123)⟩,⟨⟨Z347,Z4983,Z347,Z347⟩,⟨(R u32 Z1425 32),Z5549,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),Z7174,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3417⟩,⟨⟨Z618,Z5076,Z618,Z618⟩,⟨(R u96 Z1608 96),Z6002,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2466 48),(R Z7537 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3668⟩,⟨⟨Z883,Z5194,Z883,Z883⟩,⟨Z1869,(R (R Z6474 u21 21) u85 85),Z1869,Z1869⟩,Z2795,Z4743⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4923,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1210 32),Z5338,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u122 (R u98 Z2170 98) 122),(R Z7002 u70 70),(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,(R Z3182 u61 61)⟩,⟨⟨(R Z405 u70 70),Z5007,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R (R Z1488 u21 21) u25 25) u61 61),Z5683,(R (R (R Z1488 u21 21) u25 25) u61 61),(R (R (R Z1488 u21 21) u25 25) u61 61)⟩,⟨Z2343,(R (R Z7232 u21 21) u85 85),Z2343,Z2343⟩,Z3454⟩,⟨⟨Z660,Z5109,Z660,Z660⟩,⟨(R u96 Z1652 96),(R (R Z6094 u70 70) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7658 u21 21) u85 85) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3756⟩,⟨⟨Z967,Z5216,Z967,Z967⟩,⟨(R Z1946 u34 34),(R Z6694 u123 123),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2830,Z4768⟩⟩,⟨⟨⟨Z177,Z4939,Z177,Z177⟩,⟨(R u89 Z1281 89),Z5367,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2217,Z7062,Z2217,Z2217⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z510 u73 73),Z5033,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1534 32),Z5746,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3512⟩,⟨⟨Z697,Z5143,Z697,Z697⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6202,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2659,(R Z7774 u123 123),Z2659,Z2659⟩,Z3827⟩,⟨⟨Z999,Z5251,Z999,Z999⟩,⟨Z2009,Z6750,Z2009,Z2009⟩,Z2879,Z4797⟩⟩,⟨⟨⟨Z263,Z4960,Z263,Z263⟩,⟨(R u122 Z1353 122),Z5399,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2248 48),(R (R Z7110 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3335⟩,⟨⟨(R Z560 u73 73),Z5059,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1576 32),Z5848,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7432 u21 21) u85 85) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3616⟩,⟨⟨Z766,Z5168,Z766,Z766⟩,⟨(R Z1840 u34 34),Z6366,(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R u125 (R u113 Z2718 113) 125),Z3875⟩,⟨⟨Z1040,Z5269,Z1040,Z1040⟩,⟨(R u48 Z2038 48),Z6809,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u57 Z3000 57),Z4861⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4907,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1192,Z5299,Z1192,Z1192⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6908 u70 70),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R u125 Z3140 125)⟩,⟨⟨Z351,Z4993,Z351,Z351⟩,⟨(R u32 Z1432 32),Z5561,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2313,Z7181,Z2313,Z2313⟩,Z3430⟩,⟨⟨Z634,Z5081,Z634,Z634⟩,⟨(R u32 Z1636 32),(R Z6035 u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),Z7548,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3675⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5198,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6570,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z2810 u51 51) u53 53),Z4749⟩⟩,⟨⟨⟨Z152,Z4927,Z152,Z152⟩,⟨(R u32 Z1221 32),Z5345,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2177 98),(R Z7016 u70 70),(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R Z3235 u61 61)⟩,⟨⟨Z472,Z5015,Z472,Z472⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5691,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u48 Z2351 48),Z7258,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3467⟩,⟨⟨(R Z669 u73 73),Z5116,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1658 96),Z6118,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2604 113),(R (R Z7663 u21 21) u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3761⟩,⟨⟨Z971,Z5224,Z971,Z971⟩,⟨(R u98 Z1955 98),(R Z6717 u70 70),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2835,Z4775⟩⟩,⟨⟨⟨Z190,Z4943,Z190,Z190⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5375,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2228,Z7086,Z2228,Z2228⟩,Z3319⟩,⟨⟨Z522,Z5038,Z522,Z522⟩,⟨(R u96 Z1548 96),Z5768,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7341 u21 21) u85 85) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3531⟩,⟨⟨(R Z723 u70 70),Z5147,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1797,Z6238,Z1797,Z1797⟩,⟨Z2663,(R Z7801 u123 123),Z2663,Z2663⟩,Z3832⟩,⟨⟨Z1016,Z5255,Z1016,Z1016⟩,⟨Z2016,(R Z6762 u123 123),Z2016,Z2016⟩,Z2891,Z4816⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4969,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1381 u25 25),Z5413,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2255 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3352⟩,⟨⟨Z565,Z5063,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5883,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),Z7492,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3620⟩,⟨⟨Z773,Z5177,Z773,Z773⟩,⟨(R u98 Z1846 98),(R (R Z6404 u21 21) u85 85),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2749,Z3879⟩,⟨⟨Z1121,Z5273,Z1121,Z1121⟩,⟨(R u48 Z2050 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3006,Z4868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5280,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2070 112),Z6850,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3018⟩,⟨⟨Z310,Z4974,Z310,Z310⟩,⟨(R u89 Z1400 89),Z5488,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2274 112),(R Z7150 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3384⟩,⟨⟨Z591,Z5068,Z591,Z591⟩,⟨(R u96 Z1601 96),Z5962,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2437 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3651⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5183,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,Z6430,Z1852,Z1852⟩,Z2776,Z4733⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4913,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u85 85),Z5305,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2159 u58 58),(R (R (R Z6934 u21 21) u70 70) u85 85),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u125 (R Z3153 u121 121) 125)⟩,⟨⟨Z377,Z4998,Z377,Z377⟩,⟨(R u96 Z1450 96),Z5570,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u125 Z2333 125),Z7207,(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3437⟩,⟨⟨Z646,Z5087,Z646,Z646⟩,⟨(R u96 Z1644 96),(R Z6050 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),Z7600,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3708⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5203,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1918 u97 97),Z6606,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2820,Z4758⟩⟩,⟨⟨⟨Z159,Z4932,Z159,Z159⟩,⟨(R u96 Z1238 96),Z5353,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2193,Z7044,Z2193,Z2193⟩,(R Z3262 u123 123)⟩,⟨⟨Z498,Z5020,Z498,Z498⟩,⟨(R u32 Z1521 32),Z5707,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),Z7311,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3498⟩,⟨⟨Z678,Z5132,Z678,Z678⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6146,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2628,(R (R (R Z7671 u21 21) u85 85) u123 123),Z2628,Z2628⟩,Z3799⟩,⟨⟨(R Z984 u81 81),Z5230,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1989,Z6734,Z1989,Z1989⟩,Z2841,Z4785⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4948,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5380,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R Z2238 u123 123),(R Z7093 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3324⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5046,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z5817,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R Z7411 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3566⟩,⟨⟨Z738,Z5153,Z738,Z738⟩,⟨(R Z1812 u97 97),(R Z6286 u123 123),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2674,(R Z7844 u123 123),Z2674,Z2674⟩,Z3861⟩,⟨⟨Z1022,Z5260,Z1022,Z1022⟩,⟨Z2025,(R Z6777 u123 123),Z2025,Z2025⟩,(R u122 Z2988 122),Z4821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4887,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1154,Z5288,Z1154,Z1154⟩,⟨(R u112 Z2076 112),(R Z6888 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3077⟩,⟨⟨Z330,Z4978,Z330,Z330⟩,⟨(R u32 Z1418 32),Z5537,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),(R Z7156 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3397⟩,⟨⟨Z614,Z5072,Z614,Z614⟩,⟨(R u96 Z1605 96),(R (R Z5982 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),Z7531,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5188,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1857 98),(R (R Z6466 u21 21) u85 85),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2783 u114 114),Z4737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4919,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1203 32),Z5330,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u122 Z2165 122),(R (R (R Z6975 u21 21) u70 70) u85 85),(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3158⟩,⟨⟨Z389,Z5002,Z389,Z389⟩,⟨(R u96 Z1457 96),Z5603,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2339,Z7218,Z2339,Z2339⟩,Z3446⟩,⟨⟨Z653,Z5104,Z653,Z653⟩,⟨(R u96 Z1648 96),(R Z6074 u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2482 112),(R (R Z7654 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3715⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5211,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1923 u97 97),(R Z6646 u123 123),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2827,Z4763⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4936,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1245 96),Z5359,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2205,Z7055,Z2205,Z2205⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z507 u73 73),Z5030,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1531 32),Z5743,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),Z7325,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3505⟩,⟨⟨Z692,Z5138,Z692,Z692⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7678 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3823⟩,⟨⟨Z989,Z5242,Z989,Z989⟩,⟨Z2002,Z6742,Z2002,Z2002⟩,Z2867,Z4793⟩⟩,⟨⟨⟨Z260,Z4952,Z260,Z260⟩,⟨(R u89 Z1341 89),Z5393,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2242,Z7102,Z2242,Z2242⟩,Z3328⟩,⟨⟨Z555,Z5056,Z555,Z555⟩,⟨(R u32 Z1573 32),Z5841,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3613⟩,⟨⟨Z742,Z5165,Z742,Z742⟩,⟨(R Z1817 u97 97),(R Z6342 u123 123),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2708 113),Z3868⟩,⟨⟨Z1037,Z5265,Z1037,Z1037⟩,⟨Z2029,Z6798,Z2029,Z2029⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4904,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1180,Z5292,Z1180,Z1180⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6903 u70 70),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u125 Z3133 125)⟩,⟨⟨Z348,Z4985,Z348,Z348⟩,⟨(R u32 Z1426 32),Z5551,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,Z7175,Z2295,Z2295⟩,Z3424⟩,⟨⟨Z621,Z5077,Z621,Z621⟩,⟨(R u32 Z1627 32),(R Z6022 u123 123),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2467 48),Z7539,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3670⟩,⟨⟨(R Z904 u17 17),Z5195,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1871,(R (R Z6478 u21 21) u85 85),Z1871,Z1871⟩,Z2796,Z4744⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4924,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1215 32),Z5340,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2171 98),(R Z7005 u70 70),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R Z3184 u58 58)⟩,⟨⟨Z459,Z5012,Z459,Z459⟩,⟨(R (R Z1489 u25 25) u61 61),Z5685,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2348,(R (R Z7233 u21 21) u85 85),Z2348,Z2348⟩,Z3456⟩,⟨⟨(R Z665 u73 73),Z5110,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1653 96),(R (R Z6096 u70 70) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2511 113),(R (R Z7660 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩,⟨⟨Z968,Z5217,Z968,Z968⟩,⟨(R Z1950 u34 34),(R Z6713 u70 70),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2831,Z4769⟩⟩,⟨⟨⟨Z186,Z4940,Z186,Z186⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5368,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2219,Z7073,Z2219,Z2219⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z512,Z5034,Z512,Z512⟩,⟨(R u32 Z1535 32),Z5764,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3515⟩,⟨⟨Z704,Z5144,Z704,Z704⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6206,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2660,Z7787,Z2660,Z2660⟩,Z3829⟩,⟨⟨Z1005,Z5252,Z1005,Z1005⟩,⟨Z2010,Z6751,Z2010,Z2010⟩,Z2887,Z4799⟩⟩,⟨⟨⟨Z265,Z4966,Z265,Z265⟩,⟨Z1360,Z5401,Z1360,Z1360⟩,⟨(R u48 Z2249 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3337⟩,⟨⟨(R Z561 u73 73),Z5060,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1577 32),Z5858,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),(R Z7459 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3617⟩,⟨⟨Z767,Z5172,Z767,Z767⟩,⟨Z1843,Z6374,Z1843,Z1843⟩,(R u113 Z2719 113),Z3876⟩,⟨⟨Z1041,Z5270,Z1041,Z1041⟩,⟨(R u48 Z2039 48),Z6814,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u57 Z3002 57),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4909,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z5301,Z1193,Z1193⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6910 u70 70),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R u125 Z3141 125)⟩,⟨⟨Z352,Z4994,Z352,Z352⟩,⟨(R u96 Z1440 96),Z5562,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2318 u61 61),(R Z7186 u123 123),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3432⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5082,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1638 32),(R Z6036 u70 70),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2472 112),(R Z7562 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3677⟩,⟨⟨Z920,Z5199,Z920,Z920⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6574,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R (R Z2813 u51 51) u53 53),Z4751⟩⟩,⟨⟨⟨Z153,Z4928,Z153,Z153⟩,⟨(R u96 Z1229 96),Z5346,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u122 (R u98 Z2179 98) 122),(R Z7017 u70 70),(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,Z3236⟩,⟨⟨Z475,Z5016,Z475,Z475⟩,⟨(R u125 Z1508 125),Z5694,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2352 48),(R Z7263 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨(R Z670 u73 73),Z5122,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u98 Z1749 98),(R (R Z6122 u21 21) u85 85),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2605 113),(R (R (R Z7665 u21 21) u85 85) u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3762⟩,⟨⟨Z972,Z5225,Z972,Z972⟩,⟨(R u98 Z1956 98),(R (R (R Z6719 u21 21) u70 70) u85 85),(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2836,Z4777⟩⟩,⟨⟨⟨Z191,Z4944,Z191,Z191⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨Z2230,Z7087,Z2230,Z2230⟩,Z3320⟩,⟨⟨Z531,Z5042,Z531,Z531⟩,⟨(R u96 Z1549 96),Z5770,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,(R Z7386 u123 123),Z2401,Z2401⟩,Z3533⟩,⟨⟨Z724,Z5149,Z724,Z724⟩,⟨Z1798,(R (R Z6246 u21 21) u85 85),Z1798,Z1798⟩,⟨Z2664,(R Z7813 u123 123),Z2664,Z2664⟩,Z3854⟩,⟨⟨Z1017,Z5256,Z1017,Z1017⟩,⟨Z2019,Z6764,Z2019,Z2019⟩,Z2892,Z4817⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4970,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1385,Z5416,Z1385,Z1385⟩,⟨(R u48 Z2260 48),(R (R (R Z7116 u21 21) u85 85) u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3359⟩,⟨⟨Z567,Z5064,Z567,Z567⟩,⟨(R u32 Z1581 32),Z5887,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2433 112),Z7493,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3642⟩,⟨⟨Z774,Z5178,Z774,Z774⟩,⟨(R u98 Z1847 98),Z6414,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2750,Z3880⟩,⟨⟨Z1134,Z5274,Z1134,Z1134⟩,⟨(R u112 Z2058 112),(R (R Z6823 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3009,Z4870⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20138 ok20138)
