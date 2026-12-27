import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32626 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3457327) (lf 135254024044626) (lf 286731)) (node (lf 97318524477583) (lf 9371900836136794882072) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 9371864823832450269238) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621220008) (lf 1157559260491448428) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113261375897743) (lf 3375457) (lf 113261375897743) (lf 113261375897743)) (node (lf 93694038668630720082395158) (lf 8043618171436002656284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 185823505596499) (lf 9372081014206750490710) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867093) (lf 90169349013516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10404224882845128286218) (lf 6198790635077291409424) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124077) (lf 8855256897381701435422) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 9530515470) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 882796790993436692) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 29140078370853) (lf 9298122862643030704144) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 9298113868637915480104) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 141302814785574) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 134150754304026) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187435657) (lf 3440961) (lf 137455463252086) (lf 110511187435657)) (node (lf 7583703085) (lf 7895918118056491204636) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 8043681238323460374586) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845393964) (lf 1114132) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 29139004497941) (lf 3244399) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 8043708243428550230044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045637) (lf 141296640524300) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511223) (lf 134149814779916) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537051025421) (lf 7600761199080276983824) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091053) (lf 8855337962174994251806) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 17248878612) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067180253) (lf 127555294609428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282355879) (lf 9297861658262689251352) (lf 12282355879) (lf 12282355879)) (node (lf 21878194254) (lf 9298122878036193493036) (lf 21878194254) (lf 21878194254)) (node (lf 14967038111) (lf 17248632906) (lf 14967038111) (lf 14967038111)) (node (lf 3195157) (lf 1044950573277397028) (lf 3195157) (lf 3195157)))) (node (node (node (lf 42334217707533) (lf 3457353) (lf 9224444023316650246252) (lf 42334217707533)) (node (lf 1378133375436873762) (lf 7527046286976412385308) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 131406606491791) (lf 7896161336625625464904) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826438094895) (lf 1071947979906990118) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615985504407) (lf 3309943) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 9372026939125384740892) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653364932) (lf 130852689346670) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050661371592886) (lf 1044919785474965518) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52228882915343) (lf 7600815242275805528080) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 8855419026968287068190) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 1098966829831716886) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889951) (lf 7748380190965030502422) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 128104447385737) (lf 9297915701458217795608) (lf 128104447385737) (lf 128104447385737)) (node (lf 50033081294923) (lf 7822320302841473335342) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 16375881844) (lf 1827033) (lf 1827033)) (node (lf 3162395) (lf 9002893904764476096550) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1171471) (lf 3277139) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 6862999529118679597084) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965201) (lf 9298122896727891165262) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323242064) (lf 127557442797650) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 119309428007063) (lf 3391869) (lf 119309428007063) (lf 119309428007063)) (node (lf 94905178124558541550665754) (lf 6862972508620426952734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804116164759) (lf 909804095509110796) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979499) (lf 9076707889463073259534) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8191210140627843104918) (lf 8043618164838932889616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 401441) (lf 9297978760649094119464) (lf 401441) (lf 401441)) (node (lf 8389369941) (lf 17248321572) (lf 8389369941) (lf 8389369941)) (node (lf 2105593) (lf 8781596017478249103382) (lf 2105593) (lf 2105593))) (node (node (lf 130303739076749) (lf 7379535382582227583000) (lf 130303739076749) (lf 130303739076749)) (node (lf 13826097355) (lf 9150548926545760272430) (lf 13826097355) (lf 13826097355)) (node (lf 2023657) (lf 141302815080522) (lf 2023657) (lf 2023657)) (node (lf 3326245) (lf 129755526299716) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1613961) (lf 3277107) (lf 16376463476) (lf 1613961)) (node (lf 131404458745999) (lf 9298140881439586730008) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629963) (lf 9298086854736732602422) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255299691) (lf 1157562559563251828) (lf 8255299691) (lf 8255299691))) (node (node (lf 10035389081661512728588) (lf 3490145) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 9371783744745506291740) (lf 101717107957911) (lf 101717107957911)) (node (lf 14363033811) (lf 9372081028500401651824) (lf 14363033811) (lf 14363033811)) (node (lf 1675407238955171892) (lf 6567788564747913576460) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10404369013426501148682) (lf 7379382255796850196496) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107765) (lf 7527109338470707314718) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 127554154512398) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 1098969576328445972) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1315079681447600162) (lf 5829873772398985314328) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 46734412161093) (lf 9371909852132142661672) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 1125991177113255974) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 91270471270436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006739467) (lf 3547567) (lf 9076861031641613434930) (lf 1006739467)) (node (lf 11879702701) (lf 9297870667660967264284) (lf 11879702701) (lf 11879702701)) (node (lf 52232104534031) (lf 9298086856935755857978) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127393965) (lf 137448081276948) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1243039678521868309) (lf 3408241) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9076653869361651826838) (lf 8043735265026314502172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 91270270746662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684412239320891446) (lf 1044946173620207628) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 85837127663781805736280084) (lf 8855139796094808195088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341815) (lf 7896134291938117009438) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 135250735710228) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345131196) (lf 1071972167417741332) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31338833174565) (lf 6862900447727854010392) (lf 31338833174565) (lf 31338833174565)) (node (lf 1477229061658452036) (lf 7600869301964008489006) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 778333) (lf 17248698450) (lf 778333) (lf 778333)) (node (lf 3326229) (lf 115459861659686) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9887797121271134789642) (lf 3195211) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12483739827) (lf 8043555121041219354652) (lf 12483739827) (lf 12483739827)) (node (lf 8781650092566125297806) (lf 9298122893429356281928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114734831) (lf 13154451524) (lf 17114734831) (lf 17114734831))) (node (node (lf 100066162573463) (lf 3449251) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416622745) (lf 6862945487022662680606) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 137449759113338) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710125068344) (lf 91268994875406) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 86441664369572614550798358) (lf 6420241635954756255760) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 9298239963929923944478) (lf 17114325175) (lf 17114325175)) (node (lf 120410684874907) (lf 10805788698) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578693311) (lf 111060741341206) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 8560118009301034123400) (lf 7379481339386699038744) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 58829979639883) (lf 7822347324439237607470) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810649) (lf 16778215457) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 107764085456946) (lf 3391773) (lf 3391773)))) (node (node (node (lf 25840603750411) (lf 3391829) (lf 25840603750411) (lf 25840603750411)) (node (lf 1098979476296319140) (lf 7600878299267658596380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14027448465) (lf 9298239990318203011150) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132188794928) (lf 78074720927756) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 972878685320454280) (lf 3506557) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 138001394393243) (lf 7895990176750040891422) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108004270019068054) (lf 141302814572556) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69827243630651) (lf 9076870019049658892302) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 270367) (lf 8855337954478412857360) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 7600959370658021179432) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 1157559255659610148) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 90170288537626) (lf 3195139) (lf 3195139))) (node (node (lf 1062946280693858444) (lf 7896107267041817853976) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132458688581) (lf 9298239972726016966702) (lf 51132458688581) (lf 51132458688581)) (node (lf 2023591) (lf 1098989370558283850) (lf 2023591) (lf 2023591)) (node (lf 3260711) (lf 137452107808836) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 107763146522760) (lf 3424567) (lf 134156257230956) (lf 107763146522760)) (node (lf 8781505959783715618958) (lf 6346391615862070296604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 9298113876334496874550) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930667) (lf 747674513084563468) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 79724190736521) (lf 3195235) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642841239) (lf 8855337961075482624028) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972369477) (lf 88520216551438) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664330421) (lf 9076545758776975998988) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119857371906203) (lf 7895891089861657165840) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107381) (lf 8043618172535514284062) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 141297310679060) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366109) (lf 13556596756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98967590600869) (lf 6862891440528599253016) (lf 98967590600869) (lf 98967590600869)) (node (lf 117111747322053) (lf 7527055302971760164908) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 17248436274) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 107763145932836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 5033287691) (lf 3293509) (lf 1062977068965134410) (lf 5033287691)) (node (lf 11879686289) (lf 7379454319987958022172) (lf 11879686289) (lf 11879686289)) (node (lf 7449731087) (lf 8855419042361449857082) (lf 7449731087) (lf 7449731087)) (node (lf 138554371571884) (lf 10335879194) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 30238650343447) (lf 3506545) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639543) (lf 8855401011470265925660) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 1114241) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672183) (lf 127552878444558) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 990895282853224602) (lf 6346391609265000529936) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228309039) (lf 9371873817837565493278) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 10805755926) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 135255500439572) (lf 2089087) (lf 2089087))) (node (node (lf 101716168335525) (lf 7895918115857467949080) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 8855256906177794457646) (lf 128107132035209) (lf 128107132035209)) (node (lf 761945) (lf 15838576673) (lf 761945) (lf 761945)) (node (lf 3293463) (lf 134151559610406) (lf 3293463) (lf 3293463)))) (node (node (node (lf 95118293082253) (lf 3342667) (lf 95118293082253) (lf 95118293082253)) (node (lf 29140480991253) (lf 7527055294175667142684) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 9371873843126332932172) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735727) (lf 15838806124) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117659959279767) (lf 3187075) (lf 117659959279767) (lf 117659959279767)) (node (lf 1531963) (lf 7895963155152276619294) (lf 1531963) (lf 1531963)) (node (lf 65426781003799) (lf 1157507577001721868) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641238745) (lf 111060204470286) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122606218076311) (lf 7527055287578597376016) (lf 122606218076311) (lf 122606218076311)) (node (lf 516157) (lf 7379481348182792060968) (lf 516157) (lf 516157)) (node (lf 8191345281055680184474) (lf 141302814687258) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881518900173848766) (lf 130851950936086) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 59927477723173) (lf 8855220865286147522584) (lf 59927477723173) (lf 59927477723173)) (node (lf 12175328519692063703115) (lf 9150512897748741242926) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1777873) (lf 141302814883890) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 129754318340146) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9961593105863934074890) (lf 3539285) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 31339772796967) (lf 8855256896282189807644) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 9150548947436481200212) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 801717702841499660) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50029859676187) (lf 3408255) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001260109979) (lf 6862999530218191224862) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973401685) (lf 1125988426924900364) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445884986) (lf 1107967979624251412) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1319071) (lf 9371864802941729341456) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 9371864816135868874792) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 1157562554194542628) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 8707610884998695272474) (lf 3260675) (lf 3260675))) (node (node (lf 1433647) (lf 7822347312344609701912) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 9371765743541136310324) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145129) (lf 1157555960211685458) (lf 16175145129) (lf 16175145129)) (node (lf 3424553) (lf 130855440597066) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 11342651529) (lf 3473723) (lf 135255903092846) (lf 11342651529)) (node (lf 3288719377) (lf 6862900449926877265948) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 9298239977124063477814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 747675612596191246) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059465) (lf 3342691) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418967) (lf 8043699236229295472668) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158341) (lf 17248878625) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908508340) (lf 115458116829196) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1286173) (lf 6198808649475800924176) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 9371783745845017919518) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 1318932) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792889672658288700) (lf 15972810772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1324087979945549858) (lf 7822122132363240767512) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5839118409) (lf 8043618180232095678508) (lf 5839118409) (lf 5839118409)) (node (lf 17114587355) (lf 17248583748) (lf 17114587355) (lf 17114587355)) (node (lf 3457297) (lf 129753378816036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 24740957888523) (lf 3260743) (lf 9224444004624952574026) (lf 24740957888523)) (node (lf 8855234388183685070992) (lf 8043537106642709839900) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858300559) (lf 9372026955618059157562) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 11141185574) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1252030385236410391) (lf 3309941) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825541145) (lf 9150566931048665137180) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 141301338144850) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783959) (lf 1044917586451677198) (lf 17114783959) (lf 17114783959))) (node (node (lf 17044242358287) (lf 7822131135164449013776) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341871) (lf 8043744273325080887326) (lf 8523341871) (lf 8523341871)) (node (lf 121510733373595) (lf 127554154577942) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634616894) (lf 7748326147769501958166) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128104984289447) (lf 9371657641756916432920) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874296242312) (lf 8043618181331607306286) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1056849) (lf 15972810785) (lf 1056849) (lf 1056849)) (node (lf 3424537) (lf 7748434242956652068902) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13758603405) (lf 3359055) (lf 13758603405) (lf 13758603405)) (node (lf 101716973740197) (lf 8043564128240474112028) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 9372081008709192351820) (lf 7583965261) (lf 7583965261)) (node (lf 16040714415) (lf 16778330234) (lf 16040714415) (lf 16040714415))) (node (node (lf 10330573028833030774806) (lf 3277179) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 67624193450035) (lf 6862963501421172195358) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804250415315) (lf 10805673996) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 130851414065166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122606218043535) (lf 7822239221555506102288) (lf 122606218043535) (lf 122606218043535)) (node (lf 499769) (lf 7379517376979811090472) (lf 499769) (lf 499769)) (node (lf 6241869901) (lf 1157516374705487908) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 9002812831175090257942) (lf 1056889) (lf 1056889))) (node (node (lf 90673421238059478307602444) (lf 7896026202248525037592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12175328519692063694858) (lf 8855392014166615818286) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1712289) (lf 1157554859760517188) (lf 1712289) (lf 1712289)) (node (lf 3522847) (lf 137450899849266) (lf 3522847) (lf 3522847)))) (node (node (node (lf 95668115996815) (lf 3359067) (lf 95668115996815) (lf 95668115996815)) (node (lf 65424633258023) (lf 7527109337371195686940) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 9372026969911710318676) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464107209818288) (lf 7748308127873434304524) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 32437673615371) (lf 3539327) (lf 32437673615371) (lf 32437673615371)) (node (lf 1126004373065261210) (lf 7600878300367170224158) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 1157515273717448718) (lf 5973385289) (lf 5973385289)) (node (lf 139105067032763) (lf 747687700647411732) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 303139) (lf 7896161305839299887120) (lf 303139) (lf 303139)) (node (lf 1515697) (lf 9298086847040151207976) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 17248337958) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 115459056353306) (lf 3326211) (lf 3326211))) (node (node (lf 61026049777679) (lf 9371873814539030609944) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 9372080995515052818484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 141303620632692) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391789) (lf 15570976850) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 17314365450) (lf 3522863) (lf 137453047332946) (lf 17314365450)) (node (lf 131403519221903) (lf 8855401009271242670104) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849541) (lf 7822347328837284118582) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449976939) (lf 1126029660020228204) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410953392339) (lf 9372026973210245202010) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 6567779557548658819084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10404368998033204142090) (lf 6346364587667236257808) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094124061) (lf 9297978755151535980574) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 17248141326) (lf 8120901657) (lf 8120901657)) (node (lf 138555311210682) (lf 945847186716147732) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 10773132750418941878306) (lf 9298239956233342550032) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105505) (lf 9371900844932887904296) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 1071947981584711718) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 135250265948186) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261177481) (lf 3473729) (lf 1044950574216921138) (lf 110512261177481)) (node (lf 3288670225) (lf 8043492070646436053020) (lf 3288670225) (lf 3288670225)) (node (lf 5436465167) (lf 8855337977568157040698) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091597) (lf 15570370580) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 8855364982673246896156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995510293) (lf 88520216608782) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440148023) (lf 135249326424076) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069837) (lf 7822122127965194256400) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091037) (lf 7600977379558972555294) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 129753177489428) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067180221) (lf 1062947375842476052) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100067236446375) (lf 9371648634557661675544) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 9298140892434703007788) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 14093533217) (lf 17114587343) (lf 17114587343)) (node (lf 3227925) (lf 97867675353126) (lf 3227925) (lf 3227925)))) (node (node (node (lf 42334217805837) (lf 3490121) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816619602099) (lf 7600833263271384809500) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978771065200842) (lf 8855392028460266979400) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 13503584177088541573198) (lf 1107976776926019622) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 118208171548823) (lf 3375481) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 9372080982320913285148) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269854716100) (lf 134151224230004) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2039929) (lf 8781343811501069385742) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431771) (lf 7822176171160722800656) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 9150566932148176764958) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 1107974029086474262) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578889919) (lf 9076545764274534137878) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 128104984289417) (lf 9371702677753190219800) (lf 128104984289417) (lf 128104984289417)) (node (lf 58829979623499) (lf 8855337970971087274030) (lf 58829979623499) (lf 58829979623499)) (node (lf 1827025) (lf 17248977012) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 9076680881059448520742) (lf 3244315) (lf 3244315)))) (node (node (node (lf 25840603766799) (lf 3293523) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 8043591149838238384156) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 9371909873022863589454) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132323242032) (lf 1108000966181830738) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 828750302635278472) (lf 3416479) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104751533025091610) (lf 7379481342685233922078) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1108007568621101266) (lf 909804099200434188) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979483) (lf 9076743918260092289038) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843104910) (lf 7600959357463881646096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1056817) (lf 9371765736944066543656) (lf 1056817) (lf 1056817)) (node (lf 6241820701) (lf 127554355994660) (lf 6241820701) (lf 6241820701)) (node (lf 2105585) (lf 9076743922658138800150) (lf 2105585) (lf 2105585))) (node (node (lf 130304812884109) (lf 8043618169236979400728) (lf 130304812884109) (lf 130304812884109)) (node (lf 14631403723) (lf 9298122879135705120814) (lf 14631403723) (lf 14631403723)) (node (lf 1908903) (lf 1062960573539254346) (lf 1908903) (lf 1908903)) (node (lf 3162407) (lf 130855037943876) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1351821) (lf 3309875) (lf 16510681206) (lf 1351821)) (node (lf 855780697969049742) (lf 9298239960631389061144) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849485) (lf 9371873831031705026614) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960523) (lf 1126035157578367094) (lf 7449960523) (lf 7449960523))) (node (node (lf 82209907429036952849072140) (lf 3514795) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669491) (lf 7600959364060951412764) (lf 135802102669491) (lf 135802102669491)) (node (lf 14631469267) (lf 9372081032898448162936) (lf 14631469267) (lf 14631469267)) (node (lf 139104933028053) (lf 7748380185467472363532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073885339) (lf 7526956208386795044880) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 7600896314765679738910) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 141302814588942) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084829) (lf 1107976775717404692) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 99517413531813) (lf 6346382606463792283672) (lf 99517413531813) (lf 99517413531813)) (node (lf 178125984563269) (lf 9298239969427482083368) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604055) (lf 1157562554328760358) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 6567788577942053109796) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1812045835) (lf 3178821) (lf 9076897060438632464434) (lf 1812045835)) (node (lf 11879702673) (lf 9371657643955939688476) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556239) (lf 9371873833230728282170) (lf 61028197556239) (lf 61028197556239)) (node (lf 138554573168844) (lf 693636815114158102) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 1243039680132481045) (lf 3441009) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9076653868811560468630) (lf 8855392004271011168284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400518164) (lf 141298385354790) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684415537855774774) (lf 1108013061078171660) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 85837127663781805736280076) (lf 9297861653864642740240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341807) (lf 8043708244528061857822) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 137449758998548) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345000124) (lf 1108000964973576212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1333096279248805926) (lf 7379409281792660979736) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 128107132035269) (lf 7600878309163263246382) (lf 128107132035269) (lf 128107132035269)) (node (lf 778329) (lf 1900705) (lf 778329) (lf 778329)) (node (lf 3162391) (lf 15570616358) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10537279629) (lf 3244363) (lf 10537279629) (lf 10537279629)) (node (lf 1482805) (lf 9297933718055750565916) (lf 1482805) (lf 1482805)) (node (lf 1071978771065200782) (lf 9298239987019668127816) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16175194319) (lf 13557104714) (lf 16175194319) (lf 16175194319))) (node (node (lf 117658348617879) (lf 3473785) (lf 117658348617879) (lf 117658348617879)) (node (lf 16711622837) (lf 7379454321087469649950) (lf 16711622837) (lf 16711622837)) (node (lf 6376054867) (lf 141304022499450) (lf 6376054867) (lf 6376054867)) (node (lf 136905775554793) (lf 7453232281387094294542) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86441664369572614550798350) (lf 7600833256674315042832) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 9372026940224896368670) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855771) (lf 10335821850) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881521099734106334) (lf 115458787917846) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8560118009301034107016) (lf 7600842268271616311320) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 50033081278475) (lf 7896134300734210031662) (lf 50033081278475) (lf 50033081278475)) (node (lf 1810641) (lf 16778535034) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 111062620389426) (lf 3473693) (lf 3473693)))) (node (node (node (lf 43432789794827) (lf 3424597) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098981675319574692) (lf 7822239228152575868956) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027432137) (lf 9372026966613175435342) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107241) (lf 9076437672385918910476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 8043564129339985739806) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568621101206) (lf 1062938032141598732) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69827243499579) (lf 10066509844) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270365) (lf 9298059812248247402512) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 7896107275837910876200) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 1107975679092113444) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 91269800181786) (lf 3219847) (lf 3219847))) (node (node (lf 1062952877965025420) (lf 8855337958876459368472) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551710789) (lf 9372026949020989390894) (lf 59928551710789) (lf 59928551710789)) (node (lf 135255904026790) (lf 1107996569813041226) (lf 135255904026790) (lf 135255904026790)) (node (lf 3309863) (lf 115462277578826) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 10268844169) (lf 3522871) (lf 135255768875116) (lf 10268844169)) (node (lf 1450033) (lf 6420178592157042720796) (lf 1450033) (lf 1450033)) (node (lf 130306960629957) (lf 9371900852629469298742) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 9396355084) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 97316511015053) (lf 3228003) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802505322675) (lf 9298059818845317169180) (lf 135802505322675) (lf 135802505322675)) (node (lf 48933972369429) (lf 10805583892) (lf 48933972369429) (lf 48933972369429)) (node (lf 138555110105300) (lf 97865930522636) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 981886983952629915) (lf 8855121781696298680336) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 8855274911780210950174) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 141297579147284) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366077) (lf 14093533204) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368103) (lf 7379400274593406222360) (lf 1368103) (lf 1368103)) (node (lf 14295834821) (lf 7896026213243641315372) (lf 14295834821) (lf 14295834821)) (node (lf 8523603999) (lf 13153894433) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 111061680865316) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5033385995) (lf 3342661) (lf 8781713139655863271498) (lf 5033385995)) (node (lf 16174686381) (lf 7600815248872875294748) (lf 16174686381) (lf 16174686381)) (node (lf 61029271330831) (lf 9150566947541339553850) (lf 61029271330831) (lf 61029271330831)) (node (lf 1135039063399170220) (lf 127553684701210) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 47830836387863) (lf 3539313) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 9298122869240100470812) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206611) (lf 141300398620740) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 1071934784021889038) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615939724) (lf 6862900443329807499280) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309023) (lf 7896161313535881281566) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 10067386390) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243729007) (lf 1099008059235991572) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 92919941079177) (lf 8043492068447412797464) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874766045380) (lf 9150404811357684154414) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 761937) (lf 15839010924) (lf 761937) (lf 761937)) (node (lf 3326231) (lf 135251071254566) (lf 3326231) (lf 3326231)))) (node (node (node (lf 112710479126669) (lf 3391821) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412517) (lf 7600842270470639566876) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965263) (lf 9371900864724097204300) (lf 7583965263) (lf 7583965263)) (node (lf 132507191861423) (lf 15973023854) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1253401) (lf 3195259) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 8043537107742221467678) (lf 33539064487963) (lf 33539064487963)) (node (lf 7986733143) (lf 725164211797442572) (lf 7986733143) (lf 7986733143)) (node (lf 136905641238713) (lf 115458251046926) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014032031887) (lf 7822203192758487072784) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 7822203205952626606120) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 1071945232335880218) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 134150485868566) (lf 2105473) (lf 2105473))) (node (node (lf 59926403915789) (lf 7379517368183718068248) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175256455500821782538) (lf 9298086850338686091310) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2105561) (lf 1157559256599134258) (lf 2105561) (lf 2105561)) (node (lf 3408159) (lf 130853829984306) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9961593105864873598986) (lf 3424599) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 65424767508519) (lf 9297978754052024352796) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027399313) (lf 9298122900026426048596) (lf 14027399313) (lf 14027399313)) (node (lf 132507057856689) (lf 1098955282677137420) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437539397643) (lf 3441023) (lf 32437539397643) (lf 32437539397643)) (node (lf 855787295844221082) (lf 8043591150937750011934) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973401673) (lf 1157562552583929868) (lf 5973401673) (lf 5973401673)) (node (lf 13946297033705294348346) (lf 747682203089190932) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1319069) (lf 7822347307946563190800) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 7822347321140702724136) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 11140382753) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 97866870046746) (lf 3285391) (lf 3285391))) (node (node (lf 61026184060967) (lf 7896134288639582126104) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132458639373) (lf 8043618184630142189620) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712016073) (lf 1108000967859552338) (lf 16712016073) (lf 16712016073)) (node (lf 3457321) (lf 134153975529546) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 13490135177) (lf 3350935) (lf 137454926381166) (lf 13490135177)) (node (lf 7583703087) (lf 7526983236581629083676) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 9372026953419035902006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 9530572814) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 9371864809538799108124) (lf 105015642742935) (lf 105015642742935)) (node (lf 46734814781461) (lf 134151224172660) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982617780) (lf 15570403340) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 15944730714125) (lf 6420169578360718196752) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 7600959365160463040542) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 1056788) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 16375513108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1324087980348203042) (lf 7895909108658213191704) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 179226167328840) (lf 7600977387255553949740) (lf 179226167328840) (lf 179226167328840)) (node (lf 14967070879) (lf 13556596769) (lf 14967070879) (lf 14967070879)) (node (lf 3490065) (lf 130852890460196) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217674763) (lf 3293511) (lf 1108013065775792210) (lf 42334217674763)) (node (lf 1466419) (lf 9297915703657241051164) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 7822347338732888768584) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574767) (lf 801732002264268838) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044239291973655) (lf 3211639) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8120639529) (lf 9298140883638609985564) (lf 8120639529) (lf 8120639529)) (node (lf 990910679573217476) (lf 15570575496) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17114783927) (lf 8781325797102559870990) (lf 17114783927) (lf 17114783927))) (node (node (lf 34636696870935) (lf 7895918111459421437968) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341855) (lf 8855401012569777553438) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 141302814654486) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186097745982) (lf 1044919786011836438) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101716168335497) (lf 6715371531134182948888) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874766045320) (lf 9297996778346138517550) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 663585) (lf 15973228654) (lf 663585) (lf 663585)) (node (lf 3473689) (lf 8707664934791293583398) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13758734477) (lf 3162451) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025331) (lf 8855220867485170778140) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 7896161339924160348238) (lf 5436448785) (lf 5436448785)) (node (lf 140203773255855) (lf 127555295313970) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330573028833030774804) (lf 3309947) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 67624193450011) (lf 7527046288075924013086) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748119) (lf 9396297740) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302006923448) (lf 135249460641806) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122608365592719) (lf 7896026197850478526480) (lf 122608365592719) (lf 122608365592719)) (node (lf 499761) (lf 7822239234749645635624) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 11006148641) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 9076680872263355498518) (lf 1056881) (lf 1056881))) (node (node (lf 130304007577765) (lf 8855256894083166552088) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 9298113871936450363438) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445732885817342951584) (lf 1071964474259128388) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 111063828348996) (lf 3178789) (lf 3178789)))) (node (node (node (lf 113260302041231) (lf 3391835) (lf 113260302041231) (lf 113260302041231)) (node (lf 65424633258007) (lf 7600896313666168111132) (lf 65424633258007) (lf 65424633258007)) (node (lf 1522266157846528083) (lf 9372081013107238862932) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445818464106941382832) (lf 1044917586317459468) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50029859659787) (lf 1144014369366392867) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126003273486450842) (lf 7822239229252087496734) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8120901717) (lf 747686058359308302) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 11006148628) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 319523) (lf 8855391997673941401616) (lf 319523) (lf 319523)) (node (lf 1515681) (lf 9371873823335123632168) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 1157532867514368038) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 15570518042) (lf 3350935) (lf 3350935))) (node (node (lf 61027123585039) (lf 7896161310237346398232) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827939109294114897932) (lf 8043618185729653817398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803241) (lf 141303754850422) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457325) (lf 129756465823826) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1155209) (lf 3162419) (lf 15839592556) (lf 1155209)) (node (lf 105015105872015) (lf 9298122867041077215256) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 7896134305132256542774) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255283307) (lf 1157559260625666158) (lf 8255283307) (lf 8255283307))) (node (node (lf 26939175854093) (lf 3440993) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 9150422815860589019164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119861130461395) (lf 9372081016405773746266) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528305913909) (lf 9002749775282748817420) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10404369013426501156891) (lf 6420151563962208682000) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8389107771) (lf 9371765731446508404766) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 909815644944941070) (lf 14564384981) (lf 14564384981)) (node (lf 139654822838458) (lf 1062940778772611092) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1315075283132653602) (lf 9372026932528314974224) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 9445588753034933305504) (lf 8855401018067335692328) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 1157555957258895398) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 137449289236506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3506497) (lf 9224317890641246437426) (lf 110512261243017)) (node (lf 7583703081) (lf 8855148809891132719132) (lf 7583703081) (lf 7583703081)) (node (lf 7449731147) (lf 8043699252721969889338) (lf 7449731147) (lf 7449731147)) (node (lf 139104396091565) (lf 130851011411988) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 3342703) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 9298086840443081441308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045589) (lf 17248092180) (lf 64327672045589) (lf 64327672045589)) (node (lf 69826975031351) (lf 137448349712396) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 33537050976269) (lf 7895909104260166680592) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298010295745849426076) (lf 8043699237328807100446) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694859) (lf 141303082745876) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527037) (lf 1107983372787269652) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 9372026947921477763116) (lf 5436416069) (lf 5436416069)) (node (lf 14966972575) (lf 14094180434) (lf 14966972575) (lf 14966972575)) (node (lf 3277077) (lf 107763280150566) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9887652997286160605194) (lf 3539273) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12215287987) (lf 7822194192156302082076) (lf 12215287987) (lf 12215287987)) (node (lf 999913480378728590) (lf 9298113886230101524552) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13503521126143666798638) (lf 1125991175435534374) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 118209782161559) (lf 3408249) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 6420223629252828135454) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 141303619846260) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 9076491716680959082510) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882882575) (lf 7895963147455695224848) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 9298140884738121613342) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356763) (lf 747686059164614682) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578824415) (lf 97866601611286) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6789194545579406164104) (lf 7527046284777389129752) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 50032947060747) (lf 9298059828740921819182) (lf 50032947060747) (lf 50032947060747)) (node (lf 2105567) (lf 16510099574) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 8781596026274342125606) (lf 3277083) (lf 3277083)))) (node (node (node (lf 43432789811215) (lf 3342675) (lf 43432789811215) (lf 43432789811215)) (node (lf 846777897163571364) (lf 6863008536317934354460) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14027448521) (lf 9298140911126400680014) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991998988336) (lf 134155988959348) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 972878685320454294) (lf 3441021) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 103916399648923) (lf 7600842271570151194654) (lf 103916399648923) (lf 103916399648923)) (node (lf 999917878962176150) (lf 945844441829752844) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827377979451) (lf 1071984264193359886) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191210140627843072142) (lf 7822320286348798918672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 7822257249148155150376) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 141302814769188) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 1108013061749260310) (lf 3162371) (lf 3162371))) (node (node (lf 846773498580074636) (lf 7600959361861928157208) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14631420107) (lf 9371909855430677545006) (lf 14631420107) (lf 14631420107)) (node (lf 2023663) (lf 1071967772794011722) (lf 2023663) (lf 2023663)) (node (lf 3211559) (lf 134153572876356) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1613965) (lf 3326259) (lf 16779116666) (lf 1613965)) (node (lf 1071961176731410598) (lf 9372026936926361485336) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130305886871693) (lf 7896161326730020814902) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255266891) (lf 1157562559697469558) (lf 8255266891) (lf 8255266891))) (node (node (lf 10035389090458612408334) (lf 3539297) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 101717107859607) (lf 7822320292945868685340) (lf 101717107859607) (lf 101717107859607)) (node (lf 14631485651) (lf 17248092193) (lf 14631485651) (lf 14631485651)) (node (lf 139104933028021) (lf 1044926382410612748) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073901723) (lf 7600743184681767469072) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107757) (lf 7822257243650597011486) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 1157555955648282638) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 11945787412) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12148088997) (lf 6420169582758764707864) (lf 12148088997) (lf 12148088997)) (node (lf 178126521434181) (lf 9372026945722454507560) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054815) (lf 11945787425) (lf 6376054815) (lf 6376054815)) (node (lf 3326221) (lf 7748380198661611896868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033271307) (lf 3227973) (lf 8781560013969997512772) (lf 5033271307)) (node (lf 16174686383) (lf 6715371533333206204444) (lf 16174686383) (lf 16174686383)) (node (lf 7449862223) (lf 8043735281518988918842) (lf 7449862223) (lf 7449862223)) (node (lf 138554573168812) (lf 10067443734) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1243039680132513813) (lf 3457393) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825655849) (lf 9371900838335818137628) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 1114145) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114800375) (lf 9076870017950147264524) (lf 17114800375) (lf 17114800375))) (node (node (lf 85837127663781805736230924) (lf 9371648630159615164432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 8855364983772758523934) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961290) (lf 1157515274254319638) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513899808129212) (lf 1126015363751493652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1333096279248805924) (lf 7600770210677578252312) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 128107668906181) (lf 7822239238048180518958) (lf 128107668906181) (lf 128107668906181)) (node (lf 778321) (lf 1900673) (lf 778321) (lf 778321)) (node (lf 3211543) (lf 129753513033766) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11611021453) (lf 3260747) (lf 11611021453) (lf 11611021453)) (node (lf 33538661834789) (lf 6715398554930970476572) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071978770998050958) (lf 9372026963314640552008) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 14093975634) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419859607) (lf 3506553) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622825) (lf 7600815249972386922526) (lf 16711622825) (lf 16711622825)) (node (lf 7986667603) (lf 725157614727577612) (lf 7986667603) (lf 7986667603)) (node (lf 136905775554777) (lf 97866064740366) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 86441664369572614550765582) (lf 7895981161854204739600) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 9372080983420424912926) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 17248239642) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099733975230) (lf 15570485270) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1417261) (lf 7822203197156533583896) (lf 1417261) (lf 1417261)) (node (lf 58829174300683) (lf 8043708253324154880046) (lf 58829174300683) (lf 58829174300683)) (node (lf 2105565) (lf 17249026170) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 115460666966066) (lf 3490077) (lf 3490077)))) (node (node (node (lf 43433863536651) (lf 3473749) (lf 43433863536651) (lf 43433863536651)) (node (lf 1098981675520925860) (lf 7896026204447548293148) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948557) (lf 9372081009808703979598) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107185) (lf 738667307118788620) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 17044376608779) (lf 3359103) (lf 17044376608779) (lf 17044376608779)) (node (lf 138001528610995) (lf 9297942726354516951070) (lf 138001528610995) (lf 138001528610995)) (node (lf 1108007568553951382) (lf 1157554856002420748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 67627146502203) (lf 945838390622994452) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 270361) (lf 7600977371862391160848) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 8855337967672552390696) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 1157560355171254308) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 7231871359099246788634) (lf 3227907) (lf 3227907))) (node (node (lf 1062952877763625100) (lf 9298059816646293913624) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 42336231399437) (lf 9372062977818008420398) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081641) (lf 127557443002450) (lf 16712081641) (lf 16712081641)) (node (lf 3326247) (lf 15570911306) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 11342585993) (lf 3359035) (lf 137454792163436) (lf 11342585993)) (node (lf 3288719405) (lf 6641539521041959993372) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 8855401025763917086774) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478765) (lf 909804099670196236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697059469) (lf 3260771) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617327796375) (lf 9371846795140289593372) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995625029) (lf 1319041) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110105268) (lf 107761535320076) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 119859250954395) (lf 9297843639466133225488) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107357) (lf 9150422816960100646942) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 91270269943828) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419804) (lf 1900564) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 30239724216359) (lf 7526974227183351070744) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295867589) (lf 9297978762848117375020) (lf 14295867589) (lf 14295867589)) (node (lf 14967070935) (lf 13154656324) (lf 14967070935) (lf 14967070935)) (node (lf 3408145) (lf 115459727441956) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1155085) (lf 3162439) (lf 9224434997425697816650) (lf 1155085)) (node (lf 16174686377) (lf 7822176177757792567324) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465358) (lf 9298140900131284402234) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 11006967844) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 3178869) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 9371909845535072895004) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 111061480046666) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 6124994650483552600078) (lf 16712130743) (lf 16712130743))) (node (node (lf 990895282853224588) (lf 7379409277394614468624) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341879) (lf 8043735266125826129950) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139091) (lf 17248206870) (lf 138003542139091) (lf 138003542139091)) (node (lf 69826975227999) (lf 84672461881366) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 128104447402149) (lf 8855148807692109463576) (lf 128104447402149) (lf 128104447402149)) (node (lf 972891882211803272) (lf 9371765740242601426990) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 729169) (lf 15838748780) (lf 729169) (lf 729169)) (node (lf 3375385) (lf 137450094542886) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112711552868493) (lf 3457357) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412501) (lf 7822203199355556839452) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465169) (lf 9372026965513663807564) (lf 5436465169) (lf 5436465169)) (node (lf 17114718415) (lf 16375677044) (lf 17114718415) (lf 17114718415))) (node (node (lf 31337759301653) (lf 3219847) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624059232307) (lf 8855193846986918133790) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986667543) (lf 1157516373094875148) (lf 7986667543) (lf 7986667543)) (node (lf 136905641107641) (lf 15570419726) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606218076303) (lf 9297942718657935556624) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 9297942731852075089960) (lf 516145) (lf 516145)) (node (lf 9224371956933029609626) (lf 1107974029354909722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056895) (lf 135249997512726) (lf 1056895) (lf 1056895))) (node (node (lf 59927477723149) (lf 7600878297068635340824) (lf 59927477723149) (lf 59927477723149)) (node (lf 12175328513094859710474) (lf 9371873826633658515502) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1777825) (lf 909834887673495620) (lf 1777825) (lf 1777825)) (node (lf 3440927) (lf 134152364916786) (lf 3440927) (lf 3440927)))) (node (node (node (lf 113810124972175) (lf 3490135) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307680295) (lf 9371765730346996776988) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 9371909876321398472788) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 82472767504396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029725442059) (lf 3473791) (lf 50029725442059) (lf 50029725442059)) (node (lf 1126004373065261234) (lf 6863008537417445982238) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901719) (lf 141296773791758) (lf 8120901719) (lf 8120901719)) (node (lf 13946306040904549089338) (lf 10334978068) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1319065) (lf 7896134284241535614992) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 7896134297435675148328) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 11141390374) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 107762474844186) (lf 3293443) (lf 3293443))) (node (node (lf 34637770711055) (lf 8855364980474223640600) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 9371864822732938641460) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016041) (lf 141303083761772) (lf 16712016041) (lf 16712016041)) (node (lf 3506473) (lf 135253487173706) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 13490266249) (lf 3375425) (lf 135256305746036) (lf 13490266249)) (node (lf 3288703017) (lf 7600770212876601507868) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132620) (lf 9372062982216054931510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 82472499068948) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850312) (lf 3244397) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322647) (lf 7822347314543632957468) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327135158293) (lf 137449759055994) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 129751768203276) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 6862891436130552741904) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091061) (lf 7822320294045380313118) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278171) (lf 2105364) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792886373586534460) (lf 16509747220) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100617059377319) (lf 8043483061248158040088) (lf 100617059377319) (lf 100617059377319)) (node (lf 21878128712) (lf 9371864818334892130348) (lf 21878128712) (lf 21878128712)) (node (lf 14967038159) (lf 13557309514) (lf 14967038159) (lf 14967038159)) (node (lf 3522833) (lf 135250937036836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 24740957921293) (lf 3342663) (lf 9076870056433054236754) (lf 24740957921293)) (node (lf 1378131176279400482) (lf 9371702679952213475356) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 122609439694991) (lf 8855365006862502707272) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856700463) (lf 882796795557085222) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1252047979033067543) (lf 3252619) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639513) (lf 9371927859933582409756) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269854716114) (lf 17248878728) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 84671925010446) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52228882915351) (lf 8043492064049366286352) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325111) (lf 9298122870339612098590) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 1062938032812687382) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711701987074490430) (lf 90170020102166) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104447402121) (lf 7895963151853741735960) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 9371783754641110941742) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 106390194915959185433296928) (lf 15972966510) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 7748515307749944885286) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552966797) (lf 3195219) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996995749) (lf 9297942725255005323292) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965257) (lf 8855392031758801862734) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788145326) (lf 127556503273540) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 101715094462601) (lf 3342715) (lf 101715094462601) (lf 101715094462601)) (node (lf 67623924949019) (lf 8043555122140730982430) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415255) (lf 17248124940) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854496202495295672) (lf 137448483930126) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7010483411371519295630) (lf 9297978747454954586128) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 466993) (lf 7896026211044618059816) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 11007172644) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 8781559988681230073878) (lf 2105599) (lf 2105599))) (node (node (lf 130304007577741) (lf 9297978751853001097240) (lf 130304007577741) (lf 130304007577741)) (node (lf 119860593524939) (lf 9371900848231422787630) (lf 119860593524939) (lf 119860593524939)) (node (lf 23757406242) (lf 945866983227408458) (lf 23757406242) (lf 23757406242)) (node (lf 3260709) (lf 115461874925636) (lf 3260709) (lf 3260709)))) (node (node (node (lf 113261375783055) (lf 3473755) (lf 113261375783055) (lf 113261375783055)) (node (lf 65425170161703) (lf 7822257242551085383708) (lf 65425170161703) (lf 65425170161703)) (node (lf 185823237144659) (lf 9298239994716249522262) (lf 185823237144659) (lf 185823237144659)) (node (lf 9445818463007429755056) (lf 6125012663782550487052) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738740763) (lf 5756068777307456864272) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 7896026205547059920926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385241) (lf 9529729038) (lf 5973385241) (lf 5973385241)) (node (lf 139654890217690) (lf 11140382740) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 417827) (lf 9298113855443775946768) (lf 417827) (lf 417827)) (node (lf 2105529) (lf 7896161319033439420456) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 909818394999078950) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 129752707727386) (lf 3416479) (lf 3416479))) (node (node (lf 11142328850567662002190) (lf 8855392002071987912728) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912724082885) (lf 9298059833138968330294) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 137454524047482) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506477) (lf 130855977467986) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 1351817) (lf 3195187) (lf 15973810286) (lf 1351817)) (node (lf 131403384938639) (lf 9371909843336049639448) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 8855364996966898057270) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742795) (lf 1108019659557224564) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035244966473436872716) (lf 3473761) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 119861130461395) (lf 9372063014101892137072) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329169461) (lf 91268860657676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10404369013426366930954) (lf 6715299469142098378768) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074909) (lf 7379535385880762466334) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 945844441963970574) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 1071947978161569812) (lf 2072701) (lf 2072701))) (node (node (lf 1315079681179164706) (lf 9372080975723843518480) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1613893) (lf 9298122875837170237480) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 1157559255793827878) (lf 6376087583) (lf 6376087583)) (node (lf 3178765) (lf 9076743924857162055706) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900812294652559497) (lf 3522881) (lf 9003074055346641010738) (lf 900812294652559497)) (node (lf 7583703057) (lf 9150296715071022415900) (lf 7583703057) (lf 7583703057)) (node (lf 5302214671) (lf 8043708259921224646714) (lf 5302214671) (lf 5302214671)) (node (lf 132507057627309) (lf 135249057988628) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1243022086335823893) (lf 3375473) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 9076626847213796245654) (lf 7896161312436369653788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 88521021915162) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684415537923153974) (lf 9002812825677532119052) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 85835946946058649289785356) (lf 8043483056850111528976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 7822347315643144585246) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 141303619682324) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131228) (lf 1062960569982205972) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26940786663461) (lf 6420178589958019465240) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286981) (lf 9372080991117006307372) (lf 5973286981) (lf 5973286981)) (node (lf 17114587295) (lf 14093918290) (lf 17114587295) (lf 17114587295)) (node (lf 3293461) (lf 111061815083046) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9887797112474236461066) (lf 3162443) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12483723443) (lf 7895981168451274506268) (lf 12483723443) (lf 12483723443)) (node (lf 1071971074416656526) (lf 8855401035659521736776) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13503584176538449985582) (lf 11946491954) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 118209782210711) (lf 3424633) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 6715371534432717832222) (lf 12416622761) (lf 12416622761)) (node (lf 5973401683) (lf 135250735857782) (lf 5973401683) (lf 5973401683)) (node (lf 13872528070710259286072) (lf 90169483231246) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 86440483642843358226989070) (lf 9297915697060171284496) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819292319) (lf 9371927861033094037534) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 10335035418) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578824383) (lf 107762206408726) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8560118009301034123428) (lf 7895981166252251250712) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829040082955) (lf 9371864819434403758126) (lf 58829040082955) (lf 58829040082955)) (node (lf 1826977) (lf 17248993398) (lf 1826977) (lf 1826977)) (node (lf 3293467) (lf 9002956955159259398182) (lf 3293467) (lf 3293467)))) (node (node (node (lf 43433863553039) (lf 3375445) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925874) (lf 7379517370382741323804) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16174948559) (lf 9371927887421373104206) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323012656) (lf 135255500587126) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7969822190145161576584) (lf 3473789) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 7822203200455068467230) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002144061571222) (lf 1157540562351046668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727731871803) (lf 1108013061212389390) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1318945) (lf 7896107262643771342864) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 8043618178033072422952) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1157555957124677668) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 9224443976037650251798) (lf 3187075) (lf 3187075))) (node (node (lf 1062952877965025444) (lf 7822320290746845429784) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679437) (lf 8855419035764380090414) (lf 1679437) (lf 1679437)) (node (lf 1958055) (lf 1157555959674814538) (lf 1958055) (lf 1958055)) (node (lf 3227943) (lf 135253084520516) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1613989) (lf 3359031) (lf 130857722298476) (lf 1613989)) (node (lf 1071961176731410574) (lf 9372080980121890029592) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130306155323589) (lf 8855392018564662329398) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 675616919046504460) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090458612408332) (lf 3162467) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 105015642841255) (lf 7896107269240841109532) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 88520082333708) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 8781397853597086302220) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102265185861787) (lf 7822104113566684741648) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107741) (lf 7896044219945569435678) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 1107974028549603342) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019293) (lf 13153894420) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12148121765) (lf 6715317487938654404632) (lf 12148121765) (lf 12148121765)) (node (lf 178126521466949) (lf 9372080988917983051816) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604047) (lf 11946696754) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 97867541135396) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1812062219) (lf 3260741) (lf 1071984267817238596) (lf 1812062219)) (node (lf 11879686313) (lf 6862945485923151052828) (lf 11879686313) (lf 11879686313)) (node (lf 6375989263) (lf 8043744288718243676218) (lf 6375989263) (lf 6375989263)) (node (lf 131957301805228) (lf 127553416265750) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 8043744272225569259548) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 1319048) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672215) (lf 9529622542) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121506572230797) (lf 6198817656675055681552) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 9150512888952648220702) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 10066599958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872510601273245884) (lf 130857453862932) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 97318121824421) (lf 7822131139562495524888) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 7896026214343152943150) (lf 128106595131529) (lf 128106595131529)) (node (lf 778273) (lf 2105576) (lf 778273) (lf 778273)) (node (lf 3277079) (lf 130853024677926) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13758505101) (lf 3293515) (lf 13758505101) (lf 13758505101)) (node (lf 33538661834773) (lf 6862972507520915324956) (lf 33538661834773) (lf 33538661834773)) (node (lf 1712209) (lf 9372081006510169096264) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 1900680) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117659959230615) (lf 3539321) (lf 117659959230615) (lf 117659959230615)) (node (lf 16711622809) (lf 7822176178857304195102) (lf 16711622809) (lf 16711622809)) (node (lf 5839151127) (lf 88520081440780) (lf 5839151127) (lf 5839151127)) (node (lf 136905775456473) (lf 107761669537806) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87421577519247) (lf 7379481334988652527632) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 6715398561528040243240) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 909815645750247450) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099197104318) (lf 129752439291926) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 33538124849165) (lf 7895990173451506008088) (lf 33538124849165) (lf 33538124849165)) (node (lf 58829979607051) (lf 8855364992568851546158) (lf 58829979607051) (lf 58829979607051)) (node (lf 1810593) (lf 127555295518770) (lf 1810593) (lf 1810593)) (node (lf 3522845) (lf 15570714674) (lf 3522845) (lf 3522845)))) (node (node (node (lf 43433863667727) (lf 3490133) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 8043600157037493141532) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 8855401042256591503444) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074449) (lf 9395404812) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610971) (lf 9371729702649489375262) (lf 138001528610971) (lf 138001528610971)) (node (lf 1777753) (lf 1107974028415385612) (lf 1777753) (lf 1777753)) (node (lf 13946306041455445885018) (lf 127553415331860) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 270353) (lf 7896125277042280857616) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 9298059825442386935848) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 1125990077601628196) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 1044926383350136858) (lf 3252619) (lf 3252619))) (node (node (lf 8707709976289488437388) (lf 9371864807339775852568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 9372080992216517935150) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145161) (lf 141302815146066) (lf 16175145161) (lf 16175145161)) (node (lf 3408169) (lf 129755928952906) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 13490069641) (lf 3440955) (lf 134156391448686) (lf 13490069641)) (node (lf 3288719401) (lf 6715326497336932417564) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629901) (lf 9371909859828724056118) (lf 130306960629901) (lf 130306960629901)) (node (lf 59930564993069) (lf 127552745177100) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 97316511015049) (lf 3309923) (lf 97316511015049) (lf 97316511015049)) (node (lf 135801968418983) (lf 7600977378459460927516) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995624981) (lf 111061479989322) (lf 51132995624981) (lf 51132995624981)) (node (lf 136355885252788) (lf 111060070252556) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 119859250970779) (lf 5829873768000938803216) (lf 119859250970779) (lf 119859250970779)) (node (lf 16980091067) (lf 9297996769550045495326) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 270356) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419772) (lf 15838576660) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1324083581899038754) (lf 7600761203478323494936) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 116561924391109) (lf 9371765739143089799212) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070927) (lf 13154394180) (lf 14967070927) (lf 14967070927)) (node (lf 3440913) (lf 15570599972) (lf 3440913) (lf 3440913)))) (node (node (node (lf 24740152582155) (lf 3211591) (lf 9076870052035007725642) (lf 24740152582155)) (node (lf 16174686353) (lf 7895963154052764991516) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967755) (lf 9371927876426256826426) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574827) (lf 127554355789860) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47832447049751) (lf 3277173) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 8855419025868775440412) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 115459526557778) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775308983) (lf 82472901722126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302559) (lf 7526983229984559317008) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 8855392005370522796062) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439131) (lf 909815645481811990) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186634747966) (lf 7231817313704694988822) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 97318121824393) (lf 9297870665461944008728) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044949476249731208) (lf 7600896323561772761134) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1056857) (lf 17248911468) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 7231925408891845099558) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11611119757) (lf 3490125) (lf 11611119757) (lf 11611119757)) (node (lf 64324987297813) (lf 7895990175650529263644) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 9372062994310682837068) (lf 5436448841) (lf 5436448841)) (node (lf 17114718383) (lf 16509894774) (lf 17114718383) (lf 17114718383))) (node (node (lf 84628054252200188107210772) (lf 3244411) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624059232283) (lf 9297915704756752678942) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038939215151126) (lf 9395511308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 129751902421006) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014031999119) (lf 7822230214356251344912) (lf 105014031999119) (lf 105014031999119)) (node (lf 516129) (lf 9371729708147047514152) (lf 516129) (lf 516129)) (node (lf 6241869909) (lf 1157562553523453978) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 137449020801046) (lf 1056893) (lf 1056893))) (node (node (lf 11068532865974057410572) (lf 7822239225953552613400) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12175328519691929477130) (lf 7896161322331974303790) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 2105553) (lf 141302815031364) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 135251876560946) (lf 3490079) (lf 3490079)))) (node (node (node (lf 113811198828687) (lf 3539287) (lf 113811198828687) (lf 113811198828687)) (node (lf 30239992635415) (lf 7379535384781250838556) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 9298239993616737894484) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 7231799293808627335180) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738724379) (lf 3506559) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 7379517371482252951582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401625) (lf 725164211931660302) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140411) (lf 1107970178647539732) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1319057) (lf 9298086833846011674640) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 8855364989270316662824) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 11141128230) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 111061009776666) (lf 3318163) (lf 3318163))) (node (node (lf 61027123585063) (lf 9298086838244058185752) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344237589254090412032012) (lf 9372026952319524274228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638012073) (lf 141303217979502) (lf 15638012073) (lf 15638012073)) (node (lf 3522857) (lf 137452510462026) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 92919001391241) (lf 3408193) (lf 137455329034356) (lf 92919001391241)) (node (lf 3288702993) (lf 7822131141761518780444) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 9372080996614564446262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 91268592222228) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252833928) (lf 3211631) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135801968320663) (lf 7896134290838605381660) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 88520082391052) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827109511255) (lf 130851279847436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069845) (lf 7379400270195359711248) (lf 51129237069845) (lf 51129237069845)) (node (lf 12684992669) (lf 8043681222930297585694) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 111061479538708) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067245805) (lf 16778215444) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282306727) (lf 8855139800492854706200) (lf 12282306727) (lf 12282306727)) (node (lf 21878194248) (lf 7896161321232462676012) (lf 21878194248) (lf 21878194248)) (node (lf 17114587351) (lf 13557047370) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 137449960325156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 42333143965709) (lf 3424585) (lf 9224471030620763357266) (lf 42333143965709)) (node (lf 1378133375302656034) (lf 6862963500321660567580) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 131405532717199) (lf 9298086864632337252424) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438324303) (lf 1062940780652232742) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1252047979033116695) (lf 3277175) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639157) (lf 9298239962830412316700) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109380) (lf 141303082975340) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577650871) (lf 7453178238191565750286) (lf 16577650871) (lf 16577650871))) (node (node (lf 34636696870927) (lf 7379454313390888255504) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 9371909846634584522782) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 1071945232067444758) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889967) (lf 91269531746326) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104984289445) (lf 8855193843688383250456) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 7600959373956556062766) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 17248927854) (lf 1827037) (lf 1827037)) (node (lf 3522841) (lf 1044942876830105638) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918828892453732493) (lf 3227987) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460787) (lf 9371729701549977747484) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436416017) (lf 8855401038958056620110) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 127556905926730) (lf 1974385) (lf 1974385))) (node (node (lf 119307280507017) (lf 3375485) (lf 119307280507017) (lf 119307280507017)) (node (lf 11585104751533025091634) (lf 9297933719155262193694) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122609976631447) (lf 882794047046451212) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 7748542316153569624078) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 9371765723749927010320) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1056825) (lf 8855256902879259574312) (lf 1056825) (lf 1056825)) (node (lf 6241820749) (lf 11006910500) (lf 6241820749) (lf 6241820749)) (node (lf 2105597) (lf 9224281846451064619030) (lf 2105597) (lf 2105597))) (node (node (lf 130304812884133) (lf 9371765728147973521432) (lf 130304812884133) (lf 130304812884133)) (node (lf 119860593524939) (lf 8855401021365870575662) (lf 119860593524939) (lf 119860593524939)) (node (lf 1958121) (lf 127556906131530) (lf 1958121) (lf 1958121)) (node (lf 3309861) (lf 15570862148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 927837191354318991) (lf 3318163) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424633159703) (lf 7896044218846057807900) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823505580115) (lf 9372026971011221946454) (lf 185823505580115) (lf 185823505580115)) (node (lf 2007157) (lf 84671790792716) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707979) (lf 5829855753602429288464) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124085) (lf 8043600158137004769310) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 10805690382) (lf 8120901705) (lf 8120901705)) (node (lf 139654890217658) (lf 801731996492808212) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1351717) (lf 9371900831738748370960) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 8855392010868080934952) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 127554490212390) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 130852219371546) (lf 3449251) (lf 3449251))) (node (node (lf 91277957943850287122137102) (lf 9298113859841822457880) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323595) (lf 9371846809433940754486) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835670185) (lf 141304023285882) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359023) (lf 134154512400466) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p32626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b43ae85cd07060ddc3f087e314ea017409a47e38c1e1d743b08c1d0ec6306c3af8c1f0ea6174c1c1837d0ad20c3c38e877711c20d7415d82bd0efa2d8c4ef88a901d219a4012845d17fd1f863ae8761183a1d7c60f85d30b9a19fc3408d988eef0c3c2b486c90e3a23143b5c8e311c100763b1875f0c5618b4307875d0ec2307460d8c1f0ea617341c18377003a2d8c15d82250ed61ddc36488c5118e1df43bf88e1115619a42d984610e3a257c187805522651dde3ae8761183a174c1c1837d09fe140c5ff89df003603a23b5c01d0ec61d7c315875d0ec2307460f85d30b9a19fc3408c1309860e443008dae830703a44ef401d8ec61d7c31583e70c5a07343ae88fb0ec20df41bb81a5003a1a4c34a848f096a092c0c5826504920b443f085e30bc2177c0c1838106fa0ddc1b78d591ada359c864876b1add060e0c187db0fbe1d9c3bb87e310620e3c0cc8d7a8fc335946eb877303051dee3ef81f390fe20c200ec75d003a1d8c3af862d06fa0ddc0f9913f17e11dce3f0877b071d1dae0cc86090fca1fa43b5877311a622fc37a86ab176b146c262848c83e71d743b08c1d17fe13fc3b18c1b08ba1d7c3078c1f0ea60e041b78683056e37e436485e30bbe231c6c38e050efe22ac33481f3041a2ed200ec5f70eba1d8c3af862b22621d8460e8c1f1bf21a0c00e8bf0a2631d843af85d70ba61a4c1c885f70765374e6e991311ad100763b1875f07020df4316818b003a072a8a0c8c911c944fe0c5826ca27b1e143df513b8316071a89cc5dd105644de468888ea26b07943165133826a29d2898c2511a4d44be1788248a25b00c41ea512b8ec61d7c315486189021dc6001886111461dc2894c2f1021d449e0a78110a24b426c0cd50c98ebe1d7437e854b0edd1fb63f690c9073d448e12b8188a2431d742d185daa23f17ec36e4a4ba23e0c141808a4aa23f28fc1868a86a23b0dbc2e28162a23705cc09851198b7a1ce44768880a22f12242a8511580ce01944d35113845207aa888c3910ae6106a33ec7630cf9443e4d680631395443640f8364977f02dc4ea4b1b87b61072571cb1b00ce01945714b1b9636018c5df5101a2020d92885c785111944263bf88c6969f2d8c19c8b4e8ff3238c3fc413382e615ec02e8132a20f238c43448898f0622242de5105861a159430f81d907f61ff442bc88b10ad440e3fd88af11cd440640e88ed91de23b287fc3db0aa11eb646a87aca1fb144c36d47c3917a1f0a87dc2ed21f30a3c12450f78bfe1b726b8c22f0632062c0f24d6f9ade35c41c250f582ea039c2e98384a1e70c64117838481c705d407150f18af21cba877cd911b1e0e12876cd751af20e12875c6071e2d347668c8d1d0709039e0ba80e6a1d30cfc17c415d82e20d040ae50e79096217a3e3c7c711b721fc46d473d8eaa162c39e481591de2052872c7550e79438e3ab856906ca04b440f90e191c61f2286fc365115a22bc41150dd90be436e45e88d6a1b316f443c88ef1101216647788589137234444d4197a136065a448c8910bb9435e3f487af91461eba5e3c7630ebe1d745f78beb0c322f1a86ac5d70b9a0024869c005083d43461c08377001e00340f750c5a18a0e7241dc87f10751dbe3b790cf8bbe36ba3bdc77b106543363bd87eca1971fb41d090c98ef620f2863c76b106e0e823c7c8d50f1d431641d887f0fd52026404877321871dc400150c1899a42fe1d08481217b20dc46a885c909722f4425476f8ebe1d743b786fca17700ac85cc38f216f20ac3b387658eca000a84bc82b11a22012843c17b210d411e30185dc9b3312f460948958ef61f823b7c76f1b521d7c84b85cd0b8a1dbc2a8851b0ec61d842e9838106ee2254349869520ee123c12584bb001a0794316817b1ac211fc66e8db710b6074c3b387db031122566df8dc30a3605ec6cc90470bba22543b9886108fe127468e4d998ec61d7c31583e7080a366485ac499216711fc858c38f215f419c42d5061800641840c4479f91a21e7a856c02b0236041a855c6410c76301a848c17b212142a62669094a14f424c23f50a590fe218a851d09f0bb942862ee847f213f225484ec8a310c1426e2ee87e511aa224284cc4050c55425e3af875d06ee0dbc17986fea12b1204120909390c621fc405509183f2066a3b7c5470edd423e0bd827920bb177482e8240a11b0294693508b823602b2844c4b50d25421e13c8240a10b22542ee5083900a420646887daa0ff41f482e85dca0fb094c11f478791a21e1a83dc60720e141e6826884aa0eb09542ee823f20bb22545f6c8a310111db645e876c8edf36fc28d87630ebe41d4315876f0c1636823b7c3e70a361dba449c6a517d91dbe83c876f1126417283cc84b1a9a368401983d6a0ef1d843af82610d2941b683683d8a0eb411c0bd8d4d1b4200cc2ee8425112e0f64839c87f109d41c61eb884b0ede41be3b68002a0db414c425506ba0aa2122834c84720cf23444155059a0b21f92832c5dd112e1dd63bb87750005418e2ee88970eee1dd40bd8002a0c31f6c4688764a0bf046c024505d82f6177282dc3a1106e41663b587698ed2000a82bc89120ab235441b50538ede414644985dca09f1d843af8ba917a21a0c5e9504d917a224a825c8d50fc941260bd8d78a08f180c6db504582f6066a11ec17d0479410e22e82250ccd) (ReplayFast.packedGroup 6 0x207c3af8c89061e05ac0f3875319a2030c0628b4b003a0ccc1b28223171a00946504b718eba1d8c3b08c87056e1d7c644868316e137d615b816b0a06028406b4dd382da15a40508cca8fe722bc3f94b9d82da2e726bdc7610ebe42223dcc36501b220840fdc8c90f71079e3ae8763001a002c6bd8a0d0ebe32243b08c870ba617341be837703ce374c83b838106fa00146fa81fb039537d600680050bae174c6fa4dd38ec61d743af8c890ec2321c1be8377001609945fb86830122374a82bc82106c9079e261826d18f2079c5fb4df5876a2a6a6ebc16d01b6023c6ccc7b911921e5a6c3c52b190521be3c1886e90271e14409480f91de203a6bdc5d307060df400280e89adb0e0c1be85d301c935a64668d6591161ef26acc21b0cd1332e187812c8fc71a0c3f14cbf98aa2202655c5bd191b1ee446488848f031e043cc4c57914e315647787d098a745044354b9d81b6356409648bb91aa22ea4b8c7630ebe1d744b88c890c3a2e9a4b8c7630eba25c254dc7630ec2180465e49718c32187c5d241fb87020df42f181c483cf1a0c846404d83ce07ec895875d0ebe31643b18c550ec217341c1838106ee01340f78b9d0c3633b465f8135153600f44b889ef802a005c300404d83f644ac3b0875d18ae1d7c62c876318aa1d4c2e9838306fa00d40028d65197e3234074861b13de2e7428182bd009a1b244b888cf044e1184047879d8f0a1e725fac38103f61d74895875f18b21d8c62a837703de2e7430d8db683cf07ec5fa912b03cd2fd6895875d0ebe31643b18c55173a186c6fa439b87362f1e82b85dc83f7002c0fd4b718ea6231436447ef8bae0e0c1c08023013d07ee5fa87ef1ada178c3ae912b0ec2315c3af8c590ec6174c2e6860103f61a0462984bd09860ebc6558cbf21921c2466541fb9ada1d8c3b085df0eba315c5b882bb0c02178c0bf81fa8fdf35b42f1875d02fe1d8462b87630cfe2fd45b886010bbe0aec0fdc75d0ebe31641bb85cd070604d454d830f0ad205ac6b489710ec61d7462a8461044a1d7c62c875307020dbc0d687ef0fe21df43bf88e10f2e2084455871d011a0d94333806103f608445e34d698ec61d7462a82250ec2315c3a985d707060e0404f8021035a27bc3f985030f02232c3644bf58eba35a40c68bf49ad344ac3b0875d18ae1d7c62c824b0d0635a434a8e009ad31d743af8c5922561d8c62a838106ee35a26b7c2a304f200726b6c37722560e043ae876318aa1d7c62c8df51ad3186c0f58b9c911f223c2ee4d678bba41e41ea4d658ec21d7462b875f18b20df41bb867f0d0609b45fa4d598f92238c3db4c1d8f0222b2600c37d06ee2ffe33f826c97e30df41bb826c972f0e041bb818f12bf00140f741e787020ddc0f347e18ec61d846fc8d6903821802110c6c90752232c098c8af108102463b0875f0d2900763b187610ebe1d743a985d30b9a307c60d8c1d01222ffc22e84ff0fc204c400e8b970442186c33488ab0efe20fc4af83a896c705fc136495f870e130a47dc7850fed007609887e1003a174c2e690d1098504c63ae876318361d8460e809117fe13fc22e801d0ebe307c3a985d307060df433f8131172e088430d830d0cd222a4455877d0efe2384463871d0d92159415e88fb180104c609887610ebe1d8c04886950c0200741c0837711a7062c0f341318eba1d8c60d875f183e00743b08c1d01222ffc6fa86191802186c5cb867f09fe174c1c1837d11a600d402a805d12be29d409882bd11f7277c86a80e891a71d743b18c1b0ebe307c00e8df50c362e5c1c0837703d51f863ae8761183a1d7c60f8c130d02060c6e146638ba6175c1da41838ec21d7c34941318ebe1d7460f830f0ad21d8c60d8461044e05bc3b08c1d0ea60e0c36488c5118e1df43bf87c90f2e2214095808b0b7a03ac0a08061223a2c12048c01d0eba1d8460e876318361d7c60f85d70b9a024430d8619172e30040c187e111a6107c01a805500ba257c53a816f044e15a418786630f2a1df43e4812b025a04c428189df21aa23ea0c1c75d0ec230742e9838306fa0af46ac81828fc31d743b08c1d18261d7c60f86810fc21a4c66247e18eba1d8460e8c1309f61d7c60f86810ea61b2446587810fe6231c3bf87970ec6306c04886191802186c5cb801d0bae17341c0837717e2198c20f81ef075e05fc6fc81ad0d36062c5b14663806a01544af816f0fc1024600e875d0ec230743b18c1b0ebe307c3a98cbf1bea0ebc5f8809111561dfc4638d590cc6304c34084fb0d91198e3ae8761183a007465f8d591bea0ebc6ec83a3091e198c27a839f071a419c41a4d5985760af45b1802513bd198e00e8cbf1bea0ebc3ae876318362fc404888ab0efe231c3b08c1d0ea6174c2e686c90cfe130a048c01d0eba1d8c60d87530bae17342e286690cc6116422984610c6a3004605895f083e02442254bf1844a089c5b1802312bd23ee2e9838306fa03a2469c01d0eba1d8c60d875f183e0e446008619197e0ebc6fa413181d600743ae8761183a1d8c60d875f183e1d4c2eb85d30b9a0e0c1bb84c3026219fc53a86c90eee046c463861b0c321dfc5cb8c010f2e107c02a895f044e1f86230808e803b1d743b08c1d0ec61d7c2e985cd0c5600743f084fb09fe304c5ff8391097520c611384610cd11f8e184871c8fc300743b1875f0c56)) (q (ReplayFast.packedGroup 6 0x6c00b8a0f130e0af4281822708c21b2446388c90f2e22ac0478831007a183c0f78ba68307175c2e981c5076a07141c981828ecf178c15441c58ebe1d841be8daf0ec60e0430085e30d2a06340e246638bd213aa27dc2bb057a2e3c0128a0e8443117427f822086a3092c34a412782de01942c8808b0f261e6447788af0fa21f2c0a58351024d0fde2b48ccb07ee1c72073c7630ebe039c02644f582da0af428180d71ad21b22094c569061e1c7409483f791d20ef644587cc8317062c55e8a8901fa28aa0c5c18b163203c461b42f78722107a15bcd4d1b9a0b746c842b18f0a1f620f3d0df0cd1062e07b80ef168d04ae6c08dfb04f23742042c7630eba17341c1837703ce021409a8ac0810b079c3ae87630bae0e0c1c0812b013e2614042818a81cf18cc4b88cec810b1d743b08763190e0e041bb837d0256175c1c181e7013e2614073875f1912021415886810d0631e45fb91111536328401e913f17490ac6042812b198902162eb81e701ce173420d841d0c1e1d743b08763190e0e041b7837706fa0214057812b21ea283415e85030ebe322418785690ea6174c2e2867f1af61c74470877d118a1b1434e84e718fe134465c412b81ce1d7c3ae87631912079c3b08c870ea6175c2e68783141a140c15e812b0cfe0ac45fa841d0c1e1dda095c75d0ec604ac63c85d30b9a002426142b183ce0f9c15b82f722560ac217bc3e7225633b215bc37703ce0e0430782b68257039c04280af0ebe1d743b18c89061e15a43b08c870ea6174c2e685c507060df41b7868109f604ac0758161169603c464185550aa21b7c23b871911ca1dfc43584a9014613d2095c75d0ec21d8c643875f19120214057830f0ad2174c1c1837d0255039e04280af0ebe1d743b18c89061e15a43b08c870ba60e0c1be82f701d6039c63c812b89ea13ec0b582bd01460fda073c0e705ee1d8c3ae83bd190615242e985cd001212ea073c7630eba039c1c085d70706079c04f898505ee0ef46418549194232e401f847f17ea216c0958767196620ac1c743bd8a360bdc08c81150a360bdc0758085015e079c3b1875d0ebe174c2e6838307020df41bb83bd0f9203943318a0d014631e41f187d3080a130c83b91348fa7079c2eb85cd07c604ac20f47c986ee0dbc17a4663810a02bc3b1875d0ba60e0c1be80e50cc62832150c37d06de0a842f482a4877b146c3af875d0df90bde04280af0ec61d7c3ae85c507060dbc0b08b4b077a320c0788783141a02c400e866301422fdc17b86fd1aad0bde3af875d0ec632241bb836f0dbe1b9c61c824305ed198e3ae87610ec6321c15e85030ebe3224187856902d60fde09487c90efa1edc06d43bd810a02bc3ae87630ba60e0c1be84f50eba1d8c1de83f718f2028c68943bd8eba1d8c1b785c5010a02bc1c1816116960ddc09e80ef1872198c63c8783141a028c1de86df05f11e0e04280af1ad9198e3ae8763010a02bc1c185d306fa0fdc27ac0e514190fde3ae876306de171404280af070605845a585d3016602c463f801d09061afc27343bd8ebe1d743b18c89061e15a40b581e70ec2321c3a985d707060e0434084fb0e32238447288e90efa1dfc3c187b7110621ac3e685bd0956332c1f88bf507b631ac22a8451130a313404f87ef00422e3450682bb01b504ae3b1875d00120e5463c80e782563292042c75f0eba1d8c644830f0ad21d84643875306fa0ddc042877d11c2039c1de860f0fc61c745ff8bf6877b079c66e83bd0eba1d8c0f383770702039c0f78ba503a635821dec75d0ec6039c042877d11c21d7c644830f0ad21d8464387530fc61c746008bf68563079c3b1875d07020ddc02182b0856f07ac4b840e7800e039a158c1eb1749051e27082990d81039e3b1875d010a1df41588c790bae0e041c181e7013e26142e98ca5028e039c1de83910317013401f8ca0828f1d743b1838306fa174c0748a0d01422fdc2eb838103ce027c4c28a9b028e062c01e8ba485631d743b185d707020e0c0f3809f130a238443487c90ebe3224187856902d61d8464387530b9a1a0427d871d0c1e04ac66584ab007e0e1c20f8bf482571d8c3ae85d307060df4051812a828f079c650412b81d22832073c5e30eba1d8c2eb83810706079c04f8985010a1df442987c90ebe3224187856902d617342e28663070e0e44026803f08b604ac66a83f701d61dbc1df8cf30aaa361a042c75d0ec605ac3b08c870f6e02145068503057a0362042c5d307060df4072875d0ec21d8c64380850576051c5c640858eba1d8c0428bf701ce31fc3ae87630ea623143b08c8709ea174c1c1837d06ee03a4003826d0cfe1b220a3c38306fa174c00c80e881cf1d743b1881f0ebe3224187816b0ec2321c3a980c3018a2d2c00e82b106660d943ae8763010a2fdc3e9816b03ce1d842eb85d307060e041be80e901ce0adc4c2801f013618040308d2119d2046c0a342b783ce1d8c3ae8223043e2e346b88ba481cf1d8c3ae8021004a26141118b8c810b207c3e987b70ebe1d743b18c89061e05ac0f38761190e1d4c2eb838307020adc6fa8a0d16e216ac27a84ff18fe31346b680c3018a2d2c00e833306ca0534030809b130a33443b1875d0ba60df41aa8223010a2e340a680251696030c0734cd18eba1d8c3b08c8716e213fc62684f518fe1edc6fa8a0d056e) (ReplayFast.packedGroup 6 0xdf41bb90ed1ade43ba3facdc707020dbc106837d06ee43b46df8da10bae174c2e28443084a1f8469a84eb055209fc26a8c048fdf0e0c2e9837d0192004c07447ed8e66191a342c7610eba1a12351cc630c76317a342c6850d461a8434f8bae8d471d743b08685003a1a8c5f247e1829e02023ecc8d5113d1f4e44c85dc8b9b17342e2837706de0be42aa8dcd1b42353429590cf1b7e36843af875d0bae171422184250fa6319c3728c648fa71d7c3ae8c2718561b8c61447d197321b945d147cd92a225b40378936832f05ec0cb47c980ca019c57547bf8ec61d745988b2d0c762b923decd4d1b421d742e685c51b9a1554295873318cd1e6e2f08dae8f2310c46df476d827201cc001876d0f211e660b580a30572036a3c2c31f09411e0e3ad82250cd104d62ea85c9063604d23bfc5990ea11df62cf84e28d0b2ecc4498be087730a44124834101910ede1db85d10771199e235856d0bb519863ad866689ff1a442ba872a89f71d7c165868d0db112860b9813488b308c40f543b5870a09640f24393861e1c6a15dc5a7069e17843a8401b818a0b0c00d42218a0e167423285da828b0e2422b83fa81cf16f465f814c813b05bc01f85670259014e0b5830b007a04b2028c2bd0a06007e2de8c8d01ad006e28580e48033006402880050016007a00cc0510032006c00384a11b85006e3af875d0ec60e0c2eb838106ee027c4c3801b00a618ac0f540538eba1d7c62c8ba70082039a00dc5d700a2173420f860f010a1d743af85d707020e0c04f898708c2089c0b7801b00c21d4c41888b111161e6c046405180321d7c3ae83830ba617341be837700120034007813504da03a45618bf9141e028465240258fda066200fc019003d008e15d81ac8037006c65e875d0ebe175c1c08383003602744c385e30725007e2508cc480371d7c3ae87611916007c27d801f028a006c1d784590eba1d7c011898702de0144445879b011a088445988290fee22b445788cb0ec2322c3a98053171e00940e08a0f0a0612843644221810a1d4c342866680a706ac0c9839280a31d743af8023130e007c00d83af08b205143b08c8b010a1d4c3fa88b10cce18d41108193037a2e3c15d81aa8047007c00d83af028a00643af875d0ec2322c1c185d70702026c0118021006a2e3c50782bb02da140c02983b518f613fc5d380511586028c25280db060e1ef45fc888b17e21fd430ec17f035913fe3ae875f18b200640428763039a18743198e011bb2198469243b58032174c2e684c280a71d7c3ae87611916140c01a80190ba6173402a8053174e2b0c18583b5094b028c2b18b9c88b300643af875d0ec2322c04283830bae174c2e683810b6a16cc2308459130e316404d8023004201540298035171e283c5d38ac305760c2c5ce80a30769006e00f8145010a1d7c3ae87530706175c2e985c50702342c1d986850036199c230845308b2261c6368c590136101c222401b803e00646fc81450ebe1d743b08c8b06fa0ddc45688b3115e20a43fb801b141e00945c782bb035a05fc690826d04ae2fe200dc7bb119632643af875d0ec2322c3a985d30b8a0af428186c701b21a7426a80af00350516042875f0eba08941138b8f0046261a00fc0190ebe1d743b08c8b010a1d4c627845d09fe051450784a51bf2342c69086610752210c44588b10d0a199c8218227171e007c4c346858ebe1d742eb85c50c6a10c42258c6c8cc300643af875d0ba617341c384a7076912963ae875f028a283c3b087630c0206f400f89870727177c110c5d70b8a0e041b78392828b0514057875f0eba1d846458c4f09fe021422e87630ea605b415e80d90f7a1efc4458829119a211436483a9070e088430081c1094300643af875d0ec2322c2e985cd06fa0ddc13684c317f21a1463d42218ebe1d743b08c8b0ea60af462784ff028a02bc0b680d90f7a222c46686c70d3a021422e87bf1052223445883830bae174c2e2836f1a1608842de84a1085e134c5a68c6d1902058c222844b09c6152431a83e30cc2183c86a44a19a161d7c3ae85d70ba617142c8858d0b0e05046368c81190a3544222854909c50886042875f0eba313c22e8761191613fc057816d057a03643df8829108a0ea41c387530f7a222c46686c90032174c2e684a1076905163af875d189e00641c185c506de05945a68d6d141e08846fc8d0b028a34ea110c75d0ebe35b45078c4f0ec61d8430081c10efa1d7c3ae876119160af400c80850ea6174c2e6837d06ee09b45fc84a50442349c1c380a507691df63ae875f1ada283c2e2836f070605945a68c4f00321f84696814519f112963af875d0b8a0dbc1c18165169a095c6888cf5028b05140b4875f0eba1d8464584ff010a117400c87530ba617342e282bd01663204275869d0d8e231c46588cd119222bc445888510821ef42de83a901b612941c383b5898631ea1c9c44b04221d7c3ae8c6d010a2fbc31e875f0eba31b43b18bef0cba019c68641c59162060e445879a8123089c230808a803713ac6404019830636bc33f875f0eba1d8464580850ec61d4c1c185cd06ee00140488135158605ac00d8c4f0c02117427f8019002a283c4c382bd044e1b2446388c90f2e22ac0478831007a183c5cb8ba680371d7c3ae83770b9a0e0c0028135158605ac003867f0ec2322c04287530702))) (q (q (ReplayFast.packedGroup 6 0x1d863b0911e90eb0b1c87948298ec243da364c7590d911b1e3ac86c6825b05ac09647398eaa1ce239dc7550e751cde3aa8736810f05bc043408982de0222362c7590d891c5e3ab8716830b05e40c2418782f2061a047c16f011d022e0b7808a8cd31d6c33440db82da036a06bc16d01ad03660b680d88e331d5c38c471d8eae1c7238ac7570e291c6e3ab871a8ccb1d6c33248039052200a3e7c8290f9d210e44588749037222c42147d791161f5a001c81b0005203640d880c8f67206c3d947a990361ea23c6c81b0f191ec643f87b08f4f21fc3d3478b90fe1e2a42ac8af10a9200645788008ff722bc3fd4873919221ca435c8c910d520fe464883e90232324408487991c621ea429c8e310a5218e4778878909f228c45b47c591461f123d2c8a30f4920de45e889c8f1322f43c4483191a222d22eec8970bb916f644685bc9057221c2de4827910a16f2412c8830b79208e44085bc86cb20941b2477990460d92001c779000505260b48148829705a40a5408d82de02323c2c17d20f908fe0be823e833305ec0cc414d82d2053237ac6090de91dfe22e878280af015c3c2475f8eba1dfa27fc75f09fd20863b090fc903b0c4c889409182de02423ffc75b10611fc60bc91228ec71d7c878409f82ee027a04dc177013505960b8816482c305c40b0467b8ec619ea33cc7630cf119de3b1867681d305d407440e582ea0392397c75f0e5d1b763b086dc8ea31d743a846db8ec21b6a36cc7610db11b5e3b086d682bf05c40af416382e2058a3a7c75d0e9d1d363ae874c8e971d743a5472d8ebe1cb2395c75f0e551ca63af87288e4f1d7c393401b82ea006a099c31f02651fb60d5836510421f9646487f08fb71c1c38147bf86ca16f488588268f7b20741b2479186ca20a4413476d829e01ea3a9c14f022d1bd6301901488f7133423d444d8bba41344504447889a170c223468583f210c400e45d787d641ea2e6c6090fd9171647787fe89eb05f484a447b8a4a42fa1c1c43121810e0600483ba86fb1bd446d884e86ef182439985cc86df415440342b782f21f6a0cdc4d50741051e57e806512b50076017876c803320ac0a38019003a1d7c3ae837706de1bfc37e854b05e5006600c90cf113e17142eb806108960e041b7820b003a1d8c3af875d06fa0ddc17a819b117e11ec5ea8bd3179e2edc1c186e50bc2383415188ac83370ddc1b782f50032433c44f85c50bae0184225838104160adc3c88bb6828f007400c80610ebe1d742eb85c5219e112c0a388bf0336152c37e419b8b8a175c00c806108961d741c0836f0416227c23d8bd50ebe2f4c3b18bcf070617840cd8dc687070e0c6c0419b8b8a175c00c806108961d845e8801d0ebe1d4c1be836f0d3a22b4455819b05521efc5e580af0486031434a8685209e2ea44e5848309ea02945e441478032433c44f85c50bae0184225838106de082c3af875d06ee1ef444c814705f21784124826f0f222f545e98bb70f7e1b9470647918f2200623dfc75f0eba2f545e98bb703361b943fa8d8a8f7b00743de90c91af11ef600c90cf08f617142eb806108960e041b7820b028e17846df87bd1b8d0e0e00c847b003a43243b0875d0bd637dc6ff8de10c6e1b8c01883d91092235441b87e507424244262826f0d81051e2e285d7003201842258383223a00743b0875d0bd637dc4318d510f7e04e40a38d3a917f15241f248ad975622ae3b0875d17aa1a845e84899803a1d7c3ae85470df91e6e45188be831305e40c445d3914623620cdc7610eba2f5434f8bd0803b066c2f4879b0702066c2f3836f0032018410785d30b8a17a427185d708961e442f385e3003a37da449c06700de24ea3cdc8991b8d066e3cd819a90c710c46fb46858b8a175c00c806108961d7c3ae83e508f62f545e98bcd209e1b8c704447b8862224a0cdcdc70ba61714271801900c20e041b7820b2092433c44f88990d0a09bc2e285d70032018422587630ec21d7c3ae8bcb17be2f945f18be10c7236146f8819b084e1fac6f3887f07ca218c28d847b091e1a043498e04913f35e40fc8dbe913313346d44893884e379a120c17d04811fde46a883707391f6e0c485dd226e1f6a3fad0cb20891fbe86290448edf22f445046a38e661bd22e6c6f520a6235a150c17d20b904ae240909f208d02160bd9124803b1d8c3ae86a31795006600c8d0310561d743af86fd07020dbc1be837721da1dbc2a68da10dfe0bc42eb85c5003a17941068dbf088610943f082a0803b1d743af86ff07020dbc1be837721da1dbc17886fd0a9a412400e87f4809b0a54068401d8bbe1d743af86fd0a361bfc168837706de0bcc2a58dd11bf604ac8548dee803317348678d030f3620ac6df8dcd1b8e1ccc3ae838106fa0ddc1b7820d21da17ac3fb8893003a09bc00c804d1b521334042404d891a0f6c026401d803a09fc3f78d349127174c2e284c509d61fbc13780c70d560204460842110d11fbe1bb836f04921fbc17c4085810a2f94355863d118221a641d83a08fdf053c3f78078908b053c068404d8ec61d841c185d707020f8403e804f13de027a00cc08500321d8c3af862b009a18646db4841a146120240fd09b033117362e68d03219e207c415c5e31b5d207e3cd87f4854334d43b1838106fa0ddc1b790ef054209dc00e90ab17551fde6e3838106de) (ReplayFast.packedGroup 6 0x5c403c4c4f86f60dd41bf836d189e126c66f513183f6415a895c5930676052a892c37b06ea0dfc1b68d1ca2470c3c38c511f99b244760028cae8cc717542e38662a23302c469848099012090288ac17702ea06940138c9e8ef7028c050877aa22314a42404205840a0bca887c14f0ea6442e0878d378ae212820f6cd7d04fe34da0f4c1e906e607b265cc60b1971440e11384610cc1366615e850301b213b66cc808c89d313b42e084e8a203018c19b814ca1fb0af436250f7a1fa09240aec15d0682058c26f90f6a1fb0d1c844816321ef166c24641df83be076c17d50f58692167c35e875089ff0c7427f50f38bd21d42878c43f07c143be267847ca1cf1ea441950e3869e169c0b150df8ade1cb286ac72d0d3143462cc86fb0e99433e1a68cdca197340c38c50c98a4a11fa862c57b094142f62bb84a0a16f141427550af88e219ea854cfa3214f178c7e750a38ff6206266ec5a319b9427e26688c6a137151c246509788560f6284ac56d0835423618a810b223542261a380c70b420592841c1791aba35160038cae9a2b351408d8d149b0b05c40ba8d84a0fb0f9c1c7507ba15e11fa83cc1a50746009a83bc4cf217d41d617a810ea0bb18b4317831d0af21caa829c4670ca608b433d504f8c6218b4236867aa09b16840af5049817e0e843d9883ca08f14142ce82fca0870d042cd810d02c13c26306852b07b121260bd82771091383635a82aa9c131adc1554e058a121b6a414c4e109110b3616688289c031fe40eb40c1818203926ffc59f06921af43a64dfb880a0f826fcc517059e03a26fbc237013d14562838515019d37d628b80e48bdf17bc33e4c59800a12825d7c54707c521d62b685730915006600c8c58825f0064097466780322eba2bec0190af9176e00c86668443006411043b580320ed21c2c01910e90bf600c85da85f700641c2426b85f60d9c17e426984d60dc41344df18d4a191a6f7c3e71bcf10841f04de19b0e2d126ecc0f1150d2ef6014877497772eec5de86e317713746344847f214a22e245ec8bd08fd1dee1c6877b030d37362c9833b2231371e19d873a912f126444b4dc38b260cec3df4da19b420e3a6dfca210162266a4c7ca170166263a6dbca99164a03bc6124add8a96044256cca1115ba03dc56c4daf8f021f2a6d4c0d50f7d36860bc9138903f05ec40f4d91860a1efa6c5cad116ea01944a24d87986a03bc55d4d85852a03226c0c1bd041935ee84081869af300cc1ec4d6fa212209a226c44d0b9935b68428bed047935a609b81f10101358688181d69ab315241f14d57961e2bd405a89a896331b8c58c4d518c0e359a1cdc69f07351aa613d86a89a9b1a7439c489b9136188269dc257030d34d621087f49a5b429c11f4d2784de092c1224ce799ce19924a8c9510741349626684809a431dec0c44d13912a0622688c3e70715343601787749a17005c04f4d038ed6209267cc10f009601e267ac52509011c3638687be99e709dc1504ced8c6e1772674d04b0331212682c81988fef0f543fb884899cf307447a4ce5881a0f8266ec65b0ea1335616286da99a305bc41588270f0207ec046835d01b5332e2b58554998b152c2454cbf810201ec65ec22b013d32e621283d4996713341d04ca5857e0a92650cd3b1a720e123c6c78d10a13266064850b01d132363b5910c97670fac5d94c8b891e321e28d848a990b019c0464c8384f2066263fc27f033131ae262848f0911319e262848f090931962a5848c98bf09ec1204bff89aa2ffa62cc31904520e125e3c7050dfe15bc5e34c4f99ce33941c24c4d8d221c0a61cc4990d1130de13c823c985712647844c2984ba236a602c2330cf13006064850b09c51c4e389855b0f7d2dc62688b7097ff09fc3554bf9899a0e7a5fbd1010e752fd642583d697e309841224be1a16e23225efc4a7113d2f46247889e979f425c1c74bcd8e061bfc1a4875e978f0c7439742ab858a1b62153c2ab06d20a9a5dbc1f120892ece1eb851b0916123c1c74131875204c44154baf8a6a14f42ed4bab812601f244dc89b111d2ea625a8488974f42dc1c5478b884e21a2024c78b00912e96233867897470e8c1cb412f822205cc09785da972f127423e48c78a4e231a4b8c27b12e12dc613f80be965b2f1c57ec42507412b9613f9044957b1eb405f4a9b8fae0d92544c421026e0202398c79b0e6109f683583d884e709f413987be93df142436c49858a3612024b8c2530479226644c85dc92a342f423e493b817a1ebc86148ef8eea238e405823c91c3053c03c48db85ce091a2bec2e90af9236611e80a508f915f61778384864715f419184a091af109c82d48d5849608fa468c24b0d2d23261f5849b071d231e1ec90e71115231610d9056917b42943ef48af84a222ba45bc47d212608f245ac49b112d22be11e9083031122b614a824891570a5489746a9912222ec35448a3911223da450c2611139227e1f5838e913b0bc41234899a14a11f244bd0b108f922361f783d49117149c2404887884e0e82442c6651107307441547318d561204398851b0e090ed618c83b4910305f483a412788aa049a028c16d00a10fde0b583f68eef1d5c3bb475d82d6438a252c4fd09490aee3ae82ba825305ac094487fa22a443a3ccc4fd0f3105162af814487271d5c1c947e38eb21f8a43dc75b1ab1)) (q (ReplayFast.packedGroup 6 0x19e431a873b11e623dc47c91090f221b2410c871114b22224329845515411b1e3ab817302ee249c044817102ce176434e86c71186233c4768791043e08641138a4914b22adc60286510c6a1cdc0c543af84921af424642838e0e02241418701075e37f2387c68f15510ebe0448e0302e605c43878ab70c32186c6db8a49038333242ec85cf03820ebc86941c182ee0dd41bf8175004e07044af470f82ee05d48ba85f9004e3322141c7070b8e0db414187030e990a0e0b88173144626cc0ba86b10d5e29bc06691188113171c0b8817306da05d436f80890e9a0a0c35886af019a1c3c43989b3185e03bc5578a6f016e34c2617c17102ea033457f8b39016a34c2439c17102ea03342e783750dbe1cb40bb816702e617641bf8b1112c230d454089e3185e2fec3ab8569061e02dc27b858d055e0ccc69e87091a821b2c33e8c31044e11843df470f8dbe171c1b6874d0d3a1d3c2e783750e5a05c40b381750a3e14a4291870f0fa235bc3ab917301e226446ab8b0f09ee209c43984d6a2e705c40b98a1914ca29fc05882af09ee135c43b913d01b11c3e0b8817322e50a0e04485cf06ea1b7c396817102e60a0c387917381fa03dc3738a288e1f1b7c2e3836d0e9a1a743a7817702e62a14387899101e2247423084551506193c53d470f8e1e1f426ecc17702e224cc1138b12950b05c40b98b1501e22a126b7c17102e637624c8c17702e224cc23084551626193c58547d182e205cc0ba899101e226a2387c5230a3e1b860b387d085af024408d80d685071b7c2e3836d01121d3434e874f0b9e0dd4396817102e61b8416e82d705b61c3c1418a4d957203bc5a1428393661a740bb816702e61d6415e85030d8e230c46588cf101e30743c88d6f0fa245cc07785910b1a04f44938aa1155e0a0c10c865b0d7a29328b9c63502ee05c449e910304322d043288aea9adf18d40bb81711ade03bc49e910308aa2d043278b2a9adf18d40bb8173124e440c22a8ab70c9e2a82387c5cf06ea1b7c396817102e62eec55d870f1b652eee0778569168926ce0b8817302ea26cc077899c8fa31d6415e85031ade1b1a370c63502ee05c40b3817302ea2c444b08c351502278c61987570ad20af428186c71196233460e91031862193c613859108aa2222044c5cf06ea1b7c396817702e2059c0b985d906fe05d40c5875522da43cc5888961186a2a044f185930ad245cc370821f044e088c10c87d118622d9c5dd8c050cfa17ec2fe865318663084613850308be01944158cd10f02046c04446e182e62a042e783750dbe1cb461a8569061e05c45888593067605d44f1817712c21d540b385d906fe45dc1b2879111f243948bc8c310cfa1b8461985f91842117c28087be8dc305cc54085cf06ea1b7c3968c350ad21b840b88b110b2605d44f1817712c21d5484181670a06222422f8455073545e60b38791116605dc8818960a2ef05c45888593067605d44f1817712c21d542ea837b02ce0ae415782bd056a2d9c5fd8c3317e645d4618846122ee1b6c8b1869d0d6e30b48728c2f09e2228a8bbc5ff0cc230844588501111145d62ec837f0bf619f28b9c5cf06ea1b7c396817102e6062c8b690f3150230d41878b110b260cec0bb89610eaa17641bf86350cf230c431d822708c22eec0ba89e302ee25840b88b1102ce0dfc1b6820d041e01848b78bfb033a2d9c15c9171811a1e043bc516f81620abc54d814ca2db05c40b986eb0dca3782879c17102e61b8c6eccdd9162d3c26124824706922e5e15f82a88a5713345cb437d8c1600cc16e852b1e121ccc1be4211869a195c8798210a2d71dc423f42e585ca091a8b4c7c30205459e2ef8750a2cb031c2d0816080bb0174862516385961a3c36e51618462027a8afc02f000512e625b84b905f9456e20283e2a2ab05ec00148c78066231a696c60b006234b28a4c1790fe2095c2ee86158c2a1a2286ec31904c9411e190822903c9376e1f1846307c9360e38f87029abb1cac18b825d048d350e3258d3f88ce19ea696c42b20d9334e42883d8999b091c15f8248982f118c43a848d208e122a60ac49b08fd2cee301888e92b71834292847f21ba1bca095cdfb0b2e0f8a000c51b0b9e171c8a48477000215442a79141001a05c40b9800b021e0b441788d951aba363c0958d188ecf431c42e4001800210848a4851b12b605c40ba8767019506160e9818492b742fc2678d308ecf131485f412b84a2126c6964127824e00a40178cd2824f33340158cf6800300046d540ed85a208fa000c3e107ce452423b85d50b8e0db428d85e122aa00d40068ce51b8a456c27387670bc6177c3a8800109a2120442e90550f5a412c095819b0bb20dfc33c84d1167605dc0b986391bb6360c572827f16e222d410d895b14da03b40934b3b82e205d460a8b3b0162280a095c17102ea305c59f80b1140d00060008d3d1a7e350c095515d89a213d23b3c37b06da1d9a8add1490bc211dc8acc5d50b8e05c40ba84e3019545560bb817100f6455466c4d43899a133c6a151578cf218028aac02919fd454e0bb817100f545462ea81770bb205d401380090765453e38484a704ae1a228a4d1491b4a15248a6cd49229700ac88f5149a23a45028a3c251047d45166ce80331a91450e3658694a283336489bc02d1b3944d61308698a2671c2444d4cdf82ee) (ReplayFast.packedGroup 6 0x8c07881730422293c08e8177123a161c3e885c706ea173c1b687510e261a7454285030dc2156c543872f0cfe43f435c86bb118629fc5328c55016e4402108c11d0046161c07887d10b8e05cc1ba85cf06fe0db432b87510d3a1c4c54285030dc2156c543872f0cfe43f435c82110d76230c53f806114ca315405b814c8dc3008c3e8817702e603c448e84610b0e1b82389c5c706da1d440bb817301e2247423082270eb6161c3e8837b02e2059c1ba85cf06fe05d435886af14ca033453f80b1055e34f427b8ca10d961cbc6a087131add04760b9802301e205c419d83370666062c527895f14c9008e01185d906fe04746188b438cf2232e2ef867c83df164c6e3411d82ea008c4f181ef1866140c15e88cb02e62a040bb896102e22c440b3822708c22d0c16b811d0242375a5a1c17513c605dc4b0817116222aee09f813b1b310b5e16b8461044e1efc1b2811f0246060c6b280910272035a16bc22705ad01461138503057a0c3c02882d78286050409e83650306359416b4051861e15a423082270a060af43df85bd027e04ec3ce8091023601420f7c8cb004605d44f18173150205dc4b08171162202242ea837b02ce0dd42e78b4303de0ae415782b516ce2fec5f991750d6230c40c584610b262aec39786d9059a361c34e8c210ad214046e64abb82ea278c0b98a8102e22c440b3867f0d1e1a346168d870ac613f486548cb804605c40b985d906fe1d6c3aa8c3103160a0e324867883df008c5b18b43050605d44f18173150205dc4b08171162202242ea837b02ce0dd42e7837f06ca443482b81831aca234c3b587e518422aec5b38799185a232c39786dd1b0e17e42b48393035a30c40bf84610c36023c5cc803503dd2aee0118b6316860a0c0bb8961011245d455d846118612d8e0b88b1102e60cec199818b0d622fea5a1c17300462a040b88b1106ea173c183830f17e62e9c6c34abb82ea278c0b98a8102ee25840b88b110baa059c1b2910d1aca1dac4698c21059a232c616856309fa028c3df813d01ad234e6b281830a0221ca465c67f0d16361c2b48718850705dc4b08223044e2d9c8ba8c30804702240bb817102ce05cc4d9828301de0c0c49e80230b5616dc2d884fd09ee14042818b3516722c7c5a182d30d5e062c38888a30f22088c1138ad311962d02451c5d502e20ae415a8ad315e61a3c16647118baa0dec0b888f911d61ce434e86d90cfe1a2c46946af8baa171c1bd836d0d5e2aea169c17102e60ca41978aff01e71ac40c5402382e20a0c0778177127a0c0c4d9808906f6059c0b9837501e62b4c11182b905a6062c4518b410eb611842e2832915fe1ac45a187111bae023c050879715e644243f286c9004619fc5b147118572088c0b8817306ea0dfc01a803d02362b6406d81ef0f7605fc3f980228b8b0ae411183650e22060c2e248a382ee05c449e81670bb20dfc33c864f11462cac03f8aeb08aa1f241958c9122e10b4e4d982b902ee05c4077893d04460c0c0b385d906fe1d5419787110f220d9408d88f90306023c2d684610e762d0431a867881e705c414180ef02ee24f44d9808902ce05cc1ba85cf05a603cc1a982af057a0ad457f8b4315e645d45a084610d62062c39a869d0d6e2ce42c5873911ee22245dd8ba78d1a1cba39ac17102e603bc358818b02ee24f423083030baa059c27d82ab17762d14380867f1c161c6447388e9183a222439a91028d6317542e3837b06da1ac455dd1670db503ce14180ef02e205cc079832b06520cbc5758aff12be062a55cc37f06da08324afc5c706da195c35d8750914717641bf86510cf103ce14180ef05a605dc0b8893d0112059c0b983750bb2173c1bf80f30432089c5758b410cf2232c31a86530ca22c7c595818b0e0a117c2c7872d0e762eec45140f3850603bc169817702e224f418189b3011217540b3879120ae0d9447581fb030621cc58f895f15e603cc5a182cd0cfe1a345dd88d38e322d12079c28301de05c44af8af3136605dc49e816705a60c0c82b81fb06ca060c4398b1f11962d041de879110e223ac079908306ea173c469872f0cfe1a4459a85630139257e0b3828301de0b4c181905703f626cc05080da813b028c04e8ba70955234e141830301de02240b8817306ea0dfc5dd8b4507261c64341861b15e6234c56c48cb8bb20dfc2fe867c90e7117c3edc0db0b8b046c04742d382e21d6c3ac8b4122ea2d0a141c9b302ee05c40b3817306ea173c5118927065a0a0c55d872f05a61a343458a6315520bfc15a80a509fa324c3888a3922ea2adc11385c48e23088c2e2d13101b50b4e2e7837502e60a0c55d872f0cfe05c4511832d02ee249c4d985d906fe2ae415e85030e2219f455b822708c21f6c2e2830105fe0b4c5248a630d92373c46582610f0207bc01a808e8b8b05cc0bb8927044e140c15e87590cfe05c451185c702ce0db43c887bd119e171487e869d0ea221cc031806514b2337455048738c6a05cc0fe865714b11f6e0b982831576173c1ba87378e0a1cb2388c5cf06ea1cb438286c78b8e0db42f09166850705c40b98a23065a26cc182828315720af428187db02e605c404485c706da380c363874d031605c40b98a230b261d5c0bb892702ce1cdc55b822708c21e443df88cf0e221b2239bc17102e6288c2c9875702ee249c0b385d906fe)))) (q (q (q (ReplayFast.packedGroup 6 0x17540b3817300a2118438c8b630ffe22c44598c1d03061e4452682af16ce1c4c16686b11842062c280859310550246090817712c205d44f1802306ea173c31286290e5630c4612822708c200fc2b380910f9604b40518c2d075e02845f943af8b9e175425e817712c205d44f1837b06ea099c38287db0c220ebc32c87191e1202bc6cc409182ee258423082270046183c2e385d90f02215460e809107f21994030842b077e18d42248c2682430094011835b061604841878b99186a1894618817712c21184011860f011e060c458866896331c7422d8d02962f089c23081e695eb05cc0bb892715020094011821f044e29243128a7e956f171c1b68a878e9e17943a64a7d8ab61c5250ac62321e5220e23088830ffd214e22d803f104a214c1fc48cb82e200940118d83142a21cc078855d0fa219fc345868d161a2bc427e80a3056a2a1a439c025142a1f440118d830cfe183c0b8817310e6062c465868b0d1a29f4530855709fa0ad40528a879a5614a42548871227a036a465c17102e6286419d858702ee24742ea837b02ea35bc879855b0e2a237c47388ed183a1ce439d869d0c6a1b6c3ff88cb150528560118d830cfe009430785d506f605dc0b8817302ea03dc07e891710e6062c3758585065e285451483050e2e237c47388ed183a1ce439d869d0c6a1b6c3ff88cb144928560b8817502e62624345868d143e28540528d2a94ff05c40b98ab701de2d0247ac17102e600942e3836d0e9a23d40c54a65918623d2526c2b9011e04843c848f58baa0dec36d817702ea008c33588cb8bf617e40138cc9198e1ccc66048c38bb20dfc36588858bca19ea439c5c706da1ab43a64719804a1c6461947db86f617541ba8267091a3824124475d804a05c40b98de08e6f422c3cf87648e3305c40b98a4c8e2700940b8817317f62bd40788a648dcf20c434446e182e205d406546c78e0a171c1b685e90bce1d42362c43f07c91ae61bf836d0416179c1074663844e199232cc17116220dfc1b6806100ca018c6138bb90cb2083a30dc22708c22212308c249091a0a5433145ef8e661aaa183c40d07c508466d7808e81eb13344a8409d8c0a44ca044c0890dce1b945a3408996322c42012c17102e6044c6a4402382e205cc0898d4902ee05c40b980890046027407e80f7122e0844512822708c203d40128635060e062c1978282860f0094011809d01fa03dc0b9817702e2245c2ef86570caa284c03f8a1d00ce3422012c17102e6008c04e80fd01ee05d44c485c706da00943a886b90bc21aec0668a21142e02d469c4025860e19fc07a81730046027407e817702e203dc48b8211144a1184113875b02ea2624044908302ce0dd42e7818b0e0a0cbc3968a290ab60c1438c8dfd11d223ac2f188890f22362427b850105720abc012430781ea05cc011809d01fa05dc0b880f7122e08445128461044e1d6c0ba8989011217541bd83750b9e1cbc1838a290e06062c2ad8305065e17bc6fe85030bc21b6451345ef82e205d40b989890baa059c41187bf11da0abc15e8739142e289c34e82aa860f173c1ba872f0b8e0db408ec7030e9d03d6011809d01fa05cc0b880f70b8e0db42c085851442062c18481730046027407b80fd02e2160c50e85850caa062a04ec17702e217641bf811d12660274230845f162617bc583409d80461f4404e8a850a060af4183817102e6047450c855d02ee24cc04481670bb20dfc308818b0b0a22242de88f701ea19e431a873b06aa19f207ac0230fa20274542850302ce05c40b9811d1432157418386110316161444488b101ea05dc499908316261dd467691028c23008c3e8809d150a140c15e830702e205cc08e8a1901ea157404490830b8e059c1ba85d90b9e0dfc1b6861b1112233447486c70cf21d44589869d0d8a19fc3978d6f0726184483246c78bb20dfc4658171023a0c1c01187d1013a2a142818173143215740b3861b0b7a0af40bb89331bb219f689e879d0fb5186e0118171023a16042c18b0f1616186632a85c706da0c2635c875085ef17843a8409d860e05c408e802302e6186417b809d0b02161458786af03150c1e0b8811d02e617641bf875b0eaa2c4c0c586c70cf90bde0b8811d02e6286401187d10baa0dec27e84f70a022c345878b070d5e062c1838dd905ee186c36d86dd22c61adc3458af115ea35bc18480a1056a0cd43ae461b860e37640b88b130c3205dc499837f06da17fc56482b9011e1e5c0c187e5116206ac33081930c6a18ec1068ae085ef05c40bb893302e628642ec85cf006a00fc17b8b08860f17641bf83068c3305c40bb89330bb20dfc230845f16262c1c183c5f90cf90276011817102e6047450c855d02ee24cc3e881670bb20dfc44488250b7a23a487091070f3a44f404e8b130cfa45d42fc8ac9160e088c15c8872813b008c0b88173023a286407a855d02ee24cc3e880890baa0dec113809d0cfe070636e85e10db102760b88177126605cc50c908306ea173c8918b170e5e1a2c3468b0d15e20ad41838873013904761ba85cf023a1cdc0b9802301e20844541811d011235bc3808e030c36186451f8a79038237f2141c73b11ea307433042118bb20dfc5a1411d82e6008c07885d906fe04741418a82823b008c108811d02ee05cc078891d149e018c0bb81710bbe195403f8d08823b) (ReplayFast.packedGroup 6 0x249c0b38122825b05cc00e875d011205c42d48a81060a1d5c0438a23065a05d44ce8177124e059c0328123a2de29bc3588719057a45c208ec781011902263ae808901231b7c2e3836d02e205cc012875d003a2a043728a87031502260b9801d15020c143ab808702e2288c1968175133a0094011860f0baa0dec0b3871b11be23a447588ed0f220abc15e82b514de1c6453186b10316164c39c88890d3a13f438786d8810f05cc00e8a8102e2288c1968175133a05dc49380250046183c0b3837f0b7216cc22d846108aa36dc53f8aa10c4e188c3ae8a4b010e1c6c475879105720af451c87190bf6350a043c0250b8e05c40b9836d0dbe1b94028c18b0c9e1d3a00ec0250046183c841817702e201444d980ef127a022408e809106a60b6c19582d30e32140c091875d17760e4c47288e711d607ec3c080db0cfa036408d8455003a021a091c02500a226cc0778089023a024416987190a0605c40b9832f03160cac5758177127a0c0c011860f0b8e059c2ec812314fe11840968ad90c522c9401f856703b222c40c188571112022c1fc842900c20efc595865b089107660bb8171127a1184334412d88c200f40eb87f9115219a2091c17102ee24f40b986230c4a2c9402f803f19b104760bb8171004a0144077893d004605cc3ad875714fe2d143118625164a017c01f8c8e811305dc0b8802500a203bc49e80230b8e05cc1b6821f0432089c56c8aeb14fe18940448651023902260bb8171004a0144077893d044e29fc0118173043e2b64312875d0e0202246e5409182e2009402880ef060626cc0b3817306ea173c04885ab0b6213dc27e85030a022ce459a8719163e1abc451818b0f221c4436f916d0d161caa048c171004a014407789b30046183c0b98091055e0af415a8aff0e322bcc358818b02421d745dd870122da0e4c47488df11da048c2c58b390d6e23d439a8a7e824705dc0b8802500a203bc49e81671112118439c8a7f0d3a23d2090c3750b9e1a3408fc7050e5502460bb8171004a0144077893d060626cc011860f02ce05cc3bc8791221a0d943fd8855183a23ac87088d3023e171404881210f7e2eec2b38db70c462c5c53f4121804a0144077817115a62c7c0bb893d0606008c30785d906fe16a4090866514fe17f433d81230eba1c6c044864f0ca21f24595412382ee05c4012805101de24f418189b30046183c0b986250c462b64592803d03b2014c3bd83fa824301840b8802500a203bc2e385d90c6a10cc2258b2a8123059c0288303221a047c3c888eb0ef230743c0817702e20094077893d0046183c2e3817306da024404585a9007a00fc56c8db70c52189c3ae8a7f0e36198c36f80890c6a1d3a08fc17702e2009402880ef127a0c0c011860f02e6116c2308db714fe189c56c803d1c0102463bc87bf0f02048c045405182ea278c08f87190a061d64048812102ee25840b88b11004a059c0288c31044e118455d82d680a305c458880250b8e05cc2ec837f06da014419d833703162ee432882f70cf501460ba89e3023e1c64281809100a204840bb89610046059c09641438ad21c72096c7590c1e1ddc3648c35119e18943c8821f1731047e0488051024205dc4b08175004a008c30785d506f6059c5b1811f19361b7458b8c310ec217e40138cc2823f00945b1809100a204840bb896102ea278c0b88b110046183c0b381731b062adc0c58755023e30c411382d70f2216c427e88eb185a1c743458c34823f05c40b980250046360c55b8a6503150246028812102ee25840ba89e302e22c4401280230c1e059c0b9835f055e0af415a87130e322fcc358818b0b260244346868f0eba30b42b484fd01461c741fb88e9007a00fc4448b991b6e11843138c30812305d44f182bd0e320abc38985d51c1901460ba89e30baa19fc02882af057a1c4c706871880a3008c1ba85cf0cfe014461a872b02ee25840488b99007a087c090817513c605c458880250c1e17542e3837b02ce0db4096811f014602846168bf3097a09b413387db02fe092438c848d0e0a07643ac85030d7e1fe43a8910d0c6a195c3248143066e186c5f3412d82ee25840488b99043e04840ba89e3004a059c09685b70b62140c0298719077a2d8c1b2412d82ee25840488b99007a087c0ba89e3025a16cc6eb412d82ee25840ba89e301222e6401e81211739014602887190d0230b43418bf302ea278c15e812d02ee25840488b99007a087c33f8121004a008c30785d506f60dd42e7826d098605fc1c881d91842234c3fe40518cfe05dc4b080911732087c0288c310eae04840ba89e3004a17541bd81670dba2d8c3b085f916ce308415c88d306c904b633f817712c202445cc821f00a230c401e85d506f605cc612805f025a1c6436e87610bf244545b3412d82ee258422d8091173200f410f867f0baa0dec1ba85cf0d061a045f98c2d04da130c0bf83872209024633f817712c217541bd837501221d740968223044e2d9c61887610e321a0c89f8bf2825b02443ae856902ee25840b88b110046183c2e385d900a230c43138c2508b600fc096878110aa022c1fc806100c601941df8bb9184e194c224412d82ee258401180910eba01446188627184a00fc0ba89e306f60dd43e58dd317e609b40f08cd880a315a43ab812102ee25840ba89e302e22c4401280230c1e)) (q (ReplayFast.packedGroup 6 0x161c04387d1057a140c3ac85c702e2059c1b6812308b6115453c8a7b0c4635bc0ce86df0dc601420cec0f102e605dc48e81670fa2161c0a0812308b629e43118d6f0c4e292c111860f023e1c6c09d88e503f603620a0c1730ab615646b7862314f1048e1118089811216f43ce808c823f05dc0b9891d0c1e059c2d9845b14f2189c3118a4b1ade1e44475871a8123021c012801d0fa20af401185d502ee05c40b985cf12662864048818b023e04b422d846116122c4c313862315b21c04185803d19e2129420a84c3161902460b88091159205dc4998087003a009401185c706da048c22d846113222c24589874f0c461c0a091c7d102e205dc499822302e628642ae82bd0a061d6430785c702ce0db433e88b30b7a160c58587ff1626028432782f6812305c40bb8933004a008c0b985d906fe02446ec821f04322b6457086271612116c08f85f10ca219ea048c01d02e205cc50c855d02ee24cc04380250fa20af428187590046183c0b38091031616140798b07024604b408f845b08c211545848b131616189c311905315b235bc570830b0e360ce4646411f804a00740b88173031604b42c28a190aba021c3e885030eb2008c307816706ea173c44488e90726047c6b7412d86ea173c36f872b21e5048e0b881771266059c2fe812c81e7117c0794091803a05c40b98a190aba05dc4998087004a1f4415e85030eb2008c30781670122048c2f8812d91062c4a091c17102e628640bb893302ce17641bf8123162619ec4c880f28247059c090c46101e719f42de409182e2009400e87d1010e008c30785c706da16b42c1858116162c3c04880a116260c240b88173143205dc49982bd0a0618d4331867d116502862ec837f0c9e19ea048c1710b5a183c04886690be22c4a048c17102e628640bb89330fa20af445888d30bee2c1a043c01d004a008c30785d506f605dc0b8816702e605d404380f10aba03dc49989a9162a028409082cd0dba1d84583809116263764280875b0ffe22c44698889055e161407987128243028400e8025010e03c40b880f7162a1574011860f02e617641bf867f1b062adc465818b1ade1614879830f0e3a237c476812106aa376439d85fb0c6a19ea090c67f010e009400e80f701e205c458a88cb1ade0c3c2ae80230c1e1c744738c1d11be23b40b98d83156e062c8798585014205dc49985d506f604841a987390d3a1b6c2fd80910cd22c4a090c67f010e009400e80f701e205c458a88cb1ade0c3c2ae80230c1e1c7447588e902e6360c55b818b0eaa02840b3879102420cd438941218eaa05c40ba89a902ee24cc2ea837b02ce0dfc1b688d30f222c1c19c85ff15c21b6c0ce85e50419028600e8025010e03c40b880f7162a05d44d4855d0046183c0b98ac9024219fc6c18ab71196062c6b790f3061e1c7447281fb0f322c343478af1014234aa090c025003a021c07b817101e22c542ea837b03810246230845f162617e45834087803a00940488873010e0dec2ea85e10db902460b88173150a03f45134087803a17541bd88730db1007601285d506f605dc0b9801d1502249c0438223044e28e453f80910e321d842fd88c30db5024600e808702e605dc49382231472086452c835d02e2288c0ba899d06f60db4281809101b202bc05880b314de2abc0ce86bf0551024600e808715ea1d740b98177124e087c5248023004a2a041138a7f0c4e2a642b2835b0c1e1edc3b580910e35022609c814119560362043c17102e600745118175133a05dc4938a81004a022409680610272018c0328a591542099c091835905fe298c09087190a0603640118173003a02245408123004a0c04524862514fe021c30787bb183a19a2091c17102e6009400e8089025a01845118177124e018c52c80651542099c0c5875503b2050409c8a81065a05d44ce85d506f6059c169871902461ef482b88ed03f61ce406c869d09fa1b643458aa885a7140c15e87b884cf0dfc1b6865b041d07660b9801d02e2288c0128a8101f2420c0ec412d82e60074540802502e2288c07c9083025a076636f8ab703161ba4832412d8112021c0b9801d150205c4511832d02ee249c01185d506f6059c0468183025a076438c86d9024613ec6c18a63193a0bfc1b241d982e605dc00e8927010e05c45118175133a17542e3837b06da366405780b1016629bc55782a505521844273412d82e605dc00e8927010e02343c988ed03062a040b88a23065a05d44ce80250d3a04b438c8d99016202cc09e8a6f155e1ce435e818a825b02240b9801d150205c4511832d02ce048c096836505fe298c3568120825b05cc01281710eaa1ab40c5412382ea05cc00e899d055e0ad45378a630d620482044c08702e60074540802502e2288c1968177124e02242d480910246062c096808d0f2607644768d4c83b302440b9801d15021d74182875702e2288c1968175133a008c30785d506f6059c3ca81830ed60d9438b82bd0cfe1b6438c412d82e205cc00e8a2302ee249c2e385d900c20194550844b003a05cc0b88a2302ee249c0328aa100c629640128123031602440438a810046183c31a865303de339c53f412382e605c400e8a2302ee249c2e3836d025a2a84091806314b2196c55c86c70e9d048e00e81730eba02240b885a915020c143ab808714460cb40ba899d02ee) (ReplayFast.packedGroup 6 0x3e405f465784a20d5225ec2dd0c0a0b6a166c2cd0979116e267845a8ca716fc2e584428ca3439c1c7464f8c063fea31bc19b1dd918a626783a087f7133c1fd4627899e1d9c87746238932126c78d434b8696058230fc77121dd186e5fa882c8c33126c75743f9a0aa0fe220bc41705f9185e1f38da08c2b182c59646138a0a130a308c1a5030d17fe17c824886b305a41ac45fd8e121bca2fbd09308f917c641e839e8b8b1d7c37f4401867a0bea1b2c40106c916f62b3812e8b6f0c5488d45b38df20c5c39545b19da216b63058ed88b0b16fc2e084c28acf172c2e884c282bf166c0af45659d7e1094761455d85860392296c489091a15ac261451f888a165c2ce848c83c7078c0ee82fa8a07181c89c88c889f70a5412244e780664192260c2d1048d12fe2668898878b17743e981f321420e3c1e28002897b1f7c0c344a58ad615cc1f143d187d60f4222dc44910ca222a224c033000510ce1298c36885310dc20083e08817136c24443fb8a3642fa1fcd0a507ef0e841e3c421130a0f921e0c547175e0ef660b83e4875f13042e484be87270ebc1c9838f106620bc44a884f0c2a06221c9c6170c2606241c98688875f05e484287d31b42213c44a86890c3e06221cdc3c3078e45aa1c9c84f0fb90e46292860d21410d9620582fc86bb146c1f383e286b7126423e885d10b64154833838f1bde0e821acc7551b850d560be8d6c86a705f4354409189fa0242197c75b11050c260b7861a860b05f443042f78062235a16dc17920fd0b5e0b48dcc85a700cc84f42cd82f21dd215ec30f07ed0486113812080a3086c028412b880a04aa094c7570251099e230866281830b0c06042198ad20e4a011c343004507661a3916480bb0c7c02e41c58a1e458a0e0c5091c11067623a8df683170b3c6fa41418686434202bc57700ad04b62ba872c824710c40fc87f48243118404581c50cc5047e24e90a081ef13541cf40f38ede1f9a050c299048902262b7872a810f08d42f88d4280a318f43304025832a0364142880f0f69008e37d85990e9d00760b88173004a02840c5801d00a203f407b80870046160c50e85810c322882043c6df156d008e012801d00a203dc07e817102e6008c050818b0652285c195895f1425008e0b88173004a021c00e805101ee05d407e8989057a140c0bb89170eb2008c307816701e6047c56c83010112156c2ac8a291436188c58b8a24811323ac307817102ce05cc2de871b011228a208fc17302ee05c448b8167023e16f422d84611436189c512411f82e205cc09040f3810e009400e805101ee05c40ba817301fa262415e8177122e1d640118167023e2b6407981218ab615645148629143503ce012817302e2007402880fd02ce021c3ac80f702ee245c0ba8989057a047c56c85030046183c0798a290c4a220c512411f8602087c3c840f3810e009400e805101ee05c40ba817301fa262415e850302ee245c3ac80230c1e059c182871b0f2223a4113821f1112289456c845b0c4e286a050c087004a007402880f702e205d40b980fd13120af42818177122e1d64011860f02ce1bac2c2832f014228a42ad83050e3623a447588890f22116c230821f143628943138ad881430144197801d010e009407b817102ea05cc07e8989057a05dc48b87590046183c0b380a10ab2286c3118629144a2b641808b168143008c012801d00a203dc07e8089065e1614375808702e205d40b989890a0603fc3ac908302ce208c47688630e761ce434e869f1442028423b852d0c164192050c5d50b8e138a044c17302ee05c448b845b08c2286c3118a2480a3021c3ac801d004a008c307817702e2059c0b987d10a060af4028867f1b060224078855d12662adc0c58585023e117c07980a111120d6c10f88e90e3a2b643128d6e823f00740b88173004a008c0288d83011203c455b818b0b0a05dc499855d0cfe021c3e885030eb2183c8418167023e116c429888907820f0c466839b21f9047e00e8025011203c40b88173004601446c18ab7031616142ae867f010e1f4415e85030eb2183c58480a10c461ddc6b740a182e205dc49981671626376409040918146036c25591070f6d02260b88173004a008c0288d83156e062c00e8a190b0e05dc48e867f010e1f4415e85030eb2183c0b3809101422a0c044835b043e28fc313862514f22c646b7408982e6059c3e88177123a05c450c858701422a0c19d808908b6047c50a8a788143089c23080888123009401180511b06007428f8dca80a3008c012801d012203c40b98177123a01445418461044e03ec04387d1057a140c307908302e20284030813900c6019406c8a4f14f61eec1338c1d0316199431b9064814305dc0b9891d08c2089c046818311621ffa028c17702e60074012809101e224742c380870fa20af428187590046171c0b8816706da05040288a2f014216f4444879d11d2067451f821f025a29e431181231ade292c36f86e30f7e062c19b874f0ca2293a0cec14102e6183c1bd83750c4a35bc3f1913f14c104b60bb8173123a087c020808e8247050430781730c4e188c525871b1add028600e8025012203c40b98051145e05dc48e80870fa20af43ac802302e2116c22a845f14f229ec53b86270bfa28fc050821f03160cec096811e80a3008c012801d01e205040bb8173123a))) (q (q (ReplayFast.packedGroup 6 0xa1c5968244967309245cb8246966b2cd47de8fc1093a3c0259acb3518563c0a59ac4a709363f1a596c28916570b240644b25821e16961a3824885ff01e42d2807c85670bfc15948f988ea19ea409c81311f12c7e2bb911a85670acc3de4a4d852a068a401c80311f1212611b809a90831a64349851305961b6a1dec3bd07c51fce1c781d31a411de62b585050b2a0bf2376c02d07da0f5a238c4710c55187e36a8517019e032c1a382a28b0f376c89083e489230afc1628694865b094477e42b585ba3ed20d6cfe303f23e920bec1d30311052e5248f2e81ab05ec0148a4c81730efc05c80d5099e05ec3ba88730c3e202442483050bba126c15986ed02f90356267817f04ee03e433087b3219a203405e80bf0332411411e8241056a0cb410b806901aa189c2c8814b035a1f943ea40d58936001c71040b9817209dc26780f902f61de433087b3219a203400180bd017e411411e8241056a04dc0f88069049a3abc0408421087e189c06a84910b0d1f7602c90c48ef3094424d87dd0479161e05e80bf01b60cb43da8c55102a052c17185870c12210206ad0070bc2406478c849b01a902e626782770cc21ecc866880d017a02fc05c9045033208f412082b9066e085c17f8d5f0ef21fcc0d6468582f61a12048c56301210cbe0b7832e86131d6c18442d78eaa0b5a15ec7570579208e303882280a3114c0284b198c0e2eca45cc8b9229124ee727867d8bc2395a0bec17d21861ebc001886504ee03e4182893b08fa02fc24a84910b0e14c433e80da8d03146c08b40fb805e3b5207cc68101f203ec58bc5e920152c561288f1481f303ec07c8faa8f270c4c17940ff8e3e1bf207ec6031dad03ee2f185e101f21a047d940f9899e09dc07e80f901fe03ec3c940fd84ee133c0be90c3060a03f4404487382fa21ca3edc86510661f6a589c71f0c61205e0fd881696233fd42f08fec81eb2924210849b01e92c3e2668f9c918f182c4634b0d9e32180c78b4b0b8bc63c52532c70714c92c261b582f2960f178478e4aff84de068a57ac865106612643ed4a65839a18c21e4c4cf07920f341e79076879305f482d83c906091846125861081fb1ebc07e80be8d03133c13d8a6501f203fc07d868118bd03e626780f909012bce2f18fec95e3092c8454aeb902a0b8a570c16b02da02a22fbc4cd0bee421a56cc5df1ef502e60b4816d01712aee2928aba95a7178c8054ac98bbe3fb255ec7550eae1bc23eec7dd10152aee83d889e9573133423e4ab78a360c1a557c6cb0d2517f630285fc954309ec8ae4a9b9e2a178c77e4a99899e149421290be918f133421288c688f7109423d4a878e3e18aa377c7330ddd2a161f386309507149c6bc4a81a1223af253fc02d1cfd29ee2cf874a94f31c7c6c186ff209e0dac3af4a778c163d424c8c60b1fa5134638f8990849f182c7fe40d584ee05f4268847d10ba21943d6904b117620340018b71017a2b940cc86ab186e317c0b4832d01aa01a410b87552256093c54d4a6f869e1d424c8c6990d2a12944c848cb891e232a532c4d104f605f486183050f5e2fb405f80fd18bd1a8e30486a294c71c9434d4a6184f6134445b493d8c1224f246bc71f11ae360a524c49b07c20f941f3851b1491296638f8698949f09e48484a4da0b24242525c49b1e2129268588c14947f3ed43048fae9473182472c46eb8dd608f2517d0030c123ff2513c033005e3b7a511cfeb0c1a400a50ccff70c123fc250bca170c1a182c8204a17a06a1824819480982fa202250ac2dd2029278e29c83e2936718247ab49a9935218343048f5c93533d7c3058f669323143c25d49858c0640e24b0c02f0272257c8614109805e04e408490c291a31b0c468495f8f5e02fa49ed08512671e6c2f74927805a39f248ec0311d9123d6302901a856343940a682b111f123be365869691af1bf4469c3430ea115e62bc841e919f1a6434988cd85963812341c17b0d05232e125869891931c1c89a48a385a20902441c17b217121ce13b88ee901309dc404486384aa0d5220bc411082d194612b84a707da1942430c60b0fa5215e4118fee8ef7181c3bd485385fa199c2598484905b1534183461b8c360e3a411c60b201d20160bc90648ffb182c2ee47fb8a9a0f8a226c60908991fd63f581988fcf181c78841098f8a04223f1c4d111311f760f990a50fb70e3c1ae847e8fa309ec2f747cb893a11fa3e4c033084e457c66947b9899e225a1e5c4cf0bba20ec852862909020f2c83247959046216421a47938d0209023bdc6031fe11dde24c88988ee305ac0b680a68ecf02dc084476190a232e2328c65121151d7624c84a71e251d661288f108e9f095411f46a982721aa239bc1d31a2516962d281608e6b00ac7ba471b8e7e1c1238cc257204d1c5e015817904ae1cda389c3f521751c4601580028e1f074c3f8461f82fa187a375c79f10091ba689e88ea8dbb094473946c9835623ec45946c784a6094478d46bd80561dd2358cfad03a63a1a357c4d504f64122354c4d5017d1a7e3f590448d1b180c8324393894e095c1c9468b8a9a0f92344c251030d1a0e8af87d287f313341fc44f589ea3f821fdc42107f50fe661b880707f2202a340cabd100d19f643c87b68cc7401430190068cc320f443283f68cb7034c05546598c063f4a27ac6031fc503e642e84f50f5a) (ReplayFast.packedGroup 6 0x35d2591c17102ea374a528d08b0f3e1d9228fc17502e21afc28f84c5019a0a646d284cd1b8925be3ba87ea929b146c6e64949924a2534021896e8f9b05dc0b8817312921f345918b91007a2942591c06300ce2c8a02fc6bf0b8e05c40b985cf00be1544894854e8dc34274650451f8002146c6e68da480bf367469686bf1b0a000428d81710bb20dfc1b681751a6a147c1058cff00be1b846e9c4c50195017e0bb817307ce252402f8cd89a6b0db41bd83750d7e36141bf90ed02e205d406580c9098a09bc69a469f8eea1a7a69ac17702e201e469a807a9b9f415444846bf8d7e363a6e6cd870901370e85687c3195535f626283a30be135b66b68d7c986330c403d4d63834201e235fc17102ea03241378dc30d7e000465d8007224a238c1288d628d7f178c35f48e38eea238a6e3cd2d00bd370e11d837506da00741798db782e205cc0884daf8bc20eea6ccc4c50be1228e86388068dc3109c443906b07a51afe35f823b06f605c41b681750dc2032427082a2860b0c143ba851b1016228c00e4d898c161fde21287f699d333a43b446bfa2b205c40ba80c90d7e032a6c3c00310c935e60d280268be3000c2f84d6782e205d46b34d519bd2347c3b98dd4929305dc0b88d511af2361c021893100de25226c3c17702e205cc48d806f122d35e60b881730082019401f8a109aa3252c01f8d50929705dc0b9894b008624825e5c4cf09aa37ca4bac4d51b89083e2e385d9088a05dc0b8837f06da083c6af8b2912ea018c5e54d6f89aa326a684d0551ade178c6844d6f910e178c6ef4d6d884e33ea6b3c2990191357e21384311bc9355e0598c9a9a6b07c469a4d5182e205cc5298063143935361ce8003107935064258caa9a5b35146964d2f8b8e0dd42e7836d1a5d34f628d8cd29a7305c40b9837506da2b7483a4d2f85f2155400e4d2d86fe0dd488e81e4985b171c2e7855518590a7e14f84e28ee7129c61745718fe2129c3b9417982f215c25dec1791779175e0bc85d6897f05e425f461582f218523bbc1790eed0f160bc83c48e2305e4388493d82f224f235ec1790d7934ae0bc9062872305e41c844e782f2139a3f1c1790fc521860bc886092c305e44b0468d82f21a32389c1790e251ff60bc87fc8f9305e43e443cb82f20f2a690c17920c134360bc8d0c9a2705e48af444982f2112222dc17908b5140e0bc8502823f05e408f409d82f202721cdc1790735226e0bc889a99db05e483242f782f20bda673c1791a5933760bc90a0967705e459d4cd382f241b2664c1791aa122660bc8898889b05e42264cc382f241c21bbc17906ed33060bc8d6697c305e45f0476982f21da23b2c1790ec932ae0bc906e994b05e486147d382f21f4a650c1792109223e0bc888e993b05e482845dd82f21772448c1791121000e0bc8002993705e482d4c9388620e82648c37b06fe177c0e39150821305e40844c8f8b8e176461ac5df089530ce657805b06fe0dd400381e4986301e421f820c985b00742ea85c702e20dd42ec836d18591dd60bc8774985f05e485c4c2d825e0be2615c5c702ee05c42ec807900f6081c2214c278a360b4400e4c2584b20912610c007180b178c7274bfb9c6a00247c84bf5862e091a5f9cb1f1f112f9e13086968b4b0d042d24bc7978e091a3fac50b01c905ee0038f8882f305ec0bc87f51f122eee0038e388feb178c5d987f4977316642464bb3800e393a394c7290e5e14d42ba848a974f13ac296419f833e09125ccc6db1c0a2e5e28784888c8f10c43234b678e52437c259872c8ebf1d443af859f09192c7e2f18f9690f317a47ce484985920912285c50b0a2212223fac1791f2d1f060038f968f573ea43c6c5e31ff11dc62328381076516be282857505f914c6067816086c3090c6524357904a21e429842838b760d841ab85af0c720a0a375c46f08351b8e11881e483b30cf415440c788ea212200dc01b1b4607640638d168ae32ef43fa41d98036368c00480051a2e364c66b8ae10f4a1ea4417838f07da1f6c6cd40c789361f0205dc3d70f1a011a00dc0bb0036363468b8251000e356a05dc26f0036363468b816d02d61bac053401b8ae2092c68b816d02d605a413787710f421eb40ec86e30912122c262801b0a6e02ec3d58d2f018e2622371cd170ae2092c3b881d9000a335c3d1878902d605bc37185491b3600b402383ed0f8300246c947ab86363162371c1d91a2e15c412587710f421eb4121816d02d209bc24684c5017634bc00280c7022616de18d90bc83b3345c2b8824b0ee21e8c3e1816d02d605a46a38b470206146c246848b03b2006c4c4831b163d15c60b58169048e0b443718d47168e04043e0879f0f5616dc2b88b66968f00ac4cec00519ad1eae68b86e3133a07643d5499d9a2e05b40b581691312006c3d5c489091e2b82371c247113a37243d586e3021a2672371c16d02d6059c0b78169091a122c6ff801b0a0a23f44c486e3211216842ba809905f91eae68b824705ca2d1c697816d02d209bc085848d0916131424780bb0f562dc63cf8ae0968f00145a3899d094234dc5b3c577091512ce259848a968f053c0638b47091926760b6816b02de05a44c48013122d1b8e0b6816b133a268437189a288030afc2004b638e3e360c37f85990ad615425a3c10d21ed2d16147829502c12d061308190965b)) (q (ReplayFast.packedGroup 6 0x37145c8817702e2066c0f6c42100f5051e0938b911796051c67b8d0708b634120a3d1450ed2415409385d500be171c275837b02ee05c41b6820f0bce326c44382a9028e07b46f5477b824e175402f85c709d6173c88b4767a19e1bf2251c77b10ad06f6007826c825f373c31441278bca0db42f4837f024e083466f412781aa00340938cff19b23524251810081ab03540b881730222000428d8b911a6a03540978c911b49035606a85d90b9e06f488e841e837b35248a6817702ea36ac00188330ece230c2f0890b0746009c0de817702ea2e448a68003107a20cc48583a3004e06943b4904b1b8a066c210915318fe33ec68a81009217365468880d4918745346a48dab0bc22e443b4904b000620f40bb81710bc632a46638ae504fe13540cd81f112c2108403f8ca28ecf365409780d5081a36ac001883307ce017c2ea85c7199e0e3c2478c4f0bc213ac244441980563362097c767083200040978ca7006632d220ccd95083203541f38a10883305c40b988c3121644a420c8dc092173674461812f0002146c06a83e7121624c61eb860d1b95242e461812f0002350220cc5cf118605c40b9810f0baa0dd41b68d3905ea12ec20c48c38b9e176406a841b185a242c2478dc1083317642e780d5083230cc2ea837b0e3e1a4c31688c30bda1b6a485cd95228a0354481c3e7185d1d9e2ec85cf01aa001420d412f81aa17542e381710bb2173c097841a8e27180c2ee44c98c0a17721f8c3d5027600fc182c043120504ee0bb817302ea0f544c5804111f904065c88ca50f8a040206acd9502760c1488f8b9101aa04e409e802907e20f7428d8d670947046c68c43f186fe0dd401a81e500c2323c0038cba81ab035409d87fb1a910c1606a813b0ff6352488f802b01aa04ec0bb817106fe0db40ba8baf07c210841828d0721e2000c41e839d074632dc6f680271b0201e2182cb91099e04ec1f1851b223e00ac6e64167899e326a09dc767027644dc06a86df172217540b385cf060a0fb41fa83f107e6325c6a78d1f1bc634b409e8b130006130c6f48865198a129c6ee847d182a16342648356860b04ec06a8b911a5a0f5409e80b3016235240b8817315ba44a46d283051b1d04f609e893087ab05cc0ba899502ee05d44e2803d121507560158b911a3e341408d8101827204046138d66827b05dc0b88173027a286c01e8936827b05dc0b881730086010448b413b8ece03546968975162634b45c8802b0eca1e1c388885102e2059c0b98175192a367468c8db307da046c38986071482286c0238995093e128c1ea821f03aa04f409d84551b5125d66968767005625d41f68dc114231dcc68c49758baa173c261802b02ee05cc68f8de91aa2046c2538a451245035606a876782ee05cc6e38cd88aa7149466140d5806a03542a98d9d1b2a0fb48a087670a3603546ce8d9507da372c30680352282330a3b3c48b0bff123c61745539b3a45046e58da50a4a154a06acb9102e205cc06a8c911b4a044428d80011a69041e3048cec81ab1d9c50891530842347400080d517220dd41b682f90492326c14b897481ab03546a4802b19561f0c68e851b020e345435e87eb142217fc5db8cde8bff1d9c1ba836d04de17fa508cd4901aa2e441ba836d05f233fc00e851b021124c60bb817102e62b6c508803f126125b60bb817312da2e6c01e8a969a6305cc0ba898b007e271268ec37506da00746db82f88aa736546e58d3119b1035688e82d10ece05c40b9810f01aa35d46a482d10aa6092414b801d048e092c000837b06ea0dfc1b68d1d1a7633626b3c13922d232aa69dc05f0baa171c2758489091e294206ad11d05a200740b88173021e171c2e78555049209bc168801d000232ac3e1819302ee05c41bf836d1a76083403c8cd919fe03546dd4d3b85a20074000851b17220dec1ba837f06da0f8421f8d491a3a336467f811b0272040a2a9c01d0b8e05c40b985cf021e154a69ac4cf1b991d9e1ba836d05ea05c40b9810f0ecd34c66ce83ed0c1a330a3b3c37506da0bd46c7801d0002146c5c8817702e2372c6a482dd021233fc03d8775084232ac40587c304821d9c64d4ba388fe0e742478ba2995f06945a04c9f912a1f4a522c041148932462a48db6986313142444b9180be34c2591d04b1121223601687748f9b00b4303888c8d7f181c50b420ba10234ea102c42b02f3182c541405fa23e081402f801d02ee05c41ba837f06da05e46db82f31b0a32bc03c8c91041905e6657800919fe05e435f837f06da361410585cf0bb200d420d8d2d0b8e11143e6420580be00740b8817306ea0db45918d8504092c8e003800f0bb217540b8817302f2017c0888375003a0db41798d2d0b8e0dec0bb85cf06fe05d40658d6709c6122c261800b1682106c0e485df193e083422180790f9a33fa28fcb5516f201bc56b417980be007435f817102ea032412180cb1ace0db42ea85c702e60dd408882f907c605e4271848b072a17541bd85d90b9e130c2ef86db223e00d420f871f0d2905e602f83e502f2171c2ec844a840b0444179417980be00740bb817102e60dd41bf836d00f201ec21f820d1b0a0444102405f82ee05c41bf836d0d7e361402f8c3119fe32bc5c88b230d7e147c02f85470a920db41ba82f9049209bc000800519b205dc0ba817920f217c25c8c6bf1b0a) (q (ReplayFast.packedGroup 6 0x11e6568047133902ee26d80df019d011e60b8d9302d605bc0b48c33098a02ec6a38ca50eca326c3e287870842040c023851b07ce0fb461340bb96e20f0c6d18c171b2633146e4848b0786368c0b5816f0a36152405d8d9a98670f0c6d18b71091102ee1f6860d01752dc62478b711a2d30b645f8d9a9857141c2444c2787ba366a5b8cb710ec930968938753062a12821e1c3c31b26305e0048cac9797349c0cc482f87de33221e1cd1709362f2c3d2882f071e0f9c5e5879f10b61ea424d87d308fe0f0c28d83e31b352f2e24d8ae0973716542aa4b91881a18c25aec46f0c5d2c6e15481af02e907261b5828f039112e601484b895d30a1c6124add80621dd256dc0310c16425a563c02b1b85035e15780b501ad0dfe188837e952f165c23181768d971b2c47785750d2929462ef900e948b361c23e4a438a4e11fc0198d86948300ac5284a1ba026179480748498d123c5a2aec201034514463fa85110aba212245cc49d08fe216c8529081117117f63028ca10ba617f21b7c19b06de317a508c11702220c5486249c58a920ed2234c46902ed26ee215860b07da44b24d2c2431799265620290f0931720ec0f9839d1bde0e2a4bac547091525b60158ca4929b066c26a88390f361f424a5c3ef0139230e1a788c290af162c42b421180a600f41084803846a17ec442474d855a0654142401f82da158c051801e8dcb141c3a646c98d921dfa158c59300de190415841ffa1ca200c0ff405180a201bc19b86e492930ccc2c8814c8a030abc28080d8896312c424549378c56411c3174931806613b60158e9684c7179434c869304c61b6a1c0c381072d0d8e283817686bf33441af836301b713b406d490b805a30ba3cbc7970f0207ec415835f01b1050e187814291b3163c2288888904305ac2b48d03043117e62fc8820918b05a422a8065033b1644073413d8ba21724027813d083e067431648c38b4e0582449c46f0279215e352873890a7214c42b89bd016e26ea42bc0b101662d72429cad1134a02d456348098eb62312403c3350e711dee2318b1a8e3b156c38e477983f23b723aec311067e05d23a6c46507751c66289846502ed1b9662b814c8d730b7472c46679e8613347a04623858a0a8a2edc2571ce117667e48fe905ba3dd22eac75d1fba127478745cf8c463f922e3c5c704a21c622e3cf2304a63cca179c31305e616be1b581e48b0f3da473f81d31ef915f6315823303c9038e16480e28973046c6b3403f81960344288803e888b053c06544198b3616842464417a08a435c05f4401900e217446c41bb836e06ec0ba43f19cca38dc1298e5a87ab141427143c1862205d2000c0010b5d0ef60008586876b00041de438580021de21bfc00108010dee000841686eb0004429436d80020f021b2c00106c9078e00081e2860b000425c41df8002077a17ec001182d0066000801885f7000433342c3800215f2110c0010bb5083e0008220840f00041da41ed800244820eac001070905de00082fc82eb000417d41738062000a0b8c299049104f602a91608277055465f4127871e03de833888e81ab149c661405f829e2114020c0cb007f0b0c074401d8c16334a000c0d5001a00043ba880b003a05c40b9804105a200fc89480011722363c62f88091b8a17a46ba4041803a05c40b9810e807f00fc0208001000621441f380f70a3624c46ce4041803a32446d28b91099e00044a680f6807f049c67f8cd9024e007402f85d50b8e0dd41bf803f192213940208d4503c901060008b91027a04ec0328d57008100fe02f85d50b8e17646968445027a00fc6af806502761794275413b972204f409d80b302ee05cc4a4413b82ee05d41ea83050275049e093817702e20754210807f03e23364696817702ea04f41f88b9100021dd43f58c2b016241146ba41d59a5a05dc0ba8cd9027a07541f8404187aa010469841d5972200046ab403f82e625b44a58041007e290a093cb91003a454c2108c91024e133c6d241278002326a07bcdb70039000600e817102e60004088401d81ee007469741019b7e29b200ec1271b8a2e446a480d5001a03dc1ba836d09aa452c3ba8c9b08420be400e851b1bf604040ea80f71b95075607b85cf06ea1cb43ba81d50992348a0eac5c706da049c07b874d0baa017c27581730236370c55a86e51565040667884c919d503de6a481270baa017c2e384eb01ee040484d8b9101aa05dc006837b02e22f2c0f68c9a82030354006837b024e040409385d500be171c2758b9103aa04e406a8177001a0dec0b884d51936224c35c8ae883ab2e4406a80f7001a0dec09385d500be171c2758d0f09aa000c84d86611a0d03de06a800d01ed051e3038cec81ef049c5c8817702e20dec07b8d551a9e135464d87750ed2108421384250fd6415467b8d530832081c03f410199de343c694811b020103de06a814706f61da4093820f096a123c07b877b185607523bdccef0ef6381a0eacb9109aa342207bc0d5028e083c25a8cd91b82049c1bd8b910ed2415465587c30eea1fac107848f02ee05d43bd84d501ee066c20c83a31ada075463f88871af2328a3bdc0d51a521c5c0078d6a88332e440bb817106fe0db40cd842100fe07c41068ae50bbe35fa0a3c14706f710646a4420f824e175402f85c709d61dec2429145028f049c3b49055028e) (ReplayFast.packedGroup 6 0x2e844c08053156507be38f86930a12144c28b84ef0b822c4c0a080ff0ada146c37f82d101ca11dc3168a590c1e19fc36f81ef04860bc41768531211a165c2a8825f019a10342028213046a08b411b82151dde292479b8ac71ced085619c81010bf208465848b571e2907be38f86930d9a1424289851709de2c4c0a080ff0ada146c52c86ff06220b44072862d08da0b2c125860f0cfe1b7c63f87dd04c6106c10a854d07b602bc53c90430c6a19b4326837f02ea0ce4193810103de09940c682110b25098e0078264842b1b342848b130ada0b4438f862d08da106c2a68a790bce187c7a2823f17da3cd4652802b1ce908465848b5683df11dc62f8aa11e410506589871f0c5a11b43498a5903de15b42cc81770da21b340a041ef96261c7c316846d0596360c188834302ea19cc33681ef0d5a235a0f7c5c10e89039638f862d0d2617b407287030dfe1ab40a040e594b20c4438f86930c5a17b407284c5162611b4165860f0dbe08442b686fb211a07bc244824305e20bb40ba8235045a08dc17d8ca7019a165c1318f4b098a214c32580b7016a1b6c4d385e90429098e2628ca709121c7c349860f0dbe098c4c7864b02ee15fc789899b1372275c48389d513ba1d5422a84f11041266e0518c8e8c9713bc28983388b2f15b42cb90fe85f7145c0c580d10b3605da131c489194e03347a541ef9626296438f86930c5a084428d831105a217b407284c5059609940f785170d9a003c131866d0c9605d41bf82c30682033417d4339867202dc05a89ad1356262418589b68673263c19c858d016626e44e989d513ba1d541acc45110410ce657c8af716060c2e2c484510eae208217dc5c1098a002c003813d0696122417d84d51dda39e45638f3885f73b8c7b181091f0d098e2b6846d0016106c2a68a7883df2c4c2b68a5906221c7c349862d0bda11b40bb82630a8a29e2072cb130e3e18b4236869314b20b2c30782110ada07bc54b82fb02ee16642cd85950dfe42342f686db0d3a17a444288030d6a084c11682370dbe034407285f91e260c2c0518ab514ae2a7c5368a21067236fc158430b939e27644de8215832a3ea20f7cb130e3e18b4236869314b21b440f78373062219ec32486fe83df296438f86930c5a084438f86930d9a142428985170da213bc589856d0c5a11b452c82cb0c1e19fc36f81410dfe423418581751a860dfc3ae867b068218d40f78c7318ea2e7c5eb8c4113f62a9c62d8c0d16660c3c10a856906b107be58481ef16ae2acc55a8a8f1336291c52b8a9f14da2884186821506b31144157835896af05ac05189e9140e28144f987550e2a2364474430b842608d411682370bf22c245ab8ba1140a2e1c4c08ab3057200f418580a317392d5e3ab871511ca239c475886b0f0212a45ab899b148e28dc52b816d061a0ae43c8833915692d5e05189e9138e244401e845f011d17e66398b5718ea2e7c5be8bd713f62a9c3ab830d05720ce4646821884230b2c07f8d8306860c440ba86730cda1ab436d85c111ad00861658c49174228142fc8daf2236008455982111301215615688549613158c2b08ab283df07bc254459397ae2fdc6398b3318ea2df44fd8b9f042e0c342c982b910a907be433886f11da23a438a8b3d03de320253ccb090cf5050638f862d0282192453c4cb588621824656cdcf074109f614c84e100450716212827d15f9008e122848d0912008c2f081c49953165427585c90aa9097e12d825f02e931362a58cc5113a0bc46264ca78b3614c2532c54707b922f611d86dd04aa094c736421f843e299445e87f081ab00cc06a4ca38332349c0c34c97805a32561f68cc098ff002c13249df8e3e18b21a5c07b069601f24dcc9df016e26e239ecc7f1de10a163528335055e02d439e881305091cf6352873c9923117c4124c8f816602d457d4c85940227ec35289d694d729ac55386a5155931fe2668eec98bf3cac7928ef101f23bda5fbc16902da26ba5abc16f02d6248a5a7c2e90dfd1d163a087450db60de433d497f84a2095c7ac4959866e0ac249cc217190921563aa8bf6905716242c58b7a859f145c16786da8abf2d3c19a833116ad05162af84f9105621540a2490f908a14c22eac97f1272243c4ac833901620ac2215c60b0856334a2e7c5d50b9e3ffa06bc0a301ad1cf619a873c8dbb3a1436e8ea683ff06540ff4c578df2437a627c33b0e711f7618d87dc968711d411b8b4289cb170c2e884e4986700b46614c2d9c26309e0168cec982f0ff40bb46c18a1e071466a82448047092436085e500452dc62cb859b01011c963928692968f1ccc72b4ae18a760ed251cc4b5091526760958305087237ea434cbf119aa2f9a3e1ca391ca5087e24e82571ba1084610f82108f470a5c89747a1801a3922288c36d1c9503b6056811901da0452082c713086221a2023c43907c1006e656801b0842011c1e18da3168e351c616802d1339006e00d83c31b4605b40b581691a2e2b846c682450492092c16880a70f421e8c82a87c307421314244848d0a3615ac84681051a8e0434068851113112b8602383c31b4605b40b58ae119fa00140038cd71ab600ac01682511a8e366c053854906da1e943628dc91b7218246504ae1808e0f0c6d18029006200bc66b8d9b1a8e0db42a48dc9060e36c430285dd10761e9c1d08c6715c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc821869314b20b2c01286db0ba2172446682cf0c56008418c810906d60774114823106c200f4080854d05e2098c20d410180fe040479841098e3e1bfc52c802106321a4c1658593031e0792080c7491cd6046c76240258e3e18ac52c802106321a4c165869d0bd21b34117810102ea1d0c37f80ff05a20bbc1bf875d0682146c2b68a970266179489d80250aa208841bd8177105211bc359818b004e159417d8eeb021238ca012ca590e3e1a4c16580210bd218ac366822f020244ec18c81750e861bfc177813301fe15b454b83410eba0dfc193869d0c1e19fc36f857f0b2a00940e3821b05ae035c0ff84f1042a05ac2b183b3029a2d345f78c8900de1d6c229819c829b1d5439c88f70fae22242118453029a2d221d9cc0918da2f4c39c88130e99035e278861f11be23b462a880f0e720ecc06b8169016e053428b874d08462f5206bc75714562d2c06b8b3087671d5c6058a7501ae306a16bc319059605d4193867f031602bc16b861f11be23b462a873918c62cfc5f2806f02990b5e5f18b3d190225646304227844e0eca045c61f057a239c54f8a57124a2884547878100de085c22f808a84370c641658175064e07fc10d82ad05ae1ce45568bdd18f631e4187874d102205ac40442d791e223cc3b588110e9a295410c8bda8437304c57d8bad12b2300a0ffc0af0315071e0ff8b7d16b62b3c05b81c683ff039439c88f111ee1dac3eb861f170e2d8456b851f16f202dc4a440e597122e3c5bd8b8d147a13c43ab80d788a62082012ca590e3e1a4c0108319059618ac366822f020205d43a180ff0dfe0bbc2ca857f0bd244ec099856d152e0d043ae837f064e1a74307867f0dbe039401281c701ae1ce45c489c3171e2dec5c684f702da104a06bc8f111e61dac0fd861f170e08544e080d716c1071e5c18acf16a625645b940258d3a1b7c0e382b903fe086c06c87b511da1ce4582802515dd086e27b84fd166507fe15c81ff0436313c47981fb01b213dc27e8c5a84370ae46318bd5181613dc01241ff857207fc10d806f029a1f540fd881101b21d3427b84fd1819086e52f8bef17ba2fac3ab84fd08a6007a0ffcc4f12b223cc0fd80d909ee13f45eb41c7838e26244c6899712b2268a0e3c2d7038e27345008959135d071e0b58563038e086c0ff84f1140e25644e742d782d627dc4fc89cb13aa27d4187863b042e215210dc453141a25644e841ff8a2e0b5c50741c7843626c2072ca590e3e1a4c0108319059618ac366822f020205d43a180ff0dfe0bbc2ca857f0b861d74099856d152e0d041bf83270bd21a74307867f0dbe00f40b580e500aa026c6b8841b00c2214c1c38091038e07fc20a821b936e26d44d684530d9107fe5038a0313b2273c4f9821b0c7a07fa20ac0b709e227544ee89db0827114c28b41c793ae27ec05b89ae81230ae40488c8f01632ccc0588c0c81cb008452c83190e3e1a4c165818f03ca071c20a80e510cd0bee03f80cd0b261594757422f87fe10240bb85410e8203fa080c02104521794118822f03ba0dac38f86930d9a1a743158a590cfe17541c38413081e05dc3a086ff01fe151454b81410b3604cc3c9807f0486034417d85651dd6214c01e8eb1016a040415c80908acb01fc2b28eb7016a040440180a30e8a1f3a2b2c07f007a201c3a48565023639a2433c0271c9d209601e8807900e27cc5df89ac900f266c0518c5a900702d408080a300c72874490806314a51f3e509806512351d2605a80a302011d1605a810100de019c05189168d5b38642188e408bab1c7c34985d50d5a1bfa364c4f10a2d175601081db0e3e1a4c3158a5906320b2c35985d48c9b13e441045d58baa0bc4132461f8ac21c5228bc7570ac2145a2eac02103ba1c7c34984890baa1ab407f45f98b92174420d44718e061bfc2cc85510b92172c2b686db0c561cfc235c2330cf50396072846b08e117562b685510b86106a2c9c31903c2078c17682648a2f20943b58714895705bc2798c9081af13c406b44978b7e15b446b4493816e01421e0c2ad032a0cc4140434d869a00621d9c2ad032a1b2219cc7570ac21c542c484511a0507be38f86ff01fe15b42cd810d0aa105062b6859502ed039628983b280a703fc6c187490781008638f862d0d2617b4589814101fe15b452c871f0dfe0c44072862d08da1a4c165860f0cfe1b7c0f786db152e05dc34e888510061ad4359857f0a8a166c109822d046e01fc84682fb01a200840298eb7016a04040b68493092e028c10a87570e2a237c47288e911da07ec4448339122e313c496433988aa036415c8a328203040419c8b2700c62f2219cc06500ce2b9a080c9730baa254a05ac87f121a23fc037890480a712ac2498497007a028c05a8a07140a27cc488875500a502d64dc8755016a02dc16b890708aa275205ac8ff136e26b4029c455104100f6080898f016e02d44c440218dbe3bac2558021099e0402010c2cb0db61a7423686df0ac6014c2da84f109f213f401089c7122200f415e405382ee15fc19c838700a512ae2fc8c8f135e02dc4eb43398766009c71142b18ac212ac6298714842b2a945618a2914ba29cc19a82b080a7014c58485630ac228a405b8a7280a712ac433887110de23b43e788e90e2a085419c851700a62b0c4038a728a2f261c403895c86732e5405b8ade842b) (ReplayFast.packedGroup 6 0x2ce0598a3316d225045bb8b7316f215a427c832e816703940598b8b16aa014456b40e5959e2d4c0288b7e816703ec30f851711be13e462a8acb16a2440449f4049804a1c7c34985f301661c7c52c86930596009455785e30bbe02c431580210c1e19fc36f80db0092113c23780e5069a03ec0808b7515a22dac5be8b870b220532080c1010b121634566410182021b245bc839916dd04065ad8acf16a62dcc2498b7e81f705a40b7892e81cb012422780fb004a177c06d871f14b21a4c1658aaf0bc602c431580210c1e19fc36f86ff0032042c2af816d1056071c080875701ca1a945168b590c9a2d6a072c0e5170505b65ba8b8916d62df45c38b850506163c0a6c4f90a2d012601285df01b6012407d871f0c562abc24b8a590d260b2c368802102ee166437f8593083504065c786a516c1012638f8a590d260b2c0128aaf0bc6177c058862b00420024449804881f700942ef80db0e3e18ac557849714b21a4c16585e30162008407f8d8311ae0d0c2e1805303c608c420d8009009337e4429804881b7009438f862b057612240f740b1934a2f3419e82a2809300942f1871f155e18ac010869314b20b2c30786df019a036c37f80ff0216122400c804900fe3ada024c0610162012200cc33f003102c633f80b081f300d420d40db819a009c012871f0d261b44315802114b20b2c307867f0dbe0d3403f80db198a1214099859906f63adc05a8d8b09ee039c0a640db94b21c7c34982cb00420d3403f80cd004a178c557862b0c1e19fc36f804900ba02c475b40b3804a1c7c34986d10c560ffc20481770a820f92058c0b51b1613dc39e814d03fe028c0fc8b5280933ad43338d8a804b1c7c3158a5900420c6434982cb0c1e19fc36f80250db60b3c46688410ba2170427780b1069a03ec02482630202103484d868b0266036c0598d71029a07fc31a8a6f0ea20d2406688531dd639d408d8f3481cf38ac707811b1c3902ce09981a5004e02cc073816d01f2099c16b82b10b12114428b82e113050ac655182b118d10b860b685890a2e2afc5f485630146019c1af42d7956231f4158c7990dd20862133c97b155631dc6378c5d08be1d5c13340f985721dfc7308e331cb622c407c8d6501b1039e0d2802703c2117c073899913fa27fc4fd89f10eb6099e2c4882081cf117c0b780e71416280c13389f481cf117c111816f0eb61dfc7338e611c6639744588495030622240468521085e4302059c133016607844f389ed13d227ac4f2816f0561036e118809b02ea0d3c04040b382da04cc06d81090166179c53740db82da04cc08480b3069e230c87182a3121d02ce06d8c4312ca310461d8c4517822c743ad85690165036e2b180a301b625a46238c4b187a2f0c590875701670cdc05988c481b71d6c06d894f12c624d4229833700de259c0b685890166039a06dc22505722b8c23080da8213247c5488a8b151e2a4c1588a8c8093296438f86930596008405880250db6170442088cd059e18ac18c913500ba01241a1824305e2164c0ea85310dc6009c0848e2285631184133c5890d9104260668109007a38ba084ce17023638ca024c71f0c56008452c91350d26009446680fb059602c436d84ef0b8217442e48841059e0f9c18c81cd049619fc3818109081a15346b886e3004e0ac47118e370092046c70b40498312385c3ef802b009108564f680a3188907fe0a681ff127e2dbc5b58b6d16d215a410a41ff85ae07fc22f8757028620844738c1d04ce2e142c48b7685af25144a0830b128d0ac60138e32829b28cc5188919146a28dc51d858908a205bc28b410980ba122411d834d0632183c36f855101d644bc1a489a503aa078c0ba86350bce106c371821305520e1c01380af021205340b782b1146628c451a8a37067228ea158c1ff02520c3c0a188df11ce205460e82b104ce028c4df42b196ca2d4c19582e083ff2e045c38b791716158c10a414d923224044a1894701460ac2084ce23029a05b408482290eb608bc490891f1256248c492858903fd08be051897912e625f44b2858906b108a649480a312f5042615c80d90f6a1edc3dd88150ed63074133810904422a8c1cc8ab0844308640518c768213308c5e18109152105360a681e0842b162418441e1922223f44868909061624520a6c14d1406282c4cf89fd13ea27ac3ab8561043216243b584aa829b118433288a71162205440d83a913c227244c9810986560c0c17040fb81621c7c0128a590d26233416586db0c56008407d870307b6040424484710caa2f34897410194b2008418c871f0d260b2c13185f903c2099207dc0b10e3e1a4c52c82cb004a1b6c2e083430caa1d42058c71f0d26296416580250db617442e488cd0c56008437f80ff029a164c05883db0b2e2ea420d40b194b21c7c34982cb004218ac01288cd0db61bfc07f8841029a164c085851b05a20b3c307867f0dbe0404084836b045208c43c98243194e033403f80b101f63bba108ca670d4a2a520ffc4510d9103ee79d8e7b01f6370a058c4ef0c9600f410880b11909040652c871f0d260b2c010862b004a233436d86ff01fe053408582cf063204040ff817506fe0d040668f5483ff0dac3c98243194e03347b2414d81fe1c7c37f8a5900420c6434982cb0a9a0bc4161826303ba17e2085c10b0265040638f86ff01fe)) (q (ReplayFast.packedGroup 6 0x178c2ef80b10be617d400f860f0cfe1b7c07f810b004e00f422785b502ee026c2a2854100fe033420d83870aca018c05a81e11d6e11544124063819a0144535809101cd01462dd80a30212117422882b0807b017416580190632183c36f808f044a1e0c03188b300c223ec08080b5057200f430e8264807b44bc17686df0c1e0b2c00c805d011e08940318061020202d42c981df21ba08ec09285c30a82106c0288387012200f2092c17707fe445a047c08f0446085c11489048217062c03e80d10203166c1a0810d02c5023e06b808f01cb040452d408f855a06540478ab115462b044cf86410509023e04788e50fca06aa06bc9db181e028c53840c394b21c7c34982cb0042014c315805d063200943688aaf0166012400c80550bc6177c05885f30bea007c307867f0dbe019c07f81410b2a113c27184eb198a02bc08581df02ea4374109823b00a2030c0ae806100c6035c04788df101e040407289db0146303a072c2ad01ca0654140410197b2028c4e840e586620cd45f540d795462afc5608a9112522aac52d899f0ac2163c27c816f0f2e24e2047c2210286282a031c75b01ae1e0c0b588b111521dac0a18133025208540a680a30ac62364507405180a205ac031856302d204cc080875b01ca229c45888b3101e060c0b6815b055a05ac14081950f222554092808e82db2ff460f84f911b105a60b58757061e086446f88e711d623b460e878302d21e441568c1b180e2ec42c790ab0e7505a60ad8c1b06762c020adc33106660cd4577410b8632036e176808b831e0992031c1290432237c4738c55183a1e0c031405181160144549892b157e29741138a7280cf167c4694053804a177c38f8aaf00a6019c05bc0ff0b3e235a033c0530e3e1a4c52c82cb00420c6431580250da22abc0598049003201542f185df016217cc2fa801f0c1e19fc36f81410b2a1bec085844f09c613ac23b8cc5015e02dc06d81330252158c03380c3029a12a4438886d0f3a30743c1898312722fa20a6c4fd09f227b2033c07f00cd04a66228c77182225f41138bda80cf05ac33f85630202089407288b110de12a427c8bc500ce25aa080cb491896260c5f48c89066e019427c87550339036e057860f0ad2086446f88e511ce3154407886b183a036c3c18063095216ac27c896917864404590406398ba2cdc607806312f5036e057860f01860d040ba82130cd21e4c11d80db17b20f0460740db895213f427c89ea816f02bc33f80b701860d040ae817500c2084c06b8aa3157e2b0454889291556267c2c784f90ac20d7a06bc669114e22c445488ed03061dac06d861f01ae04ca06dc08d1245035e5618a73066a163c31c873a816f19fc03f808b00a204cc4958abf00ce2972028c7150c3e16a45558a9d14aa014450f408b91be239c62a8c1d0f062a8c5388a251252018e032894880a71c7c3498a590596008418c862b004a1b4455780b30092006402a85e30bbe02c4307867f0dbe02dc029844f0b860ffc20888d70df6042c031808b14d6187c4738c1d222e0b0c1098669158229c43528ab081171c7c3158693004a1b4455780b30092296416580210632006402a85df00a60ffc2e188d7016e183c33f808a80c71c7c3158693004a1b4455780b3009229641658021063201542ef80db00fe235c2f180b10bea007c1f3860f0cfe035c7858063011704a4075911680c701fc04590371dd2109c031408b81163b843058425005a1fdc4908aa314d2089c52940d7857a3ab47488e6b011707e42188a5280a71c7c3498a590596008418c862b004a1b4455780b30092006402a80b70bc6177c05885f30bea007c307867f0dbe05dc2bf809b00a616642a0810b1c420024013841b006a078c0ee83270202086c06b808a82030af43ab8a6b0c3e158404588e70ed6084460e877f095624a2029c71f0c561a4c01286d1155e02cc52c82cb004205dc02981dd0202106c0048e20820303fc38f862b0d2600943688aaf01660ef207cca7d0c3e050c554409b8bbe0aec2cd80fe80ab11bc1188055013605dc0ba815b010102de52c871f0d260b2c0108019004a2abc2f185df016217cc31586d1016601242fa801f0c1e04cc05b81770afe03e205bc60f0e3e18ac34980250da22abc059804914b200842fa801f0be60b2c2f185df0162006409985c307fe235c06d86fb00fe040463e8be918322d2464480b70d4a2562080c101024104ce61f8c0917a625dc1138c6881f3009438f86930be603e4625839918f903e638f8693004a2abc2ef85f30c561b4405980490bea007c307812101f2426406d807b02030404033c63d00ce3aca090c96b0732260207cc22501ca229c42c80f902032f8c1cc8bc481f3114c31e8067086a04841df80f881f71c0c2cc86fe81cb114c33440b38bbe125a024c463152e07b407f401f8e3e1a4c01286d1155e18ac52c802106320b2c307867f0dbe01242ef85e30be602c424b80e50dfe03fc00c810b02821654227846f09d602bc05980c3068205d410980fb02022e045c78b6f16c228ec4e0875509f20abc5bc858f003d040630f8143146903ee47288e703f630743348b6d137e14045af40e58c1e1b7c15d834d0b3e1df40bb84eb198a113c23780af026602ce05985a901ca22a43b5871516f2164456b40e581ca16444a087ff16ed039656a887b1589) (ReplayFast.packedGroup 6 0x3f7a2d1c70f1e29167e0048e4e8b3317947f345978bbe3a7a2c9c2110b2317847f3458f8bbe3f8a2c6c5df203116268aa85e10422395a2a8c4d50aa1151e2a3848b091e12342628c9b185e10841f38a648aff3f348008a4f1ff90d4600c871f091e157c1f38b130c5607342f683511a4115e6015802f1cd115ce30187d28adb09e44574569933a00622b2cd8708fd158e44a87da8ac31dd416687eb17950f0601783c08abf00bc61743439bb60f942f085df06c20ecc20f87030dfa16fc1a191668aa7129c38b455184fe25822a0c60b090914d684e87308a6313ec3088a4c80430c04010451f863a09b228bc60b0a2d12c613d8656804b00947bd413b8cbe04ea239c1f90b9911c61f6802d08e500962f08f831eee177c23884671efe009425844719eee177c2338f7f084a13942388e308a2f1094272411d89120474245450d899a0bda08ec4c50a360472280c78b0bb913f6129835489ef133430a44f1884e130465a44e5993613065da8cd28963373c57e44ab80622012254cadd0bb911c60168470892f373c0ee449584ae3482249c5cb0aa91216212812e88eb094411e4473a2aa1d82238c0051cfd07b600181ec88cf182c7bf4465891e126400c8f8088c30fb4441445d81ee227a22ac4cd1b99114e25a8ba914720bec5cd444f9b0e33d2045c60d0115110624d841a81171334045443b85720be41b4826c886f0fb46198c8b1b4110d612584c088471c1c465441d95023dfa20dc3c5073630bc1e790b2882f181c7be441588ee0064090848f05a217da209c3ed185d1046247801888132ba40ef8b40880324cc41c4225a1f608921ffc25f048d0fbe128849b116d0f461fa812687630ec43378600878325bc84840f984c22fc409980f9052a2fd408543bd8a6a12ca1d9c3e31bb615e20dcc17503720aa204dc5950135023e306808e86c716541b1438b884a325a1c2c31105e90dfe885811686f7094477a436f9fa228547be436181fe168c46b435f863e42f21acc33f007a0be2096c31702590d3e2338dfa869b12d45d4820f072d0d0616e823e867742648ad833b0c5d071e21c81c686770c8404443399a7e37ec33b415989be056401f43378a1a30aa19ac53309610cce1f083e3086e0532020c04101a10cc61b9904e865f0c2436d837105964352184c69706121a4a0b0c5a502c10c3e12482b921d10c2e256814c86130c74396430380ca0f8217dc8cf0ade28e2032c403182d015e02b806485df0e5c23283e084571f8403d822b1a150b8625a801885af129c167c6e7111d0af665c906b15f907b642881ec857715cc25d42b984920c4412242b183a63a620a6c53b02990abe20483ff02ed0a1607b838a8507129c09341b19ea63f5405c8fb080ff39a403f8ec6835f06bc0d88174850309845f38bf1048e23bc36981d884cf133444340d781ae285c302898483570de4136406f80de06aa131c02f19d908be2ce807a8453223c3e99081219a328a113c031084e3532112c25f03c1088e394831d11b50886178889d0ff615343ee8114843713342ee90a5222108660db855c842b122c12385b70229084e266849d14890846266866083ff11e41e941ef8912091434d82c50d6e2e620f6c8331631005e00b8473013d01be16082c7048901b6247907c80d71034878406980d2105c05f90490f5e01b4652406980d220f41d0806f00d61a7a034d0cd22aa01a482241e191b60914143817483bb10940cd41c99bb60f8c2048176838f10f40bb41c59f42178c7c641c39f3a06b62f08f968357070c0ba419d85a20dba0c5c7d1118222ec3d884010179060e20390f082e705cc430416f8c0e2a0a0b6cc9f0d1105ae3ec864481ab181c1f780d482d31dd43fe41638c0e1f4a0aec1d31a41022e292808a82b706b4767414d8a6605da0a1c48f0032173a0a0cc8304f20694353813b8d861802099c6950d32143c66a41298ee63c4a092ce7f1d260b74752412196c6006208ec60b0389042e1608b1a8213170c09d41018c121bba07cc369039103c630383d081cf0bac59240e58ada1dea06dc33510ad035e1df86be819b0c5c62b40c38ade16ca05ac5a714dd02ce1e18da2814713941c2409b8a1205da048c5e31fbd023e0168552811b11bc027841c81171b84240407f83a63b5a032c3230c61018e23a8b5c80bb141c2398176803f01ec220801e80ab126c25f4053846e23e2028c43f0d15012645e86dd0bb63a0a01ec373041900962668f7880432bac3de401f887605da00cca5900420064119871f0d260b2c18c817501b61c7c37f87430e8e17b433d85d10db5006638f8a590d260b2c0128aaf0bc6177c05880190492008418c82cb0115006638f8a590d260b2c0128aaf0bc6177c05885f30c561b440598049004217d400f83190c1e19fc36f801900aa014c02e80c3007a0aec1a186fb22ce05d42bf821301a2062c013805100c602d40328c1d023a1e0c489406591ce21f407c8a09025226844db8a050aae11e4078852e80c7014403f806300ca04cc07c88e7183a1e0c1588c5c80cb1ab4032878301ae06540724065916222a40c1876b011a24e407c806515d9018e114878311521dac07c8121026501462dc85b500c6078411780511245018e22f846108aa30f201ec0c314b21c7c34982cb0042014c2c9862b00ba0c6401286d1155e02cc024801900aa))) (q (q (ReplayFast.packedGroup 6 0x214408182e7084e099c1138527040a05bc1d183d307ce0e6c247838902520e5c2da42e7806e3fb2081c037005e344c428883d0206109c13382270a4e05bc1e9839b0712123c1f383a30bc204a61cb8fe68207040c1a18d0d101603ac7e582e70bc204a2173c41502421c7c7fa82d111aa450a0b7c5270f91040e0178d13107a05bc0818fed200e099c153c5e5201505be15382e7006a344c428802f01660d0c17b8427044e149c265816f15060f4c6da839b08ae05121a1cd0d1fde1c4c17e42a785ce183c01a8d1310a200bc05982a705ee109c113852709962a0c1e9800d0736115c1c48d9702890b9e1738d1310a220f41a1842704ce08140b78a1a868700bc7f78e9703a63484125824504de0f0417ec5df1fe10b9e6898851107a00bc153842704ce089c293820515060e8c1e983e70736123c1c483970b323f8a153cd1310ca05742f082a685bf154c78842a79fe600bc7fa82131e21057600c848f157204fe2f08ff482533f2c7fa84331fe5040e0018851040a3fb2036c1431ff5014600c806d00a1029e30588048107074c1fa905f1e2101466c1871f16260b9c2be4045994a1f143b2879f0a3612e408d8dc302060b4409f824704963484166908b014e073c0d4849f01b2205c16f403786da00dc0288f94806f01142a6868b0ff60bf402885b9008a1a2c2a687fb05fa01440ae8129008a1a2c2a687fb05fa014404183871ff20d0c7ff8253070e3a641f3823b14223c4c13485cf075e01d43b98571006e255a041c05101060112094c36d00a216e409441b18bc23fe2094c051025201142a6868b0ff60bf40aec5931fb9020e2a6868b0ff60bf4041412980a2011434587fb0a9a0bf41f383871da63a647fc8029068604a47ff4045808a01441b68f78810708847e64051810605743fd84070d1610842a6882d080601440f481b11e8e3f841538fe283631fec2a681e9044200140d84463899e09dc0344403905a0014201441d8bbe3f7a201ce1b1ca2393c33e84cd020a0fe62ef8e5283d3016489341b19c8e02e4716415d810600340ae415182a23dea041c1e9010606c434587fb00a215342108f9b07f210142018f99184a180c0978f3c87f3020c0f481b104423e3c3fd854d1f2202e420e8f3c87530ea441f87d483d3020c0d8868b08423b1c74080291f2e326c2f08b0e836317b47b48083810606c4231854d0ff6100c61284050d16108402881e91d3a3a7c73a82a78c0604ba0f4c1b108c61fec20281e908061a2c2108083044215340288c25054e178480281d31f9e3d3413b88af1e290a9e23b8193054e13a41fc81d308ca151c26782771725151e775856d1ea911967a28659025d0fe67e8901307f23c5a231c61f0363020c0ae82210d1610842a687fb03623f245088137029e3d1c13b84cf209106c60ae87fb0a9a020c1108a11029e0f9c23b819308ca0d0c2e781b1071e1ee44198eeb12fe22540c484631ce911967e780b91e99118e23b85cf036230bc57a87b900721ea4775897f015910760a78a1082a317840a8415d8bda3dec2f085ed1eea054677a80f51f05020e0a8815d01061fec2028e691d3a3a6c2f08ea3099a04142cb408382a2020a0aec5ed1cfe054620e84650ff60544202815d00523b5c76a85e11db60fdc38985df1db1057634584210476326c26687fb080a151c2f0815c82a311943fd868b08c6153420e863900523b3c05c8eb71daa28440a88c348c730f9c11d84770c7a057400188330c723f7a31ec421193613341f384630c7a107c2df8c348c7b000c41984770bc23f9c31cc143071d11962f68ebd005211947ba800310ca20f42b08f7d0d1a18e2232cebd0052000c4328465100a3df43018638883b107431e802904423b3231ec68b0842326c26682211fae18ee2f08fce883b187c20e463995b23dfa30fc5ed001238c230ec00310ca20f42b0441d8bda3dd47b98ebd00522ef400187df0fd6219423285870312092c7bd85df048a09bc20e446588ca2ae47c185e11ef5184601480028beb17741fbd0a5107613341fb45ed8bda01142fb80451d021c442fa45f7800a38d22fac2110be717847ce45ed808a3e5a2edc25f0cda277a2dcc0051c9915fe2ef857e808b01142dc800506da39321fcc25107f116e6022800d008a16e42ddc0051c9d16e602285b90b7617560028e488b77011407a80050cf916e602285b7800a38822dac5e5205d1586202915b1bf6146c2108ba2808b158402280091c2516a68ad8dfb0a3610848604561808a15842d445b384a216ae13c88e28b530db42c9c0091c99057678a8fcf200a09440ae45618ac201122c4c5e51e5d15862cf802b22aa08442f085478012395a022c0450a8e0db474c4547808a020e74a8e6f01ea3a6c2f08ea2808b0114041836d1fb9020e0158547010502a62f09000808b01140548fdf005645542c940a98056455410880a9005632943d28f150936422c1288fce8303050c78b40a9805632943d28b070936422c12885e11fad01161b680451fba020e0158ca50f4a32ac3c48f1301523fec0a180830e2e3ffa054c02b07ea0ac482f408389a2050c57840458106393c0418fdf0056455441980451e29020e041802b0b11020e0159155042220cc5838591008b046c0158ca50f4a32ac3c48561093606941c6908b01520e8c0c080d3008a020c01345a78b3e) (ReplayFast.packedGroup 6 0x194478c4071806e00940388e4b000a13b41c48fca80e300dc0128071006e392c3b2878700e600dc012800503fe3a5c0418fee83ff001401b80511d2e0b7c7f94051800620cc028801903fe14f425784830ce20dd2039c037004a01cc7f585df00661dd412785dc83ff006438f848f120618aa033c6fd00ce1c0a0fec00310a20fb43768c8b185d06062678f5a82bb38b40028e7482533f6c0068e9680e704a401b80250a4e00cc22a915510a205e4039413f828e126c0c04129806e3c4401b802500e200dc012804500c204a409f4149800a3a5a094cd9f0786084c8aa8ff310ca05740948fee80e300ac1e98e9680d300a474b404580e23b540388069006e01140a481fd04f21b7c84787d3103e0d5486681a7049a411419582e3003634040ff41fd88fe3b420fac4cd04f2423c65082d10a6906561e783cd218105262f08eda828b09e43ba85ab0fd6202c1268c83208a421c0d38ced06560b8c30581fd10022062038c037008a00940a480711fda0bdc2628c651ff101c60a48145070e01a401b804508c606540fa8031084e089c56e82f70ed213cc3f584cb0f1e402c2f2807103f2401a0fac03702923fb20cac2b31fd9052601b8045004a01a40a28149032a07d417b84c518ca02a20fac037027d065611d869d032a2b7417b87eb098a31942bf4195832a293c17e4149870e07d4231813f0062109c1138add05ee1da43f584c709961e3c03881f900e717842c64071a08a01cc03882750292117c1d441f58dbe133417b81f5107642945de8bf919662ae42408451085e003427c855719c633841ab41f584f21b7c3f5880b1182320c8228c37210e1aac0d381f5049a1d54171801b03fd0ace0188add0fd6202c36f82790b56320c8439045049a069c0fa82e3003636b40ffc815056506563f48bed0eb230da0a2c195028a3b3c01b8045004a07fc166849f800a386a23fc5df0b590b367348ed3005a0fb42ff8cc483ff11047574195832a05160a28fdf006e01a40a28fdb1e1e00c4128850c828b05140348037008a009423f8031006a1b7c56e880b03fe094416641ff8062000c41e81ff110e13146328f12859b000c69082cd11c608fc0b181a704ea0c040eb90a305c511fe01b814507a70014725439b84a2126c1e987df10161a240c481a9034e0e6a1e9c1f3214a0e3c1c6847d07a611fa1cdc23d047e09d4010414580d2127c1cd803115ba1f7c1288037008a00942908fdf00da0512290c037008a051401b8045004a127c0348251073600c456e87df00da14362d5859088f304dc340406d87da062461781d3091e126c662806c873701a401b8045028a0e6c7f643d38b021564279845706ad0e6e01483898bc20e6a0ffc4270062106c001822705ee21441c481fe828b3a5474b8e9b0062051474c85df0a2e3a7a0a2c03119ae336c36f847705ee089c0a3841b09960e940a280b309f2000c428842705ee0e941e9858108f2155c2978da721b1127e73780371e2200dc02280250052000c428842705ee1f342628c6502473c3c78b8f130286106a034c1231f9e048c24f8ed5006e011401282231ff200dc0228025225e09bc17880691e9a05c4286900a8a3f1c7c28ec72304d9127e09182e6882b41a41c74123824610542ef849e89731104786449f9d9a00c4232c99119d910562ef8123082a00dc022802504463b4c20a8037008a009417885b11db2109409788911d6e41540b88afd099a3b6a20ac03708ca177c20a44658bbe011401b80250bc2227489782f108660afc28f8bcc88671c7c2f08bcc882b128c2544123806e011401281231f96088e2a58c4d113a44bc1788703057e09b43918222824700dc76880371f9600dc7f58037008a009489782f10bbe048a034c4cf00d1048e1378ff10246133c2668f4902e23fd21e0c4a30fa50076212801c82f310940bc4195806e3b42022c0451daa011401b819500661dd42ef85b10bb9065601b80451da1040e01f8488808b040c0228e4e820701140818195005e177c21384e50c16394a0cac04501df00dc7254045878201140178103082a109c17b84e5098a182c244848f0866402c2c4802f0eea1f7c3b4878f194a2fb43d282510d1202b4471823f01de06540394433805e09e458a88e2882b00bc21384e50c161784201c5df1e3216cc80c43c1808a00dc7f685e1005e0e6e78885b31fe901160818037008a00bc7e5842709ca26441a1c5df1f9d099e2ef8a76808b0024075810321ee00bc36f82670686109c78a84e505ee182c3038fdf098a401c8028489091a179424780452016157c74d855107ce3d3406880cb05120a4428581e3162614b21a1c2e704cf040c13383430bbe109c01784e505ee182c53b84d506a3178480c4343806e177c7a486851fe1099e075810321ee0d0c133858e868703ac01b810321ee00bc1a1842709ca0bdc26280cb0a1614b42ef835109450d0e075810321ee099c2ef80371fe1099e017843119360f04262826f01a105be39f871b0dfe15bc397410382063b4c0b78103036105be0818ff9006e040c7f58a2722aa229417b84272002177c1278ffd03f237c41e04103820600dc768816f04ce00cc695860b0bca3b92133c0330a4e11547734205806634aa0b7c5e11da200cc29384551db504a62668455193617c4522868d0a42147422884f90f29040e0178d13107a)) (q (ReplayFast.packedGroup 6 0x1dc32044b99f2a12e42da8f9108823bea328c1f115fd192e12f82448c8b053c11744b99c6a3e4c3228f69000a3a0425c864b0b3119362188c9a8c9700dc5f946458b6a38d47c98f911df6126c0d680051f3a133423e885d20aa22ec2d98ec7029e08bc320826f0bda3e7a117c0c901a2037c009822f09c519063fd854d142118f60a78c01108905865b88161010118e6270848c8147028c27585a10221187e14a814f108a2cb464c45ff805a3a02069c0b3029e284461283970b96194c069430b880a2eba14fc34d080a37ec8ad833b069e05341858397075a1b9424440e9829e03a4020829f087a138a14fc14f00be042414f80c88bdb13342f74339a2b60cec29c834f067211ac1b9872b043d0ff61fe82488b6b002471a4473886211ca264cf9f1ed21af426445b3886232ca2d6c4cd02090d3620283350699096e257825b0daa1a5a199c2af066516667cf86091f350f1e2ee90a5099e0f1c097434d869a37ea2cbc49b01ed164e65e876c8b23131414c88448b1f1084656458d838e0abc1f04589805a39ba2bfc323016a1c022bec60d1cb115de190862a8ae3131402f456d805a384a2afc02d10090d1629286ec85473e64010901481bb053c222884501ba004c151834500f1151e7fa8537805a3a8a297c02d1d0d14864af8ca48a3b00b474a450d84fe24f216bc25705ad13b60e98f88899711bc20f435384f60d544688352898f39142f78e40836b06d47f644b9805633b2259c0291cfd121e0148e8688ff31942a580b688c71f9c79344618bd23b6a22fca7b17721d2a22ec6091db910ee128834088672fb4650442f8c122012208c60904c5100e2aa848a87fb10ec12243d39646293a0afd04d02be12321e7c5d7111e24f428d9067098a2f4424340f781ee0e321e6c60d1fd10f2e305860d20350f260fc844c863b0a1c14781e102ea0c744d243c3805a00c473443a98a963194178912f21ea1c121cdc60708b90b0648e8cec836b183480640f9836a03e20dcc2c103710bee25a82fa8677101419d40618b7e0182177c3fd05dd078687d81e08713141c3b842a7806629fa10fc4050c61028e24180a2804305fc01041fd893a087a058c2bf016105161f6890a827f095c25380ac81d7074c4a540618ade000424540458a6e12ca010c021006e3fb40fe8021008a04fc1c480eb00c200b4159406180c21b7c0a28517054d0e2609f81fd004200dc01280330a2e2c542d582a686eb138441480cf091e196a18dc09700f107f618d81fc86af3a740028e508657175474a431b863600842d3431b80420acc01b813f04460094010802b1fda3c540f690050066154c1f690090822220a17ec54b016633120a3c147200904fe09f80211ff10b9e73380051d550b7e00c8ff2854f0a9c80342cd805a3a6a0a4cea9000a397a09fc149027d0ace2dd8e9a829300842cf413f82920084727813f04cf001474d413f9fbe11dc09f422b82c63a4a0fec0211f9d052601082e681df1094041c5270066334a036c6c706a9014600680b2804301440368c65098a00dc01080091c9618541fc402180a201b46328cc50446152c075804500c200dc07781490106006c26286df1c4232c433e814504f20082041c04500a201b42a58cc5000a02cc01b822301de07f4022805100da152c662800504463194262803701de052400d80eb0dbe09dc041802d1cde336c010c251004208f41e688a2810701b40288223010507f67a3815d04ce07d601681fc82933f240a48163800a391a0a4c48f1d26048e016846081df123c7ed8f111f96392c0028e9701663d2413b825110e622bc11e803b179d02ce8938577184901c61e483ca80db02cc03680371fd601c4016800d1d3102ce059804500a201b401b80091c960184075800900361b7c7108cb10042178472b8195028902ce036800d0012384c028800901de00b40c98e47113a44bc17885df0166208c69540d3829e08aa036c0d300da3932069c06d1c9201b407784411c4102ce15f85df0bc202c4219851c80e715140aa811080db02cc028807300da0b7c0288073016601b406982e2804309444478ca106aa42045f6827504e21a240c4823f034e0082069c0b301a61104091860703ea2c1a069c073097202ca036c0d31f9a3f740168f1304a201b2069c02d008a05248aa8ca510ca058c3d2813f1fc2048c0a1825108fa43bc05584c51e8e034c2224149827e3f22059c07300a203ac01b86df01663f6c7e58feb1b3e0e6c788407380e60144022814905660b34171c0051d310b36022805100e6052415982cd02920acc16fc0051d290b3600284411cdd0ace1598fdd113a092c0168f1300db1dd43ef806c856700b4897826f027e3d1c267877502ce1da43f584210f5a41146b480be827f00b41f6813f185d0526002822680e700dc0288149113a0bc48978045006e00d41138feb006e092c78882bf1fb601cc7a485df08663fcc13687b906321c8c542422785e222740a7910f063644a2039cfdb1fde126c1fa87f280a300dc012807300a205a401985df0a2e07fe0048e5282d30024725407182d2177c7fe405180a201cc01b8025006e3f6c01985170b1d01460398037004a01c402880330107145c2ef85e108063f4a028c037004a01c401980730a2e0fe40398071006e009401981ed0a2e294400280330a2e177c0288e9f202e) (q (ReplayFast.packedGroup 6 0x3f640ce8fe883973fd47888fcb1fb6067626683ee80bf179c2f4804900be187c3c681b715e6059c2928a991a6a3c640168e9f088200347f14167a0363c7c212844102ce3fa4016800d1d49017e024805f1c9a06dc267818b033a2a64729419da03640847ec84250339062e7f88ff51fee3c440c58fca836f3d247aa8f5708f63d420c0c4d51ade2a24290416b829e1d4c088831505ea0cf4322415384020c6a02fc14f009208d402f8c25001a1982024c5e90f1a179c2f190070bc6402c28680491ef6086c806412f82d62242024c5e31ff2179c2f19007009204bc2f18f4d0a1a0f1a0a5c3c71e9904be2f4809f852a053c117861e80cb23d480740498bce17a40a980dd0bc601240328fd3013e052c28d812f1e5228bc81e84b11ec1052e18382b107c904be7f18f5120ee10840a5409f82a6053c2f1809f000a33942068235087a071c31e838505360b1a04fc14f00ca178c008854f0c8a0a6c0d084e30fc201e41ed80530aee0992032c5e3001a00242028dfb067201944ce812f0a26027a0a9c5e900923ff480c900f11ea17d2024c5e90092003400281b70bc6054c28d850d030239820a9c00507ca0f8c02c81150222054c03b82f506e60dc415281cb034506de02485f30c6a053c32a85430c7a0a3414d85e3036e1034163c1e304cb0684317805300f106de32a85430c7a0a6c002814f04de146c0d08cf905a2033417a831102661bd40db866706ee398a0dbcca1213a1204266806d20523c9445c902a830b1b8c0f281b7004d03a610c8174813f1a5c392826506d20afc16383d509c5012604f80e90012178c02481850bd2108431a82b10a360c7c31a8a2f112241547a5819b20750c7e83b89b303010ac621c854f07c6054c18f811505ea0c5c1898330830b027c07485e90bc600247fc83e50a3606043048f1f14923fa2024c09f01d2178c00484b70bd210e421085f30dea22443e99055112a012420f83e30a3606047fd90230562062412886371e55012629c84a50a9e0f8c1d9815300ee15ec08a82f506221a641b882a5034606940c38049030a171a25bc3e50a3617a437a8ff9030317748528180826b10f40e38539039103a604f8635002201942e485c10bc603a42028dfb067226741cb87190d2e1c941328369057e0b1c09a83d580ee068a074c0e91ff104be25b839681d31bd400880650b9217cc07484210bd219943e9812f0a36225473a854f07c63d140a98077072a0f540d181a5030a21221eac26f054a01b4162830881d31bd41f2851b0bd203a2181c9b30bb90196181843d038e01944f1430382120c0a0c0cd250902184c0c040e98bba4294692900a813f17cc31a814f0a9e146c2a18539013e17a4322826f051a0a6c27185e301d2163406f8135088a13141ea8e0514c619bc2408a2f099519be84e8ca10a1b182480640e9801214e42a1851b029e1bd407481c70bba037c09a90a5088a13141ea8e050902132c34d80cd0646043a265c06d204503a63b684cb07c1027e0a7854f0a8617a431e828d053603a4271843906e6027c6b140e98bd214342e880e88cd318247c24667a04a3cb4431903e8ccb41dc8608f54863f4314191857b063e0dcc827841e8c2717748528cdd093612042678ef08bef077c317454f94220f8a271c2f506fd0e1614680e10191017e0e1854f0b82017a09ac135070a043a11ac5bf0b92138c02041d5858e072c0ea826d046a277a2f9c63501b9164e24d87e2850f44bc178889d050e147c5e64575a15a1f1c351450d8b261f8226ec36909b91426019851689cb00142708829029e00fa260c03109820bda225c34d08950f4e2848308833b06741e944dd86f20a2432544b989320f42200c40115f903c6212871320e603c2108c0030421125e1fb88c10bd911e626a850c87f7456c1fd8dfa831709ec0c5447181be1374222444b9bf604ac19d834f08950f4e83b84790d5d0f26212894c86fb00bc32641c38b2a153c2e484e2835b167408440dd9f3612e42da80dd035a088c7b4836d1f2600cc30584251f2238d40028c951d0106b60d684b901ba3e3c1b68f930c163e740e18ec71f2e178c1e98f8883873e7425c80dd06da3e4c30581c3092e3cf20e1c4b901ba0db47c984250c1638d400282fd054e139206ec0dd1f3e070c79e84d51f2e178c2868f8881ef224482a839f18d603da06ecf9f0972037413e8f9d06fa3b1c2188f970bc60f247c4437d897216642da8f9106fa2c7c7c48e35000a11c474044f1802601e21becf9303d2184c7b440f3866e12bc06f84db0da2146206ecf9f0b3212e40798f9301ba3b1c01884f081bb03cc7c985990b6a12e406e86390a36007401685f681bb17cc7c984251f1e3e7c7c88f9d06fa009471a800501ba3a04262802d0ae917ce43c8f93084a3e7c7c7837d004a109471a80051d0202cc0168d3c81e73e7c7c786651d8e3e5c58f8f890be6293c07984728ccb12e40f48f690b32184a205c4af0815184e676802b0bef17dc74041e98a9207a4059457587da0af205bc48d091602dc03385750c25198632a80108cb7122c85b848c87bf0e3c1d083e708420f7a32cc5490916123428284eb0b3a22fa059c0b3091519560a78753224e0c5402582f5067e01e20f4c54903d2356225ccf9b1f2a12e479e84cf0c2a3cf47c98b1f1f123e5c01b8f9f0be6133c28646538d16) (ReplayFast.packedGroup 6 0x20341a08f8281f740340c58bed01f632820c5c25312e20d0479a4179963e035c00e85e70bc60ed4299853b0b1a142c26d80cf04de403407d84fc81af035c853416b82d63f4a06bcb1f003a035c5694153a0420526304901881af27142f380d70292052e80f8609202d05263e9880d203e3e0421d8f1a81af179c2f183b50a3614cc29d858d095e122426288cf09b61c1c06b8129a01a03ee304900681af32741a990db1eae04047a8409f80120a7a03bc5e700ee027c06e83c1112a3fbc788870f072604a2028cc65198a152c0a782fd09be136c02885bc813f00741b680d71fa200742f380d700ca327486d8fd91fae3f4c384809f0201035e2f3801d01ba179c03280d70bce01944e2836f05b5035e12987d3112a20340c481d3138a035c78f83411de9035e4408393024a00342ec407780ee3fcc2f380dd1faa179c00e836d00ca00741b68f1b0fa62034128823f138a407c16e8f8080ef01dc579836d003901de2f3801d01ba01dc07d80d70bc601cc24785e320620f440a4407389161224039856f119d03ee2f1801d00ca0ed42998073091e12bc0e3861707c1019637a806480ef007403b85e31fb6034e25a8489096a0bec1e9832e80ef00744e285e300ee17647f48fe31fce0ddc04fc51b076901de25a833500e70c2419786d5173101260f48658803b1e342f385e90bc6402c024801d02f203ec2f48b1f00e613a403b85e30316009404f8fed08b629da04fc4cd0bc61774852828680ef0fdc2f484cd0bc6052c3ef88c100ee092c0c481cd01a6080418e8249013e1d7482782cb0dee173c1d78c7518e21a8460640d38496061c0d28221099a178c2f490fb03460bfc137831d0486025c355853510720654729863f0c5101de26682210bc643ec12381e104020bfc1188053013e18bc1f39009112e3f7a039c049003a05e407d85e3163e01dc06980731fd9034e2ee90a502a501de2f180d309f6092c4568531031208043ae81cd165a413c03b86f907c905e600e85e9009208ac251827b20323fd42ee848520e63d540bc88ab004909ee024801d0456128c13d4153899a22ac012888b097e054c7f9427b8bc617748528ca1099a09ec012828791163fb213dd12f05e209bc29a422b803a17a458f80490bc6402c11585e30cc508ae26685e30bd20f1c2ee888f214a42040ca822503c20c7412582b9030e06940d184810a360f8c1f287630ecd065610085311e99062e2f4828681f7178c2f490fb044a006438f83730d821a544d2821903aa1572069c3f70fbd027e8ad86f9043d01c637c83b280bf1624788405780321c7c07d8304803b00743c6403b884a1f3200ec5e7003a00ec4c8805700be01c47e48fd509320f12038c01d00760034232802d1d25017e4c880490032123c25f85e91fad00ee00e803b1f95015e2f3801d00763f2c7e98fd1084a1c4c83987cd0455007601d818b00ae17a42f380250066149c00e84552031015e2f485e70316017c58f803b0092178c02b814300e201ce305900680e312fc80540578092003402b86c700e201cc3059019202e3c640ca821280e70d547a6826f013e034a02bc71f003200341ca805716262a1c039823303ca235c1b382e90b8908d63918b4e835b123c24c82de831700ec5794153893a3c4204fc5450c79017e2f385e90076128c02f8025013e3fd425f85dd02a600345258fda82a724c43ba405f8076128c02481ad031600142ee90a520e601c402f8c271d3d017e212805f046a146c0a7875302a60b0c1468644831700240c541ad8076128c58f80491c9632845f68e53035a121471685e304f60b4458a823e84f7053c3a98cf90a8a068431e41ad884a1774852907300e2017c28d82350ea60b44150826f035908d67a787cd1ce9017e02f8480835b18f40d68844845f04542bf8116807700ec3c641c3843e11ac84c40438c9e3ff201dc5e31f9e178c2f48b1f0386012411a803b0b76050c74d87db0f523c548058251045e13340568043116908be128849b0ac6062201dc5bb007506de60a8e208077179c024801100762c34128849b14921f6c21087a9112a2034313868908ea069413781a30ca601dc0db822f2116057201dce9b0fa6225478a8251093633b40c4803b1b4108d62f48b1f038608d413d830719ca146c210829ba1823f9a13dc0490bd208d47f384cd1fce3a5400881431e1e11f4128885b14c222dc3cf8f4704de422c3228f74846b179c27a821b8bba0fdc7f341fd829e19020e1c5e90385072e72886031ca5070e2da80490bc6179c0e1856922b6146c20285a9203a07f478e41c38cc617741fb900a836f3dfc3018f7c833b092c27d416b8c123f620b3c2cd1fd903be1e58a1880bf1334212853707b101262f4805f009203bc511802509ce3faa077c05f009200942f380ef1fea3fdc50c821a81df0f2c04fc09f01de406204fc5270066115202fc5e900be2c7c024816b013e059c7f58a23100a00b417141678012179c0db81671432062e7fa8f1100aa3f6a0b3c1671532022c80c416b80be002458f80490bce05ac0c58feb20023ff48018fcd07923d2a0c5c1b7099e062c0b38525153208d40ce827b203105ae004816b0a36070c422826f033a28bc78986571f9906760e5819d1e323c7c23d8f1c833b067411a84751016429467a8c1504cb13347f342359fa611ec7eb419da042))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c19c8c2d1c290ce61618331984e392a197cf1f0c1a3c4218fc0ef0637177c0da4315836633b2177ce13061e391c18a87c30bca395c4e28e310d7a1ae4177431599da00a40158e1b1c6215240f48e2d04ee33cc1aa881f05a2092c0d2811509160d7c0c8430f9c9a388424d841b1c96393c2f080f51cad0c1673a888d1e910c0e2a486c485fb0f347ed42f78d7a0b74177c80b210d0ba60e38cec811f0fb404742e39fb610947f142df9efa3e0425c8e7e81ab3a547f080d51ee90b6674a80291d9d0b2e0a780c8858f1ccc5ff42a7805634aa152c1c3215e0dcc39542879d3e07e473441d9848a076412341b392620a9c7bb4069878601a476840f9836603e20e3c1c7050d0a868758462849f14bc7d34243806e00920e3c02f096501862e5806080ef01dc028404b8096014200ec01d00a106b63f58bb683471c2c3df419d85e22f1a0b9c60507a1057e1a684b514720bbc19a830901362ea209cc66b0675029e12a834080ff03742ef8f9680a3179c06e81a30bce029c03f80510446271409c80ef02be131428081ac82bf0a54124848d021a013209cc1391ea204e403f80a700a2088c4e289a902e61314246851b19ce3d22028c0a700fe04e487b815f00a200920b9cdcf19250146028802f02e6013426282a482e7145c7a4415f814e01fc87b813902be13140268f510272029c03f90f702be1314026836d1e6a10447ab415f814e01fc09c805106da324c41a883b21020c0c14a830f0a6104e62f48ad300fe13540b983bf084e221c41c87af027213541e585008273111c26a80af014e088c87d815f004a1d7c09c86a916622ca413786a1048a2cbc2f188cc82e7135403f8173035a13540538223004a00bc152417380fe0db44e284d502e632d4028417389aa3e141be901a80ff01fc76985e7048601fc7f5824f095501fe0b9819d00fe11840458edc80ff01fc0ce8173048611842f380a70b62139c01288ab09ee3aea03fc5e902e63b6c0e3819d02e601fc30585931d5d06760b982431da105ce2f4819d0486179c0b941ad9fee32d47f8419d899a0bdc2f384cd0d3a090c03f8ff1033a10c407784a3035a2542132c5031ca1090e3c685e704ca01fc12185e9053e3b6c30c84be848717a41219019042209ee014828d1ca5090e1328243005209ec2668ad284f710c40828cb5217e405455b8ea48487099432684cd048509962f481a3014e014411085e3201613341c1864d020a146c017827b060e3df2121c42f204101fe03f8fdd00fe3b3c2f4824300fe179c150826505ee1934816424380fe3f7403f8ecf0bd2179c03f824305363f9c7f18dcf0b650a6e7f186091fd1090e2f1824284c70f1c7a34243814e088403f826504c60a6c13d8242853713d467283070842146c14d407f8f1a002403f42b18cd23dfa03fc5e70bd201fa121c64d200d01fe03f82431db605ce80c81731fe9090e0d185e304850a9617b864d1fe1090e26682f71fd9067628085dd10760a9203fc07f15a503f68098603203101fe12185e3014e01fc20281c307f63adc14a82d9014e0a540068405115a091415886f9058e293203fc0fd0fa6225403f83c71d7101fe053800d00fe06740c442438bc60b2c12142d989f613fc1cb82ef0a2a0eea121c2430b520192121c5dd1076090a165c0a70442003413d8210858f0f740438d710c5d0b0e2be8e4a82cb166c0b242b1801a101449b905307c1098e1318f74838742641a781c2814f029c58f42a59fe23fd42d98fea85370a6c7ee429f88ba3b62053c1a3214e179c14f8af30062029c02842a180623f6a14fc5e7180a0a8414f877510161f7c00d8b0b032609443448d2111c608fc10e82ad0652178c1808dad0fd90a8660282a1005200142f18e9a8543000c41e85e90bc6090c7fc429f800a271413d428d800a3a7a07ec0fd1db10a1e2bc8ebc84f715e42594253884e1302121d00b0b66401a117d00d0c0a4012115cea50c123a7a0ebc18903a6384a0e3c5e71db1068e2f18ed4832b179c028418b8bc63dea0c3c5e71ca505e62038d58821310143fd409f80523a6203dc3ed082a26ea03bc5e9009501ce57e8e528097179c03980770096014400e807b000a0a9c28b407b800a3194662854b05fa08bc28284eb01460ba42df8c588097012c028c5e3200d012e03b83bf003a01cc02585090049012e1df801d18ca33142a58051098a128c03d82fd224e012c2c7876c80f7141427580a30b42167403d804b021101ce2f18fcf0bce178c039860f00ee2c7c1e5900d200e1f4c44a8ca117da177400d842502f2061c01a809f04a2451c344818906aa0b5416c81a5055a08740eb826f0ff2068c88681f10eb604ba0c3c2cd0ee905e600680d3859a33b204fcf0f071616dc737407380ee0f2c2f18c9d0ede1f4c44a8b1f00e61b1c0c381a5201a027c809900f20223c5c033865110c5027e36381890b76074c74d40738bc6007403b83cb013e01cc8078fe107160d5a039c3cb111e419c039848f113e3f7a04fc0d30039019e21285cc80a33194662854b08fe019c28280510e42028c261800d064501de03b809f15e503ee0a7810e813f00741b6809e81af26cc7a8409f81ae2c7c00e89c501f6179c0b5809f111e1e7c7e48f730293391c0028e931e1a04fe08d813e81f7007406b8b1f02f227142f385e301f640840a482530fa6) (ReplayFast.packedGroup 6 0x22c7f6413380063e4208ec43f010104662f381038bbe3eaa07fc203175503ee08c82d101f503f60f9883b0a92123424584c5091e0f7a068c2b904920344422815705f1026e36290f100d610a429d853306ca12bc244809b061103b62c685330391025602280ec803f0014022814f0206137c26d8177012a007a076c0b3029e14fc20581770132007a069c27f0eea06b40c040a3800601fa050c257059d00fe41484e10c72056401f814f1995020e3478600808718045a1802680830954253838f216a20cc28d87a9101a03b2001c00b05860104051804300060984041800f09a1020e130871f0d2a006400588a102420bb400782bb1626077c36980fe8007002c00380a3010608840ed83451c9e178472a800301aa13341ad400380062bd2041c0070016020c00780411c9e17842e78e4d014206cc0b78a4308ce33b2050c0a31c9e1784020800f010639342e78193225e22741788071134a01a419180b50a361592041c00b0bbe028c2f2800f0082173c0c98ff91e2a3a6c0418071036605bc2098146810701a40b78413023901c61788c29221e034a021c0a30106010c15e800f00e208840a2800b014204cc07e80f5161904ce67685f501ab3e0c0158ea281433f9c1a9821080e309840058bf1048e1ad403886948087003c02085cf0106010c05082bd000e072c086821a80870af402080431ff6003c2e78fdd07a2002c74c40a18bc23c5404180a304420af42f0800f0082173c7fc80d50142092c005866305d2063416f8a411d35035633181728107010404180d5014622842ef8007001e39342f084a302663c4410a8fda8267128c0dc8fe71eea0b8c16940d5800e020c2ef80d50266003c02085cf0946177485281f3033a3fd4788852b1fe506760ce889f1ca106767f384f71fc504ce04185df00823c4c7f58fff1ff63ff459d906717be003c7ee40d58bc2020a069cc29225e2274178837f04b20d1c15440838106128c05180d311420672041cfed0146034c2f288a104b60984007800b17e2091c61481b301aa09bc09986f7010632bc6744083903a07ac119865d0842084c15080831de9084e5f0900483730994710414794863dd2069c0a301a622740208ff91e2a3fb40a3819d80160c520b7cf111fe6084c7fa4147882e181c521849d2021034e00580d31fda06cc0a340d39fda05bc25180d282df028c178912f04b209740c9816f033a1d1c154822700d2051a096c261048e2fc4099812d0e5a172443440a3800e076c72780a3037217842ef8bf104de396472984971cad096e0208ff8842b126c25f8e5683b7010472641b9828a0af402080a3001e173c00381b8837f2ef475741b98f860434724418d897e33b444c8fe70b220d4a0b9c10d04c505160208123800e393208ec2d91fca084c7f3410d824e042e1ae8cdc820f001c72540a3800e392c051810b0016041c737805f065e35041874107820e028c085800b001e126c08681451d49043624d8bf104c2091c19e82d100160104306852512b6432455d870710be44d434a849110960aec3768e9d03be18cc74d85fb1681042e00580411446041c13080a31d320fb4085848f226a2f9c3838bf1048e0b1419e831702ea3fe40df8b41039a076c44d8ffa8217048c05141078146041c020800f0b9e106a083c0410146288c7ff81070b723a62083c041070a3c4a051c00f1fd20bf400581071fb6044c13080411fba149412382d122aa219446e80a32191041e0208fdd0b9e0e447ed40e78d463892051c48f11921bca020c00b020e0104039c2f10a960852020c00f020e271403981070016064c085828117e2001c130826f048e0af402085eb01de041c19c800b008a12840738bf104de001c05184dd031a2d040ef911308b22d9c89a848f023a04344708068823b3fdc74b81731fdd0436086811d04b6394208ece9d1d460f3c752410da01e096c74f40a3820e0ce400580450942039c5f8826f04c2001c0c982a90372028c1b784910da62d0403486250c020e8c7298e4b084a0bbc14387ee80833f9c7f182e31fb63fa4089811d080235bc25784c51e8e12340868040857b001c1be4281a03e40747f28ff31d4200b41f690090bbe405c22f811d084a0af439985670b0a1314221852d0bf2314212dc02d07a2322c2eb410b800e178472740a384c2091c1758bf10672042c154828106de2d041bc84910da6096c312820d014618042468017021a01e2039c107138a01cc0058fdf036a3c5474d8fed070b0fb41414073820e271400585df01de001c70985dd070620ec0f9807307da392a1c1cfe31fb6044c28b436f83720aa40c8837903d50ce612e82e4831b06340df82e502e90b3e3848605059d041e0038e311c9e041c00585df1c26394c01585170a21046e08d8489091a123c28d80ad086a2b1a083c00b06de0ce40838e5886fb177c727436f9c6200ac7094073871e123c61880731c950d5e149835686bf122c2c2865a86af0bac12442c3800e0b0a1a9c7351d290d3e2f285df20150b0e1618345801e39221a0c4e102050cc631c8eda831f3a940158f84822714747ed40b58e0a02d408940ff8e3e006415d8b13150e063c34a850f0976172c2b5846b0c9203fa15dc5f905750c3e78f83451e2102e678980b91dd50b0e709830f05860db472583310c160ce61fc8e4e85df0fb46c442c385de)) (q (ReplayFast.packedGroup 6 0x884178912f022a3e9c7d8814700e2146c0b78ec902aa1c1c03d816b15b6047a0b5c847109a20c484e87cb18723c0203dcfbd1d1601ec7e2415f8002228400182211156089c08a8fa71f62093c764851b02de10ac08fcf07023e3f1208ac89d225e0afc1788d830e061c84391826d022a002c250411585e20452000c2f1189a152c000870280e7057c111800b00e5057e44e912f057e0bc40b781550e3e1c8c0de415581621aec37f40e580160592046c4cf054101767e780030bc63e8a017c009001a00bc1f3808d096a01742b68e4a80bb321c14f8e4a805f2ea425a8397074628e4006808d098a00bc1d58363008a06cc2f8402f975228e42ca84b5072e141c07284eb011a00bc36f82fb0712114c02e876d096a00340468069072e0e8c6cc8ba881cb2ea425a839714720024072804506c60eac72740e5975212d41cb850714721654046802f0dbe1554072856f155d039601786df096a28e42498380811b00bc36f815e805f00bc04685e32019023618f8fb5005f0c7c017808d048e05aa017c08d02d6039425a8cc51eee00bc0a940e5896a25d2046c00d06da12d4662800f147212241de853d011a083c02e834b00fa20a41908fa702aa35f2046c00f06da12d41cb83bd05c2023451c80e500fa331429e834b10520c841f3851b1f4e06cc14f432180960804112431f831a002472c431b81ba0ac4724425d84ba08fa18ac1cd03910ab612581c8843b3bf47d78573101a22546bb8d7304a21a24157823f03120ab410e832903a21fb2187c6b1042a0cb40c4430b84b611241b68fa682f7096c406836d1f6a38e421d817a82530c2c09443099f523ec424c8126815b126c05641558066249a08bc53f02aa045a032c065184d0156032805485af019416b42fd80ca157a086c065021907d603281f48507019414142f780ca191a17ac0650be9094e0328252825f019409740f780ca03da177c065078d0bb603283d085d3019421b422980ca08a20b6c06502d90b960328c3285bf0194376412780ca049a16dc0650eed0b560328cf285a7019455e42c380ca1a0a160c0650c35047e032811e856f019444d42b180ca3682157c06506a90a9e03282da854b019466e42a180ca226214fc06519850a6e0328ca0852f019464e428f80ca0f5a142c0650c410a0603286f082730194321412b80ca423a094c139008f112c1a68405066a011c095833b02ee04a406b413980ca10146ac834d0c6a04e47b7800d0bba1af474681391d1d0996032859684c72a1c338805684c3019427e425d80ca10ca12dc0650fa507ae25381ea84b300ac0a9416580ca093c676410f822a0594087425780ca34aa036c06500d90956032881e832f01940cb403d867e00f417a408580ca0212126c0651009091e03284a8845f0194142422b80ca224210dc065097d028624e80a0842b4204109c065111d08468a186cb05ca2274396420580ca0b020fec0650bb9042e032810b1b4107ae12a82ce83b7019415341cb83960efc76a8e1b0bbe3b6428b800500d1072e70d80051da227140e38152825b27bc5cb86d881f32fc413082e50bc60a5c147812d01f210220e4c065056d065603284e682d705ac2f181951dca01943e981c90c2a131463284491d8107261b68ed0832b179c0b5c06519da06341b6891d1d95054e0328cec8297003c7d24147891e006459a41439ed61c447434129875a0a9208cc4db1052188c28c40f5801e0072079c0770c3e0142077c2bf1655035e20284ad072d00de0018036800300042b3848a81a7136c0654001891612342c2800080cb050c0c6831f01de051c0a180f502521f0c03289c5056101962f0815300ca035c2a8829f01a600ac002822a80cb17840a98065039205aa032c0050456000c08c80650296154c0ca4065800a08ac015806501e606544b687a50236131426f8c9b055e379a0e4c005045600ac00181190b5609440ca41298bbe03d208cc5df0b3103d607a85e5025103d60a181930bd608bc72780ef028603d44e28f7b000a3f3c805900d05ee3a6a07ac0ef0286271407a8f4d000a271478a8f7b1d3625b43d2811b09be136c19940f581ea3dec80580d300560aca07acf7b2016154476a40ef81de05bc51740ef81de051c1c38119032a03d40a985e10251065678c86091e3d051e0ca814701df05bc0774147832a07243e18e591c9239343028e51080a00348788e13028e386a0e4c00902de0a6a0cac1950f86002414d41958636065430281c91ca239241a681391c9d0726004841c832b39640048fe8830b001c00e4143832a050c0e4801d06da050c2f385e30251021e00e8051076a14cc29d858d0a160cdc00285e707b6178c0c28053010e009a0c2c62b0c5e0c840c241c9800e30140a1419582860724305819483932bcc0a1c1031c72050c0dcc0091f49050e7d7860b1f4e28fc0a181b586da3ea20a1ca3f08ee0e1c7d786031f5a050c3058fa7000a1f6c74381b50c223b220dacfaf0c163e9c77e8a49084200147438a3f08ee0e1c3018fad02861f6c31387111e7e07f47b541ad803a3e220cec021000603720c6c021014506062ef900c82e70b54126823e82df177c2cf811882b318341024147805218720a2c2111f65046620e85df1ff20d3c0a281190bbe051c00180211f2d051e0da80f51e29051608c80030bbe01fc01085f5201a) (ReplayFast.packedGroup 6 0xdb40f480190062042406e8007052e096c86d880d1caa38cc35c874f1c52039c7134141803200c42f54109847605fc03b8033021104be006852e80670064018806d000603740108033201609e40a9826103d2401c7f69009201a0b34200840b000a15c2019c01900060374018812f006600d4173412f82a60354019c2431e2900c600c80310006037401080331ef616ec01ec02102d6063c0a9403380da17a4270823b09ca053c422844506820a740098079007a08341b9910e806300642f48faa8033059400180dd003200c412b806d004207f412d883b101a04bc72c80331c9607a4718843b1c4100ce0368425006615b41ce8e310282139472b412f84ae0014097817300bd04be0368005004207a4097816b031d05ce12185e10a8d04be036800503d204ba0b5c25b101a076c21d8e6e825f07f43d3806d1dea06d4128824304de0dd406a403182ca000c06e806d0032394c0028e9f03b60bf47bf81e91fe100660b2800301ba006412b803104f63b62034c0051ca500c6018801b00da02bc23b806901b707e421881fd04b60a5c0428197025e20ec406876f04f209d413881a70eb6324c1ce82f7074e162c26b887710861e4447b817301b501a60368ed11c3600140e38eaf0a92090c1984031877e0934018849f00d105962f1814b97760374084c109022b01c47d382fd1d0d042603681091d9207a47b5817b1df9042671c8005090e093200cc5e3003204240368fa5001a3a1c12d81530e22093c0f48f6a8213006408a810901ba0084036803f03d2043e0d08e310d720a9a01fc06d004200fc0d0810f1cad006608a8e1b022a00647248257048e0b0c0148e4b1c6205e47094019821203742f180191f4a04a410e40198bc6006208ac0090bc63e9408a8009000a0b6412b4115822a0014036800904ae044c0f48352822b178c0dc41098006178c0a541078a123daa036c23b00da01dc0058153021201b401581070bd219640c5806c820f0424016823b00da041c03b41099d36178c036c11504ae0454178827700060424017806d00fd042608a82f102ca09dc001807f02123c3a0b2c16504ba04540b282f1006e09dc15a816b062e063a0b5c037056a00140b542b580060ad47cf416b806e09dc0848f1f02d638c218bc16b03690ad6001816b1ed1087610e8fac855f14ec07641159c7205945dd81b900fe0db477e8115056a09747b54165855e01c40b282af85e20abc0518277021216da15dc0051cb10abe178831700060abc11d82bb01450c5e13b806d01450bee007807685e338b40ae823b05f601dc79f82f11e92076c79a800904ba3d1a188cfa706da3ed2178c2f105f7001c71642f1847601dc15682fd02b90b56022840b0fc2238416a846885c306cc0a942d589be14fc24642bf85d2025671c80051d0d007e017801f012a00420fac2bf03ea2b22160c6d10d1e1224245853f09d507d60fa85df05650afe017841c857700bc15d82bf03ea3a4a15fc2bf03ea3a1a15fc1f51cde047c73a42bb9f4a044c12b42af9f263d2411d80771f4e09dc0848f10855b028c7c4429f84ae3eb2147c37106220c5c8a181d884c73a5c0e98fee84bb08ac82a88bf1ab2152421083e70742319c093424384f2042211cc0bb002108de285828909b6033a0a0c3a30456412c14d879b052e1dbc3998279028224f432f8399027103c61cd8c8b01e108d6109908103a60fd417681890d0e0ada119c02d0a2d089e2448ca90915088e2e185d1174d083e285852c841708543f841eb8e6604e2053cfb105362fb442781eb1e0a3dc40538fba83d707ac7798eff097a3be20f5c20b03d6453c7c5420b9eda029c7db42078506387a102c2fd1f4d06360c687788243000409041e38006090a0dec02f02dd02f635882ac814b029405e41b586f60aba0d0ce55005e39220b8c17f00ed05ae16e82d48247048c7ca415f832a3e9a0aac20b0425051e6bd8212823f09dc084411584a20972087c27904c1042612882ae81eb13542f740898be605bc7cd407b89fe0224245407382a60004031cf6b008300ac7434001831a0004087807301ea01ec2f081091f6201040318fc3099a11dc0a382a080831fec1f384990082086c785410980f6063408780730bc21a2c2a68108800301ec2f18001031a3e8a087c5e300f503d603d85e3031a03d2084c5df06c103d60da807280f7063403d8faa81c73b242438152816b000c7c7407b80022ecc03b407380e20592031c18d00c5015e02b840f04c5018e000800f00ee04240a9800d049d00661028fa68003000403985e7075203d2000c001113a44bc15f822105e2018c08a851f0dfe0d2403d80b10632081c119826d150e0aec00c40b18c6218b4236909480f744bc178889d057e018c28f86ff0692000400e807b02de02c203dc89d225e0afc0f1806300f61cfc2ed823504d901ee0008063003a03740108071800a38e2031c00b185222840018001113a44bc15f824b04420bc4031835702e21e8c0ba8fa7022a3ec40a3824f0a36151469b80710cda01ea038c1df000617dc31683e70e0e01c203dc22d046e19d4221807d021d01c614782c102d63ef2031c00111420ebc614889d225e0afc178815f00e2179c2f190fb063a2f3436b800703be06bc27487210646038c1db80b50a3215140bb81a10cea018c11c40719142000c000889d0496))) (q (q (ReplayFast.packedGroup 6 0xc613785df0456412c0228031039642440344031808a00d4137808500ce000c2ef80dd04aa06a410b829721b6006c02580050656394c6588e5901ee0e9c1d281f70062392c30a84c509121234247851b06360fa42f08e5709a60ddc6c881008063012c0028e590bbe394c01a85e1009a395c018847902b90116137808500ce09540d281f1045641542ef807b00de02dc1d182e10066177c0c980450ba2170422187e10102169406184d901262ce2061c5a5091a410c2f08b38816f08ac82a80b581ee0b8c1ce40458066064c05a8671008a14b426283a1084217843f08ba70a7e0d7a022c2d5008a05dc20c853f022e044414784a0816b18042f082c505560b5416081d880df07f42ef804b138a178457080ed006202c405a8ea500de3a8a05ac033076a2714115905502c210840a981db0742035426a8f34816302d474f407b810a08ac82581fd0bbe072c143825321223fc44e280b480cf177c025804703fe00340048e130466392a011c0670b7602c406182970ede00cc00185df01ba012c12282b900f6092c0e481cd016e2e4432f80051ca6392c30a8425098a04e40118b468187012c15d40b180960aec01982490bbe178400180dd05a2091412582290392069c05880051cad02c614b90db0cfe00d430780051ca61ccc1bb8281061a358438e406780ce3a6c041800300ce3e5c74d8f7b00560932041c0031f2e27147f682e90b4d019e019824905a2091412582b90006064c00d804b0c1e177c06e80b100ce0be41ac83270452072407b829703fa069c0d483a7074a1dbc86d8083039e02d406980c30bc2032a069c6bd1f09030e16981e70185032e35e8f8281870b4c39986a3050204e42ad842d0f7d02d635e8f7e810700cc2d285df00963a947098e9f0bc23a8c23c84731cea072c27883b880cf000c01985df01ba02c415c82450096020c033826d0592178412982e903963a9474f8ea3059601be23c8e7480cf020c019824905d60ae412285df0162271405a806f0bc2192c33980030bbe037402580f7052e094c17483a30ede072c7528e9f1d46180404b8067058207c447040838066092417582b9048a177c05889c5016a01bc168804b1fee3fc406185e10c963fd4339837701ee146c1d180830915030e4e28f11009600cc15c82450162000c03d826d1fe60de414181e5150902de00185df01ba092c02581c9039a4172058c0330bbe092416882450496000c02580b107fa00bc2f08e951fd23f8c7878f751fce29046458574816302c44e285df016b392c2b685171ca502c64e285df00120e0a057c5e7009601ec0d5904e81271064821865a80ef01dc27d82950c3e053c07782b901d101d6019807700962ba419c80f903be06bc0ba80750322293403d822d0c5901de17590f880eb012c01980f906722ba42f481df035e0644007807b01620d7a018c031076901361578306807f044c0a940338066308403b4033807e00cc026807f0006002c071806d02821b141578031881600c201fc033016a42a2019c0331c8e00fc7e980051d2608cc7e589c504b23dca01fc343006701d401f80330126107412680af05ba177c7bd8e4f04ba00140b340af82560d3a049c04b030100ce03a803f003200cc03680af08ee401c00d8fdf01b63b5203ac17f00ee3e8c081814a807f0024723803f00ea0e1c0258e1b048e392c2028d59021d00fe7238075070e01b405b8109007e024c08140b7805e00c48ad409382e201d617d804d014604a2026c0a301ca0ab2025c04d00fe0db40008025009600840af404b80960db400085e70bc60034035c1b31fda145c803405384da0762025c04b009b00041b6800b05c1012e03f804b00420004185836d0049012e2f4804b21f601442f185e7009a0dcc029806b033e06ec0ea405386da014c11880930c5e21d4375406b8002012c87d8051009a080452682fe809b179c02585e3044a078418e824b0492037405b80c3062a413a018c2af09b600c487889950bbe0f9c244848f024e3f7a018c04d0a360abc01884db09de0db40f4806b01a60cdc11b848901a2011c285812d091e09bc14a80dd0196037c7d882970ede07f43d3836d1f6a011c7b58fa51dfa055409f81a500e9037e244848f06da006c0fe825b045607cc86688bb01ae037c7ba8f811efe3e0c77a8d4b033202141c6820b05ae17bc1bb84d3034e06a40fb83a50602068a06fc22b1176096c866829721b61dbc0fe87a7003612242478199010a06940d381a900ea046c7878d1b1e323c7478d898b056204040fb85ef09a60e941f9870c80eb0acc19586010562197c1f383e1084201d40138e5303d6395a06bce59000a063c8aa40d386da03747ec836d1faa3f5c7b98fd303fa0ddc14b87a721b6040438381490bb2035c0e1406b8a360abc018827d0c75013628d82af0062000c003804d04fa17a471d404d8a3614ec1578031000e136c0268e470a660abc001800f000e01ac26d836d1aba08dc06885e30522077c318862d07b604f4339820d00f901360f48003001e001c035836d0bd6396c0268b4501a101ae87885e70bbe0f9c7d882071f7d00c601890f10bce26541f3806b0006001c7d882071f4901ae87883e70bbe26542f3806b047209bc11d836d03d207f412d81f3101a090411e85d9071e08bc1f8848f0746037c08c815701a5035e1d680d68063) (ReplayFast.packedGroup 6 0xc0c00a40438032005c01180451f121ac4021802f0093020c7d84045857a0052021c019002e01da00cc019000a00540fa800b001a39540218e491c420e4c71a404380463942013c0170206005200cc0150d8a10a40a6836d21e2152429d843f000a013c03e834b03e2136c00c80d104de021400b8e38803300543628429029a14ec21f854921e2013c1a584db00fa08240f880590046002c07f805b06da026c299872704d609a4192817501c2033c1378085002a1b142a4836d0136002c0118183077e005c0538310802f179c00ac04d0bc600640138015002e44bc0ce8fa7020e005c0ce8fae802f005c00a8043005e014a021c0170046395472c806b1ca1005e0048043002a005c0118003000a01141958fe105c63f6c089882e808b03740138019048a092c01181c904c603c41198e9c802f000c06e8ff11fc60ba4146401580d2017401780171ca63f8c00a81fd039603f41618f7e802f01a401b805d009a00bc2f080490396005c02580451fd2011c0028ea4809710c40fc8023089a3f9c8098047000a3a8a00bc0370046005c72c404980d200dc02e804d005e17840118071002a005e72880030032006c06e8037004e0914125824905a201346588e491cae1c4c14d814701ee0724399837701fa174c0d281a7074a0e9c02581d10502156c718852304e50056026802700320924034803700ba178415c8023000a0124570835905f20dac2d28079010213c400b801501322e9406486010cb61b440a64071805e01147f4804705763a9202ec069006e01c403a804500ba40842b980870092035a043c22b0fb201142b990cd0396063408290910d4a0bda03ac04d0bc201d400c803700e2000c013824905a24074115847906ee39543ec8f530a3611cc00281cb01660ff203ac019006e01c40118003004e01ac11587d900ba404c23c84731e9e072c0f483fc80e3008c807901b202e01ae0138019048a092c12482d1059e322c2fe406980e2008c7d680771d0e00bc7d8800f09da3bf410580dc8033013400c8e4700d60014034406b809a006403a4027809a0064013806b1f9201d60048e4680d7009c1c3804d0032058c0344061804639440238e12804f017403a808700d60374010826f009a09540d28027006a0cac07b800500970e8c11587d905361e6c72c8e570122394a013c08700d607f41378085004e0184025815b1d2a012435e8f74809701ac03a826f04aa069411587d905361e6c06e81fd0042009c02680fd01ee012c1d1825901623a947518091927a1ccc1cc86a7027604e2025c04b00f7011c73f406b810e01840388076804f009c04380539c9639240118e5101e2394a013c061004e021c021c00500ed009e04381fd1076009c1d180b4804f013403a80dd0042009c2f0806100860b1402981d90d1e0b041134053804601d406e802704de021c04281f1000a014c74e8fef0466403a029c0531fb6011c74b405384b6008412981cb05aa035c0ac802480870134011826f010e09540d2808503e20184021850b0182001427881cb02b60a1c0fc8253008e40ca013c26f0046021c12a81a503fa20ec026809100a60a2c13e806b0fea009a029c06100ea014c043804d004601ec11182a906f20b148ab407b810e01340118289025a01ec013c601004e00140638097013219e2048c3a3066e0e7c262852c810f01d406e800d00a3008c01782132102002472a80511ca1014e1b3836905220a4c0294083842a1fc477e407b818a083a03bc0231f5a3e940238e8680eb001c030806f800638e2035c1c10d9e14b2034c04d0032019e0118fd11f92011c74940618bc6013202ec5e1009901460048e130e1e3882026c04d1fbe003c06e8213210200340179009004640142d18e9a809b0acc02380232009012e0118f7c808f011c1fa8259006a013428d805d009608d4030854900a23daa030c0a31f4d01761fa82e48097013412c85e300950146011800303c6161c04e8f84809b01342454047808e013624782ec808f013438383f5008e0a140e980510f82393a028c5e30bbe03740018bba809b09640fe9073009a3e04245851b0a920b7c7f9404d84b2122c28d82df00961a64125805104b61cdc02640518d32092c31a801904b622540be80dd226a0172026c07f0006178c15e8fae80973fb42a48f7a808f20dc14b40458006008c15140338066079418983fe80670d9c2d7403186d20dc417c8ccc804700c42f38023020600c601180471f560114018800700a100c6018869d008e01140258033009a0184137829b200e1e6c80680f51e9900ce02380310066271403b822b200e41547a681dd1fd9018600280070066012c12282b9049208640f2809305f20cfc82784ff044e021c040404d808a011c0198295009a02ec57080ec809b0014019804b000e0a5427d82b9043203440f284df209e02bc3488061080500c60238b170061011e2f18031808a00c400380dc806300c40228023057e096c7d389c5000a050a018c03100463e940188090808b008c6028e38806300c42f1804b008a00c42f380dd0016011c03a806a808b00c4006804b0bce011c0fe80451fe2223474f4045845641540fe804b0062179c02385e900121dd4006817f0366151c079830503ba2bca018c02302523e9c7d585df1f5e04bc28b4023804600c47278267004600c404181db1ef5)) (q (ReplayFast.packedGroup 6 0x4c008801502fe00740008005002e007c0068e6f00523abc78a85e10031005e009801f0936042a009c009003e003400b8112800b002400f800d02a60014089825b0f52017c22082511d2e072401c80ac800b005400f817f003a0024000802300363c3c05c8005002608ac210905507423c542668b0680370054128801f02fe007411d80090002096c00880330f522034002801b015a03ec11f402382a6007c004800d05b207f40178022801300240a980251c9600342b64025803e00940048027001a388472382510056096c44a81d6805700247284027805a00ac00f802700ca0054015817f003a000400f800d00423a9474b8ea308f605bc74f402b802a05bc2cf803106a2007c6de8387005500c600f802d004a002411d801f0062395c72885ad1c3500b62f0859e803f005401b823b005a3b4c01a801e806f00547fc801502fe00747e680011e26090c054402d802a003404f8152801b0034016401b802a05fc00e80010536427460a849b05621564132845705421604279825b0f52006c6998f45104e05b412881fb035203640554035802a06c2019c01502fe007408f8000805b00542dc85d5002e00bc2db4027802e05a47ed4017870e009c24d801704362c4200bc441002d009e78880171e1d008e0df8e6e800b054401081fd000a008c14d909d04b61c442948c151cdd008e0c78774800b00840a882bb000a0a6c84e8529036d004612d80111eea1c4419540118002054c2ea8f0f00423fa46cb825b112a07f400d817f1d2a0b640088fe10142074c7f281891fbe009c12582511fce08447e4401183fa0bbc1fb8f471fce004423881350025000608a8001005a008a000c0011f5a008c012c29b0456427482a8560804700547d4400180463e940008fa7004a3ebc0fe907300760034743400180463e940068015004a3ebc0118fa51f52183c0bf86b1061e3e8c01980011f6a3bf410a81fd053606243d8879b0496091413785ed1f660a6479f808d099e0292019c60f0d620122012c01502dd008e04a80350c1e00541fa86b106120fd40e482ed08460ada000c015003a00dc7d58015006e008c00681bd003a037401280330082018c00082211f7100ce00a801d0066005401b8fa88067005401b801d0bc20512012c0370049008e00681bd0e3e070c0119099043e19cc019400180fe00f47d680011ed500f63078f6b04423e8c012802d9f4a00bc77e4025801a0c3a011c4050ff6008c1798b12804700540de81210e3e015c0e1401f8062001c00a8023003a3ecc00a801d0046007c7d38195004a005400e802317e600b400f80231f4e00c4002803d05fa3a2201ec03d01163ed201ec89d000202f2018c0230062005400e8e38806300b4011803d0062003c71e40319c860154018403d805a007c01e85e31cb500f60c38e570086231c01e861f0bc638ca021c5e31cbd00f62a08e2c805b0054011801f1c9a0054002802d1d16001c00a8205038900b600a81848047005400f8003003239347ca8005002a3a6417e8fea8033007c011802d007a001400c80551e21006600180190bfe054a00cc0210116006201ec0031c6a392c010808b1cb100b601680050f4100b6001802d00422fea016c02d1cb2392c26685250ada3732016c02d00123f6a016c4cd00123fa4089844e8047000c00f8e57000a3e7475182fd1fe9007e011801f005a3c74017c49b021900b600a9000803f008c00f802d005e00f402a8015003a3bf201ec4cd0bc6002c00380311c2238ec24d82db15720bb47d8885d1c7e2fc42ef88bb00e609bc2634031800e387a017c0150f5500b600a803705ea3934801800504b607f414d8e990f66433441d879b0e223de401680131e96135413f82c715ca02fc7fe81f1026e0472016c015084210fc1d0819b1ffa13147a5844d088a053c0f884f08027053c3f0876d03e2004c042826f0191008e00a8023005a00246588e4d0057006c015402d804600b400a8fdc805b006c6cb802b83fa009e266883b214a2fe41d08ab9090213e422885830aae04c2011ce5700123f9a00fce4f001200548058f151ff201547ef40179536000c00b8efb00423c7c14b8e210a4a212c16f80051cdd00660328ea4802f3c4c00ac015004e005c1298fed138a0b0c7bd4017802e072a00ac5df0029005e00c80430006005c00f8e8100460db402284c88047010c0018019003e3a040328f92803f010c12b802d003e010c00b8021003200540c781b321e20f9c011825b101a00bc0e9802b013a3e02017ce93024a1e147504023802a006401681b30d8a14cc878801f0086005c010802300621794096805106a6107c023822900c20acc0d283b0805b0064022802f0012384c01e802d1c9500f60178009003e395400b81d3005e002424a8e20805f011400f80430042005c00c802f007a3a547f28fe901d63f6a01ec0170032011c0f68e96805f011400f80170032044c0238e971d420fac1418e6e803f00bc025804d00da005c02180030032005400f803d00f63dd201ec04300060054017804b009a01b400f80190079013600c8066809700bc0218019002a008c0fa86c521e210fc4e285df0a660f9c20f846f00fa07c4104820304be0ffc32580cd04de07bc822848f09061fac3d381f3071e3a54787811b1ee9005e00c80231d3a005c12c8f7d008a3fbc016829e808b) (q (ReplayFast.packedGroup 2 0x240028001035a002c78a8e9b093600140048127054a0f9c1f6851b07c63fb2004c0150002048a002c5a70002178c00281331f490016000800f00fd00060048001001a004401f4001802a007c0088005001a05fc00e80010042384c725808f1cb10046002801f05ea24ea002c153002a002400f817f003a) (ReplayFast.packedGroup 0 0xa80010112000c00385e300dd000e00a8001000a000c0444005802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32626 : (runProg 6 (evenMask 217) (s32626,get4 s32626 0) p32626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h35 h50 h51 h52 h57 h66 h74 h85 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s32626 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3540,(R (R Z7671 u21 21) u85 85),(R u1 Z13 1)⟩,⟨Z1180,Z5041,Z1180,Z1180⟩,⟨Z1954,Z5679,Z1954,Z1954⟩,⟨(R Z2680 u114 114),Z6680,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3758,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1381,Z5143,Z1381,Z1381⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5862,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R (R Z6947 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R Z639 u9 9),Z4735,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1521 32),Z5254,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),(R (R Z6123 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u117 117),(R Z7217 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z894,Z4892,Z894,Z894⟩,⟨(R u96 Z1656 96),Z5401,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),(R Z6428 u52 52),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,(R (R Z7431 u21 21) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z185,Z3616,(R (R Z7687 u21 21) u85 85),Z185⟩,⟨(R u32 Z1216 32),Z5067,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R Z2759 u50 50),(R (R (R (R Z6752 u4 4) u21 21) u74 74) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z471,Z3821,Z471,Z471⟩,⟨Z1407,Z5167,Z1407,Z1407⟩,⟨Z2153,(R Z5956 u4 4),Z2153,Z2153⟩,⟨Z3006,(R (R Z6979 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z679,Z4760,Z679,Z679⟩,⟨(R u96 Z1560 96),Z5273,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2308,(R (R Z6212 u52 52) u74 74),Z2308,Z2308⟩,⟨Z3192,(R (R Z7242 u52 52) u74 74),Z3192,Z3192⟩⟩,⟨⟨(R u115 Z980 115),Z4919,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5497,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2434 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3413,(R Z7546 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z263,Z3656,Z7845,Z263⟩,⟨(R (R Z1280 u9 9) u57 57),Z5093,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2023,Z5768,Z2023,Z2023⟩,⟨Z2807,(R Z6814 u4 4),Z2807,Z2807⟩⟩,⟨⟨Z544,Z3856,Z544,Z544⟩,⟨(R u96 Z1444 96),Z5189,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2187 u74 74),(R Z6014 u4 4),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3048 u121 121),(R Z7076 u52 52),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z739,Z4791,Z739,Z739⟩,⟨(R u96 Z1601 96),Z5303,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,Z6282,Z2335,Z2335⟩,⟨Z3249,Z7325,Z3249,Z3249⟩⟩,⟨⟨Z1031,Z4950,Z1031,Z1031⟩,⟨Z1873,Z5544,Z1873,Z1873⟩,⟨(R u112 Z2473 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3441,Z7594,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z300,Z3703,Z300,Z300⟩,⟨Z1342,Z5116,Z1342,Z1342⟩,⟨(R u48 Z2050 48),Z5826,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2861 u52 52),(R (R Z6863 u4 4) u52 52),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z601,Z3874,Z601,Z601⟩,⟨Z1489,Z5224,Z1489,Z1489⟩,⟨Z2231,Z6069,Z2231,Z2231⟩,⟨Z3107,Z7150,Z3107,Z3107⟩⟩,⟨⟨Z773,Z4854,Z773,Z773⟩,⟨(R u32 Z1639 32),Z5361,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2360 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7379,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1140,Z5002,Z1140,Z1140⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5574,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6608 u52 52),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3496,(R (R Z7647 u21 21) u85 85),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3559,(R (R (R Z7675 u21 21) u52 52) u85 85),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1194,Z5049,Z1194,Z1194⟩,⟨Z1958,Z5685,Z1958,Z1958⟩,⟨(R u49 Z2692 49),Z6708,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3762,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1389,Z5147,Z1389,Z1389⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5871,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6960,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4741,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1532 32),Z5259,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),(R Z6146 u52 52),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,(R Z7224 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4904,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1723,Z5407,Z1723,Z1723⟩,⟨(R u48 Z2406 48),Z6446,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3375,(R (R Z7489 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3620,Z7725,(R u1 Z195 1)⟩,⟨(R u96 Z1229 96),Z5071,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1992,Z5730,Z1992,Z1992⟩,⟨Z2780,(R (R Z6763 u4 4) u74 74),Z2780,Z2780⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3827,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1411,Z5173,Z1411,Z1411⟩,⟨Z2159,(R Z5978 u4 4),Z2159,Z2159⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7010 u52 52),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z694,Z4764,Z694,Z694⟩,⟨(R u32 Z1573 32),Z5286,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,(R Z6226 u74 74),Z2314,Z2314⟩,⟨Z3206,(R Z7274 u74 74),Z3206,Z3206⟩⟩,⟨⟨Z991,Z4926,Z991,Z991⟩,⟨(R (R Z1844 u4 4) u52 52),Z5513,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u48 Z2456 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3420,(R (R Z7571 u21 21) u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3663,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5097,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2027,Z5777,Z2027,Z2027⟩,⟨(R u115 Z2818 115),(R (R (R Z6819 u4 4) u21 21) u85 85),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3861,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5197,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,(R Z6026 u4 4),Z2193,Z2193⟩,⟨(R Z3078 u52 52),(R (R Z7095 u21 21) u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z747,Z4799,Z747,Z747⟩,⟨(R u96 Z1605 96),Z5308,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2339,(R (R Z6302 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3253,(R (R Z7335 u21 21) u85 85),Z3253,Z3253⟩⟩,⟨⟨Z1040,Z4969,Z1040,Z1040⟩,⟨Z1885,Z5559,Z1885,Z1885⟩,⟨(R u112 Z2477 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,(R (R Z7633 u21 21) u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z314,Z3708,Z314,Z314⟩,⟨(R Z1357 u74 74),Z5130,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u112 Z2065 112),Z5833,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2866 u52 52),(R (R Z6889 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z617 u74 74),Z3878,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1502,Z5229,Z1502,Z1502⟩,⟨(R Z2239 u99 99),(R Z6080 u52 52),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3120,Z7168,Z3120,Z3120⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4864,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5374,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z6392,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3319,(R (R Z7399 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R Z1144 u85 85),Z5015,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1929,Z5582,Z1929,Z1929⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6618,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,⟨Z3503,(R (R Z7651 u21 21) u85 85),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u74 74),Z3575,(R (R Z7679 u21 21) u85 85),(R (R u66 Z87 66) u74 74)⟩,⟨Z1199,Z5058,Z1199,Z1199⟩,⟨Z1966,Z5691,Z1966,Z1966⟩,⟨Z2736,(R Z6718 u4 4),Z2736,Z2736⟩⟩,⟨⟨Z380,Z3767,Z380,Z380⟩,⟨Z1398,Z5153,Z1398,Z1398⟩,⟨Z2138,Z5883,Z2138,Z2138⟩,⟨Z2991,Z6969,Z2991,Z2991⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4745,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5263,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R Z6172 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3175,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4910,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1749,Z5422,Z1749,Z1749⟩,⟨(R u48 Z2410 48),(R (R Z6452 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,(R (R Z7502 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3639,(R Z7803 u52 52),(R u1 Z207 1)⟩,⟨(R u96 Z1241 96),Z5078,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u35 Z1996 35),Z5743,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z6781 u4 4) u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z518,Z3831,Z518,Z518⟩,⟨(R u32 Z1420 32),Z5179,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,(R (R (R Z5983 u4 4) u21 21) u85 85),Z2167,Z2167⟩,⟨Z3032,(R (R Z7047 u52 52) u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z720 u74 74),Z4769,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1577 32),Z5291,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2319,(R (R Z6246 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3211,(R (R Z7281 u52 52) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1017,Z4931,Z1017,Z1017⟩,⟨Z1863,Z5528,Z1863,Z1863⟩,⟨(R u48 Z2461 48),(R (R Z6473 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3428,(R (R Z7575 u21 21) u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z287,Z3670,Z287,Z287⟩,⟨Z1315,Z5106,Z1315,Z1315⟩,⟨(R u48 Z2035 48),Z5795,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2822,(R (R (R Z6824 u4 4) u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3866,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1466,Z5202,Z1466,Z1466⟩,⟨Z2205,Z6040,Z2205,Z2205⟩,⟨Z3092,(R (R Z7110 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z763,Z4817,Z763,Z763⟩,⟨(R u32 Z1627 32),Z5330,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2343,(R Z6328 u52 52),Z2343,Z2343⟩,⟨Z3262,(R (R Z7339 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z1113,Z4975,Z1113,Z1113⟩,⟨(R Z1892 u33 33),Z5563,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2481 112),(R Z6512 u52 52),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,(R (R Z7638 u21 21) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3715,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1362,Z5134,Z1362,Z1362⟩,⟨(R u112 Z2073 112),Z5840,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2878,(R Z6906 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z622,Z3882,Z622,Z622⟩,⟨Z1511,Z5236,Z1511,Z1511⟩,⟨(R u48 Z2243 48),Z6098,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3127 u57 57),(R Z7186 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4875,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5389,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z6400,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3323,Z7418,Z3323,Z3323⟩⟩,⟨⟨Z1148,Z5029,Z1148,Z1148⟩,⟨Z1937,Z5597,Z1937,Z1937⟩,⟨(R u115 Z2661 115),Z6640,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3510,(R (R Z7663 u21 21) u85 85),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z181 66),Z3594,(R (R Z7683 u21 21) u85 85),(R u66 Z181 66)⟩,⟨(R u32 Z1209 32),Z5062,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1971,Z5703,Z1971,Z1971⟩,⟨Z2748,(R Z6735 u4 4),Z2748,Z2748⟩⟩,⟨⟨Z386,Z3774,Z386,Z386⟩,⟨Z1402,Z5160,Z1402,Z1402⟩,⟨Z2144,(R Z5930 u52 52),Z2144,Z2144⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6975 u21 21) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z671,Z4752,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5267,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2292,Z2292⟩,⟨Z3181,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4914,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u35 Z1770 35),Z5459,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2430 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3395,(R (R Z7507 u21 21) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z255,Z3647,Z7814,Z255⟩,⟨Z1250,Z5083,Z1250,Z1250⟩,⟨Z2007,Z5749,Z2007,Z2007⟩,⟨Z2795,(R (R (R Z6806 u4 4) u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3848,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5184,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,(R Z6004 u4 4),Z2179,Z2179⟩,⟨(R u115 Z3042 115),(R Z7062 u52 52),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z735,Z4777,Z735,Z735⟩,⟨(R u32 Z1581 32),Z5298,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2330,(R Z6270 u52 52),Z2330,Z2330⟩,⟨Z3234,Z7300,Z3234,Z3234⟩⟩,⟨⟨Z1022,Z4936,Z1022,Z1022⟩,⟨(R Z1868 u99 99),Z5537,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u48 Z2468 48),(R (R Z6477 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3434,Z7581,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3680,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1335,Z5110,Z1335,Z1335⟩,⟨(R u48 Z2044 48),Z5816,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u115 Z2832 115),(R (R (R Z6828 u4 4) u21 21) u85 85),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R Z590 u4 4),Z3870,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1479,Z5211,Z1479,Z1479⟩,⟨Z2218,(R (R Z6054 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3101,(R (R Z7114 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z768,Z4842,Z768,Z768⟩,⟨(R u32 Z1632 32),Z5353,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2350 48),Z6352,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7350,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1121,Z4996,Z1121,Z1121⟩,⟨(R Z1897 u33 33),Z5568,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u112 Z2485 112),Z6552,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3467,(R (R Z7642 u21 21) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3733,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1375,Z5139,Z1375,Z1375⟩,⟨Z2084,Z5849,Z2084,Z2084⟩,⟨Z2890,Z6925,Z2890,Z2890⟩⟩,⟨⟨Z632,Z3886,Z632,Z632⟩,⟨(R Z1516 u85 85),Z5250,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2253 48),Z6116,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3141,(R Z7202 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4883,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1652 96),Z5395,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3327,(R (R Z7427 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z1167,Z5035,Z1167,Z1167⟩,⟨Z1948,Z5652,Z1948,Z1948⟩,⟨Z2671,(R Z6664 u52 52),Z2671,Z2671⟩,⟨Z3528,(R (R (R Z7667 u21 21) u52 52) u85 85),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3543,(R (R Z7672 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1184,Z5043,Z1184,Z1184⟩,⟨Z1955,Z5680,Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z6686,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨Z1383,Z5144,Z1383,Z1383⟩,⟨Z2110,Z5865,Z2110,Z2110⟩,⟨Z2959,Z6948,Z2959,Z2959⟩⟩,⟨⟨(R Z640 u9 9),Z4736,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1522 32),Z5256,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7220 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z904 u2 2),Z4899,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1657 96),Z5402,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z6434,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,(R (R Z7432 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z186,Z3617,(R Z7712 u52 52),Z186⟩,⟨(R u32 Z1218 32),Z5068,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u35 Z1984 35),Z5713,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2774,(R (R (R Z6758 u4 4) u52 52) u74 74),Z2774,Z2774⟩⟩,⟨⟨Z472,Z3823,Z472,Z472⟩,⟨Z1408,Z5168,Z1408,Z1408⟩,⟨Z2154,(R Z5958 u4 4),Z2154,Z2154⟩,⟨Z3009,(R (R Z6980 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z680,Z4761,Z680,Z680⟩,⟨(R u96 Z1561 96),Z5277,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,(R Z6214 u74 74),Z2311,Z2311⟩,⟨Z3193,(R Z7243 u74 74),Z3193,Z3193⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4920,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u112 Z2435 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3415,(R (R Z7567 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z267,Z3658,Z267,Z267⟩,⟨Z1281,Z5094,Z1281,Z1281⟩,⟨(R Z2024 u99 99),Z5770,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2808 u51 51),(R Z6816 u4 4),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z545,Z3858,Z545,Z545⟩,⟨(R u96 Z1445 96),Z5192,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2188 u74 74),(R Z6018 u4 4),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3052,Z7078,Z3052,Z3052⟩⟩,⟨⟨Z740,Z4792,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5304,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2336,Z6286,Z2336,Z2336⟩,⟨Z3250,Z7330,Z3250,Z3250⟩⟩,⟨⟨Z1034,Z4951,Z1034,Z1034⟩,⟨Z1879,Z5547,Z1879,Z1879⟩,⟨(R u112 Z2474 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,Z7595,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z308,Z3704,Z308,Z308⟩,⟨Z1348,Z5122,Z1348,Z1348⟩,⟨(R u112 Z2058 112),Z5827,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2862 u52 52),(R Z6867 u4 4),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R Z612 u74 74),Z3875,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1490 u21 21),Z5225,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2236 u99 99),Z6071,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3108,Z7156,Z3108,Z3108⟩⟩,⟨⟨Z774,Z4860,Z774,Z774⟩,⟨(R u32 Z1640 32),Z5362,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2361 48),(R Z6378 u52 52),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7381,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1141,Z5007,Z1141,Z1141⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5575,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6610,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3498,(R (R Z7648 u21 21) u85 85),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3560,(R (R (R Z7676 u21 21) u52 52) u85 85),(R u66 (R u65 Z67 65) 66)⟩,⟨(R Z1195 u85 85),Z5052,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1959,Z5686,Z1959,Z1959⟩,⟨(R u49 Z2693 49),Z6710,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z377,Z3763,Z377,Z377⟩,⟨Z1390,Z5149,Z1390,Z1390⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5872,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2984,Z6964,Z2984,Z2984⟩⟩,⟨⟨Z654,Z4742,Z654,Z654⟩,⟨(R u32 Z1533 32),Z5260,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R Z6148 u52 52),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3164,(R Z7225 u74 74),Z3164,Z3164⟩⟩,⟨⟨Z920,Z4906,Z920,Z920⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5413,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6448,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3632,Z7730,(R u1 Z199 1)⟩,⟨(R u96 Z1235 96),Z5072,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1993,Z5731,Z1993,Z1993⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6764 u4 4),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3828,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1412,Z5174,Z1412,Z1412⟩,⟨Z2162,(R Z5980 u4 4),Z2162,Z2162⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7025 u52 52),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z695,Z4766,Z695,Z695⟩,⟨(R u32 Z1574 32),Z5287,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,(R Z6230 u74 74),Z2315,Z2315⟩,⟨Z3207,(R Z7276 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4927,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1856,Z5524,Z1856,Z1856⟩,⟨(R u48 Z2457 48),(R (R (R Z6470 u21 21) u52 52) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3422,(R (R (R Z7572 u21 21) u52 52) u85 85),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3665,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1307,Z5100,Z1307,Z1307⟩,⟨(R Z2028 u99 99),Z5784,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u115 Z2819 115),(R (R (R Z6821 u4 4) u21 21) u85 85),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3862,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5198,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u35 Z2200 35),(R Z6028 u4 4),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3080,Z7099,Z3080,Z3080⟩⟩,⟨⟨Z748,Z4805,Z748,Z748⟩,⟨(R u96 Z1606 96),Z5309,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2340,(R (R Z6303 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3258,(R (R Z7336 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z1041,Z4971,Z1041,Z1041⟩,⟨Z1886,Z5560,Z1886,Z1886⟩,⟨(R u112 Z2478 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,(R (R Z7635 u21 21) u85 85),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z315,Z3710,Z315,Z315⟩,⟨(R Z1358 u74 74),Z5131,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u112 Z2067 112),Z5834,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2867,Z6899,Z2867,Z2867⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨Z1504,Z5230,Z1504,Z1504⟩,⟨(R Z2240 u99 99),Z6082,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3121,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4866,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5376,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),Z6394,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3320,(R (R Z7411 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z1145 u85 85),Z5017,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1930,Z5583,Z1930,Z1930⟩,⟨(R u115 (R Z2626 u99 99) 115),Z6622,(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩,⟨Z3505,(R (R Z7660 u21 21) u85 85),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z3579,(R (R Z7680 u21 21) u85 85),(R u66 Z178 66)⟩,⟨Z1201,Z5059,Z1201,Z1201⟩,⟨Z1967,Z5692,Z1967,Z1967⟩,⟨Z2742,(R (R (R Z6719 u4 4) u21 21) u85 85),Z2742,Z2742⟩⟩,⟨⟨Z382,Z3769,Z382,Z382⟩,⟨Z1399,Z5155,Z1399,Z1399⟩,⟨Z2140,(R Z5887 u74 74),Z2140,Z2140⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6971 u21 21) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4747,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1547 96),Z5264,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),(R Z6176 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3176,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z936,Z4911,Z936,Z936⟩,⟨(R u66 Z1753 66),Z5448,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u48 Z2411 48),(R (R Z6453 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3392,(R (R Z7504 u21 21) u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3641,Z7808,(R u1 Z212 1)⟩,⟨(R u96 Z1242 96),Z5080,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1997,Z5744,Z1997,Z1997⟩,⟨(R Z2786 u114 114),(R (R Z6787 u4 4) u52 52),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z519,Z3832,Z519,Z519⟩,⟨(R u32 Z1424 32),Z5181,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2168,(R Z5992 u4 4),Z2168,Z2168⟩,⟨(R u115 Z3033 115),(R Z7049 u74 74),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z721,Z4773,Z721,Z721⟩,⟨(R u32 Z1578 32),Z5292,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,(R (R Z6247 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3222,(R Z7284 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z1018,Z4932,Z1018,Z1018⟩,⟨(R Z1865 u99 99),Z5529,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u48 Z2462 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3430,(R (R Z7576 u21 21) u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z288,Z3672,Z288,Z288⟩,⟨Z1316,Z5107,Z1316,Z1316⟩,⟨(R u48 Z2038 48),Z5801,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2823,(R (R (R Z6825 u4 4) u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨Z565,Z3867,Z565,Z565⟩,⟨Z1472,Z5203,Z1472,Z1472⟩,⟨(R u35 Z2206 35),Z6042,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3093,(R (R Z7111 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨Z764,Z4819,Z764,Z764⟩,⟨(R u32 Z1628 32),Z5333,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2344,Z6334,Z2344,Z2344⟩,⟨Z3264,(R (R Z7340 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z1114,Z4992,Z1114,Z1114⟩,⟨(R Z1893 u33 33),Z5564,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u112 Z2482 112),Z6524,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3462,(R (R Z7639 u21 21) u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3719,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1369,Z5136,Z1369,Z1369⟩,⟨(R u112 Z2074 112),Z5841,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2879,(R Z6914 u74 74),Z2879,Z2879⟩⟩,⟨⟨Z626,Z3883,Z626,Z626⟩,⟨(R Z1513 u85 85),Z5242,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2247 48),Z6100,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3130 u57 57),(R Z7189 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4876,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5390,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3324,(R (R Z7423 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z1155,Z5030,Z1155,Z1155⟩,⟨Z1942,Z5603,Z1942,Z1942⟩,⟨(R u115 Z2662 115),Z6646,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3512,(R (R Z7664 u21 21) u85 85),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z182 66),Z3613,(R (R Z7684 u21 21) u85 85),(R u66 Z182 66)⟩,⟨(R u32 Z1210 32),Z5064,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,Z5704,Z1972,Z1972⟩,⟨Z2749,(R (R (R Z6736 u4 4) u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z403,Z3810,Z403,Z403⟩,⟨Z1403,Z5164,Z1403,Z1403⟩,⟨Z2145,Z5943,Z2145,Z2145⟩,⟨(R Z2998 u114 114),(R (R (R Z6976 u21 21) u52 52) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z676,Z4754,Z676,Z676⟩,⟨(R u96 Z1557 96),Z5269,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2295,Z2295⟩,⟨Z3182,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4915,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5473,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2431 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3397,(R (R Z7508 u21 21) u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z257,Z3649,(R Z7821 u52 52),Z257⟩,⟨Z1254,Z5086,Z1254,Z1254⟩,⟨Z2013,Z5761,Z2013,Z2013⟩,⟨Z2796,(R Z6807 u4 4),Z2796,Z2796⟩⟩,⟨⟨(R Z535 u9 9),Z3852,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1431 32),Z5185,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2184 u74 74),(R (R Z6006 u4 4) u52 52),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u115 Z3043 115),Z7064,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z736,Z4778,Z736,Z736⟩,⟨(R u32 Z1582 32),Z5299,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,(R Z6272 u52 52),Z2332,Z2332⟩,⟨Z3235,(R Z7301 u52 52),Z3235,Z3235⟩⟩,⟨⟨Z1023,Z4940,Z1023,Z1023⟩,⟨(R Z1869 u99 99),Z5540,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u48 Z2469 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3436,Z7583,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3697,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1337,Z5111,Z1337,Z1337⟩,⟨(R u48 Z2045 48),Z5817,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2833,(R (R Z6833 u4 4) u52 52),Z2833,Z2833⟩⟩,⟨⟨(R Z591 u4 4),Z3871,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1482,Z5213,Z1482,Z1482⟩,⟨Z2219,(R (R Z6055 u21 21) u85 85),Z2219,Z2219⟩,⟨Z3103,(R (R Z7116 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z770,Z4843,Z770,Z770⟩,⟨(R u32 Z1633 32),Z5356,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7360,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1134,Z4998,Z1134,Z1134⟩,⟨Z1899,Z5570,Z1899,Z1899⟩,⟨(R u112 Z2487 112),Z6554,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,(R (R Z7644 u21 21) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3735,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1376,Z5140,Z1376,Z1376⟩,⟨(R (R Z2104 u33 33) u57 57),Z5852,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2891,(R Z6926 u52 52),Z2891,Z2891⟩⟩,⟨⟨Z633,Z4509,Z633,Z633⟩,⟨(R Z1517 u85 85),Z5251,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2254 48),Z6118,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4885,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1653 96),Z5396,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z6412,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3328,(R (R (R Z7428 u21 21) u52 52) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1168,Z5036,Z1168,Z1168⟩,⟨Z1950,Z5658,Z1950,Z1950⟩,⟨Z2672,(R Z6668 u52 52),Z2672,Z2672⟩,⟨Z3531,(R (R Z7668 u21 21) u85 85),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3553,(R (R (R Z7673 u21 21) u52 52) u85 85),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1191,Z5045,Z1191,Z1191⟩,⟨Z1956,Z5681,Z1956,Z1956⟩,⟨(R u49 Z2686 49),Z6692,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z356,Z3760,Z356,Z356⟩,⟨Z1385,Z5145,Z1385,Z1385⟩,⟨(R (R Z2130 u97 97) u121 121),Z5868,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2962,Z6956,Z2962,Z2962⟩⟩,⟨⟨(R Z641 u9 9),Z4737,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1523 32),Z5257,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6138,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7222 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4900,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5404,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z6436,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,(R (R Z7433 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3618,Z7717,Z187⟩,⟨(R u32 Z1219 32),Z5069,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u35 Z1989 35),Z5720,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2775,(R (R Z6760 u4 4) u74 74),Z2775,Z2775⟩⟩,⟨⟨Z475,Z3825,Z475,Z475⟩,⟨Z1409,Z5170,Z1409,Z1409⟩,⟨Z2155,(R (R Z5964 u4 4) u74 74),Z2155,Z2155⟩,⟨Z3018,(R (R Z6981 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z688,Z4762,Z688,Z688⟩,⟨Z1570,Z5280,Z1570,Z1570⟩,⟨Z2312,(R Z6216 u74 74),Z2312,Z2312⟩,⟨Z3202,(R Z7246 u74 74),Z3202,Z3202⟩⟩,⟨⟨Z989,Z4921,Z989,Z989⟩,⟨(R u35 Z1819 35),Z5505,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u112 Z2436 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3417,(R (R Z7568 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3660,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5095,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R Z2025 u99 99),Z5772,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z2810 u51 51),(R Z6817 u4 4),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z548,Z3859,Z548,Z548⟩,⟨(R u96 Z1446 96),Z5194,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,(R Z6020 u4 4),Z2189,Z2189⟩,⟨Z3075,Z7080,Z3075,Z3075⟩⟩,⟨⟨Z742,Z4793,Z742,Z742⟩,⟨(R u96 Z1603 96),Z5305,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2337,Z6298,Z2337,Z2337⟩,⟨Z3251,(R (R Z7332 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z1036,Z4957,Z1036,Z1036⟩,⟨Z1880,Z5549,Z1880,Z1880⟩,⟨(R u112 Z2475 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3446,Z7614,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z309,Z3706,Z309,Z309⟩,⟨(R Z1354 u74 74),Z5127,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u112 Z2061 112),Z5830,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2864,(R (R Z6871 u4 4) u52 52),Z2864,Z2864⟩⟩,⟨⟨(R Z614 u74 74),Z3876,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1498,Z5227,Z1498,Z1498⟩,⟨(R Z2237 u99 99),Z6074,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3109,(R Z7159 u52 52),Z3109,Z3109⟩⟩,⟨⟨Z775,Z4861,Z775,Z775⟩,⟨(R u32 Z1642 32),Z5366,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R Z6380 u52 52),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3317,(R Z7386 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R Z1142 u85 85),Z5013,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5576,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6614,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3500,(R (R Z7649 u21 21) u85 85),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3561,(R (R (R Z7677 u21 21) u52 52) u85 85),(R u66 (R u65 Z68 65) 66)⟩,⟨(R Z1196 u85 85),Z5053,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1960,Z5687,Z1960,Z1960⟩,⟨(R u49 Z2698 49),Z6712,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z378 u4 4),Z3764,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z5874 u4 4),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2985,(R Z6965 u52 52),Z2985,Z2985⟩⟩,⟨⟨Z660,Z4743,Z660,Z660⟩,⟨(R u32 Z1534 32),Z5261,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6156,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3165,Z3165⟩⟩,⟨⟨(R u66 Z923 66),Z4907,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5414,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R Z6449 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3635,Z7744,(R u1 Z201 1)⟩,⟨(R u96 Z1236 96),Z5076,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u35 Z1994 35),Z5733,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z6767 u4 4) u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3829,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z5177,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,(R (R (R Z5981 u4 4) u21 21) u85 85),Z2164,Z2164⟩,⟨(R u115 Z3030 115),Z7032,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z697,Z4767,Z697,Z697⟩,⟨(R u32 Z1575 32),Z5288,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2316,Z6240,Z2316,Z2316⟩,⟨Z3208,(R Z7277 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z4929,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1858,Z5525,Z1858,Z1858⟩,⟨(R u48 Z2458 48),(R (R (R Z6471 u21 21) u52 52) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3424,(R (R Z7573 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3666,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1312,Z5103,Z1312,Z1312⟩,⟨(R Z2029 u99 99),Z5785,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u115 Z2820 115),(R (R (R Z6822 u4 4) u21 21) u85 85),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R Z561 u73 73),Z3863,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1457 96),Z5200,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 Z2203 35),Z6030,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3081,(R (R Z7107 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z749,Z4807,Z749,Z749⟩,⟨(R u96 Z1607 96),Z5312,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,(R (R Z6304 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3260,(R (R (R Z7337 u21 21) u52 52) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z1095,Z4972,Z1095,Z1095⟩,⟨Z1887,Z5561,Z1887,Z1887⟩,⟨(R u112 Z2479 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,(R (R Z7636 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z316,Z3712,Z316,Z316⟩,⟨(R Z1359 u74 74),Z5132,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2070 112),Z5837,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2870,(R Z6903 u74 74),Z2870,Z2870⟩⟩,⟨⟨Z620,Z3880,Z620,Z620⟩,⟨Z1505,Z5233,Z1505,Z1505⟩,⟨(R Z2241 u99 99),Z6084,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3125,(R Z7181 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4868,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5378,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),Z6396,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3321,Z7413,Z3321,Z3321⟩⟩,⟨⟨(R Z1146 u85 85),Z5019,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1931,Z5585,Z1931,Z1931⟩,⟨(R u115 Z2659 115),(R Z6630 u52 52),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3506,(R (R (R Z7661 u21 21) u52 52) u85 85),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z3589,(R (R Z7681 u21 21) u85 85),(R u66 Z179 66)⟩,⟨(R u32 Z1203 32),Z5060,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1969,Z5694,Z1969,Z1969⟩,⟨Z2743,(R Z6723 u4 4),Z2743,Z2743⟩⟩,⟨⟨Z383,Z3771,Z383,Z383⟩,⟨Z1400,Z5156,Z1400,Z1400⟩,⟨Z2141,(R (R Z5907 u21 21) u85 85),Z2141,Z2141⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6972 u21 21) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4749,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5265,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),(R Z6182 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3179,(R (R (R (R Z7232 u21 21) u52 52) u74 74) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z941,Z4912,Z941,Z941⟩,⟨(R u66 Z1756 66),Z5452,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2428 112),(R (R Z6454 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3393,(R (R Z7505 u21 21) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z247,Z3642,Z7811,Z247⟩,⟨(R u96 Z1245 96),Z5081,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2001,Z5745,Z2001,Z2001⟩,⟨Z2787,(R (R (R Z6794 u4 4) u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z522,Z3842,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5182,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,(R Z5998 u4 4),Z2170,Z2170⟩,⟨(R u115 Z3034 115),Z7055,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨(R Z723 u74 74),Z4774,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1579 32),Z5293,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2327,(R (R Z6248 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3228,(R (R Z7295 u21 21) u85 85),Z3228,Z3228⟩⟩,⟨⟨Z1019,Z4933,Z1019,Z1019⟩,⟨(R Z1866 u99 99),Z5531,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u48 Z2465 48),(R (R Z6475 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3432,(R (R Z7577 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z289,Z3675,Z289,Z289⟩,⟨Z1317,Z5108,Z1317,Z1317⟩,⟨(R u48 Z2039 48),Z5813,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u115 Z2830 115),(R (R (R Z6826 u4 4) u21 21) u85 85),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z568,Z3868,Z568,Z568⟩,⟨Z1473,Z5204,Z1473,Z1473⟩,⟨(R u35 Z2209 35),Z6052,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3094,(R (R (R Z7112 u21 21) u52 52) u85 85),Z3094,Z3094⟩⟩,⟨⟨Z765,Z4824,Z765,Z765⟩,⟨(R u32 Z1629 32),Z5338,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2345,Z6342,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7341 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1115,Z4994,Z1115,Z1115⟩,⟨(R Z1894 u33 33),Z5565,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u112 Z2483 112),Z6538,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3463,(R (R Z7640 u21 21) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z335,Z3722,Z335,Z335⟩,⟨Z1371,Z5137,Z1371,Z1371⟩,⟨(R u112 Z2076 112),Z5842,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2882,(R (R Z6920 u21 21) u85 85),Z2882,Z2882⟩⟩,⟨⟨Z627,Z3884,Z627,Z627⟩,⟨(R Z1514 u85 85),Z5247,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2248 48),(R Z6104 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3131 u57 57),(R (R (R Z7190 u21 21) u74 74) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4877,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5391,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3325,(R (R Z7424 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z1165,Z5032,Z1165,Z1165⟩,⟨Z1943,Z5624,Z1943,Z1943⟩,⟨(R u115 Z2663 115),(R Z6656 u52 52),(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3514,(R (R Z7665 u21 21) u85 85),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z183 66),Z3614,(R (R Z7685 u21 21) u85 85),(R u66 Z183 66)⟩,⟨(R u32 Z1212 32),Z5065,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1974,Z5706,Z1974,Z1974⟩,⟨Z2750,(R (R Z6748 u4 4) u74 74),Z2750,Z2750⟩⟩,⟨⟨Z404,Z3813,Z404,Z404⟩,⟨Z1405,Z5165,Z1405,Z1405⟩,⟨Z2146,Z5951,Z2146,Z2146⟩,⟨Z2999,(R (R Z6977 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z677,Z4757,Z677,Z677⟩,⟨(R u96 Z1558 96),Z5270,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2302,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2302,Z2302⟩,⟨Z3184,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z967,Z4916,Z967,Z967⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5480,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2432 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3399,(R (R Z7510 u21 21) u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z261,Z3651,Z7828,Z261⟩,⟨(R (R Z1278 u9 9) u57 57),Z5087,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2018,Z5764,Z2018,Z2018⟩,⟨Z2797,(R Z6808 u4 4),Z2797,Z2797⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3854,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5186,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2185 u74 74),(R (R Z6008 u4 4) u52 52),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3044,(R (R Z7070 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z737,Z4779,Z737,Z737⟩,⟨(R u96 Z1599 96),Z5301,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,Z6274,Z2333,Z2333⟩,⟨Z3236,(R (R Z7308 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z1025,Z4946,Z1025,Z1025⟩,⟨Z1870,Z5541,Z1870,Z1870⟩,⟨(R u48 Z2471 48),(R (R Z6479 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,Z7590,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z293,Z3699,Z293,Z293⟩,⟨Z1338,Z5113,Z1338,Z1338⟩,⟨(R u48 Z2047 48),Z5819,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2837 u117 117),(R (R Z6842 u4 4) u52 52),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z599,Z3872,Z599,Z599⟩,⟨Z1485,Z5217,Z1485,Z1485⟩,⟨Z2225,(R (R Z6056 u21 21) u85 85),Z2225,Z2225⟩,⟨Z3104,(R (R Z7117 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨Z771,Z4847,Z771,Z771⟩,⟨(R u32 Z1636 32),Z5357,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7373,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1137,Z5000,Z1137,Z1137⟩,⟨(R (R Z1918 u97 97) u117 117),Z5571,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6602,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3493,(R (R Z7645 u21 21) u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3738,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1378,Z5141,Z1378,Z1378⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5858,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2892,Z6933,Z2892,Z2892⟩⟩,⟨⟨Z634,Z4733,Z634,Z634⟩,⟨(R Z1518 u85 85),Z5252,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2255 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4887,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1654 96),Z5397,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z6418,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3331,(R (R Z7429 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R Z1172 u21 21),Z5038,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1951,Z5670,Z1951,Z1951⟩,⟨Z2673,(R Z6670 u52 52),Z2673,Z2673⟩,⟨Z3533,(R (R Z7669 u21 21) u85 85),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3555,(R (R (R Z7674 u21 21) u52 52) u85 85),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1193,Z5046,Z1193,Z1193⟩,⟨Z1957,Z5683,Z1957,Z1957⟩,⟨(R u49 Z2687 49),Z6702,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z374 u4 4),Z3761,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1388,Z5146,Z1388,Z1388⟩,⟨(R (R Z2131 u73 73) u97 97),Z5870,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2965,(R (R Z6959 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R Z643 u9 9),Z4739,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1531 32),Z5258,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6142,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R Z7223 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4903,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1712,Z5406,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z6440,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3372,Z7472,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3619,Z7724,(R Z192 u67 67)⟩,⟨(R u32 Z1221 32),Z5070,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u35 Z1990 35),Z5727,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2776,(R (R Z6762 u4 4) u74 74),Z2776,Z2776⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3826,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1410,Z5172,Z1410,Z1410⟩,⟨Z2156,(R Z5970 u4 4),Z2156,Z2156⟩,⟨(R (R Z3021 u51 51) u57 57),Z6989,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z692,Z4763,Z692,Z692⟩,⟨Z1572,Z5285,Z1572,Z1572⟩,⟨Z2313,(R Z6224 u74 74),Z2313,Z2313⟩,⟨Z3205,(R Z7267 u74 74),Z3205,Z3205⟩⟩,⟨⟨Z990,Z4923,Z990,Z990⟩,⟨(R u35 Z1820 35),Z5508,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2437 112),(R (R Z6467 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3418,(R (R Z7570 u21 21) u85 85),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3661,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5096,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R Z2026 u99 99),Z5775,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R Z2813 u51 51),(R (R (R Z6818 u4 4) u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z557,Z3860,Z557,Z557⟩,⟨(R u96 Z1450 96),Z5196,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u35 Z2191 35),(R Z6022 u4 4),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R Z3077 u52 52),(R (R Z7083 u21 21) u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z745,Z4797,Z745,Z745⟩,⟨(R u96 Z1604 96),Z5306,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,(R (R Z6301 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3252,(R (R Z7333 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z1037,Z4960,Z1037,Z1037⟩,⟨Z1881,Z5558,Z1881,Z1881⟩,⟨(R u112 Z2476 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3447,Z7615,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z310,Z3707,Z310,Z310⟩,⟨(R Z1356 u74 74),Z5128,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2064 112),Z5831,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2865 u52 52),(R (R Z6872 u4 4) u52 52),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z616,Z3877,Z616,Z616⟩,⟨Z1499,Z5228,Z1499,Z1499⟩,⟨Z2238,Z6076,Z2238,Z2238⟩,⟨Z3115,(R Z7161 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z777,Z4862,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5368,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),Z6388,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3318,Z7394,Z3318,Z3318⟩⟩,⟨⟨(R Z1143 u85 85),Z5014,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1924,Z5577,Z1924,Z1924⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6616,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,⟨Z3501,(R (R Z7650 u21 21) u85 85),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3572,(R (R Z7678 u21 21) u85 85),(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1198 u85 85),Z5056,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1962,Z5689,Z1962,Z1962⟩,⟨Z2734,(R Z6715 u4 4),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u4 4),Z3765,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1397,Z5151,Z1397,Z1397⟩,⟨Z2136,Z5879,Z2136,Z2136⟩,⟨Z2988,Z6967,Z2988,Z2988⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4744,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5262,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z6162,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3166,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R u66 Z926 66),Z4909,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5417,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,(R (R Z7501 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3637,(R Z7755 u52 52),(R u1 Z205 1)⟩,⟨(R u96 Z1238 96),Z5077,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u35 Z1995 35),Z5738,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6773 u4 4) u52 52),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨(R u32 Z1419 32),Z5178,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,(R (R (R Z5982 u4 4) u21 21) u85 85),Z2165,Z2165⟩,⟨Z3031,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z706,Z4768,Z706,Z706⟩,⟨(R u32 Z1576 32),Z5289,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2318,(R (R Z6245 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3210,(R (R Z7279 u52 52) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1016,Z4930,Z1016,Z1016⟩,⟨Z1860,Z5526,Z1860,Z1860⟩,⟨(R u48 Z2460 48),(R (R (R Z6472 u21 21) u52 52) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3427,(R (R Z7574 u21 21) u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3668,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1313,Z5104,Z1313,Z1313⟩,⟨Z2030,Z5788,Z2030,Z2030⟩,⟨Z2821,(R (R (R (R Z6823 u4 4) u21 21) u52 52) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3864,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5201,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u35 Z2204 35),(R Z6034 u74 74),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3086,(R (R Z7108 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨Z761,Z4816,Z761,Z761⟩,⟨(R u96 Z1608 96),Z5328,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2342,Z6318,Z2342,Z2342⟩,⟨Z3261,(R (R Z7338 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z1112,Z4973,Z1112,Z1112⟩,⟨Z1891,Z5562,Z1891,Z1891⟩,⟨(R u112 Z2480 112),(R Z6510 u52 52),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3458,(R (R (R Z7637 u21 21) u52 52) u85 85),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z320,Z3713,Z320,Z320⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z5839,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2872,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z621,Z3881,Z621,Z621⟩,⟨Z1508,Z5234,Z1508,Z1508⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨(R Z3126 u57 57),(R (R Z7182 u52 52) u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4870,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5380,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z6398,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R Z7417 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z1147,Z5028,Z1147,Z1147⟩,⟨Z1934,Z5586,Z1934,Z1934⟩,⟨(R u115 Z2660 115),(R Z6632 u52 52),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3509,(R (R Z7662 u21 21) u85 85),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z180 66),Z3593,(R (R Z7682 u21 21) u85 85),(R u66 Z180 66)⟩,⟨(R u32 Z1206 32),Z5061,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1970,Z5697,Z1970,Z1970⟩,⟨Z2744,(R (R Z6725 u4 4) u52 52),Z2744,Z2744⟩⟩,⟨⟨Z385,Z3773,Z385,Z385⟩,⟨Z1401,Z5157,Z1401,Z1401⟩,⟨Z2143,Z5923,Z2143,Z2143⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6974 u21 21) u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4751,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5266,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3180,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4913,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5453,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2429 112),(R (R Z6455 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3394,(R (R (R Z7506 u21 21) u52 52) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z250,Z3644,Z7813,Z250⟩,⟨(R u96 Z1247 96),Z5082,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2006,Z5746,Z2006,Z2006⟩,⟨Z2789,(R (R Z6800 u4 4) u52 52),Z2789,Z2789⟩⟩,⟨⟨Z531,Z3847,Z531,Z531⟩,⟨(R u32 Z1426 32),Z5183,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,(R Z6002 u4 4),Z2176,Z2176⟩,⟨Z3035,(R (R Z7056 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z724,Z4775,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5294,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2328,Z6262,Z2328,Z2328⟩,⟨Z3233,Z7297,Z3233,Z3233⟩⟩,⟨⟨Z1021,Z4935,Z1021,Z1021⟩,⟨(R Z1867 u99 99),Z5534,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u48 Z2466 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,Z7578,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3677,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨(R u48 Z2041 48),Z5815,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u115 Z2831 115),(R (R (R Z6827 u4 4) u21 21) u85 85),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z588,Z3869,Z588,Z588⟩,⟨Z1476,Z5206,Z1476,Z1476⟩,⟨Z2212,(R (R Z6053 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3100,(R (R Z7113 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z767,Z4831,Z767,Z767⟩,⟨(R u32 Z1630 32),Z5339,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2349 48),Z6348,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7342 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1119 u21 21),Z4995,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1896 u33 33),Z5566,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u112 Z2484 112),(R Z6548 u52 52),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,(R (R Z7641 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z346,Z3724,Z346,Z346⟩,⟨Z1374,Z5138,Z1374,Z1374⟩,⟨Z2083,Z5848,Z2083,Z2083⟩,⟨Z2888,Z6922,Z2888,Z2888⟩⟩,⟨⟨Z628,Z3885,Z628,Z628⟩,⟨Z1515,Z5248,Z1515,Z1515⟩,⟨(R u48 Z2249 48),Z6110,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3135,(R Z7200 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4881,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5393,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R (R Z6403 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3326,(R (R Z7426 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z1166,Z5034,Z1166,Z1166⟩,⟨Z1946,Z5649,Z1946,Z1946⟩,⟨(R u115 Z2664 115),(R Z6660 u52 52),(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3515,(R (R Z7666 u21 21) u85 85),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3615,(R (R Z7686 u21 21) u85 85),Z184⟩,⟨(R u32 Z1215 32),Z5066,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1976,Z5707,Z1976,Z1976⟩,⟨Z2754,(R (R Z6751 u4 4) u74 74),Z2754,Z2754⟩⟩,⟨⟨Z405,Z3820,Z405,Z405⟩,⟨Z1406,Z5166,Z1406,Z1406⟩,⟨Z2151,(R Z5954 u4 4),Z2151,Z2151⟩,⟨Z3005,(R (R Z6978 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z678,Z4758,Z678,Z678⟩,⟨(R u96 Z1559 96),Z5272,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,(R Z6202 u74 74),Z2305,Z2305⟩,⟨Z3189,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R u115 Z971 115),Z4917,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5488,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2433 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3412,(R (R Z7511 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z262,Z3654,Z7831,Z262⟩,⟨(R (R Z1279 u9 9) u57 57),Z5091,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2019,Z5766,Z2019,Z2019⟩,⟨Z2801,(R Z6813 u4 4),Z2801,Z2801⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3855,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5188,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2186 u74 74),(R Z6012 u4 4),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u115 Z3045 115),Z7074,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z738,Z4789,Z738,Z738⟩,⟨(R u96 Z1600 96),Z5302,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,Z6278,Z2334,Z2334⟩,⟨Z3248,(R (R Z7320 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z1028,Z4948,Z1028,Z1028⟩,⟨Z1871,Z5543,Z1871,Z1871⟩,⟨(R u112 Z2472 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3439,(R Z7591 u52 52),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3701,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1340,Z5114,Z1340,Z1340⟩,⟨(R u48 Z2048 48),Z5824,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,(R (R Z6857 u4 4) u52 52),Z2840,Z2840⟩⟩,⟨⟨Z600,Z3873,Z600,Z600⟩,⟨(R Z1488 u21 21),Z5220,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2228,Z6062,Z2228,Z2228⟩,⟨Z3105,Z7145,Z3105,Z3105⟩⟩,⟨⟨Z772,Z4848,Z772,Z772⟩,⟨(R u32 Z1638 32),Z5359,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2359 48),(R (R Z6355 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7376,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1139,Z5001,Z1139,Z1139⟩,⟨(R (R Z1919 u69 69) u97 97),Z5573,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z6606 u52 52),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3495,(R (R (R Z7646 u21 21) u52 52) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3756,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1380,Z5142,Z1380,Z1380⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5859,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R (R Z6934 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z638,Z4734,Z638,Z638⟩,⟨(R u32 Z1520 32),Z5253,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7216 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z883,Z4888,Z883,Z883⟩,⟨(R u96 Z1655 96),Z5399,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,(R Z6426 u52 52),Z2401,Z2401⟩,⟨Z3333,(R (R Z7430 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z1173,Z5040,Z1173,Z1173⟩,⟨Z1953,Z5671,Z1953,Z1953⟩,⟨Z2674,(R Z6672 u52 52),Z2674,Z2674⟩,⟨Z3536,(R (R Z7670 u21 21) u85 85),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32626 ok32626)
