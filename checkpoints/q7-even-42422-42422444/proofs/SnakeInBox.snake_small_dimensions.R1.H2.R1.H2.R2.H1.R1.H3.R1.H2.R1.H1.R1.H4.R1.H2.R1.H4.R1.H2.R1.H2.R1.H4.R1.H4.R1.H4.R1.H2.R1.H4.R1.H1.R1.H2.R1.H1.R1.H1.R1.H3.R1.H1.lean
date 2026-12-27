import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s40753 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3375389) (lf 6272631653468280750094) (lf 2113540)) (node (lf 8191210140627843104918) (lf 5829873772398985314328) (lf 1126008766681956422) (lf 8191210140627843104918)) (node (lf 4228341815) (lf 7822320299542938452008) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 10805493780) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3457357) (lf 966676) (lf 13624254603)) (node (lf 101716168319113) (lf 7600869289869380583448) (lf 101716168319113) (lf 101716168319113)) (node (lf 7896134315035445444742) (lf 9150666020136072118318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9445732885817342951584) (lf 1157536166049300518) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175854093) (lf 3473789) (lf 91269800181786) (lf 26939175854093)) (node (lf 105015105872015) (lf 7895963154052764991516) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480378728646) (lf 8855401038958056620110) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104933028053) (lf 141301337931858) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 972878685320454280) (lf 7379409277394614468624) (lf 11141038118) (lf 972878685320454280)) (node (lf 3825655849) (lf 7895963155152276619294) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907479) (lf 765700456734605324) (lf 65427317907479) (lf 65427317907479)) (node (lf 115457138711701987074490430) (lf 74774710435848) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 9530359822) (lf 11074084997)) (node (lf 3557105701) (lf 6420178589958019465240) (lf 3557105701) (lf 3557105701)) (node (lf 12819292319) (lf 9371909852132142661672) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1157540563022135318) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887797121271134789636) (lf 3318163) (lf 7919747092) (lf 9887797121271134789636)) (node (lf 129205167055019) (lf 8043618169236979400728) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 8855364996966898057270) (lf 1663051) (lf 1663051)) (node (lf 16712081577) (lf 909820594022334506) (lf 16712081577) (lf 16712081577))) (node (node (lf 7674638256168252850316) (lf 878294296917508126) (lf 7453376403172240179226) (lf 7674638256168252850316)) (node (lf 7583703081) (lf 8043591149838238384156) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 9298140915524447191126) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 7748263089678137262088) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776331) (lf 6420241635954756255760) (lf 7453376411968333201450) (lf 102815008776331)) (node (lf 16711622825) (lf 7600869293167915466782) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 725162012908371982) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 76973732954124) (lf 3195139) (lf 3195139)))) (node (node (node (lf 22541129293829) (lf 3391797) (lf 891795194289242132) (lf 22541129293829)) (node (lf 1324087980348211239) (lf 6715371531134182948888) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564861) (lf 7600869301964008489006) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 945844442769276954) (lf 14967070927) (lf 14967070927))) (node (node (lf 6346382602072256233604) (lf 3342703) (lf 747680009434742806) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 9371873814539030609944) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 8043681238323460374586) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772262573) (lf 14093533217) (lf 15772262573) (lf 15772262573))) (node (node (lf 47832447000599) (lf 6420151563962208682000) (lf 93469494558756) (lf 47832447000599)) (node (lf 1523892) (lf 7822320292945868685340) (lf 1523892) (lf 1523892)) (node (lf 185823505596499) (lf 725157614459142152) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702429936701104186) (lf 82472499068936) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 33537050976269) (lf 7896026197850478526480) (lf 1125993373519233066) (lf 33537050976269)) (node (lf 12819325099) (lf 8043699237328807100446) (lf 12819325099) (lf 12819325099)) (node (lf 14564270233) (lf 1157540562485264398) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 115458116829196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 891803990382395412) (lf 92919001325701)) (node (lf 31338833174565) (lf 7895981166252251250712) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 7822347324439237607470) (lf 1630403) (lf 1630403)) (node (lf 663585) (lf 909817295487451172) (lf 663585) (lf 663585))) (node (node (lf 96216999387271) (lf 3424633) (lf 9002902903167637831702) (lf 96216999387271)) (node (lf 26941189349415) (lf 6715326497336932417564) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139655) (lf 9372026955618059157562) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648379043718479918) (lf 1157540566243360838) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 963870386419859607) (lf 6862891436130552741904) (lf 909817292064899108) (lf 963870386419859607)) (node (lf 34638307581975) (lf 9150566931048665137180) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007206611) (lf 88519813742600) (lf 134705007206611) (lf 134705007206611)) (node (lf 14020102025499227619388) (lf 7748398197666958622728) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 52228882915351) (lf 7896134284241535614992) (lf 16375513198) (lf 52228882915351)) (node (lf 4094074909) (lf 9372080983420424912926) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 91270269943828) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 747675606019375118) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 738668412133474318) (lf 1138823)) (node (lf 270367) (lf 6715317487938654404632) (lf 1098989367538335818) (lf 270367)) (node (lf 4228309039) (lf 9298059825442386935848) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 1157509776696098838) (lf 6241869853) (lf 6241869853))) (node (node (lf 11476885643) (lf 3195219) (lf 1098987168514752532) (lf 11476885643)) (node (lf 6789194545579406164104) (lf 7527091320773662916632) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 9372062977818008420398) (lf 1646665) (lf 1646665)) (node (lf 15705358530) (lf 141298385141798) (lf 15705358530) (lf 15705358530))) (node (node (lf 44531361882121) (lf 3383707) (lf 9002758790178584969242) (lf 44531361882121)) (node (lf 855780697969082510) (lf 6862963500321660567580) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 999913480378695822) (lf 8855419053356566134862) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138555110105300) (lf 134151224066158) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 50031738724379) (lf 8855148803294062952464) (lf 891803993067012134) (lf 50031738724379)) (node (lf 8120639541) (lf 6862963501421172195358) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 1157533965281181708) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754602934462) (lf 6272532573176966791180) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 10134560903) (lf 3506473) (lf 7748524301755060109326) (lf 10134560903)) (node (lf 10773132750418941878276) (lf 7379409281792660979736) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 17114325151) (lf 9372062974519473537064) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 141297311465494) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093899) (lf 3473761) (lf 84672461881366) (lf 112710479093899)) (node (lf 1053944578930204810) (lf 7896107267041817853976) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 181425459003467) (lf 8855392018564662329398) (lf 181425459003467) (lf 181425459003467)) (node (lf 136355549855912) (lf 93469293789226) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 29139004497941) (lf 1144021519950659638) (lf 9224263834251578359834) (lf 29139004497941)) (node (lf 11879702673) (lf 8855256896282189807644) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 9372062999808240975958) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070710125068344) (lf 6051171642093026263048) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 837756402579759242) (lf 7379481334988652527632) (lf 9224263843047671382058) (lf 837756402579759242)) (node (lf 67624059232299) (lf 7527109338470707314718) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385241) (lf 738678859104550926) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 7305604284502109274124) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 82471291109396) (lf 40133852274697)) (node (lf 100617059377319) (lf 7600815246673852039192) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105535) (lf 8855256906177794457646) (lf 2105535) (lf 2105535)) (node (lf 17114587351) (lf 1157559254988521498) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046286980775231620) (lf 3457393) (lf 7748398205363540017174) (lf 7527046286980775231620)) (node (lf 11611234469) (lf 9298122867041077215256) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458444) (lf 8043708259921224646714) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980222125) (lf 1319022) (lf 16980222125) (lf 16980222125))) (node (node (lf 1252047979033067543) (lf 7526956208386795044880) (lf 765702104525652004) (lf 1252047979033067543)) (node (lf 11363464596172608667668) (lf 8043699236229295472668) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119861130453186) (lf 725162012505718792) (lf 119861130453186) (lf 119861130453186)) (node (lf 139105067032763) (lf 84671522357256) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280084) (lf 7896044212248988041232) (lf 134153707094086) (lf 85837127663781805736280084)) (node (lf 138001528610971) (lf 8855364983772758523934) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 1157559254183215118) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244301) (lf 137448349712396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187435657) (lf 3342663) (lf 91267384262676) (lf 110511187435657)) (node (lf 10920724719606218145800) (lf 7379481339386699038744) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 47834058006599) (lf 9298086850338686091310) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 1157559255659610148) (lf 1827025) (lf 1827025))) (node (node (lf 96217938911371) (lf 3539321) (lf 9224281846451064619030) (lf 96217938911371)) (node (lf 61026049810471) (lf 7822131141761518780444) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 9298086864632337252424) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200477232) (lf 108862456643654) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 13745439023113) (lf 7895909104260166680592) (lf 9224317882944665042980) (lf 13745439023113)) (node (lf 11437260579666835849238) (lf 9372026939125384740892) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 134155184283858) (lf 1125988426656464904) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980599029) (lf 9127706632) (lf 16980599029) (lf 16980599029))) (node (node (lf 34636696838159) (lf 9371873810140984098832) (lf 137455329034356) (lf 34636696838159)) (node (lf 8389107741) (lf 7822203205952626606120) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 270356) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 78072707710990) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1089541) (lf 3490079) (lf 7453232281387094294542) (lf 1089541)) (node (lf 1319071) (lf 7600761203478323494936) (lf 1126010965705277514) (lf 1319071)) (node (lf 8523341871) (lf 9298086847040151207976) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 765700457405693974) (lf 8389369933) (lf 8389369933))) (node (node (lf 1155085) (lf 3342675) (lf 111058056986644) (lf 1155085)) (node (lf 163830319906859) (lf 8043600154838469885976) (lf 163830319906859) (lf 163830319906859)) (node (lf 1477229061658451976) (lf 9371864822732938641460) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1892519) (lf 1125991177113255974) (lf 1892519) (lf 1892519))) (node (node (lf 79724190736521) (lf 3539327) (lf 7748398207562563272730) (lf 79724190736521)) (node (lf 3288719405) (lf 7527055294175667142684) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 9150666037728258162766) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982617780) (lf 141304022384750) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1270064576834273307) (lf 6862945479326081286160) (lf 945847189132427302) (lf 1270064576834273307)) (node (lf 12416639157) (lf 7600842271570151194654) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 88520082178060) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056889) (lf 639588120282644492) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208351879) (lf 3260715) (lf 909805197973864462) (lf 11208351879)) (node (lf 99517413499013) (lf 7895918115857467949080) (lf 99517413499013) (lf 99517413499013)) (node (lf 499769) (lf 9371765739143089799212) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 1157516374034399258) (lf 6376087583) (lf 6376087583))) (node (node (lf 112709673787525) (lf 3424613) (lf 7453223278585886048278) (lf 112709673787525)) (node (lf 26941055131661) (lf 9298059816646293913624) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314784459) (lf 8855401025763917086774) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056427) (lf 141298653642794) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 963886881576763476) (lf 6272640672762163413028) (lf 46732801187861)) (node (lf 16174686381) (lf 7822257242551085383708) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 9372081016405773746266) (lf 14027399313) (lf 14027399313)) (node (lf 16711884985) (lf 675614712372822024) (lf 16711884985) (lf 16711884985))) (node (node (lf 981886983952621706) (lf 7895990169053459496976) (lf 909820591136653354) (lf 981886983952621706)) (node (lf 67623924883483) (lf 9150422816960100646942) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384981) (lf 1157518572252381198) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 738667312621846540) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152083120300036) (lf 3375425) (lf 11006148628) (lf 9740205152083120300036)) (node (lf 100617059360903) (lf 8855193843688383250456) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105533) (lf 8043618181331607306286) (lf 2105533) (lf 2105533)) (node (lf 17114587295) (lf 747687708901818404) (lf 17114587295) (lf 17114587295))) (node (node (lf 43432789811215) (lf 3211639) (lf 108861718052886) (lf 43432789811215)) (node (lf 11879686309) (lf 9298239960631389061144) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082829) (lf 8043735281518988918842) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554170245292) (lf 16375619700) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 118207768879239) (lf 8043465042451602014224) (lf 115459727441956) (lf 118207768879239)) (node (lf 16443187381) (lf 8043708243428550230044) (lf 16443187381) (lf 16443187381)) (node (lf 64327135158293) (lf 747686057956655112) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144052860663447738) (lf 7453223270889304653832) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 121506572230797) (lf 7896107262643771342864) (lf 13556891722) (lf 121506572230797)) (node (lf 138001260044443) (lf 8043735266125826129950) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626072694811) (lf 1157562552718147598) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293455) (lf 9224263826554996965388) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7379382255801213173892) (lf 3539273) (lf 945849385739436052) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 7895990173451506008088) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393167559) (lf 9298113871936450363438) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 1157562554194542628) (lf 1810641) (lf 1810641))) (node (node (lf 6420178585566483398790) (lf 3244411) (lf 6125057707475405668378) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 9150296715071022415900) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 9372081006510169096264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389599349) (lf 945866983227408458) (lf 8389599349) (lf 8389599349))) (node (node (lf 84628054252200188107210760) (lf 9297861653864642740240) (lf 93469628776486) (lf 84628054252200188107210760)) (node (lf 101717107859607) (lf 6420223629252828135454) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 76974471151628) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549853) (lf 7748524298456525225992) (lf 16980549853) (lf 16980549853))) (node (node (lf 86441664369572614550765582) (lf 9371900831738748370960) (lf 9002920943954426413126) (lf 86441664369572614550765582)) (node (lf 16980091067) (lf 7379517376979811090472) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 141300532297748) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 82472901722126) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1409392645) (lf 3162407) (lf 7748398200965493506062) (lf 1409392645)) (node (lf 1351717) (lf 9297861658262689251352) (lf 1126034055449444462) (lf 1351717)) (node (lf 12819325103) (lf 9298113868637915480104) (lf 12819325103) (lf 12819325103)) (node (lf 16980353243) (lf 1157533965952270358) (lf 16980353243) (lf 16980353243))) (node (node (lf 42334217805837) (lf 3490133) (lf 115456103563284) (lf 42334217805837)) (node (lf 96218878664843) (lf 9371765728147973521432) (lf 96218878664843) (lf 96218878664843)) (node (lf 13490512009) (lf 9298059833138968330294) (lf 13490512009) (lf 13490512009)) (node (lf 16711999689) (lf 11409563690) (lf 16711999689) (lf 16711999689))) (node (node (lf 114910844559503) (lf 878301993096364056) (lf 10335666202) (lf 114910844559503)) (node (lf 3288703017) (lf 8855220867485170778140) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 9372081009808703979598) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 1157562559563251828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194837147) (lf 7895963147455695224848) (lf 11409408042) (lf 120407194837147)) (node (lf 12416622761) (lf 9150368773764572102686) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962077846) (lf 1125988426924900364) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2105593) (lf 9395404812) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13356032135) (lf 3440941) (lf 1098956382323769358) (lf 13356032135)) (node (lf 98967322140804) (lf 9297870665461944008728) (lf 98967322140804) (lf 98967322140804)) (node (lf 1056825) (lf 7896161321232462676012) (lf 1056825) (lf 1056825)) (node (lf 8523604047) (lf 17248239642) (lf 8523604047) (lf 8523604047))) (node (node (lf 95118293049477) (lf 3244399) (lf 91269531746326) (lf 95118293049477)) (node (lf 90671650296583557193433100) (lf 7896134288639582126104) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8634058124478226456770) (lf 9298239977124063477814) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 17248600134) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981059645553156100) (lf 1144052856904466556) (lf 7748380198661611896868) (lf 10182981059645553156100)) (node (lf 12550856885) (lf 9150422815860589019164) (lf 12550856885) (lf 12550856885)) (node (lf 50033618231379) (lf 1319041) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 945830694041583624) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069845) (lf 9297942718657935556624) (lf 945849388155682858) (lf 51129237069845)) (node (lf 12685107355) (lf 7600959365160463040542) (lf 12685107355) (lf 12685107355)) (node (lf 14564368585) (lf 1157533965415399438) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 7748398199865981878284) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261111943) (lf 3506497) (lf 90167872618516) (lf 110512261111943)) (node (lf 1035923583082487942) (lf 6420241640352802766872) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1450145) (lf 7600959373956556062766) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 11007172644) (lf 761937) (lf 761937))) (node (node (lf 1216014783430656015) (lf 3309943) (lf 134150485868566) (lf 1216014783430656015)) (node (lf 11611185293) (lf 6198817663272125448220) (lf 11611185293) (lf 11611185293)) (node (lf 14027432077) (lf 8855419042361449857082) (lf 14027432077) (lf 14027432077)) (node (lf 62129856700463) (lf 17249026170) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782210711) (lf 5829873768000938803216) (lf 137449960325156) (lf 118209782210711)) (node (lf 1098981675520925860) (lf 8855392004271011168284) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400632852) (lf 891801246032773128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144052309766652090) (lf 7748380183268449107976) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 990895282853224588) (lf 7600977371862391160848) (lf 14093762642) (lf 990895282853224588)) (node (lf 4094124077) (lf 9298140884738121613342) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 141297579147284) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 945832895481266188) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379454317793767399556) (lf 3260747) (lf 13556596756) (lf 7379454317793767399556)) (node (lf 12416524455) (lf 9297942723055982067736) (lf 12416524455) (lf 12416524455)) (node (lf 127007083520135) (lf 9298122879135705120814) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105561) (lf 17248337958) (lf 2105561) (lf 2105561))) (node (node (lf 7600842271574581174406) (lf 3375485) (lf 7748371185964799000602) (lf 7600842271574581174406)) (node (lf 97318524477583) (lf 6862945485923151052828) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 9372062994310682837068) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121131061) (lf 1157559258209747018) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635278472) (lf 6420178585559972954128) (lf 111061815083046) (lf 828750302635278472)) (node (lf 105015642742935) (lf 7379454321087469649950) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003847) (lf 1157509776025010188) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243728991) (lf 909801899438981128) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 105014031999119) (lf 9298239956233342550032) (lf 945864781318471750) (lf 105014031999119)) (node (lf 12684992669) (lf 9297978760649094119464) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 141301337702420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244315) (lf 7453178238191565750286) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 90169483231246) (lf 1106053)) (node (lf 8191210140627843104910) (lf 6198808653873847435288) (lf 1098987168649347142) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 7896107275837910876200) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 17247944724) (lf 6241869909) (lf 6241869909))) (node (node (lf 10403045515) (lf 3490125) (lf 16778215444) (lf 10403045515)) (node (lf 12416524453) (lf 7896017195049270280216) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 9298239972726016966702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 945847192018108454) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854089) (lf 3506557) (lf 7305658335394219212826) (lf 26939175854089)) (node (lf 7010555477762724118670) (lf 8043537106642709839900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 9150548944137946316878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 115459526410322) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269787) (lf 7526983229984559317008) (lf 137450094542886) (lf 1269787)) (node (lf 3825655833) (lf 8043537107742221467678) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 10805673996) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578693311) (lf 1098953083788886024) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 134149948997646) (lf 11074117765)) (node (lf 2751766533) (lf 6641539518842936737816) (lf 2751766533) (lf 2751766533)) (node (lf 17114325175) (lf 9371927866530652176424) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 141297311399958) (lf 16980353229) (lf 16980353229))) (node (node (lf 95117487743115) (lf 3375457) (lf 137447141654548) (lf 95117487743115)) (node (lf 837765199746654346) (lf 7527172385566955733016) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033081294923) (lf 9150512902146787754038) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174882985) (lf 1157536166317735978) (lf 16174882985) (lf 16174882985))) (node (node (lf 7674638256168252850312) (lf 981891932425502760) (lf 7748524308352129875994) (lf 7674638256168252850312)) (node (lf 7583703057) (lf 7600878299267658596380) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 9371927891819419615318) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070710259515448) (lf 630578722541502472) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120407194820747) (lf 7600833256674315042832) (lf 7748524317148222898218) (lf 120407194820747)) (node (lf 16711622809) (lf 8043591150937750011934) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 1157507577135939598) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 82472767504396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133315338245) (lf 3424565) (lf 909809593067159572) (lf 40133315338245)) (node (lf 161631296618535) (lf 6862945483724127797272) (lf 161631296618535) (lf 161631296618535)) (node (lf 1564857) (lf 9371756733043346669614) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 1157540563290570778) (lf 17114587355) (lf 17114587355))) (node (node (lf 7526974222789667537028) (lf 3375473) (lf 93468555034646) (lf 7526974222789667537028)) (node (lf 11879686315) (lf 7896161310237346398232) (lf 11879686315) (lf 11879686315)) (node (lf 1679437) (lf 8043699252721969889338) (lf 1679437) (lf 1679437)) (node (lf 16980517069) (lf 14094180434) (lf 16980517069) (lf 16980517069))) (node (node (lf 47832447049751) (lf 6715299469142098378768) (lf 7453250307880231714852) (lf 47832447049751)) (node (lf 1523894) (lf 7896107269240841109532) (lf 1523894) (lf 1523894)) (node (lf 120410953392339) (lf 1157503178686709768) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702428837122097210) (lf 7748308125674411048968) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 51129237020685) (lf 9297978747454954586128) (lf 111063962566726) (lf 51129237020685)) (node (lf 12819325083) (lf 7822347315643144585246) (lf 12819325083) (lf 12819325083)) (node (lf 16711884953) (lf 88520216395790) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 9396142092) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370117) (lf 3227975) (lf 909818389160312852) (lf 110511187370117)) (node (lf 22542605918217) (lf 6641611576436974796824) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 7896134300734210031662) (lf 1663171) (lf 1663171)) (node (lf 106390194915959185433296928) (lf 909817293339967524) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113809185431687) (lf 3449251) (lf 9224263832052555104278) (lf 113809185431687)) (node (lf 26941189316623) (lf 6862900449926877265948) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 9372062984415078187066) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740299874350) (lf 108862456578118) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 963870386017198214) (lf 7379400270195359711248) (lf 909817292601770020) (lf 963870386017198214)) (node (lf 65425170161703) (lf 9298140883638609985564) (lf 65425170161703) (lf 65425170161703)) (node (lf 120960776315090) (lf 141296371875848) (lf 120960776315090) (lf 120960776315090)) (node (lf 114852675792889672658288700) (lf 108860778528776) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870927) (lf 8043708236831480463376) (lf 966766) (lf 34636696870927)) (node (lf 8389107765) (lf 6715398561528040243240) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 141298384551956) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293461) (lf 9529622542) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 9224110705267177717774) (lf 1597575)) (node (lf 270365) (lf 6862891440528599253016) (lf 111058594152522) (lf 270365)) (node (lf 4228309023) (lf 7822347321140702724136) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 738678859641421846) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624369291) (lf 3227987) (lf 108859570569236) (lf 13624369291)) (node (lf 1400875) (lf 7600878297068635340824) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9372080992216517935150) (lf 44535120453641) (lf 44535120453641)) (node (lf 958501) (lf 1157559255793827878) (lf 958501) (lf 958501))) (node (node (lf 82209907429036952849072140) (lf 3408255) (lf 747682208457998362) (lf 82209907429036952849072140)) (node (lf 855780697969049742) (lf 8043555121041219354652) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999912930287337614) (lf 9150566958536455831630) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138555110105268) (lf 141303619682414) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 50031738740763) (lf 9150296708473952649232) (lf 891803993603883046) (lf 50031738740763)) (node (lf 3825541145) (lf 7527046288075924013086) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 909815644810723340) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105473) (lf 78074720927756) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3522857) (lf 891790799464349710) (lf 11208302727)) (node (lf 99517413531813) (lf 7526983234382605828120) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371806279240076607646) (lf 9372080988917983051816) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087639) (lf 738678859909857306) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552835723) (lf 3490145) (lf 6125057705276382412822) (lf 112711552835723)) (node (lf 1053944579064422538) (lf 8043681219631762702360) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 181425459019851) (lf 9298113876334496874550) (lf 181425459019851) (lf 181425459019851)) (node (lf 131956832010408) (lf 141298653577258) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 46731190542357) (lf 981891933633462330) (lf 9002956948562189631514) (lf 46731190542357)) (node (lf 16174686383) (lf 9297978754052024352796) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 9372081014206750490710) (lf 16174948557) (lf 16174948557)) (node (lf 16712114393) (lf 6124958618387998687240) (lf 16712114393) (lf 16712114393))) (node (node (lf 981871590655615114) (lf 7527055287578597376016) (lf 7748542331546732412970) (lf 981871590655615114)) (node (lf 67624059232283) (lf 7822257243650597011486) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 747686058359308302) (lf 8120901705) (lf 8120901705)) (node (lf 3285391) (lf 90169349013516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 3473723) (lf 738675003700232212) (lf 40134926016521)) (node (lf 96218610196615) (lf 7822176175558769311768) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548473) (lf 9150404811357684154414) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 88521021767706) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980976582788) (lf 3482023) (lf 765694407407386646) (lf 7527046286980976582788)) (node (lf 12684992683) (lf 9371909843336049639448) (lf 12684992683) (lf 12684992683)) (node (lf 12249052440094493458444) (lf 9298086856935755857978) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 138554573144268) (lf 1056878) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 1252047979033116695) (lf 7600743184681767469072) (lf 9224137738959569895460) (lf 1252047979033116695)) (node (lf 11363716799950966136852) (lf 9371864809538799108124) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1744981) (lf 1157507576733286408) (lf 1744981) (lf 1744981)) (node (lf 140204578660539) (lf 7305604282303086018568) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85837127663781805736280076) (lf 8043618164838932889616) (lf 13288521798) (lf 85837127663781805736280076)) (node (lf 12550758555) (lf 9150512888952648220702) (lf 12550758555) (lf 12550758555)) (node (lf 67626341195803) (lf 88520216461326) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293453) (lf 7748524300655548481548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261177481) (lf 3375433) (lf 11408850964) (lf 110512261177481)) (node (lf 10920724719606218129416) (lf 7527055291976643887128) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 179225630408775) (lf 9371873826633658515502) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105567) (lf 90170758971428) (lf 2105567) (lf 2105567))) (node (node (lf 113810124955787) (lf 3187075) (lf 9224317875248083648534) (lf 113810124955787)) (node (lf 61026049810447) (lf 7895918118056491204636) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197556239) (lf 9298113886230101524552) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974481) (lf 141300532691014) (lf 1974481) (lf 1974481))) (node (node (lf 31337759285257) (lf 8043483056850111528976) (lf 90167873224740) (lf 31337759285257)) (node (lf 11437512784544570728470) (lf 9372062967922403770396) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134155184308437) (lf 725157614727577612) (lf 134155184308437) (lf 134155184308437)) (node (lf 139105067245789) (lf 134149546344456) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 52228882882575) (lf 7896161305839299887120) (lf 16778215542) (lf 52228882882575)) (node (lf 12685107381) (lf 9297942731852075089960) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 1318932) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293463) (lf 1125977980355641358) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 872488965) (lf 3522847) (lf 747675610851360782) (lf 872488965)) (node (lf 1319069) (lf 7895909108658213191704) (lf 115456640663634) (lf 1319069)) (node (lf 8523341855) (lf 9371873823335123632168) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1157518572789252118) (lf 8389369885) (lf 8389369885))) (node (node (lf 24740957921293) (lf 3391829) (lf 1098989367538040852) (lf 24740957921293)) (node (lf 163831125213227) (lf 8855256894083166552088) (lf 163831125213227) (lf 163831125213227)) (node (lf 14027399367) (lf 9371873829932193398836) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 1157562554328760358) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 878288798956634136) (lf 108861986488346) (lf 97316511015053)) (node (lf 3288719401) (lf 7600842270470639566876) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 9298239990318203011150) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511255) (lf 134151224082548) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1270064576834289691) (lf 7379454313390888255504) (lf 108863060230186) (lf 1270064576834289691)) (node (lf 12416639145) (lf 7895990176750040891422) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176198) (lf 141296640311308) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056881) (lf 738667307118788620) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 945833994456023054) (lf 13355835527)) (node (lf 810742502202318980) (lf 8043492068447412797464) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 499761) (lf 8043618180232095678508) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 765700457674129434) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293082253) (lf 3506533) (lf 738672809643114518) (lf 95118293082253)) (node (lf 33538124898341) (lf 9371846792941266337816) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410282221707) (lf 9150548930943806783542) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925323) (lf 1125993376136511530) (lf 1925323) (lf 1925323))) (node (node (lf 10182836931263069331460) (lf 981902379597906006) (lf 91270471270436) (lf 10182836931263069331460)) (node (lf 11879653521) (lf 7896044218846057807900) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 9372063014101892137072) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410180837560) (lf 765686706262409224) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1286173) (lf 8043564121643404345360) (lf 9224281857446180896810) (lf 1286173)) (node (lf 11585104751533025091626) (lf 9297996769550045495326) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384969) (lf 10805690382) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 9224110704167666089996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083657170948) (lf 3408193) (lf 909817289648668692) (lf 9740205152083657170948)) (node (lf 127005875364007) (lf 9150341748868272947224) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515697) (lf 8855274920576303972398) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 1157516374705487908) (lf 778333) (lf 778333))) (node (node (lf 43433863553039) (lf 3228023) (lf 111060741341206) (lf 43433863553039)) (node (lf 11879686285) (lf 9372026936926361485336) (lf 11879686285) (lf 11879686285)) (node (lf 14832738507) (lf 8043744288718243676218) (lf 14832738507) (lf 14832738507)) (node (lf 138554572898476) (lf 1319030) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 118209782161559) (lf 8855121781696298680336) (lf 11006754852) (lf 118209782161559)) (node (lf 12685058213) (lf 8855364982673246896156) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610133) (lf 765700456466169864) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144052860663316666) (lf 9224110701968642834440) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 121508719730843) (lf 8043681215233716191248) (lf 134153975529546) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 8855392005370522796062) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626072629275) (lf 88520752545812) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408145) (lf 909804097925365772) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7379454313395251101828) (lf 3162443) (lf 93465870680084) (lf 7379454313395251101828)) (node (lf 11342766245) (lf 8043564126041450856472) (lf 11342766245) (lf 11342766245)) (node (lf 113812943986823) (lf 9371900848231422787630) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105565) (lf 765703206922960934) (lf 2105565) (lf 2105565))) (node (node (lf 7600770206283894702214) (lf 3277179) (lf 90170288537626) (lf 7600770206283894702214)) (node (lf 91277957943850287122137102) (lf 9297870667660967264284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 9371873843126332932172) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 1157540566511796298) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107194376) (lf 9371648630159615164432) (lf 7305676356389798494246) (lf 84628054252200188107194376)) (node (lf 12819292327) (lf 6641584558137745408030) (lf 12819292327) (lf 12819292327)) (node (lf 65426915254343) (lf 141296639574028) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345000124) (lf 7748542312855034740744) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421577519247) (lf 9298122862643030704144) (lf 909835984299442246) (lf 87421577519247)) (node (lf 12685058221) (lf 7822239234749645635624) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 111061479538708) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490073) (lf 6051225688587089690638) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 2483134469) (lf 3211559) (lf 108861181181966) (lf 2483134469)) (node (lf 29140078370853) (lf 9371648634557661675544) (lf 137447141720174) (lf 29140078370853)) (node (lf 12819325087) (lf 9371900844932887904296) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 909815645481811990) (lf 14832853149) (lf 14832853149))) (node (node (lf 9887652997286160605188) (lf 3539285) (lf 1098993765584617492) (lf 9887652997286160605188)) (node (lf 102815948431499) (lf 7379535382582227583000) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027399305) (lf 9371846809433940754486) (lf 14027399305) (lf 14027399305)) (node (lf 16711999657) (lf 17248370730) (lf 16711999657) (lf 16711999657))) (node (node (lf 97316510998665) (lf 900827138058944536) (lf 134150754304026) (lf 97316510998665)) (node (lf 3288702993) (lf 9297942725255005323292) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 9298239993616737894484) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 141304022384758) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 102814874558603) (lf 8043537100045640073232) (lf 134151828045866) (lf 102814874558603)) (node (lf 12416622745) (lf 9297942726354516951070) (lf 12416622745) (lf 12416622745)) (node (lf 999917328870719638) (lf 1157562552583929868) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105585) (lf 909804095509004300) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7305658333200028598407) (lf 3457325) (lf 738672804676943892) (lf 7305658333200028598407)) (node (lf 98967590576260) (lf 9371657641756916432920) (lf 98967590576260) (lf 98967590576260)) (node (lf 401441) (lf 9371927868729675431980) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 891801247240732698) (lf 6375989279) (lf 6375989279))) (node (node (lf 112710479093893) (lf 3260783) (lf 7305658333195195957270) (lf 112710479093893)) (node (lf 11068316686594672508940) (lf 8043708241229526974488) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8043708269824413548682) (lf 9372026953419035902006) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 13556596769) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 5756068777307456864272) (lf 747687705479266340) (lf 1237015)) (node (lf 12483739828) (lf 9297996768450533867548) (lf 12483739828) (lf 12483739828)) (node (lf 1522266157846528083) (lf 17247879201) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727731871803) (lf 74774172827656) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537051025421) (lf 9371729694952907980816) (lf 9224317886243199926314) (lf 33537051025421)) (node (lf 16845873339) (lf 7896107270340352737310) (lf 16845873339) (lf 16845873339)) (node (lf 16711885013) (lf 909815644944941070) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 765688910386118668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 84122371432581) (lf 3522881) (lf 1125990074983677972) (lf 84122371432581)) (node (lf 1035927981128999046) (lf 7379472332187444281368) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 2105521) (lf 8855337970971087274030) (lf 2105521) (lf 2105521)) (node (lf 1056861) (lf 17248321572) (lf 1056861) (lf 1056861))) (node (node (lf 1216014783430770703) (lf 3342711) (lf 10067296278) (lf 1216014783430770703)) (node (lf 12684992653) (lf 6346391615862070296604) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 9150566947541339553850) (lf 14832738445) (lf 14832738445)) (node (lf 69826438094895) (lf 909835987185123398) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782145159) (lf 6198808649475800924176) (lf 7453376408669798318116) (lf 118209782145159)) (node (lf 1499191) (lf 9371900838335818137628) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 1157533965012746248) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 747672312316477448) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 7896125277042280857616) (lf 134154512400466) (lf 1302559)) (node (lf 4094124061) (lf 9371927861033094037534) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 90170758299668) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522833) (lf 76973733691404) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3293515) (lf 14093533204) (lf 9597722763)) (node (lf 11342766217) (lf 9371729699350954491928) (lf 11342766217) (lf 11342766217)) (node (lf 127008023109831) (lf 9371909855430677545006) (lf 127008023109831) (lf 127008023109831)) (node (lf 1777825) (lf 891803996489564198) (lf 1777825) (lf 1777825))) (node (node (lf 7600842271574514024582) (lf 3391869) (lf 738675008666370074) (lf 7600842271574514024582)) (node (lf 105015105904807) (lf 7379454319987958022172) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 9372081008709192351820) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 111061479899210) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972865490711134344) (lf 6641539514444890226704) (lf 115459861659686) (lf 972865490711134344)) (node (lf 855785096552431766) (lf 7527028273677414498334) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 47834326425623) (lf 738678858970333196) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243728959) (lf 9224281838754483224584) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 122608365592719) (lf 9372026932528314974224) (lf 9224317901636362715206) (lf 122608365592719)) (node (lf 16980091053) (lf 9371765736944066543656) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 10805428244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277083) (lf 693632415322816526) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 1138821) (lf 3440925) (lf 7453223274187839537166) (lf 1138821)) (node (lf 8191210140627843072142) (lf 6346382606463792283672) (lf 9224471024023693590598) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 8855337967672552390696) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 137449758998548) (lf 6241869901) (lf 6241869901))) (node (node (lf 11476787339) (lf 3359055) (lf 909835981346619412) (lf 11476787339)) (node (lf 11342749833) (lf 6863008534118911098904) (lf 11342749833) (lf 11342749833)) (node (lf 8486466154191170060422) (lf 9372026949020989390894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 1157540564095877158) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3539325) (lf 7748380193164053757978) (lf 44531361898505)) (node (lf 855780697969082534) (lf 9297915703657241051164) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 936862535504150670) (lf 9298122896727891165262) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641074869) (lf 141301337997394) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 32437673631771) (lf 7895918111459421437968) (lf 7453376409769309945894) (lf 32437673631771)) (node (lf 8120639543) (lf 8855193846986918133790) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 17248124940) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754603163870) (lf 1125974681821560840) (lf 140754603163870) (lf 140754603163870)))) (node (node (node (lf 90169349832837) (lf 3424553) (lf 9530425358) (lf 90169349832837)) (node (lf 3020201989) (lf 6715326495137909162008) (lf 3020201989) (lf 3020201989)) (node (lf 12819226783) (lf 9298239969427482083368) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 1157559254720086038) (lf 14832738461) (lf 14832738461))) (node (node (lf 112709673787531) (lf 3408225) (lf 137447141720084) (lf 112709673787531)) (node (lf 1053944579064430763) (lf 7600959361861928157208) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1486237360290627659) (lf 9298086854736732602422) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16711753897) (lf 945849391041364010) (lf 16711753897) (lf 16711753897))) (node (node (lf 7674638256168252833928) (lf 981891932693938220) (lf 891797395997245466) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 7822239228152575868956) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 9298239994716249522262) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 9224002615577585745928) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073901723) (lf 7895981161854204739600) (lf 9002902914162754109482) (lf 120409073901723)) (node (lf 1531963) (lf 7896026205547059920926) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 725164211931660302) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 7453160222693544607756) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666164741) (lf 3359031) (lf 945838390622994452) (lf 22541666164741)) (node (lf 161631833489447) (lf 7379454317788934766616) (lf 161631833489447) (lf 161631833489447)) (node (lf 1564849) (lf 7600878309163263246382) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 141297579835418) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 7305676347593705472022) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 8043744270026546003992) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 9371864826031473524794) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980517037) (lf 14093918290) (lf 16980517037) (lf 16980517037))) (node (node (lf 1252030385236410391) (lf 6862873421732043227152) (lf 7748398213060121411620) (lf 1252030385236410391)) (node (lf 1482805) (lf 8855337961075482624028) (lf 1482805) (lf 1482805)) (node (lf 117661972979906) (lf 88519813005320) (lf 117661972979906) (lf 117661972979906)) (node (lf 1702429936633724986) (lf 675614718815289352) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85835946946058649289785356) (lf 9371765723749927010320) (lf 115462009143366) (lf 85835946946058649289785356)) (node (lf 16845889723) (lf 7896134291938117009438) (lf 16845889723) (lf 16845889723)) (node (lf 9150562459341049888920) (lf 141296774529038) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3293449) (lf 134149814779916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261111941) (lf 3260743) (lf 945847186716147732) (lf 110512261111941)) (node (lf 26940786663433) (lf 6715398552731947221016) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 8043708253324154880046) (lf 1728707) (lf 1728707)) (node (lf 1827037) (lf 945846092506480676) (lf 1827037) (lf 1827037))) (node (node (lf 113810124972175) (lf 3473785) (lf 9002920917566147346454) (lf 113810124972175)) (node (lf 34637770743847) (lf 7526983236581629083676) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104534087) (lf 9372080998813587701818) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974385) (lf 141300532625478) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851398) (lf 7600761199080276983824) (lf 9224281854147646013476) (lf 963870386419851398)) (node (lf 65425170161687) (lf 9371927859933582409756) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098999269854716114) (lf 1157559253780561928) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 14020102025499227422780) (lf 111059801817096) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 52228882915343) (lf 9150512881256066826256) (lf 16778215534) (lf 52228882915343)) (node (lf 4094009373) (lf 7379481348182792060968) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 93469293232148) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 891790796242714638) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 91268994875406) (lf 1597579)) (node (lf 270361) (lf 7379400274593406222360) (lf 1098989367672602698) (lf 270361)) (node (lf 8523341879) (lf 7896134297435675148328) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 1157515274254319638) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624500363) (lf 3277139) (lf 1126008766681628692) (lf 13624500363)) (node (lf 32438747504683) (lf 7822239225953552613400) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964745) (lf 9371765743541136310324) (lf 48933166964745) (lf 48933166964745)) (node (lf 23891705892) (lf 91270270599206) (lf 23891705892) (lf 23891705892))) (node (node (lf 82209907429036952849072136) (lf 3473791) (lf 9224119719063502241818) (lf 82209907429036952849072136)) (node (lf 855780147877691534) (lf 9297933718055750565916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 9298140911126400680014) (lf 1712209) (lf 1712209)) (node (lf 136355885252788) (lf 10805493870) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1270046982769180699) (lf 9297870661063897497616) (lf 909818391576526886) (lf 1270046982769180699)) (node (lf 8120639529) (lf 8043555122140730982430) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631447) (lf 945844441829752844) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056895) (lf 7305550241306580729868) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 909805197436993550) (lf 13355786375)) (node (lf 95119098552453) (lf 7600770210677578252312) (lf 95119098552453) (lf 95119098552453)) (node (lf 516145) (lf 7527055302971760164908) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 1157515274522755098) (lf 6376087631) (lf 6376087631))) (node (node (lf 86321394720901) (lf 3514795) (lf 6272631657866327261206) (lf 86321394720901)) (node (lf 1417261) (lf 8855337958876459368472) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 9371900852629469298742) (lf 120410416455883) (lf 120410416455883)) (node (lf 136354878521512) (lf 1157559256062263338) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 46732801155093) (lf 963883583041880142) (lf 1098962979259269146) (lf 46732801155093)) (node (lf 11879686313) (lf 9371765730346996776988) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 9372026973210245202010) (lf 14027432081) (lf 14027432081)) (node (lf 16712114361) (lf 78074452492296) (lf 16712114361) (lf 16712114361))) (node (node (lf 981886983952629915) (lf 7600842263873569800208) (lf 909820590599782442) (lf 981886983952629915)) (node (lf 34638576050203) (lf 8043618172535514284062) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973286937) (lf 1157516373229092878) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 7453223273088327909388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926082057) (lf 3277119) (lf 10334978068) (lf 40134926082057)) (node (lf 100616656707719) (lf 7895963151853741735960) (lf 100616656707719) (lf 100616656707719)) (node (lf 1548465) (lf 9371765740242601426990) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 141297579900954) (lf 17114587343) (lf 17114587343))) (node (node (lf 1171471) (lf 3506545) (lf 765694407944257558) (lf 1171471)) (node (lf 11611234445) (lf 9298140881439586730008) (lf 11611234445) (lf 11611234445)) (node (lf 1495245659191222284) (lf 9371873833230728282170) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 138554573144236) (lf 2105454) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 100615985504407) (lf 7822104113566684741648) (lf 108862657576996) (lf 100615985504407)) (node (lf 93091568025198314593222676) (lf 7822347314543632957468) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972369429) (lf 725164211529007112) (lf 48933972369429) (lf 48933972369429)) (node (lf 138004481663163) (lf 6272631650169745866760) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 85837127663781805736230924) (lf 7600959357463881646096) (lf 137452242026566) (lf 85837127663781805736230924)) (node (lf 16845856939) (lf 9298086841542593069086) (lf 16845856939) (lf 16845856939)) (node (lf 67626072694859) (lf 141296774594574) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211535) (lf 891789699415851020) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261243017) (lf 3457353) (lf 891806189405683732) (lf 110512261243017)) (node (lf 97318121824421) (lf 7600842268271616311320) (lf 97318121824421) (lf 97318121824421)) (node (lf 179226167279687) (lf 7896161322331974303790) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826977) (lf 141298250989604) (lf 1826977) (lf 1826977))) (node (node (lf 96217938911367) (lf 3195259) (lf 82471291830294) (lf 96217938911367)) (node (lf 34637770711055) (lf 8043492070646436053020) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 9298239987019668127816) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974449) (lf 1126008769299300422) (lf 1974449) (lf 1974449))) (node (node (lf 48929945329673) (lf 8855139796094808195088) (lf 1125990074984284196) (lf 48929945329673)) (node (lf 12416639143) (lf 9372080982320913285148) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 1157503178955145228) (lf 1761367) (lf 1761367)) (node (lf 16980599005) (lf 9127772168) (lf 16980599005) (lf 16980599005))) (node (node (lf 86441664369572614550798358) (lf 8855391997673941401616) (lf 7748542346939895201862) (lf 86441664369572614550798358)) (node (lf 12685107373) (lf 9371729708147047514152) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 2105364) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326231) (lf 6051207674188580175886) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1409359877) (lf 3178789) (lf 93468018163726) (lf 1409359877)) (node (lf 1319065) (lf 8043483061248158040088) (lf 1126015363751723090) (lf 1319065)) (node (lf 96114251522628260181950494) (lf 7896161319033439420456) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853205) (lf 10805755926) (lf 14832853205) (lf 14832853205))) (node (node (lf 42333143965709) (lf 3424597) (lf 111058593857556) (lf 42333143965709)) (node (lf 163831125229611) (lf 9150404799263056248856) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912455614601) (lf 9372026952319524274228) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081639) (lf 11408850977) (lf 16712081639) (lf 16712081639))) (node (node (lf 114908697059469) (lf 878294296514854936) (lf 111061009776666) (lf 114908697059469)) (node (lf 3288719377) (lf 7822203199355556839452) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 9372026966613175435342) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 141303619698804) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 87421711769739) (lf 7600815242275805528080) (lf 111062083518506) (lf 87421711769739)) (node (lf 12416639129) (lf 8043564129339985739806) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176150) (lf 1157559254048997388) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105599) (lf 747674506507747340) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 1098956382189502478) (lf 11208417415)) (node (lf 98967590600869) (lf 8855148807692109463576) (lf 98967590600869) (lf 98967590600869)) (node (lf 1056829) (lf 9371783753541599313964) (lf 1056829) (lf 1056829)) (node (lf 8523604055) (lf 1157518573057687578) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479126669) (lf 3539301) (lf 738672810179985430) (lf 112710479126669)) (node (lf 24741897609229) (lf 9371864807339775852568) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206375243915) (lf 9298122883533751631926) (lf 129206375243915) (lf 129206375243915)) (node (lf 1925291) (lf 1157562554597195818) (lf 1925291) (lf 1925291))) (node (node (lf 10182981046451145187332) (lf 1144034165206794330) (lf 7305658340891777351716) (lf 10182981046451145187332)) (node (lf 16174686377) (lf 8043618171436002656284) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 9372081028500401651824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056315) (lf 9126969352) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 8855220860888101011472) (lf 945849387618811946) (lf 15944730714125)) (node (lf 11585104751533025091610) (lf 9371783745845017919518) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885015) (lf 17248141326) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 91268860657676) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92918464454791) (lf 3440961) (lf 945846087204503572) (lf 92918464454791)) (node (lf 819750800968704134) (lf 9297915701458217795608) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1515681) (lf 9297996778346138517550) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 765702107411333156) (lf 778329) (lf 778329))) (node (node (lf 43433863667727) (lf 3252619) (lf 115458787917846) (lf 43433863667727)) (node (lf 103915460010125) (lf 9372062965723380514840) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 9298122885732774887482) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574799) (lf 2105462) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488007) (lf 9297843639466133225488) (lf 134151425392676) (lf 100615985488007)) (node (lf 16443220149) (lf 7896161312436369653788) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045589) (lf 10805641224) (lf 64327672045589) (lf 64327672045589)) (node (lf 9372081034554964132026) (lf 91268592222216) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282853224602) (lf 8855337954478412857360) (lf 13556957258) (lf 990895282853224602)) (node (lf 1548349) (lf 8855419026968287068190) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 141297310679060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3440913) (lf 909804098462236684) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379454317793297612932) (lf 3195211) (lf 1125993373518610452) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 8855220865286147522584) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023060679) (lf 8855401021365870575662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810593) (lf 1157518573862993958) (lf 1810593) (lf 1810593))) (node (node (lf 7600842263877932630150) (lf 3309947) (lf 7305649328194964455450) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 9371657643955939688476) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300559) (lf 9371927886321861476428) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 111061479833674) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101715094462601) (lf 6198817656675055681552) (lf 7453250308979743342630) (lf 101715094462601)) (node (lf 12819292311) (lf 6715371534432717832222) (lf 12819292311) (lf 12819292311)) (node (lf 48934106488855) (lf 1157507577001721868) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 909801898902110216) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 9371909838938003128336) (lf 9224281872839343685702) (lf 105014032031887)) (node (lf 12685058205) (lf 7896026211044618059816) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 141300800765972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 84671925010446) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 2483200005) (lf 3227943) (lf 111060204470286) (lf 2483200005)) (node (lf 24741763391493) (lf 6198817661073102192664) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325179) (lf 8855401018067335692328) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1157536164975558678) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797112474236461060) (lf 3359067) (lf 115456640434196) (lf 9887797112474236461060)) (node (lf 129205167038635) (lf 7600896311467144855576) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270217) (lf 9371864823832450269238) (lf 14564270217) (lf 14564270217)) (node (lf 15503794345) (lf 891806195512819754) (lf 15503794345) (lf 15503794345))) (node (node (lf 114908697043081) (lf 927848735823216664) (lf 10335731738) (lf 114908697043081)) (node (lf 7583703085) (lf 9371729701549977747484) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 9372026969911710318676) (lf 5436416017) (lf 5436416017)) (node (lf 1684412239320891446) (lf 76974940848136) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 120407060603019) (lf 8855193839290336739344) (lf 11409473578) (lf 120407060603019)) (node (lf 16711622837) (lf 9371729702649489375262) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 88520215658510) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 945832893064839180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3506477) (lf 747680004065902612) (lf 1122313)) (node (lf 1368103) (lf 6420223625954293252120) (lf 1368103) (lf 1368103)) (node (lf 1056817) (lf 9372026947921477763116) (lf 1056817) (lf 1056817)) (node (lf 8523603999) (lf 1157533966220705818) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552835717) (lf 3285391) (lf 7453232285785140805654) (lf 112711552835717)) (node (lf 11068316686594672459788) (lf 9150512885654113337368) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8634004080183119200394) (lf 9372062982216054931510) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175161517) (lf 13557309514) (lf 16175161517) (lf 16175161517))) (node (node (lf 30238650343447) (lf 5829855753602429288464) (lf 747687706016137252) (lf 30238650343447)) (node (lf 12483739828) (lf 9371783744745506291740) (lf 12483739828) (lf 12483739828)) (node (lf 185823237144659) (lf 725156514947497992) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827243499579) (lf 74774709698568) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237069837) (lf 7600869285471334072336) (lf 93466408108074) (lf 51129237069837)) (node (lf 103916399583387) (lf 8855337962174994251806) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 1157536164438687758) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 108861046964236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 765703198936973332) (lf 92918464454789)) (node (lf 1035927981531652230) (lf 7527046284777389129752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 2105505) (lf 9298059828740921819182) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 891802896977936420) (lf 729169) (lf 729169))) (node (node (lf 96216999387275) (lf 3375481) (lf 137449020801046) (lf 96216999387275)) (node (lf 6936768500368374268044) (lf 6420178592157042720796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990906280989769868) (lf 9298140900131284402234) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648386740367253582) (lf 1157536168196784198) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 819742003801809030) (lf 6420169578360718196752) (lf 7748524313849688014884) (lf 819742003801809030)) (node (lf 31339772698647) (lf 8855401011470265925660) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262711230484) (lf 909815644542287880) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727732084797) (lf 93467615510536) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 17044242358287) (lf 9371864802941729341456) (lf 14093828178) (lf 17044242358287)) (node (lf 8389107771) (lf 9298239963929923944478) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 90168610816020) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178773) (lf 1125976880844816396) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10403029131) (lf 3342667) (lf 901140) (lf 10403029131)) (node (lf 97318121808009) (lf 6715425574329711493144) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211393151111) (lf 8855419035764380090414) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105553) (lf 1157533967026012198) (lf 2105553) (lf 2105553))) (node (node (lf 1187857) (lf 3416479) (lf 738675009203240986) (lf 1187857)) (node (lf 96218744414351) (lf 7600815248872875294748) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 8855392031758801862734) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727329169461) (lf 141300801126474) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878685320454294) (lf 6715326490739862650896) (lf 11140972582) (lf 972878685320454294)) (node (lf 1515577) (lf 7600815249972386922526) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 1157515273583230988) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634616894) (lf 945830695921139720) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7010483411371519295630) (lf 9372062961325334003728) (lf 1098987168515080262) (lf 7010483411371519295630)) (node (lf 16980091037) (lf 8043618178033072422952) (lf 16980091037) (lf 16980091037)) (node (lf 9224362949183415074970) (lf 17247879188) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293467) (lf 9002704740385986658318) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 1597573) (lf 3473693) (lf 738668411596603406) (lf 1597573)) (node (lf 1318945) (lf 6420169582758764707864) (lf 1126008766682021958) (lf 1318945)) (node (lf 8523341883) (lf 9150485872852442087464) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 141304022384660) (lf 8389369947) (lf 8389369947))) (node (node (lf 13624270987) (lf 3162451) (lf 108859033698324) (lf 13624270987)) (node (lf 11879653513) (lf 7379517368183718068248) (lf 11879653513) (lf 11879653513)) (node (lf 8486466157489704943750) (lf 9298276001523035996206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 91270270533670) (lf 1925315) (lf 1925315))) (node (node (lf 26939175837705) (lf 3359103) (lf 747682207921127450) (lf 26939175837705)) (node (lf 792729753094504590) (lf 9371702679952213475356) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 999913480378728590) (lf 9371909873022863589454) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664330421) (lf 1157562557281550418) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859676187) (lf 8043492064049366286352) (lf 7748524314949199642662) (lf 50029859676187)) (node (lf 3825639449) (lf 9297915704756752678942) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 891801246301208588) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118423230) (lf 6051171644292049518604) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 137448483930126) (lf 9597689991)) (node (lf 3557072901) (lf 6862900447727854010392) (lf 3557072901) (lf 3557072901)) (node (lf 17114325167) (lf 9372026945722454507560) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 88520753332246) (lf 16980353181) (lf 16980353181))) (node (node (lf 95118293049483) (lf 3440993) (lf 6051225692985136201750) (lf 95118293049483)) (node (lf 1053937981860438154) (lf 7822320290746845429784) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 181424653697099) (lf 9371873831031705026614) (lf 181424653697099) (lf 181424653697099)) (node (lf 136355549855944) (lf 1157540564364312618) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 15944596496389) (lf 981891933230809140) (lf 9002902905366661087258) (lf 15944596496389)) (node (lf 11879702697) (lf 7896026204447548293148) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 9372026971011221946454) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710259286072) (lf 639585915219591176) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120409073868939) (lf 8043555114444149587984) (lf 891806192627138602) (lf 120409073868939)) (node (lf 33539064422427) (lf 8855256897381701435422) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901717) (lf 1157509776159227918) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 84671790792716) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 3522871) (lf 82470754238484) (lf 22541666230281)) (node (lf 161631833538599) (lf 7527028270378879615000) (lf 161631833538599) (lf 161631833538599)) (node (lf 1564833) (lf 7896026214343152943150) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 1098966830100152346) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980976582794) (lf 3441009) (lf 7453250300183650320406) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 9150548914451132366872) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688525) (lf 7896134307331279798330) (lf 51132458688525) (lf 51132458688525)) (node (lf 16174915757) (lf 17248698450) (lf 16174915757) (lf 16174915757))) (node (node (lf 1252047977422454807) (lf 7379382255796850196496) (lf 765702103988781092) (lf 1252047977422454807)) (node (lf 64324987297813) (lf 9298059818845317169180) (lf 64324987297813) (lf 64324987297813)) (node (lf 119860996235458) (lf 141296371138568) (lf 119860996235458) (lf 119860996235458)) (node (lf 139105067163835) (lf 9224047651573859532808) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 85837127537679366701088780) (lf 7600896307069098344464) (lf 13288456262) (lf 85837127537679366701088780)) (node (lf 138001528610987) (lf 8043708244528061857822) (lf 138001528610987) (lf 138001528610987)) (node (lf 1794139) (lf 1098966829294845966) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 9396207628) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001391241) (lf 3293511) (lf 91266847391764) (lf 92919001391241)) (node (lf 31338833174537) (lf 6862972505321892069400) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 9150512897748741242926) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 90170758905892) (lf 1827033) (lf 1827033))) (node (node (lf 113811198713999) (lf 3506553) (lf 909809596020375574) (lf 113811198713999)) (node (lf 25841409253391) (lf 7600770212876601507868) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556295) (lf 8855365006862502707272) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323012656) (lf 1157559257941311558) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1253401) (lf 7822122127965194256400) (lf 945846089083928612) (lf 1253401)) (node (lf 65424633159703) (lf 9298239962830412316700) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154915848402) (lf 88519813808136) (lf 134154915848402) (lf 134154915848402)) (node (lf 14020102025498824769596) (lf 115457848393736) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52231030431771) (lf 9298086833846011674640) (lf 16375529588) (lf 52231030431771)) (node (lf 8389107757) (lf 7600842277067709333544) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 141298653020180) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227927) (lf 909805195020632078) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 106661890015364) (lf 3473695) (lf 7305658328797149446158) (lf 106661890015364)) (node (lf 270353) (lf 7526974227183351070744) (lf 9224471026222716846154) (lf 270353)) (node (lf 4228243487) (lf 8855364989270316662824) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 1157516373765963798) (lf 6241820701) (lf 6241820701))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 945866977925742612) (lf 7453250302387237781643)) (node (lf 1342104577880981547) (lf 7896026202248525037592) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12101460473106039095304) (lf 8043618184630142189620) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892551) (lf 141298385207334) (lf 1892551) (lf 1892551))) (node (node (lf 82209907429036952849055752) (lf 3506559) (lf 93468823470106) (lf 82209907429036952849055752)) (node (lf 1450033) (lf 9371720694350722990108) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 9371927887421373104206) (lf 5436465229) (lf 5436465229)) (node (lf 138554908508340) (lf 17247944814) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1270064574955225115) (lf 9371657637358869921808) (lf 945847188595556390) (lf 1270064574955225115)) (node (lf 8120639513) (lf 7379481342685233922078) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 1157540562351046668) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056893) (lf 7453124193896525578252) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 9002920913168100835342) (lf 10134610055)) (node (lf 99517145063557) (lf 7822131139562495524888) (lf 99517145063557) (lf 99517145063557)) (node (lf 516129) (lf 7895990184446622285868) (lf 516129) (lf 516129)) (node (lf 8523604059) (lf 747686059164614682) (lf 8523604059) (lf 8523604059))) (node (node (lf 95117487743109) (lf 3539297) (lf 90170020102166) (lf 95117487743109)) (node (lf 26941055131685) (lf 9150485864056349065240) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813212455051) (lf 8043744286519220420662) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355549610152) (lf 93469293854762) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 46731190509573) (lf 981897981551394894) (lf 1098962979393536026) (lf 46731190509573)) (node (lf 11879686289) (lf 7527109337371195686940) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 9372063002007264231514) (lf 16174948553) (lf 16174948553)) (node (lf 136905641107641) (lf 9224011622776840503304) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 981886983818403978) (lf 7822203192758487072784) (lf 9002920928561263624234) (lf 981886983818403978)) (node (lf 67624193450027) (lf 8855274911780210950174) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901657) (lf 765700456868823054) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 738667312084975628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098951421956) (lf 3350935) (lf 765702099425329172) (lf 9740061028098951421956)) (node (lf 127005875314855) (lf 8043537104443686584344) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548449) (lf 7600896323561772761134) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 1157562553523453978) (lf 14966972575) (lf 14966972575))) (node (node (lf 25840603766799) (lf 3539313) (lf 9224137731262988501014) (lf 25840603766799)) (node (lf 97318390243469) (lf 9371927857734559154200) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432139) (lf 7896161328929044070458) (lf 14027432139) (lf 14027432139)) (node (lf 131957100478636) (lf 16375513121) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 118208171548823) (lf 7895891089861657165840) (lf 111061680865316) (lf 118208171548823)) (node (lf 12416622757) (lf 7896134290838605381660) (lf 12416622757) (lf 12416622757)) (node (lf 51132995624981) (lf 738678858701897736) (lf 51132995624981) (lf 51132995624981)) (node (lf 1144052860663447770) (lf 90169080578056) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 103914386186381) (lf 7822320286348798918672) (lf 115462277578826) (lf 103914386186381)) (node (lf 16845856923) (lf 9371873817837565493278) (lf 16845856923) (lf 16845856923)) (node (lf 50033349713947) (lf 1125988427059118094) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 891789699952721932) (lf 3244303) (lf 3244303)))) (node (node (node (lf 6198790635083801870468) (lf 3490121) (lf 909820588183601172) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 7822203197156533583896) (lf 101716168335525) (lf 101716168335525)) (node (lf 179226167328839) (lf 8855392014166615818286) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 1125990077601628196) (lf 1810649) (lf 1810649))) (node (node (lf 113810124955783) (lf 3219847) (lf 9224470997635414523926) (lf 113810124955783)) (node (lf 61027123585063) (lf 8855148809891132719132) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 9372026963314640552008) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 1157562556476244038) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210772) (lf 9150287701274697891856) (lf 1125990074984349732) (lf 84628054252200188107210772)) (node (lf 12416639127) (lf 6346436652957855711262) (lf 12416639127) (lf 12416639127)) (node (lf 48934106587207) (lf 88520081440780) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598973) (lf 137448081276936) (lf 16980598973) (lf 16980598973))) (node (node (lf 86441664369572614550798350) (lf 9298113855443775946768) (lf 909835983762571334) (lf 86441664369572614550798350)) (node (lf 12685107357) (lf 7379508369780556333096) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 108862456250388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 6124994650483552600078) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 2483101701) (lf 3309861) (lf 7453250295785603809294) (lf 2483101701)) (node (lf 1319057) (lf 8855139800492854706200) (lf 1126015363751788626) (lf 1319057)) (node (lf 12819325111) (lf 8855392010868080934952) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 891801246972297238) (lf 14832853197) (lf 14832853197))) (node (node (lf 42334217707533) (lf 3473749) (lf 1126010965704917012) (lf 42334217707533)) (node (lf 102816082665643) (lf 9297978751853001097240) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 16175128745) (lf 11409825834) (lf 16175128745) (lf 16175128745))) (node (node (lf 114908697059465) (lf 878297595049787416) (lf 115459056353306) (lf 114908697059465)) (node (lf 7583703087) (lf 7895990175650529263644) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 9372062995410194464846) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 1126034058066739316) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008792731) (lf 7822176171160722800656) (lf 115460130095146) (lf 102815008792731)) (node (lf 16711622839) (lf 8855220868584682405918) (lf 16711622839) (lf 16711622839)) (node (lf 972895731106496662) (lf 88520082243596) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105597) (lf 765688905285664780) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 78073245319182) (lf 13355901063)) (node (lf 94569275629700) (lf 9150296712871999160344) (lf 94569275629700) (lf 94569275629700)) (node (lf 466993) (lf 8043708252224643252268) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 10805788698) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552868493) (lf 3211631) (lf 9224110709665224228886) (lf 112711552868493)) (node (lf 33538124898317) (lf 7822347312344609701912) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410416439435) (lf 9371927874227233570870) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 13288874054) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981059645284720644) (lf 1144046259834699888) (lf 7453232293481722200100) (lf 10182981059645284720644)) (node (lf 16174686353) (lf 8855274910680699322396) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 9372081032898448162936) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 909801896485748744) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025429) (lf 9150368766067990708240) (lf 9002956957358282653738) (lf 33537051025429)) (node (lf 12685107371) (lf 7527172388865490616350) (lf 12685107371) (lf 12685107371)) (node (lf 14564384921) (lf 891801246435426318) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 93467883945996) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499207) (lf 3473729) (lf 90167335747604) (lf 110510650499207)) (node (lf 1035927981531660455) (lf 9371702677753190219800) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 2105529) (lf 9371783754641110941742) (lf 2105529) (lf 2105529)) (node (lf 778273) (lf 1157518573728776228) (lf 778273) (lf 778273))) (node (node (lf 1215997190170869775) (lf 3277175) (lf 10067230742) (lf 1215997190170869775)) (node (lf 12684992677) (lf 9372080980121890029592) (lf 12684992677) (lf 12684992677)) (node (lf 13758980237) (lf 9371909862027747311674) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574767) (lf 16778535034) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532423) (lf 9371630615761105649680) (lf 11006820388) (lf 118208171532423)) (node (lf 16443154597) (lf 8043735265026314502172) (lf 16443154597) (lf 16443154597)) (node (lf 12544200349672429731860) (lf 17248092168) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1135045110511911098) (lf 7305658325498614562824) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 8117414157133615939724) (lf 9298059812248247402512) (lf 137452510462026) (lf 8117414157133615939724)) (node (lf 4094124085) (lf 9150566932148176764958) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 88521021014036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457297) (lf 945832894944395276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379454317793767399558) (lf 3244363) (lf 13288128532) (lf 7379454317793767399558)) (node (lf 11879653543) (lf 9150368770466037219352) (lf 11879653543) (lf 11879653543)) (node (lf 118210990497927) (lf 9150548926545760272430) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777873) (lf 11141390374) (lf 1777873) (lf 1777873))) (node (node (lf 7600842271574581174410) (lf 3342715) (lf 7453223280784909303834) (lf 7600842271574581174410)) (node (lf 97318524510351) (lf 6715371533333206204444) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 9372026965513663807564) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131093) (lf 141300801060938) (lf 8121131093) (lf 8121131093))) (node (node (lf 119307280507017) (lf 6346391609265000529936) (lf 108862791794726) (lf 119307280507017)) (node (lf 12282290327) (lf 6862945487022662680606) (lf 12282290327) (lf 12282290327)) (node (lf 52232641470487) (lf 725164211797442572) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827243729007) (lf 9002920909869565952008) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 122606218076303) (lf 9371927853336512643088) (lf 945864780781600838) (lf 122606218076303)) (node (lf 16980091061) (lf 8855256902879259574312) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 115459526115348) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195163) (lf 7305604285601620901902) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 9463472261) (lf 3260711) (lf 115458251046926) (lf 9463472261)) (node (lf 3020234789) (lf 6346391613663047041048) (lf 3020234789) (lf 3020234789)) (node (lf 12819292335) (lf 9298122875837170237480) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 945844442500841494) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887797121270329483268) (lf 3473755) (lf 1126015363751493652) (lf 9887797121270329483268)) (node (lf 102816082649227) (lf 7896044216647034552344) (lf 102816082649227) (lf 102816082649227)) (node (lf 972891882211819656) (lf 7896134305132256542774) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16712081609) (lf 1157533967294447658) (lf 16712081609) (lf 16712081609))) (node (node (lf 7674566190327676371080) (lf 963877532842246168) (lf 137449289236506) (lf 7674566190327676371080)) (node (lf 3288670225) (lf 6862999529118679597084) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 9372081013107238862932) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537855774774) (lf 7453115184498247565320) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120409073885339) (lf 9297915697060171284496) (lf 137450362978346) (lf 120409073885339)) (node (lf 12416524441) (lf 6862999530218191224862) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 141296773791758) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 76973196083212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 3522863) (lf 10066509844) (lf 13745036271621)) (node (lf 30239724216359) (lf 6641584554839210524696) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 9372080991117006307372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 1157536165243994138) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552966797) (lf 3309935) (lf 7748380190965030502422) (lf 112711552966797)) (node (lf 97318390292645) (lf 9298086838244058185752) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058123378647646346) (lf 9372080996614564446262) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980467885) (lf 13557047370) (lf 16980467885) (lf 16980467885))) (node (node (lf 47830836387863) (lf 6198790635077291409424) (lf 9224119724561060380708) (lf 47830836387863)) (node (lf 1491124) (lf 7600959364060951412764) (lf 1491124) (lf 1491124)) (node (lf 185823505580115) (lf 1157502079175065608) (lf 185823505580115) (lf 185823505580115)) (node (lf 1702429936701104218) (lf 5682272789415183171592) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 51131384569883) (lf 9371756716550672252944) (lf 1125993373519167530) (lf 51131384569883)) (node (lf 138001394393243) (lf 7600977379558972555294) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 945844441963970574) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 111060070252556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110510650499205) (lf 3162439) (lf 11140382740) (lf 110510650499205)) (node (lf 1384489) (lf 7600833261072361553944) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9371864819434403758126) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056849) (lf 1157533966891794468) (lf 1056849) (lf 1056849))) (node (node (lf 113809185431691) (lf 3408249) (lf 891795196973989910) (lf 113809185431691)) (node (lf 1433647) (lf 6641539521041959993372) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9371927876426256826426) (lf 1695823) (lf 1695823)) (node (lf 1648386740367253550) (lf 945864784204152902) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 963857191877664902) (lf 6641530507245635469328) (lf 7748542328248197529636) (lf 963857191877664902)) (node (lf 65424767508519) (lf 8855419025868775440412) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771155) (lf 945844441561317384) (lf 134704738771155) (lf 134704738771155)) (node (lf 14020102025499227619420) (lf 7453250292487068925960) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 34636696870935) (lf 7822347307946563190800) (lf 137453047332946) (lf 34636696870935)) (node (lf 4094074925) (lf 9372026940224896368670) (lf 4094074925) (lf 4094074925)) (node (lf 121510733373595) (lf 141298250317844) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 738668406630416398) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11476770955) (lf 3391821) (lf 16375513108) (lf 11476770955)) (node (lf 11879653541) (lf 7379508360984463310872) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093634) (lf 9371927869829187059758) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1712289) (lf 909818394999078950) (lf 1712289) (lf 1712289))) (node (node (lf 9346855575561) (lf 3441021) (lf 9224110711864247484442) (lf 9346855575561)) (node (lf 105015105904783) (lf 7822176177757792567324) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439662223) (lf 8043744299713359953998) (lf 122609439662223) (lf 122609439662223)) (node (lf 7852433461) (lf 1157562556744679498) (lf 7852433461) (lf 7852433461))) (node (node (lf 7969822190145161576584) (lf 6862900443329807499280) (lf 134151559610406) (lf 7969822190145161576584)) (node (lf 3825655861) (lf 7822176178857304195102) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907527) (lf 747686058225090572) (lf 65427317907527) (lf 65427317907527)) (node (lf 115457138711704186097745982) (lf 945830696458010632) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191075032088930599054) (lf 9372080975723843518480) (lf 108859570896966) (lf 8191075032088930599054)) (node (lf 1564735) (lf 7600959370658021179432) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 141303619682324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326235) (lf 6125057700878335901710) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p40753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d689c8081031207747318574a2b710641e94e63807e0d6c0a287e50f4620b400a829520dd15d689c8081001a00243048189048207740c1813b007e041410780cd002a005c01e801106860cfc8ae932f226e450c7318295105a1e8c3e687e501b6051c26f862d0ada15d48ad8693090d4cbe1f5834f212e37d46f98179078a07f422f8237064e288289cc609031209040d981dd007e041410780fd002a005c00880c1055a4c3c147882d0f461f343f280db028e05141ad913908c2118c232915d0b9e4cb627491c4a2bb4cb48a751398ada18b426f85c7001e4cc499785cf09d215241a1833f266644e401c915ca6670fb4167834f213e37dc6fc932aa663130435b9082a65f4cbc996c343265a0cfa997d1371cc600e42ba915aa65b0fb4167834f212e37d46f9932b878a117a994c211083607f2993c0db094e4c963e688ef10e94c8e95b881aa64312a498fc87711154c763fe931b914223d298cc0db262f196c4315311802a004c7d052bba45621d23f4c57b257611b2120c041007e077412087e8a60f1aec344530389564c0443a83a50f460d0c3f2835b02891fa600980150fd23e82979c3e9260d1e0606d881d0cb723543e7457787220dea1d9c2df26190d7623186bb09810906020803f03ba1fa432d81b30206083c07e824105be0bc417680d326064c441d9801500264c0425583db10ea21e43d187ab0fca23cc0a3814506ba4bcc98387bf0e7e241c3c686350f010ece01f820f076612aa2b8c5770ae2198a1d9c015002621d443c87a30f561f943fd83b2a62300542e9931100fe41aa988c041007e1fa407e801700220304988930ea62b11ac43093138f4621d42535311858e45bc986c6b926194c3e00a906aa60706cc00a801700224c0a1d9c193028a0f6c1d992f3121221223f4c3670fd14c361e682aa8483010401f81dd04820d9c32d81b301fa0044986807f23394c3606082cd23394c0e98680c101860b34981530d80fe0204837447f88c211fa985c78d0c721e02984c78d0f014bce400885125e54c1e3c78613087e073442988fd10054c163c986e725fb10fc46488cb10ad4bce97992fca6070b6426b9142a603064c3fd87ab10f212aa478c88b0bab235447845758af615d42ea8663113a242445152ff80fe0b1c06047e9828a1fa43d5881f04894bf61ae8361087d4bee46188859212221297cd25f0951196e32d8041249f0b9c92782908cb7040c10780150026005c1f2865b039a4bde40387b910760af232dc1dd007e0104173824106ba0d841f280170026083c081865b087e214c3da883705794bd642088430f6a1edc4298805087e4bce32d81cc848309040a2881f25e322f43f452ef8f361e5c3ca8d190dae344a976c2e905e236c2975c5d1257d4ba633e845d08b602dc09052c5a58a11aa973c8a110cd1ece41185410f662242972c2e705294b8e01380f2a5c3006496fd2a7000249dc3fc52dd852a4b6e3d98834a5b320cc96bc0010f5e1eb296ac4ab25a7497c14a52d18f66208a967c82308de4b363d98868a59707740c980db0fee4b2647787cca58f1e6c3cc86a70d52122412f846b04864b1643388a110414b0e43087a310ea12aa960d2b908dd4afe2bc92bd88de4aee2a092b990c24ade477888890ef235443b52958f2e1e5435892950e9d4ad62b28caca52b4a54339866b24d217dc959c46325631ac43445295a4d23b1c35887970f2a1d441e686730cd649a494a85f6a55f0b7436652959d9a171c3cd879708b6114436586cd09ae0b7410c9295105e1a3c3d38ed51d72222c2bc8540a55b06d400c80a0a53b1e6c3cb929ca55719e43398562a55323ac3ee52a7836a0642952c6db0dae3282951c8a1111d4a8614b86cca53f22f4446529d85921b3294dc79b0f2e4a6625686caa52f097c12252958f361e5c36682ad1cb60b2474d929385d20a42948c2f1048d4a3e78784e71dd549a635887970f2a1d442f683cd24d14a360da801902714a2e0968dfea5131e6c3cc867d0cf21a3c943c49f0d5d4a1633c86730ad54a0e0da8138a5031a3c280527f91d61f1a93ec79b0f2e1b2a93dc4a924f3000443b927791aa1e92938c057024549a61d285c70f361e5c9348eab24e21b2a93ac111004e49ce03d80f4a4e33bdc3cd8797098612a443d87af10660a4c936c2ad0d9949a6930879b0f2e1b2c26185c7074a112411e845b060a49a43d3881d10c649b42e384c3244a20cc3d7887b09521a3c77e82e90f361e643ca8edd2466090c12f86af091211b438b926f8e323222936c3a524d21e9c431881d0cfa19ac751868f0a023a7c273846f08d612243cd87990f2a3ac4357825f048a1c64935c7171a2d49a64178877244a12a4751526780f6496a932c7990f2e0d5c3855263a4ba12aa930c4650d11497e419925d914221ea92dc033001d4966273925789564956237924110e9494e1568290a4a3018c0c0524f905a1e8c40d8242a49b00bc007524b80f64926013800ea48f01ec0075245a45a0a52921c833052949064778860a47f2354417523d9c8a3bdc2e78f00a477091c3d3881ca4731e643cb8c4118ce1bd463452379a1e1b5c68452358b1e1522919c2e924634894917c247245b20b4915c8ef103548a6273846ea44f388c1748e12a44b0ba414a522385d2091a910c4e70955487e78082e91d09487628d83210dcd) (ReplayFast.packedGroup 6 0x60c09d803f0082040c10780cd002a004c00b85750e6a09041be844308964c4c4028a1d07320e4c5118a2507c24cd48ae83d305160d2442192f50f6e102441c8a2105720a5c50f48058896110c1be839b073e0e5499c8b7716ea2dcc1e983e105160d2442192f50f6e102441c8b7105720a5c5b742418482077409d803f008200540098017007a2aec9a08a1d100a4d427cac1931bbb222c3fcc8d50ff1201601e803f02762aec0ee8043002e004c00a820f008215d49a08a29143a09040818f9507fe11042229353267e0a246ee83590d4a1bbc1b98a37144a0e1440292f3145e1c1c51c533f83ba04ec55d9341267e28729a9c017002600541078103007e010450e80431452112422083ff0e6a288c1f086a5146e0e2497992f5069a28e437786fb0ee6187c51748058b4e183c2ae8893112a1ed43db88df100a1ca421881cc9f2b00f401f8abb008206cc07e8015002e00447ca935320a1396e72d8e5908bd4d4e50e81b325fe0d4c9a94f95807e010450e80fd002a005c008905125fe08ec19682d51f294d4e39a818307a63e54513826d076241727cac7350306379c1e983b1144d15d612081dd030604ec021803f0082033400a8013002e00f42ba935308864c4c9aa8a1d1f2609bc7ca535588aa04ec99d53538aea09040ee813b007e010400a8013002e00f455d9327143a4d467c982731f294d3e35886d0a69b0f149a5c373068505e609d8178a6931a9451b53478d621b3a9a2c23b1f2535f619683f3045635ee6be8d7b08bd4d0e19683f304560b729a0c13b264d4cd61f09334a67f09cc82f4e719cde39c422f533d842a4cc433c845ea6770e7c8ba53038d721a2255dc183019a08440fe81832606062455d533987b60df41cd839f072a2dcc5ba933588024cce97a8348a65f1a4c344532b87e60cb422f5327842a05e255dc447019a07fc21286670c8a193c9988a7301a62aea989c21103f94c0e22380cd03fe106c21286670c9e4cc495bca9d01a6299a8bacb7922cf17040bd515d96ee0e7c5135139901210fc3dd88589bc7005482f4de19bc2378c22f506594aa4cdc60450639ce639d422f4e638d221a2272bc01520f137e65c79337144115d60d980fd002a005c0088575176f01fc06082c720a12dee2a08921a56e1f923e6c7fb117a20c22bac575048206cc0ee803f019a1f344908e63030604ec01f804101fa005c0088bb706b605143f287a30fee20b443a8193074a0d046fc8391055a0fcc14891311caa395c1b981fd16f6117a5dbc0fd00220d0c1d281930ff61eac41888791bf20e9400a8017055a2eda490c7cd0aea09040d981dd007e03344908e6381a64c0a490c13b007e03f400a801112420d6c0a287e50f461fdc416887503260e941a0839106a637e415682cf05224c4c82e49218306010407e801500220d0c19f83a526520d3c0c987fb0f5620c443c89211bf3032c26184a892430fac1d282ad059e08ac1478b710832379a3e6c0170f9a24840408df5802a414a5bdc325065a2dc2490c7cd036603f400b801122ce030a3e6c575048206cc0ee8183019a1f3400480811bea005400882df16f6418c16a82cf124245d26fac13b007e005401e80111bf208ec6fa932f068537e600a801705aa0b3c8ae8e6312430e9483283408f9b060c09d8043007e010407e8015007a004406082d5059e1f341ad81450fca1e8c3fb8193074a0d041c88ded20be37ac6fc45758aea248400a8017209e0bac82b492183ba06cc12081890aea034c89c803f01fa24841ad81450fca1e8c416887500224c9c06584c3094d4c9e00a82ad05aa0b3c149905d06da4c4e1b98de79bca379c22f4921819a060c0ee81b30482171c0c4857501a644e42e79313001a002416f813b007e010407e8015007a004449080cb09864c9c82e932b04a94c9e17584a710ea1e8c3f281470ada152484c531381fa005400b80110182030c15684c32626413c92fc4a724be0a4a989c0fd0022030c26180c1027600fc0208015007a24841ad814526261f92490c343067e4ca41158921266544e62ba82df031209040ee8015002e004489c8009010245d4831914305d64582831cb7b1beb08ec11b839106a6418c6fa8df306e64ce25bdc343067e0fac1a79063212e37d46f98b7b04a945d601f8015002e0ab48ae835b028a1f943d1882d264e0ab416a82cf052645d47508ea306da37e289cc1b301fa005c00880c32272459a993c2932285459e26b914ea27306cc07e801101820ab40c481dd030604ec021803f0082033400a803d0f9a0d6c0a287e50f4620b4149906aa0cb0e448318df51be637e61b9845e8f9b0d0c19f932904560d3c5bc8a1d1bd64cd22bac18903ba00fc00a857506b605143f287a3105a0a5483545758aea173c89c800d0312171c12081b303ba060c09d803f01fa033400a801700220d0c19f93290f9a032c2618df9209e0a54993882d09d61e8c3f281470ada15248b34df9802a0cfc1a7834307d6004411b932b052a20b43d187e5028e15b42a4909f20ca37dc6fc8b7aa67309b422f532b867e0d3c1a183eb20ba37946f3907516f709b499547cd801a171c021803f0082005400b803d055a02ac9998b7b0946036c3e687a3105a2ede147904e96f72dec5158bb707324cde10a93358b8205fa999c34f266608ac2a38549143a16c4998c21502fd)) (q (ReplayFast.packedGroup 6 0xc9c1f281c5100e1ee441d82b905160c2255dc2e70485299651280cf14c91f9609d803d264d15c62b880d301a22e3a2b8cbb9019e31622abc289038f1a4412e4195828a04ec021803f0082040c082820f019a00540098017007a004410885570fca0df42219313040a18a4322864b0c9e19440e38197032a15c452b8a4f149a290c3c684070e7a2aec1cb839114a628fc38983d7256f1df4428c851087d2aee52b8a4d14821c64840457188a6110c10780cd07320e4c1d0935f15aa15c455d889d001d2aee334866708c2127a44ec24b061515c61078a1115760d2495b41c7827603341088443040a194432586450cca18a422b844b041e4ccc5018a57149e29343c6860906ca071c525880110061efc3da889d114a198c2b885a10bae294c39a873726c62952999c13b019a084422182050ca2193c322931306fa03f41cc83932666114c221937100fa02249b28f92a6e30e642298443035e44e414b827906054cce1078b6f1086284455d83e1081a4cca3f2c7e526df108420d8342920f241c3df88c30dcd4db682c8fa1045603129b5c1d11f3121265068ab315362a1c3c683db038a200440187bf0f6a2124429843f070a2abc1da87350e7a1ce45558ab10e0618643b953698d4a2af40698a76a6bf4d7c559533b895a4cea9b3c46108e6003a9b0c07d1f314cee0618f988fcb155c108813b007e0104066801526260814335864f0ca21f940cb834107ea117c99d8a571492034c51e832b14a21b5483e533b87ea117c09d834325ef09dc1bd47e58276033410882050ca2192c322866b0cca18a42ab8145007e0104082820f002a004c3f292f71406295c5278a4d0f1a18241b281c71496200440187bf0f6a227445286630ae216842eb8a530e6a1cf439b8705148629541f58772a5ef004400b8013002a040c01f813b028a155c3f280fd019a4c4c10882050cd64cac9a0864f041e4d84193884326760f9497b81c4a6c3117c00a8013002e0d4c7c9534180fa030299dca5901a6297a3f2c13b019a084410286510c9619143148557028a00fc0208105041e0054009801700224d8456a933b147e280c5298a4f149a0f843f24ad58f1a1e4456a47e58c1207142d087e4915f1ef4457533b8022005c009801501fa033409d931304220814335933b0c8a4d029b2c27306054d8609d80cd04220814328864b0c8a19ac3328629041e4d8451f8a0314ae293c52683e1038a1e34304880110060d943df87b51496227445285710bae1cd439e8737148629541f893638e021dca9b0c0cd04220814322866b262603f499d9340a6bf1e349adca8714fe0d2454d5341835e01f49a28f93065a0b5c22f533b8422068489c832d07da117a89cc0c12689155e108813b019a00f42ab8443040a199c0bd47278e4e2f8e3db88e08fef071c3f2c663100623f4452472597f610445f14557842205e21b2c6030aad090689c81c4828b04ec021803f0082040c082820f019a005400b818303ba09040a28443089611549898365140228741cc83930742288c5128a370f220d240c687f70f461f940a381d50ab7180430d8621146628bc2abc62b0aad0d262008348886b0a5c125830286cb115409d803d267507f63c8834d10821ed442988df087e0d943924145848207740c1803f0082040c08280150026005c01e934103fa280450e8213028a110421a81d50c4218943138a2f145628e4828822b143e0f9c41e44c98426189405f81d6886b051422081dd007e00f40098015041e0414081818304824d040fe8a010426288c0ea86010c3618843128627146628bc5158a39086a1e3c37e935b0e761d8c47f89010f6e1ee444a88810ab6173c26445578b3e14e4331855726bb2294449c8fd11254d6e1ff8a27031a105c20e87f7144a28ec3d1837f0f1a1f9421f814710b2167c31a88ab8f7622ac331535988324d6451344358c1605141ff81fd007a004c1078105007e010c0ee8241268204ec21a83d7144e063420b841d08321fdc5128a3b1bf21e8c06987e5028e167c31a87190cc6228c45287bf0f6a241c43f877d0992174c980535987fe107c2138a2514764cfe3c68348828b077401f803d002e004c08281030082060c120934103fa28041098a1d028a0fd40ea86250c4e396c5158a39143e0f9c99f483d8c1620f29a9c473007520e63cb8799147228dc30683e70de6169c2ae82bd112a238c41c4e5b87ea0cb41158e5a828b00f400b8013002a083c0828103008200fc0c181dd04824d040fe8a1d14020044511814526a64d5e1fc9355847641429a9c21303aa117c3128627065a28ac51c8a1f07c64cfa9a8c59d0b6616fc2dc8a31146e28bc1c486fb0c1a15d299fc611107b0af4266883d110722b44415339887e4c24428c851266b24244834145802a005c3c587950f2e1e6451d8a39146e0f8c37a8389069a21043da8853087e101c206818d028a1fdc97ac8ef0fc94bce3c587950f2e1e6451d8a39146e10448b4c3e30712201637a880483fb00f401f818304824d0409d80cd042207f40ff84250882199432781d510852dde38a8719158d16068b485cf22c90d261eb837f087e16041a44b7391fa21025b7ca7b01a62b0255dca6501a62a2a508ca6301a62a02421ca0701a62842402c34d087e160642088fd10a515d63c8855d11261ed445288df0cc61604392424183ba) (q (ReplayFast.packedGroup 6 0xdfc5184851940e2894428878b0f2a1e643cd8a3b146e28d431c840d0e2a1b54483930890a3281c512832707ea084c22f842714761a9451b88498e2a420241cc78d0c061cf4331877d266a228a402c913041e03f406687af100a199c33785b30b7e16e45188a37145e1e441b28a3310721c9e393819d096e090241cca371462244c5128717107206749af936c90730fd410981d70482020425680c5045643f2402c52312260ae451883d50d4a28dc3c887e7145e0d94519834d089220e472d8a1e8fcf0fd4109862103aa076403e8727a6ce003c126803a87ab289415c8a310d4a0dfe51b871721010d361098850828f004401e8017002a0414081803f008606540e281790276083c066814703d207ac0688727100a167433c85b30b7e16e43f383ff140e0c9c109834d151e2b1c561837f0f221bec1a481fd153e0f545b7434d864e084c0a18a95151a1e441c4834d0df60d9422f85751522182c62c8a8887ff04ec55c8a0707fd1f9e09d87e6900b0c9c09d8849100a148c35282b9140e084c5158a8f158e1e441a48a9f07de106422f879515961c547014a2b82862a541a68a2b0f2a2a643898e029457084c22f842708322a6454287130ab62a44428c61b26750d361c4879107aa0ff421f8a9710a61bd43da8841069920161938213140e2a2c1bf88510d4a2af43c88349153a0fbc22f8797100a2afa428c42708322b0499f8a9c909304ec54082b90fcf2a0c0a18a0714f91c9e067813b041e03343d78a630a461c9c2ce866f0b6616fc2dc8a7114ee29bc3c883890df60d942ba8a730c1629ac054c4ad09ba02a49af47278a46033c0f581e90276083c3528a770f220e2415c8a71028629943f387270f2e29e4402c3e310091c9e10987270d011f9e30d862114e60d9453747278b420e243c886410c9a29cc53d87130ab6299c603832d14b20f7c21f872710a9156e1c487911ae1051e008803d002e00540828103007e010c0ca81c502f204ec1078a230ab60b7c1939359109228949a481c50426065401f8103041e005400b879107120d244288a2701b60fbc3e7845f0f4e1e5c3f38a39028e0f8c37a85a103f921461c4879104260d2451383ef08be1e543cb879b147628e451a840d0e2a0f8c36a88512615156e51182130276083c06687af1bf2156c2ce866f0b6616fc2dc9351146228dc5178a390f220e2437d836507fa15d451981d50c1606749af8a2a8ab7288c979852304262844518855b0d4a28dc3c88bee8ab728445188a23144a1a9451b87910692289c2ad916787de148c10981d503364d9c24f4f93899228aa5f7cbef0ab61a025f7c3890f2218a4320864d146628ec389841117de301c5138d7187ae1cf495b4c0784260fbc20b845e97df10441c48791065a0cd450f8a3507be1b5c99c4a118a4611c424f4179842605e2503c41f109309241bd42418a8a17da0e2c195028a010c01f80410206083c00a8013038a0df41208849148a2de457d839b074607a45f78a11180d21261be8399073e0e8453f8a29141a35c45574241838a0df40ca8145027600fc0208103041e0054009803d140e3e4c50e8a0303d20344524904b04820f8451f83911091412e3c8879314a61a7c5284f9388aa2ede09d9166940f07141be8195028a00fc08180150026005c008839907260e7c1d08a071f3203f40668bb708a6110c181826f20a1281e1078a65140e033c2048a011446284451b4a079442281c5318a771ae307a4508c3e10f2209023fbc0d301a228820e2c195028a04ec021803f008204141078015002600f40e28a11148a2de457d933103d616742de85c31802301c30787910fed28460e28195028a04ec01f804101fa0054009803d266e287406780d1147a28447cc4b6f8832117a508c011002e005401e813b266e28745248a110a4601f40618b6f088e112420c841f035a2904320861702861a042d98a4c96df00449a0832500fa2dbc0d44a118276375c8258dd9047208dc19283f308be107c424ca41028629343f2c5b30573191c2388598838b06540a28043007e040c10780fd019a005400980170fca28440e28a29141a033c0f48a69268a35cc6b88f931ade0ae4220884885730c9c15c936508be296c16283ed060609249ad5345923600449a25365857235f452d5345864e01f49a0800f035210d620c8434838b28440ca8015002607149a28f98a6c32184236534580fa0f0c0d4533b8c821a023d7c7af262507160e28a1101fa0054009801700224cec1969344a6774cec9a2d3411f314cee11583f326c544e66c18d8508bd3e5e30e84dc98b319042918449088e185c2568681092e140a5b7c01526c91ebe06980d11bf1071600887e5142206540a2803f0206083c00a8013002e44e40e282df083206b40d485c700fa022404593451f2e3e6c156829110661ebc43d8c59095507169b080fd019a06ac0d4841d038a148c9b386412676140a0e2c1c50f1a2dba89cc0111422065400a8013002e44e29b2c3ed1bda37ac22f5139a6c203f40d4913907da0cb49b182d91ae635bc22f53639bbe376c22f535f8a524d9c32084ad0a054cce2138419083e4d7a989ca2d019e29b262cc0d126b2288a5dcc853087d21262138419083e21249af4a11828a210e00a904c87ff050c54541c587fe083c4218a1107c2071440187b510a610fc1c493688573) (ReplayFast.packedGroup 6 0x76459647e58f2a24a4339845d08ae11446ff81d9165a1f94007880506b21f9c1e5833a900b1e5433c845d08ae4a140108cad030204ac54c47e79d5a36543ca845b08a2201473447e59b2a1e5433e845d08b611443f3808901061a4c09087e504b62714138809305ba30c2402c2dd056a30c23f3ce8b0f2a116c224808901063ab46e4830305ce31323f2cdc90f2a19f422e845b1aca048c07f89c48f830f3c1a147af9dde139c7884727810606c2300c5410b3b000444688bd0f5115d61e781a88ab707cc0d54435a47e222a1bfc8eb0f810df6002867308ba11440d58365815a07621a4c7970f2a49a43a742b990464b34236424b8b1e05120fec03702890716041800e8343173429f419d8f361e5c35a86ca83371e543268680832b106c0d0820282f70cb4115828882f305e41ee83d9161905e658483e71675051e3c885a10c56198a0a2c461090d0416294849e815311243358202807f010c01f80410206041410780cd002a005c01e8011032a07140a2837d08ae051c0bc8a1d148a033c0f481eb01a228f4524904b0a4605ec525837f0b3a19bc2d985bf149a294c0a183651482293c1c88a3f0df615d430580a9148d05ee291891508ae084c09d86210b721a041a6864d0c8e293c52b8a4d028629041cb839114a628fc389855b14861ebc0cd834882f3051c1be813b041e03341cc8393074205e40ce81e903d603440bd891b150e2a9453f8aaf02861e44554935b0496066c1a48aa70b4e1bec0fe83e31562189c15c43498c420ae20cdc19b001d0ae622583fe82f70e841c9839906fa04ec0bd82b906921f944248a8f15062b1c2d386fb03fa0f7c530843507ae0a5c54f443588a6110c184434987420e4c1cc84530896110c1be891d15022a2c55e8ab70f22169c37d834903fa2a741ef843514bd0ae62b6814310922a2c53e8a950b4e1bec2ba85230f221804305880501522a220bdc3a107260e64229844b027616e439387e70572247c5478a83158e1e441a4817b153d1f9e1d083930732114c225891d15022a2c55e8791069205ec54e47278b7218841d083930732115c229844b0426050c545891914fa2a54291834d0d022a443268a990e26156c0bd8a84833b03341d083930732114c225844306fa083c4898a23144a28dc3c8834922ba067451785a70df607f41ef8a1f086b10d414b830304de0b74053800e833b244c066839908a6112c0bdc621042607540cd800f086a4d520bcc393028e04ec3fb8a65262605e4067814314d21f945384179828e1fdc989839314ca0e841cc845708960df41078a29144628dc3c8834922ba05e451785a70df607f41ef8a1f02f616cc51883650aea28cc305819f1f2505ee2918a11069a28c41b28a3282f31fdc98986210b72459a0a3c21302760e7c1ca8179028e2fc40a18c030b6e05ea0bcc39f042604ec8ba414784262eda0a2c1c5032a010c01f80410206041410780fd019a00540098017007a00440a28179143a291406781e901a228f45248147033a35cc6ef83d585b208da0cec3f5122a084c09d904b07aa292c1bf86670cde16cc526814306ca2904527841f08be0c94393819d001e1ebe12893528e4f084c12081d7096e12b406243d587ea148c10986210b721a043238a4d0286290420f845f064a08dc8284147827628fc0a3878b0f2e1e64832916914a5051e51f8a450a46412c0a38a4b06fe167433385b30b7e2934529836507121bec52785750c16291c256850686ff292c291834d1422293c1b28a4c828f29142dc8a450a46084c31086810c8e29340a18a41083e4d5c22f832526a905160e28213032a051409d8043007e040c082820f01fa033400a8013002e00f40088179028e246c51480cf03d207ac0688a69154a0c9c1bf83f51bda117c1ea84270832107c2ce8ab315362a1c0a18aa90b6216d45538aaf0e2a20e45558727033a003c125c47d049600ea393c66f07ea0ffe10981d487ab0fd4193821308be109c20c841f15662a6c54381431552191c1ea8aaf0e2a1c9c55385a710722aac1ff834c8e4f0fd410986210d0207540ec852100fa1c9c06243d59536084c1ea8aa7209a4dac34083ff8a422a8c1ff8a5b0e4f08ac82843ff87b220f21eac7050e650dfe193821314fe4ccc1bf845f0f161e5c3cc8ab122d22aba1bfc3ef07fa2ac43c78a0726b5051e008803d002e004c00a8105020600fc0218195038a05e410981450276083c07e80cd028e0fd41bf81e903d603441ea859d0cce19bc33c85b30b7e16e4393832707fe117c2138419083e21243f38a8f15962a7c5bb8839158a31643d747e7884e107c56a8143100a2a6454a8c590e261ebe88e819d26d91c9e067813b041e03343d7891714e229dc53781430f2229941b2872714e50f5606881eb03d2083c1ea8ded0fcd2126546814315851f9e19383f5042604ec22f8427083e1a943f382b915822a2c4248abc8fcf0fd4109832708be109c20c841f0d4a2b541ff8523069a1f9c4028a8f158e2b2c54f8ac3158a169c5bb8838900b050c546836515211f9e1fa82130c4207540ec807d03610f560f580cf0276083c06687af122e0ae4538814314ca1f9c537859f07aa1e2c3cb879914f229dc379860d0cc64d742ae43d58a460d3453983650f221a9453b437f900a281c51283d50b6616fc1bf43d5940e21441ea8a2c86ff)))) (q (q (ReplayFast.packedGroup 6 0x2a468a89fb16d22f7c06881871b4d2a164738a83915a1fca540c3170dd129f673e8e9f05d23b9253cce9b1d9a0ba473c4a73810e29ca53bc6130cc529ce018800e839b0fa40e647e58dea1f92538c79b0f2e1b3248ec79b0f322472537c6830d4d228e53288a28faf1fc447188a68f731ee43eb4a6b8f7e202c0f74a6791862996484880a94c705cc4ee81cc91a323bc4684a5f80fa02a252dc0a3001d296609289fa94af1e643cb87951a6e1c5c6954a538cc61ca45f188a69497322c36c8d189493116c22b8451089200ac01a933c948f28fc3cd87990cf219f49434a458f361e643574a3f8f361e6433e867908b6115c144849f0d221a9a51ec6f52515210637a83e306961ca442088fd11bd28ee3cd87990d2209ec3544a3780ba017c3574a358f7a1f6a517c07d03a928ae21f88550f6e23843944a258f16288e46f8728938b1e6c3cc869104e61aa2494c929138a1e5c3cd86d30f32247c1158a1f8d961a0c3544929938a24a43cb879b0da61e543cc8cf919f6324450886f5123e0b2411c82731e163ab43ca845b08920c1474582e918bd247e3cb879b123e1b4a508c7990f2e1c2a4eec80311fa1fba4e2c7990f2a33e43cb8cfb13ba1bd44e28c9093bb1e5c3cd86d3059a02443ca8cf70f1619f4335845b08921b2c35886b314222d2c05989dd041e0c8c28f86e9119a1eec3ec810b019a0c242838c5f01a633ca508c7950f2e33ec3c586730cd61144224820b0c260fa43b389030f7620240e5818307a617ec662818919e9281e3dc88c8938b1e5c3cd86d305b2115c22886ef06b124a63cb879b0da61e643ca8cf919f61e2c33c845d08ae114449480b91696007c0c089c5156a32442d7838f0f561bbc0118358938b1e643ca8cf907121e5c67d86f50f1619e422e8457125202e45a581810f5616bc55a49298f321e5467c879719f61e2c33c867308ba115c228891f004208c4648818103b21bd41c48ab5169616bc3d5491f88b611440ce82dc923b1a9c48dc79b0f2e246634186cc90db232c436491780aa003a48ac79b0f3208ac35749138f7a20aa41bc83d001d20be3cc87970e11209e2c78162904b022c00748238e521bbc2b548198cf2117422b818087cf0c8c28f810e80b31e543cc8cbd0cf219cc1f380590b4e158c65648058ba63bca3fac3230a3e1ba23f2c3e30ecd01661f3879b0f2e016436586cd0f2a19cc22e84510fca1fd459680bf03b11fd63ca8799197a1e6c65d8797197e1e2c33c845d08ae184c1f487670f5623ec21b838d071e1ed45fd8a99118a0604374806d0a36326a3f2c7950f3232f43cb8cbf0cf219cc37786f325691eae1f486130e521d9c46f87a391fa23ea1f3c79b0f2e016436586cd0f2a1e6465e8cbb197e1e2c339845d08a20f9c5fd838d06421eac3d1872911be23843da87b711f6231c37486590a3e1d9c4e283e9016e208a3d1c7a304321e6c3cb80590d961b343ca8799197a24a433c845d08ae16ac2d78c9b1532060441e8063001e02ac1a1829b0fc91e8e3d587950f3632ec1f38bfb06421e6465e838d0f1619e422e84570f461ca432e85af0dd22a6446381810f6e00f4412826a8f571e5c3ca8799197a1bc465f479f8cfa117422d879e8f4f4a2435447a38f2a1e6c65d83210f3232f41c6879700b21b2c366878b0cfa117422d88e111ca1edc3dc88c7104e1ba4135851f007a27143cfc0b702490f9e3cd879700b21b34156879512521e6412f87a30e161a241a2822b06860e9434883e70f3e37b21f3c45b08ae11442248e531cda0d241f38e708f3f007411488150f3e20641228e788f471e543cc8cbd04be1e5c02c8cbf12521a241a183a50de21a447458f1506923c641f3c2451036207c3d187ab11da235c3a2871f0b8e15b42a4431d8d3a1a2215ec7bd0fe9016618e82bd0f321e5c35a86b1100a1c24341879b0cf219cc35486a70ac60244377879512521144224834307a601f41f3805900cb019400743e783061e543cc8cbd0f2e32fc3c5867d0cf2117422b8181093e2a64106838f0b5e1ca446f88e10f6a1edc40188fb118e0f9c0cf8b2d0867184c1f481ca87cf1e543cd8cbb0f2e32fc494878b196e152430384710ece329c21985130dd10c7635a87e5057b1e543cc8cbd0f2e32fc37887a704321e543cd8cbb0f2e32fc3c5809105b230c418e83e7057a20dc41d87b50f72231448087670cb21ba23d3c82f0d661e543cc879b19761e5c65f878b0cfa19cc22e845103b22cb430983e90ece23ec3da88c50f4e1c247cb86d3193a08ac28b8bfb120f0c84374482f8f2a1e6465e8797197e323438586f5105e1e9a428c1890e76393a417c0910f2a1e6465e879b19761e5c65f878b0cf219cc402821905b230c418e83e7057a20ec2b587b9195a2404379860d0ecd201622b845106b20cfa3f2c7970f3619f4339845b08a20b743f247e78f361e5c33e86730fcb1b3436986b309b91e9e3ca84510ce611740ec8b2d125219f43358d951bfe06d472488510fce20143d387e5001e3b9c041808b1b92140c77c84e9194d1e9e6ff879508a219cc22e81d9165a21443f388051b2a3ab400c867d08b600043d287a7068620bc1d28293055a024c11b89c500aa0492428c79508a219cc22e81d9165a36546ff81b51c9221261e58342907b19e422e845702fa00a40c048398ce6117422881d89047) (q (ReplayFast.packedGroup 6 0x116c05189fb024a019c03486ae81471e543cc879b1a66040469380a3192a040c0a6838d028e309a0a6c7950f36028c64a81011a4e214c10587970f2a1e6c69a83e90f16237c3cc8d330b42040c21f88a50cf2117422b845103020534010815186b21bbc394414d8f2a1e6c49b88370f2a1e643cd8d330b421e5c69a86130416015c3c5814d17be18dc3318519150e24a20a6c79b0f2a19ac22e814d00b210042048ce1190a03a40ca414788ba115c33c8181007a20f43ca87990f3634cc2d088a50fa61e5c69a8613041624dc3c5806d00c233bc28e8663028e043431b8d2d019a2f7c05481a3001d040e02b879b0f2a24dc33c845d08ae0c7c18d8315184e30f4642934305320604030883682031e543cd88530f2e34d41f4820b0f3234cc3c5814f02a605445ef8059070a102c21f87950f36028c64a87990cf2117422b81810202040c4fd80670d5d040e02b879b0f2a24dc18f831b062a309c61e8c8500c24d0c14c800e82031e6c3ca806900da27ec18f8c268147214c40687ef0f2e1e543cd8d3507d2082c02b87991a661e2c33e845d08b60e240518ad3039a19542d085ab1a4e33bc544814f02a62f7c02c840b087e07c4066812113f6040c3cd87950cf2115c216831f0202309c0f8806d17be053c99841038f2a1e6c3cc8d33039a16ac67785a11a4e19543f780a315a60e24429880d0f2e34d41f4820b00ae1e2c6ba814f02a62f7c02c840b087e07c418f8103184e01b469f41cd8f2a1e6c3cc8d3307121e5c69a86f51449028e1c4820b0b5e04a40b740578f2e1e543cd8d350f3234cc048856515a608342d7838f0146325421981cd0ce6117422881d50f2a1e6c1888057126e1efa219c79b0f2a1594569843317be028c64a831100ae24dc339845d08a2003c03d807d153a04a46ec81dd1b3d028e051845708a227141ac86ef0622015c3ca87990f3634cc2b28ad3071e16bc3cb8d35126e1e2c339845d08a2003c03e81d50f562da2422c20d14c51efe03e800e8f4f238c3f843118f2a1e643cd8d330aca2b4c01188270dde0e3c2d7878b0f4e1ca447087b710aa23743df8845142210cc5ef80a3047a0c4402c813d08160da2413c7970f2a1e6c69a87991a6619e4339845708a228f2219ca2300ae1e543cd8937001e008c2b28ad30f2e34d43cc8d330cf219cc22b8451147a284493286ef00ae1e543cc879b1a661594569838f0b5e1e5c3c586790ce619ac22e8449003e1e9c3948709147e237c47085630f6a1edc401885506220d0c2198827040110ce3ca879b0aca2b4c10680910f2e34d40c1819708662da2188c0a30f2a1e643cd8d330aca2b4c1c7820d0f2e34d43c583390492338464283dd080610fc18a831113f602bc61e47a7803e1e6c3cc87a6839b2da43098129039a27740b74a45817202ec3694a2388ba01ec52f40a380ae1e6c3ca8937148a028c00740a58f6a288a051c79b0f2e1e5422e845b089201fc03d807d152a0c0c0548c8517be033c4fd80a501461b4a54ec1d516d12a6622b845106b129163cd87990cfa19e422d84570046007c1448a45093e2a5e34786a8947b15ac1ac8d1d147a325254ac7970f2a1e6c69a86730cd61144224807f00f601f40408dad252a0f4c2fd8dd119c21cec6964477803e003a02bc7950f3624dc004847700aa00cc017803101c2038c6428d1500ae38647078e23244e139c70e86bb054e02dc25e40578f2a1e6c23b856515a601540198031005e200202ac7990f3619f422e845b0246015c02a86ae88ef1e543cd845b089227ec23b8027005200b40158a950616321254ac7950f3619ac224845d040a2f7c2b28ad3019e20046d144778f2a1e6c4fd856515a611dc54a8cef00922a5c6a18d5b0f361e5433e866b0a12358c2768d14952f00bc01888011a952a563ca879b0aca2b4c4fd8477152319e433e849e951b116c224889c88ef0024001879b0f2a1e64335845d089200dc019820517be1a3c23b86a71a4e4d9c09f8d1501a2368a44cc7f111c61f52400c79b0f2a19e43358457089216641bd8d27028201623ddc7bb113111de3cd87950cfa117422d847d005a11dc68a812319de27ec02480d11a85159641e8a8b151204ec048879b0f2a24dc3cc879708ba003c03f807b00fa020451780a916d22f7c2b28a8d152201640a98d270c6e20040c28ce106721c2a405c2eb1d1120063cb87950f3634d41f4861304161e2c22884490396200440487bf0f76202c48181ed0ec6101439a83d319c12a463cb87950f3634d41f4861304161e2c339866b08162a440e5880110121efc3dd880b120607b43b186310e6a17ec6964a9188161e543cc879b1a660e143cb8d3507d2184c3c586730cd6061c69685fb0e6a4a543b1836911f224264848844951b1e5c3ca879b1a6a0fa4309845d01522f7c09d87991a661e2c339866b1c9237240c381e31a5a17ec39a92950ec63a2c47c83770f7e0164422838506d115963ca879b08ba02a45ef87971a6a24dc3cc8d330cf219cc33586ef0de61bd468e8c950aca2a340b2854906ee0ce42fd8ce1252a06147184a8d8f2a1e6c22e80a917be19f433585430b1e34b428181871a2a369c71f84e91c792a2e33c845d08ae007c0c04a2f8ce611742288a2e9513117422b867902f92a1e3cd87950cfa19cc22e845b08a213742598087011612bc696812103ae) (ReplayFast.packedGroup 6 0x19cc22888510146214c2388d190a261c242b185431a62003c316807d0cc607543048b6c90a7214405187950f2e24e433e866b090e003c040807b0a0d2146548882f8f2e1e6422b879b0d5e1a9c348870b02f62472413c5990ac9208e1c6838f185601b456b481385120a723f3c565197d1b062c7815e8147028c3f345658f2e1e5452b86c11a55028e05185649013152c38444b1841a0e3c2d7816f150a1ca20e4c61307d21d9c0e48903115a2022243c4610d1e121a14ec79b0f322a5a051c29d01460b2425846c1828238a2258c4510ce611740ec8461123e1b04997845b08ae11241e581a906860aac1bd81f306150a762308451089212c440683d30d1e0a72200c0570f321e5c3ca878b18522c1c6158bed0416184c1f4831708021d9c3d18852901b1184401c68f25610a763b1829d0d1120064008b65167a062c57a48018c562ed40c38cde896312c43f7c6b50f691f4e35d87b588c2169e34786888963169c3cb87950f6a12c23a9c05f024912c6228845b24ca0b74339879b0f2e19ac2fd86d3096229c22d3c67308a211740eb87950cf219ac224875324ca1f4c2d38cdf167a061c5da8201105e12d42b145a788a24994339845d03ae028c3ca867d0fde2d9431583110152169c26e47ef88a2116c16e87970f2a115c224818916da2c3c39d8eb51b360ad473847d388a2116c16e87970f2a35e471a8e4f1c5a0ad461f8c3b0e7630d23a9c7970f2a1d4a2d3c46109f61acc26044b588c248d2051c0a3010e169c25a47bd8316393a3dbc7970f2a19cc33585fb0f6b1ac43a846f58f7a204a25ac0a3010e19cc3cd87970cfa073626e86d28147028c3cd87970dea1ed40e684b50d991ed604787638f361e5c35a86cc8eab0e34388d2fd0dd11bd62b2808d0b4d18ae0c4818517b5169e3cd87990d1e1aa433e867309ba247c1158a108acb114422d855da4ca0b720a8c79502a22c72219ce931c6239d40d1c3b1052505463cb8795191631fc4288c56828f062472741038762315a051c79b0f321e5c04480a314221b4c9a18a1e8147022c339867d09b9015e3cd87950ce611742288057014607645b440a58d621d52051c0570f2a1e6c33e845d08b6115c2288449014604ec0818125267a27ec56980a51252025469f81691ae5029633e8057014a19cc26e41038f2e1e543cd8d350f3234cc3c586f515a616bc1c781030dde1eaa081c7950f3600f40a880a5014604ec3cb87950f3634d41f486130f3234cc3c586790ce619ac22e845708921bcc2d38103030608045ef81871a5a17ec2fb87350a6e1d8c47f87b7112a1564095855c82071e543cc879b1a661e5c69a80a302760fa4309867908ba115c0a340a5814604ec3cb87950f3634d41f486130f3234cc33c845d08ae040c0c180a5007a068c68e81478aba169c105838f025605cc4ee81c8814b1e6c3ca80a503463472052c7950f321e6c699845b0892114422b80a302764cf4569838f0b5e1e5c69a878b0de602940a341a38f2a1e6c08181a31a5a17bc95541a3814604ec3ca879b0cf219ac22e8449034618b4318862b1a2a2f7c693820509f616620d1c5c70206022c0d981af0206060c051813b00ae1e6c3ca87970cf219cc22e845b08ae11441e5817d03462b4c0958d1d0d6615ac93292ae88030e14204843e8347028c09d80570f361e5433c845d08ae05f46b981a315a5040e051813b00ae1e6c3cb87950cd61174224820117be040c69681870c6235e437a8ad3027a01640d18129192a100472786b706721d52200c7970f2a1e6c69a873b067233820d1c7950f321e6c699838f0b5e1e5c69a83e90c26082c02b878b0cfa117422d81c910061ed43f788a502e6198c01e810914b1040e051813b0f2a1e6c33c845d08ae15743ca879b0206100468e812b1bb1040e3ca879b089219ac051813b08ba08045ef893708a2061467085651a3a1bd4569812b08661cd41e9808d0206068a37ac0a302762a222b2c7950f36028c09d845d0cf2115c200855d82fa2b4a0d1c1a3001d10063ca879b089219ac051813b08ba08045ef8679080110ce3cb87950f3634d41f486130f3234cc3c586f30b4e1d8c47f842d8f6e22542ae41038f2a1e6c224866b014604ec22e820117be061467081df0f2e1e6433c8457020610b40be8ad3027a209c02c83390e2110b63ca879b089219ac09d845d04022f7c33c845702fa2b4c200c13f1a4e150c2ca4103814604ec3cd87950cf219cc22e8457004205f4569813f1a4e040c68e81078a86158a081c7950f321e6c699845d08ae028c09d867902fa2b4c1c7867d08b6015c09289fb0f2e34d41f4820b0f16051c08187b51ae6351c4298107087d0c46228845b05ba07363cd87970da5068e3ca879b089219ac051813b08ba08045ef80a303ba015c0d18d6d036a367a0d1c13b0f361e5422d845708a21124013803300624cf44008ad2829b009c0a64195811a003a0a6c085001d028e05187b5029a1bbc3cd8795028e05469428d1c829b1e6c3ca80a30f6a23ec3cb8d3507d2184c3c58766828f1e543cd88fb0f2e34d41f486130f3234cc3c586f30ecd040e3cd87950cf2117422b812b03022b4a051c7950f36082c3cc8d330f1619e433987ef11be028c56985af071e05bc09588231a3904063c5845708a20542051c67908ba115c0be80570f2a1e643cd867d08ba))) (q (ReplayFast.packedGroup 6 0x3863cb87950f3234dc2d78091014619e433980b7016a30fc5b683e501c21f9e095860f1089196601e80a30f2e1e543cc8d3700ae117433e86790ce6116c32e86590a3e145c4ff8cfb024201ac03480b7016a02446158ad7187e2db41c683e5108a1f6609580e0868f015c3cb879506420c8c615806b13fd019e3ca8797068e2b5c3cc879b0d5e09ec03389ff038719f4335845b0892070a1a3c34702761e5c3ca87991a6e33c42d5803d0f361e2c106838f02e21fcc45688e70e521abc142862b81461e5c3ca87991a6e19e4339845708a20d642b58565992e1bec68f43e78bde164a1a3c7950f2e2a2456b879b0f321abc14283e70f2e1e5405186790ce6115c2288359192e0d1c6ff812d01c10f9e3ca879715122b5c335844908ba08145f083e71c190d1e3cb87950cd6112422e820517c20d1c6ea83e78f2e1e5433c866b0c5503862b58d1e80ab1e5c3ca866b08920384015802d0cfa116c02a89ff0387142418581c281c31e5c3ca80e119e2117433e86790cd6116c22b8449024627fc1f38039006e05fc1028ad717c201246a180cf0616322a1f3c7950f2e19f422d845d024627fc070879b0f3219ac22486af0a1222740e1c7970f2a346402b8c8b0db21f62070c3e70f2a1e5c0e189ff08b6112468c80e10aca00d418587d98f2e1e5468c8c8b01a637122b2c7970f2a346407081c313fe11743358449040a2f840688dc48abb2334239c8ad0fb1070e22e867d08b649c2070c7970f2a015c33c866b08b6112436c8c8b06162924128803500722b5c4138cbe81471e5c3ca87991a6e015c3c586ef014620f456b820d071e16bc39488e111c61f5446381c30122038402a89ff0646147c373810f0092011c6788c2b07ce3464546855c87cf19f433584730a1103860e180910f2e1e543cc8d370dde028c41e8ad7071e1e2c2d7872911c2238c46387d5041a015c06681eb13fe03840718c8b1a320c5c28986d90dcd07ae191851f0215070e3cb87950f3234dc37780a3107a2b5c1c7878b0b5e1ca447088e30faa083402b845d0cf219cc22881d916da0c444ff83230a3e0f9c0e180cd0066042c0868095009233ec0828cf08387015c3ca879701460c444ff83230f161e6469b86ef107a2b5c1c785af0e52238447188c70a3e1b9c33e866b08b611240e181eb006e00d4284830b1495157636c8c8a83d707ac07f8d9f02d2368a0f5cd7302d235d20e1c7950f2e028c18889ff07ce015c28f84510ce611740ec8b6d0f3234dc377883d15ae0e3c3c585af0e52239c45687f311c2238c453820d0cd611246a18d3f1a8e05c40e1813b0cc608140f58be087cf015c191878b0f2e1e543cc8d370dde028c41e8ad7071e16bc39488e111c6147c3ea820d08ba19f4335845b089200f4016802b0052009c08682050a120c2c5f08d1901aa322a188c45d0cfa116c09280270241028e37787970f2a1e6469b878b08ba19e4339866b08ae114422480a3007a28ec188849907ce07645b6820b0aba2b5c1c785af0e52239c45687f302e204ec2cc837b0fcd15763cb879508a219cc22e83e703b22db410580a30622159401e8799127219f422d806913fe1c24007882f0126025461f8cfb1f2e02342ae482f80ae147c191878b021e1f6445688cd0fe90f9e05183110aca28ec01e87970f2a1e6469b893900ae1e2c22d844901220f9c56b806900da27fc615820f0646147c1c6810f0fb2003c456807f00f620a4466830304d21b9c9768c8a87cf0244051803d0dde1e5c3ca87991a6e015c3c5820d071e16bc39488e111c61f5441783e713fd20be3cb87950f3234dc2d7838f014600f410686ef0f161ca447388ad0fe605c409d83110932117433c866b089204441028be10c5704fc2cc8d2a862315940518a3b0dde1e5c3ca87991a6e015c3cd878b0cfa19ac22d844919e21abc353851b0b561a3c188862b15ae01c41c781110e52142418588e11a32322c47186d9062e231c373462b8f2e1e5449c80570cfa19ac22d8449106e019c040807f144601ec4ff850106062f8468c8c8b019e1b646e2431188a2028c3cd87990d5e0a143cb86a70d1e15943ca893900ae117433e86730cd6116c22481d916da0c4456b8837123a0b74046808501120a6c14c8501040633943db8c8b1a3218ac36c8e448623028c3cd87990d5e0a143cb87950aca24e422e867d0ce6116c0b380710242003c042808709ba0c422b2c0a30dde1e5c3ca87991a6e015c3cd878b105e33c435785ab00c2017456b89ff071e1592417c7970f2a1bbc3cc8d3700ae1e2c031805f15ae27fc1c785af0acb1ca447088e30807231c3fa40a38dde1e5c3ca87991a6e1e2c22e867d0cf219cc22d845703022b5c4178403027612c424f80a3053a1594011828906ee1c240b1858f0ac515963ca879715ae24e422e86790ce611443df81d516da04ac68f85630b1e003c511815e880720bc33e8679093e214441787970f2a1e6469b86ef08ba115c33c818115ae0e3c3c585af0e5223844718855114e083402b845b01460a740118a1105121c2495588530aca32fc19c824919ca322c18b8403087e0f6c1ec8b6d017230fa429c0570f2e1e543c584710a86346469885130c5a198c304860516da02ec67d4851905e1e5c3ca87991a6e1bbc22e84570cf2060456b838f0f1616bc39488e111c6229c106893900ae) (q (ReplayFast.packedGroup 6 0x36e2483c2991d3621ec45088330522240e97688fb8d2236b2451c6911d010a663ca86830f2e0a643a8829b12350a7e4d589d901aa260a14cc08d0ce6022433585fb08ba0214054845100fe075c22d867d02421e5428382991c7e3bfc6de8ef711460a7c470c80111bb1ddc77e48a38f361e5445188dd1d020bc44da89ad0daa26ea46ec7950d263b7477e84ed0eee27a2451c79b0f2a228c06880d3172e1b545ce4299811a19cc044866b0bf6117404280a900fe116c33e812108920a6443884eb09d239147888ee50ba61a4c18588c7918e261c06a89b2918f03440698b9490e31e5422d84491b8a369c6e884e70ba636e4349830b1b9a1ddc02b86d918fd0a66046866b010a19f42838673011217ec22e80a908a201fc0eb845b02421e5c3ca82991c8a364c6e28f110ba634345a88d0f13c62f1c39c8093019e332461b829718c90a660468673011219ac2fd845d010a02a4228807f03ae116c33e812110e23744727891b05320a6c44e88a3138e06144b248a3913a033c589818718c922763cd8795179e2f2436b8b9090e3022443885d31c7121c63cd87970f2a34246868d0f0dae1ce4632829f1991215634187970f2a1d440d3874e90a738d475187950ce619ac75a85fb0ba61ddc68748518d260c12422c57113991f3e0ee807981b6000493b87ce80ef01e40018076907b082c095838b02e520e61fc8764906f1e4c483482f865e0482415c6e11053129c92e88be904f190c3c448238c92164a40ccc4b24de31da3f9c3750686106c0ae47f18a660cdc09147e78a52185c34047db8f261b9a3ecc53102411f5e383861f0ee51d9610981d88df705940b080290736060232cc3e90ec910a632884290f1101b60a9839500d918ae2d986470a461a022b2c6930615100e01780f0862b198c45181f084d709ac4dd831713f509ae19183151909070e105878f14ed05fe3c7860d0dfa1d9a05ac6630fae05ba051c081097501b62db817c80d300a4007405588a2115c339867908ba1e543cb89390146015405a808502fe01a456b856b00da37b468f81d916da04c464b8359004220da034cded01461e5c3ca845d0cf219cc228856b00da01a20bfc0a30f2e1e543cc8d3708ba19f433c867308b61144036812513fe083c0bf813b10322b5c1c785af0386238c3f8816f0ad601a60ec806882ff1e543cb867d08b61174036812513fe19e422b817f15ae09ac67880491aad09ae33c867d0f321e6c24f868f0d521e543cb867d08ba01b422b867902fe2b5c24f80550f3234dc3c585af071e070c47188e10e5202d4042840304d61f62201c0330cfa116c22e8125010a19cc22b828905fa03d427d84dd033909ae05187970f2a1e6469b822f250a15920e1c7950f2e19f422d845d00da04944ff80570f16100a05ac26b00db18ac02a807b0f2e1e5449c92490f2e1e5405186790ce615ac68f845d08ae060456b806d16da04ac6f6406d81461e543cb86790ce615ac68f87991a6e196437d8c9700da18ac02a807b012224e433e800f0066127c6788915038630fc4ff80b5105d19663ca879708ba115c33c818115ae028c339856b1a3e18ac02a893908a235946ff812b02d22db471281d5005e1efa315c01f004601b2135c0a30f2e1e5422d845104d6196401082dd0c5630fc7348d95056a3ab232cc6730cfa196426e8055010e1e5c3ca87d990722db405187970f2a24e433c86730ad6347c6f6812b106e2b5a32cc79704d61e6c22d84510da60b743658683050a0ae63cc879b0d5109ae3ca87970572116c3cd845108921b4c13582dc857319f422d845d024a01543cb879b0ce6114422484dd010e1acc15c803309f603d418289c5255d0ae63ca879708b61124523826b938a0c1453c8c8a839b0ae412240e185fa0aaa034cd1f02562db2033c2dd0399015602a806700d21264036c0a30f2e1e5422e86790ce6115c2288359030218ac2b58c9715ae37fc0968d1e80d3019c3cd879900d1015603387970f2a1e643cd845d0cfa116c02a89ff02461264034c68f0d4d01560338069093201a401080fd00aa0a14039406981c2008c6f687970f2a117422b867903022b5c02a80a30ce601b403441c38f2a1e5c22e84570cf2060456b87991a6e196402b40e18f2a1e5c22e84570cf2060456b80a30ce611440ec826b00d31f645b640678f2e1e5422e867d0cf2116c22b8067024627fc070818115ae09ac03487950f2e19f422d845d00ce048c4ff89c5038509ae6b98d4701fe367a070c7970f2a03845b6867d08b61174033812304d627fa32cc5af0a3e0c8c1078049021e12441a3c7db10ba21c2135c7950f2e117422b867903022b5c051867d0ce6127c2b58cf11a3e01240958d4681c301543cb8795127228bc00780bb017220bc61f406d8f2e1e5449c845d0ce611443df81d480d3028c3cb879508ba19cc22b845103b20d645b68129192d019e3cb87950f3234dc033882300ce0d1c32c87950f2e01a44ff803d04d6233c42e882b1192232c47287991a6e1e2c0708c2b00da0a1456b85af0c561ca2135c0570f161ba2070c269047a070a034c067068e00f405187970f2a1e6469b845d0cfa116c090806b00d202446158ad7071a08342d780e1104e347c4178c3f01662db409587e702e60f843f98c97115a2a64414821904d520be3cb879b055a1b4a413c0a32509) (ReplayFast.packedGroup 6 0xec44fd84ad19be17447428549068616640ac81d51001289647084df08a211241e9808f0d0a115c1748e4525d63c041a1837b005e003c0088a250a9228be2b68a10944b1a0c94d41038eee040a3d6c08f0d0a115c2248e9312720d0c1ad837b048e00bc410800f114200443d680009447023c34286830f361e6422e867d08b6115c22484bd06860dec01780f5001e02c450fca370249284623789ff8002218447787a093f71a0c93e49dd88a211241e9879508b637446e283091b4e1a441d88dad1b9a4bb43bb8c5693b32a2c4e3c05b02490b86477936082a305441708db10d22023c34789b59d62116c224830508ae11448318eab1d4619f433c866b1d3e1404273891d1c2616641bd83670b06327a4d9c685011e003c22e867908ae057402d818085c305441708dbd0d223bdc74082e908b61124182808f1dfa1a3c33e86790cd6115c2248501123a16641bd881893571e5c3ca8c6b18d21ce439b92d492733c441748e9285c31a4417048dd8eee1b8a40cc7990f2a20623e3cd070dae3402170c1510f8e023c3cc87950cfa19e4335845b08ae112418288dd0d1e140448e859906f60b8449c8819903226ac38a8713188d26ae3ca87991032016438b8c7a9273115c224808f123a0dec33586790b321e5c3ca928f1c5231146358c6918c61cdc0a1836518ca06945c842e188ae1124047845b060a24741bd866b0cf216643ca88e114fa0d9417082e9126e1ddc70785831a0d0b860c1879b0f2e1e2c69d8e891c460b8417283670b0601646588cb5193e1de439b84e1195e1b9c0d288c314d62e9248ec02f03e603ea48ac8750dc622de47788b69207137c25548e19e1e0ba474748dd8f321e5433e866b1e223a4c78d82e90d1e140477787af18ce31ac38a871311474b3c1234871811e03ec0d283648f8f116c2248dd10f8e37146e683090eee240c3ca891518d5215669087391a450d96047868508ba19cc22b845108920d0c1bd802f03e6003c079836503512146341879b0f2e1b2c36684c3055a497a39dc73d0e760152219c08f08ae11241a181b103e60dea0a8c6730cd6116c228844907a617ec0a882991d6a3a8c71a85d31d562144349830508663ac2428ceab1d461e5c3ca867d0cd63a7c28084e7095f051c68787391a190a66339866b0bf6114422483d305323bfc77b845b08921a4418284331df90a6634782990ce619ac2fd845108920f4c3ca867d08b6140425781470d220c149478c5118ae1ddc48f44af88a211241e9845b12360ec434883051c9a10ce3bb80e88533114422483d30d061e6c3cb845b0d961b3426184c9055a0a4441988a110f6129c49c88510f5d0546339866b0bf6114422483d302a23ad47518e350ba63aac49b843305323322219c67d0cd64a0214cc9370f2a4bbc39c8d0e82a30b7c228844907a61a0c3cd879702a21b2c36684c309920ab449c887b114220cc149891b05d21a4421941518ce619ac2fd8eff1c7e3bdc1d882e9126e3a0446e81478f2e1e546648ccd0e6e332a047c6830f361e5c3ca808f0e9e23840478855252a21c4451408f811e022c33e807d0d061e6c3cb867301d7137436540e98f2a015463f873b18ad023e341879b0f2e023c36640a78daa26d40688b96811f03a406686830f361e5c04784af0f8d023e4d98451053211241e9845d01d20334054845b06123a6c3cb8673011e02040eb80a702a21ef40a3889d18d231940758c4e8f7b1e5c788891b1355051e0a8879b028e1b5463e40a7853203a43de8e9a811f114414c844907a6116c07480cd061221c474d8ef7011e029c48e49b38d061e6c3cb86730cd617ec470c4b30d9521c6341879b0f2e1b3414c80e91d361a0c3cd8797055a1b2c26188e110e2129a470c0e909d613a43478ee490e321ec450883305221ef617582e70d223a22075c7390f7903a6074887111c2020c04388dd1d024a5407548dd8cfa19ac349850081d72384043807b0ce60a64228808301d221c471f845d03ae03ac3ca866b08920f4c2fd8eff1002237477b48e181d221c4341879b0f2e36f4257c4af0d9521c633e866b09424a023e3c67d0cd6141a074c7c710e2021c04180e9252a228a074c0871dee020c71f867308a2117403d81d705323a6c3ca866b08920f4c2fd8eff123a03a4470491d9c7e3bfc1d886730cd617ec46e891c9357314439b8c54923b1e5402b81510db23332483c3b1052a20b447dc8ef0686206c1ad824690e31f1c6e28dbd0116369c22e80a90ce6114404081d705321a0c3cd87970f2a112436584b30e9e37441e988010eee37323e3c6830f361e5c36687c700f601f4438929511f521c63e3807b00fa369c25082991d3619cc335845108920f4c2fd8dd110e20ec42e98cc88f8f0ab414c8e9b0d061e6c3cb87950d96130c48387c70ea21d3c1d285c710e74be414947c788b60a6422487c70d220c123e3c673010619ac228829908920f4c22e81d70f361e5c34186cb09860ab474d8009127221ec43988a111d620cc3e38293123a080407c80fd135626cc6bc83b11b3526ce00c809e935737641d88e0692731284339866b0bf612a4253891f028f051c49bc6db0db2015a0a3c79b02a21b546298b190e7a051a48fce450ba63c4248ec451053211241e98e9b05220a4c1a1837708660ba448dce4507623c42483cdc5120e129c48ac4e70d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac711405d820601744dac7950d061e5c475c3cd0ea10176081805d1b6922e623786e10622218a42fcf01247a180242ac7970f2a3414683873719fd202696282468e2f1e5c3ca88550e76335c39b8cd4886727742374365936a218a188c8d51171075e2e78cfe81d70d9c2be8cae80bb01741e583650866295c075405d8cf219ac02e85930f2a117433984510bf20c447728eef1dd63b8471e87770ba2348c2be8e19005e29640eb8d8916ca06d46f8431180ba3b6440483110d061e6c3cb92a101d71a0c3cd87970cfa19cc22b844906860dec0178a5901d50c4633c866b00ba164c04786830f321e5c3ca867305560f2c2fc83111dca3bbc7758ee11c7a1ddc2e880551a4634bc38b805906721c2c3788ee686230174047868305560f2c33586730bf20a9c76c831110133b54047866b0ce617e41ae84df101120563ca8a231d11202671c92eb1d8d104678092eb1c890c4633c866b0b26023c22e867d08ae112428087e3102a00bc013837b0402202419f881901ee05ec18880b30822217c744893703dd217e11f8367181a24dc7114815811e1a143cd879908ba19f422d800f14b2287c07a47e38f361e547878efd1e0a139c2e68a488fbb17343cfd279095506762e792be80bb1a0c3cd8797033a4a8402e477988ba19e422b89fa80bb067416f868500ba15142a5808f0d061e6c3cb867d0ce6115c224834306820d6c1bd8345005e003c52c86cb09ba1de43cf82471cf11e7e008882111421f8c6c28ded250638e20cec68500ba1524047868305560f2c3ee808f0d0a003c3cf819c8fbb023c34182a708ae1124017802706f60cfc0bd928888031ddc3a2405d9d7219ac33c85990ada3b6402e8e79079600bc52c86830f361e5c9508685011e003c341879b0f2e19f433982a70d964a743cf854709ba0d7426f846f10be218c43288eb11aa22f43ee88151172235c766854b055a19cc228845d03ae1a14047800f0022116c22b84491daa1ddc02a871f0e361b8c1ad823f0de20cfc2008345045238b46be928326c51e7e339866b0bf612b451b405d805e1a14047800f0ada1a0c3cd879705520aac1a182df06b605643658e79011e1e6c3cc824710422284433846f08da137c24480f30d5e01743cf4a598d0a023c007845b08ae007c0118289251128de0478683146e0a9a52bc4ad033928de04786850d061e6c3cc84bd01ea28dc3cf4a4b8ba612aa524d23718c921563cb879510aa334a4e3ca8b08ba19f422d89c6906b00bc41a4a239d0a38c43bb85790ba2348a4fdc9fb00c206024fdc79b0f32117433c845724a21aba4eec86313b31ddc4dac8d511721b8a4d9c4df142122361238755a5ae2082208c0590f361e643cb878b196a327c6238cb319622e945938bf50a26104418b820907d21d52438c809111a3baa404c87110111f1e68b8c670dae34420f7c79b0f2a1f1c6314103820607bc6d886910d1e1e54341879708b6112422b845120c64a543a785f3011e26d249cc2b5052507be34881ee920f327c470c7151a052236770857d1c3121c62bc85831c4121461bb81648ea7000414a923f0f490f9e2bd8a1083df040c34786830f2a1e5c3a8874f0b8e07bc1d283cf252a3a3c73e83e71d0217b474285790a82223445e8831052a24dc95f43e789ce21420f7ce8902a30f3c94a410388b611240a881031b620f9c349830503de1d4a1f3c6911d563ad475887771d3e1e5422d845708a21124182906311c221c41ad89fb120e3a9c2bc83e6920f1a1422884490a921de425683d3144521c602c836710e2384a470c08f0cf219ac2b68599005e21c41ad81590e3e03ec46c84df06f921c622884490686241c1e941038d22040a404cf050af638a21f3c05718f61c7c36c88d906fb4b9c23742e58e8a23c42a041038d1e040a0f7c08f0d0a1a0c27d803310e21302081c45b08920c140818151011e1a1422e867d0cf219ac22b81ef06f60b940f9802f0806003c1be859313b2057a1bec5ef06f90b9604786850d061e5433e86790cd637446e28dad1b9a14246dc82e90eee13042f78dc10b2615e463d41ef88b61124182810302a21e6c3cb87950cf219ac1a1893907ce241c2cc81ef05ca20647758e290ef23c142bd8c7b18ea31e436a873725791de634285ef0a910b9633586790b321a143cc87970f2a238453e893705d21ddc707805513f6160c2378d071a52218425688ef0a92222490f86f11d16202429e41ef8cd619e42cc81830f361e5c3c58d3b1dca3a247878e231032160c1b382e500b232c465a87790e6e32bc2f781a51e022e942a081ef1112204447788ad10c2206c466846d243a0912483c08f120d0f9e04786850d0619f433c866b1b8a36b46e6850905d220641f384c09273023c33c866b1ba224e478d88190b32241e0f9802f1366100a41ac1f302c91ef62bd85408f5b160c5084753811e1a14341845d0cfa19cc335845b089213ec01984c1097a03d407d85f90402163c007848101621d4a081c6910205075641a8745109e23da081c45b08920c144ee845107a605443ca87ad0d1e288c0ea87bd1d1238c40818e8e8f7b137c341879b0f2e1e54483834306b6292462b877725321ef2524c91b148f1ddc371923b1171241e4838e4c947b091c512c35b06850756228844907a61a143ca845d0cf219cc33588e114fa28947448e310eee) (ReplayFast.packedGroup 6 0x252c4f38965137a277c2d583870dfa1eaa429c89d145a2e845e1812d1bf9211e5e780cf13d11e965e580cf13c905ee047805d019a112422d830b0d060a9c342866b0cfa14244da867305560f2c3bc85fb097a4ba422e80a9053219e422b833f02f61e942cc802900d201840ae47a586be1e643ca8a1f11c2341a3bcc08f0d060174066844908b60c2c15581510d0a1e643cb86790ce619ac2a485470b321de419c875c8ef3117402e80cd011e1a0c224845b06160aac1e580a9054e0a643428457067e05ec01480690ef205721afc7990f2a0d7c935805886bf1c4c38c8ca285331a44347835f02a20174066808f0d0a1a0c3cb87950cfa19ac28482990de612c42f8874e896319ac33e805d019a142422d84490606202c1c283631dfa3c6c4d58eb086c719ac33e805d019a14243cc8c6702a21e5c3c5845708920d8c5438a7906f61e94631813b0672054c385888f247231045368543096204b4630429980ba0d7c405866b0cfa0334284845b08920c0c3cb879508a20a6454283d306860d6c40d8c6b18d2313c3d287391e35206e02e880b138e091c40d88ef105a211c77784ed1e21211e429845108920f4c423891b076213b471e48539d3e13b475548479016116c22480cd06061e6c3ca8c5318ae1b5414a8eaa8f4b1e5c3ca8c6b18d2313c53c87391d26228c777429980ba0d7c40581510d061e5c3ca838505321d443a783490e470e942e38e7525aa3a0214cc05d070a0d7c405866b0cfa033428482991d56214c758438d88ba19f422d8123003e04821afc69106bd0dae3d2800086bf0174066845b08920c2c347835f1d1e1a0c02e886706be023c15580cd0f361e643cb87950f16117433e866b079602a428486af1e1e3bac726848909da31ac6338c6917ce2e44404840d071a07741b5884710ba1bc4474872290cf0d7c747835f00ba21861788f0e86bf1a3c1af475d8e1615aa1afca7d00ba03343ca867d0cd60d7c2848e89138e31ac3bb89b51d251bce2f784c086bf1a0c53e808f05561e6c3cc879707961abc244835f06b60ce4123870b1042228443386f30ada4a742368e5f0d163b9a379c1510d0a19e4339856b0a890d7e335867d00ba033428481510d060d2404786850f321e5c3ca881906be0d8c1c284ed09823bbc2a187770e1201546448c730de63b9a1b1ca8718890d7e40c856d0cd619f402e80cd0a1205443418349011e1a143cc87970f2a34ec7728f1108da218443388ef114221d4410891f048e090c260836306be150c3848f0b150e138c3ae871500aa1bcc639475d8f361e643cb8c81190e0c843ae4a878f321e54635871518cd29f6347866b0cfa01740668509011e1a0c15582a70d0a1e5422e845b136a0f2c0548a871d12271c7498e31113a1ddc06781dd13d2383c0918a7d00d12a1e02e82f11d991d763ae9304923f0e1477b891f09552a160a886830f2e1e542f6874e91af22f446b48f3917a23ca53ec45d0cfa116c057812082a31a3c0a84a798f321e54635871318cd0546348815094ef26ec0688b9c94c72f1406789e0920f241c68349dd93ba3c3a52fc0d301aa261236bc66b0ce617e433c85930f361e643ca82df0a7620540818d0b1a12343c38986d71e1d14ee0f7853b1e21205677788151e3528de5318e8e938f39f42768e88911f19ac33e805d019a142404786850d061e5c3ca84c1070a31ac6348c6524721cdc78c441188a2112494a83d2870b28dc4e38ee482a3017406686830f2e1e5433e86790cd6116c224859308223bac7478f05111e0c0c2848f0f09da07bc2b7838502a21d421c2c79700ba3ac41738c690f32319c3ca8c6b0f1611442248f1b0e721cdc62792e518ca0f4c0cf882d162623bc40d92910de20e143d5488f88223bac02e80cd011e1a0c33e86730cd6116c22489b51e36142418582ab079617e41ae87e28a771e5c3ca86730cd6341c68288550e7217e41e58cc6882319e4335859300ba0334341879b0f2e116c22484110606202c40c835b0a76277452f8a632522206c477882d24da0a4229dc81906b619ac33e805d019a142404786850d061e6c3cc87970f2a318c63a8c7b18f231dc36a8e891dca3c0412384e910423bdc45084c1111e171c29d854b0de629c63848f0a9017202c17382f11d55202e4058e7494d70b9c9294a639cfa15e47424a5f9d4e15e474f4a5988de295e920882c94931a0c3cd879708b6114416e84d70d951046341929d082128de27584ed1db9288e73e83671c31287e4e080cf1749104602e80cd08b611241858410902b15e478344118cf219ac2c9805d019a023c34286830f361e6422e867d0ce6116c22b844905564c341e585f9015210441ad837b067214241ae89fb102a12243578289005201a4030815e93f719ac33e80cd0a123c447728ef713ba13a442a48158cd619cc2fc808f0cfa0174066850906ba1e5c3cc870b102a39f476e8ee705e213ac91c48158cd619cc2fc86790b2601742768ed9102a0bc440449dd9dca15e478044118cd619cc047930d0d060aac1e585f90cf2164c02e881908220bc473e88151d2510463358673011e4c3434182ab079617e402e80cd0cfa14247888ee506ba10444e3c4e91ded0176348805c900b057c4e380f080bb1a3c02e41038206201472141038ba2173471f40eb9e023c3c74486790cd6115c224837b0b2a)) (q (ReplayFast.packedGroup 6 0x22843e547c591421f12426c8cb110120ee465883a9037238c40d483991c62252417c8fd10fd105645e84148ff722f43fd47e1917a1f823e4c8d50f911f0e47787c28d1b22d4346482791661a3240dc8b10d19198e45486629033229c3314815914a198a21fc859087d1e7642b843e882b213420a40018f3a00023d8c7b100011e863d0800083db08240f6410d841e04320f8c20903e11fd628d88368fe302e441c47e38f2a209a3ebc7970fad1f6610b882e87c7085c3ec40a388c6028a0bfc3e302fd07ae10781ea8f531e4c3fa424b806e092a3c4c5291f2d1e1e01192fe824b085c092411f842e047a091c2170245048610b8120897b118c25e420584220812100c211040115162328544890b1184242448188c21202241c4610905151e23285468a9311942a444b988c612e2260c4630981060610a818082fb08540be44bb88c612ea25fc463097d1e163ca87888e671e6439941ff842207fa101c21104051dce3ca87868e771e543c246fd8f2e1dca36bc07f0e7516ae10b87f080db085403644c987f213221aec08d06b9142e21f8663115e216a282c43f10ba216a258c1f301e512be019814486bf01ec08880c4861b07cc3934307810624720f7c4ab263e15020ecc5790b9a4af20ebc2f105d645ca0e1c50b0cd214120bdc307088a0c32075c1dd172102a61af89371031019635a87a900ca1ae40bd406588ba02a47778ee51dd61ddc0e180eb011a118c02e879b0f3201920e1ceeb08ae11241bd8a2300b103ae0548eef1dca3bac3bb86790cd6164c770805d0f361e643ca867d0ce6140476e85f510a217346918db9126a21c40428064815303ac0e186bb015203ac0e186bb09621c8c33c866b0b2619cc2fa867d0a02017422d8449061607bc51b8815258e1f8c17885791b8103ae02e87990f361aa407589c5147628fa075c0cd0cf219ac2c9867303861aec2fa867d0a021a1c0ec80eb03ae16ac37e86d709ce12ba271c51f0cc622a446588c90fe9070e0e1845d80ba1e6c3cc867d0cf21a9c51d849e815319ac33e85090cf2164c22e8673089217d425880a90e463c6c0eb835f01120f2c1bb8205036112c6339866b0bea19e42c98f0f13f637120e1c1c30892116c185866b0cfa142433984b108c6023426084e3055512c60e1844908b60c2c335867d0a1219e42c984b11e22205439181ee896319cc33585f50386112422d830b0cfa142433c859310a61f8c4fd80ea83871ebc258406583861a9c33e867900ca127a3d7c46305d914ee3bb8ed48963017433e866b0a0212c434e80e10fa211743358449103512c6339866b0bea19f42808085019a19e42c980eb10a6205477f81d70f5e0f2c29d892d09620aa2429c6730cd617d433e85010cf2164c37e85ab0dae139c0a383cb095d1b5e77e85791de512be33e866b0a02017436b92c681d719cc33585f50cf2164c7888f0113ba3bdc38b85cd079624cc25780ea90a33bbc77087950ce619ac76e85f5070a1734687481b87960ddc10047d1810a0bf401880fa81c3021407041d78cfa19ac2808eff0f5e19ac33985f70cf2164c77f8f07102a075c727435f86be1e643ca89068f53119417647a5806a21423bcc745263621ea39dc6b5059a0aa2391c38509ce36f2389c4ed25791bf6339866b0e6a17d433c8593146e3a0427388548dcf1ea4000469d85fa00c412e40a98cf219ac2c9805d08ba19f428085ab10e200d41bb825d02ca0bf442480a88b5719cc33587350bea1e5442a871709ce0f2c77e81030eee348a271c3cb0bf112be4ee8dc510be02140178011001d051e0a3873b0f2e1e5425741d981121174339845b08ae114422483cb068606c40d7837b02aa07cc007830b054602e40ec44b18ce6114439381af01da003c05c8764882303fc06c4065805201921b1c05d258d0d262e8853e85db017434442e388c61a2215cc8a10fa10a662c1846e8387017415c417b8f2e1e5447541518ba21502047cba501a2270202ec6910d1e054402e80cd011e1a14341867d0cd614240bd81c3070a271c54286f308220d0c1ad881a838701740bd866b0cfa03342848151011e1a1434181c30de612c434187970f2a0f3c3a841c38f2e1a0c3cd86cd08a205ec224805d1016070c1e98341053212c41158a488387054434187970f2a1d443a78349150a1c8a0bdc66b0cfa017406685090892116c185808f0d0a1a0c22e8451054e0aac1e580a902f60b8c1c284bd25d213240e18f0f09da3baa0e1c79900ba0334224845b06160bb414c86830d0a19ac33e8509011e0e1426081510f361e5c3ca869d038603444dd89b9014e1c4c4d885430de229c20e1c79905da1e6c3cb87950f1625e45ce8b9717362e3c56e851f064618e405385ab03861b9c50388a885db2e6406889b685c73b540bd89b500ba0334224845b06160d8a0bdc45d00ba033404786830892116c18582ab079602a4153866b0cfa1424342879b0f321e5c3ca845102f60e144e380d301aa24dc25e82ed05c634ec77292e90992138c4c689591312263c4c583e91e1e1c544be8339260a0e244bd417b80ba05ec4308e8e82f7117402e80cd011e1a0c224845b06160aac1e580a9054e26d4335867d0a12054414c86850f321e5c3ca878b0ce6115c228869d0ef217ec25e92e9099205ec1bd83390f4a211c3898a630a86054c42980cf139a) (q (ReplayFast.packedGroup 6 0x5142ca87c700aa015c3ca878b06ee054c0ac8a9114f62e7463f8c4318d608342d7863b0c0e1f9428981018f462052054c7350cd6112422880e907a6019402e867916ee0cfc0548595006e04040cc829c81531cd4224845101d20f4c19f805d00ca2ddc230879b0f2e19f433980a900660404041800f09ba019c11886d28203118422d845700fa003c011801f102502a633987350cd617d43ca867d0a0e2a440548c7f1dfa173478240e986863a6c39a806508c201743cd87970cfa19e4339866b100a00e412c837701d217d42ca81450a0e04040418341001e06bc5228198820319cc39a866b0bea19e42ca87170f2a040c66f83b11c9a390c2be8e0881d320141bb805d00ca00e412c8e9b08c21e6c3cb867d0cd611241a0819902021edc10080e9126e051c283807b01e2003c218c0af039702c4369410180ba019401c825903321e6c3cb8abf148a0174032803904b2066403e866b089206bc0d48101040906663cd87970cfa19cc26e93430da5040633987350cd617ec0c1805d00ca00e412c80570f321e5c3ca845708a2033455e822f00ce024454583590e12150c0a28bdf01ca06640e5810113ea1ea42ae81ea8397015402b87990f2a338c5b589fd0752072a080c05500ae1e542d0810108620e3c50d89570397184c0e587a9140e201a080c45708a20d64377805500ae1e543d5810112e623945f0ca070f512f7e04181a9015a03c2402ce9b0e6a019402e867d0ce619ac22b844906f600dc73c82e901d217ec2fa824b0b1e141c04181f3100a2af25d2d26310651f1e5d2879b0f321e543e34b9781120f441554a9188b6115c228844925da2f84831422d845a0a72391c3cb05550e163cd805d0f3211c43534065972e01945ef43638eaa0912032c723172e3b9422e8e8900ca37143cc879b00ba1a9c33e866b0a0249d4548406580ca0e141b14be389ce4c52391cb970e462f7a405c0130f610d8e405836297c30bac1748dac97bf1e643cd805d0d521a9c032867d0cf2127c14280668e471e643cd805d0d521a9c5cb867d0cd614040328a91050a49d45ef92ed0e463ae25efc45d1cf12f6e52b82908e471e643cd805d0d52116c22b823d06c60a2493a87229793004c96b4bc3867208ea486ca0712192ede1388b98974b24dc3cd87990f2a320436a8c8880cf1e6c3cb867d0ce6116c228806697431acc04084d709792e660158258972f1acc032805d0f361e643cb867d0cf2116c22886a70d9a1b2c354849f09ae0a1416e4437841e198c40c87b90f4e043421b8172972b18542fd4b8f810e003a5bbc03904b92dbe0bd830900720c9c12d4b65884a080a5a8cdb31b6a1a025a5c5f10a8d27fe4ff846a967b0d0419f83a506b648c2596c0fb01e62c761948124961f139c5084b0d8afa22f2584c15d0b6e060257ac3a515ab4b641494ad395864782563c0d302192b162f8854891ab0ab446a4ac386ae0d0255fc4650f7d2af623281c4956f1b9c3fd818e956b0fcc192845e9567363c6c6845e955f00543d04aa9a5b20a42552c35307912a8e2c18a84953f0e6c2de817c953b235c40f4a9986ae08e2543c691150d2a5e5f18728952b0d6c1224a8d8af211b2544c52509052a1e1398258950b0d9c45e4a8186ae0cfa53ec023248d29e614284990d55263e4c7887c94e34b6c4604a638d1e120a524c4e7053128fe1ad833e9477163c12584850a4612142a484970bc528de7a7801520a1032e0658005018d28b62a385450b0a178a512c7570ea2108c3f14a23872e1cca50fc2df048d27ee2e389e98ada1522436c49110da198a2f1c5db0bc61a024f2c01d20bd27768bd82e7203d273613c825886e31a4413c837104b5271e00a86e6938b12ac98f853e84ef09dc12c49c18356084c0e88680937b154429e488f8b9e223a4dbd31f095526d615c88329357167429e498fa5b60a424c6c38f0a15262e17582909313005c96b497d86ce091a4bdc4df03b603ea4bcc8d710a924d626f9256923f00443d8491d85ce091a48dd22f05210e8635586a70742241e2da873291fb005c7aa48efa47e0a42475c3a525c923a61d28a2491c7006496b48e185ce0a42433c71d0e361e3420688670efd235612f8236919713a492a84a691934ae429e48bd82d2005445ac14925e21b9a459c7b110fa129a458c0150f6122be04181f308050f261dd8340877f0efc1e448ad8a5a048a1e4c3c908bd22a631383fd0ec9229e1368258914b108410248a1802a4b5a44ec4ab0ada137c0a248958b9e120c24284df0ada223e255931f10b522062e7932110b521fe16f82908ed71dac3ab487b81fe004c1b587c9013d21c61bb834290df0ddc3e048679156243a430c35710bf0f3c1a0485d81064932170c2e10f41216e2e7854090b313a423748578fb6281c33148558e3e15043ba85c70eb1029e36d80a690831e3c42047ab8f1e1eaa214c7950851072610581c88fef1fdc98946f381161bca41ec5a9107919663c786588fcb1e443f248538f262a02428c39926551ca63c887288397082c0e5477d8f1a1df23bfc78d0efd1d863c78760821f083c087410b841e042a374c7930dd105ce106817282df08340b74171841a05c23b3c78f0ecd1d7e3c7875e907f217441f484f915a21ba408c8ad10211ec642787b08fff213c3ff47ed909e1fb23fec8a10ff91fae45087ea8f97) (ReplayFast.packedGroup 6 0x36a2680c217042a097c02380771a7933fe26f80f2820f19ec33a810699f704ac29e4cf9872a096a643c527190d33de1cc839104b503e601182d9047503de07b800901f133d61dc845e99e7020c0f9830d19e306a4677c61b0ec9339624c802d0905338e03780750a621f62670ce7f06ce386a66fc4e914212266191851f0fb5166e44c810c8b2f166c333859699af033c20781f099ab1464305881899a700a40b24ccd999a0d0c665d3290836080c2c68cca999b10846038203199719142a44cc98e0e1c14537ca6f0d95331e3418cc584ba096c19f834308320c9c1cc835508bd32f62dc85b1090932de34980390bfa17ec320858b028932d633286710a0d0b5616b82d108bd0b3e16782d508bd32ce21186490f091f5e1fb87d69963021c27d84bc995f1a443554379806a0de412e4cad8af614f2653c527194719042844c9f8d22096a64ec02309ae0b640624c9b84e200840158691150e08e402c8c9784b6107c1c88054992b000c117825899230a9c002823699130b1c6444c8d80420a14645c2c9046d322615382a9131e09aa643c32901ce0482640c6bb083e105c1c249f58c9a27d23f3c63f0fcd31f6296812498eb192c5b2426b80460b1c1358c5918ea08ea4e2c5cd138931ee04482a898eb0fac63a4c778d760e34153841918eb0c9c22f4c638c4a1d92630c6210ec9317e11d8399046d0a06010828104713166163802304d60e6411d4c578b62166262ac64b04052a4601c8a9098a70084138823707e608e2628c2730d2208dc001825a989f00e40a242c58d6a0b142268441054a0aa40028085046e09cc1854c4b811a12f2623c5cd0a81310e290850696ef1a4c5bb41ef8b9a07ba620c5ed0a9130fe15583ed054d2e6613d8b988fcf16cc3f34c3d89d612aa61dc8d7117530de30b84dc818f0b3436b80c7186b0fbc0cf83fe9863023435d869300720e1412c82a7082e30a61c98b88980f10840ac8bfb8c9608125f7c1c30072108432781c30a0e0814349852302b212125cbc4eb171b12ac99280da871b1aec1c64b89865a0fb422f4b6b8ba61d125a8c2730d221ab255cc03115712cee7058d4915c3085c10a802b00422b8222ec211042a1172575c21104260f2c0d44ae184e201ba55ec3cd0bf12ae617e80f0930b097c244807684a315ec95e408f842e2784108898501aa26c4518813d011e05a409d8455088e0dec124825104a619f40a28045009a1ec4434846d1bdd28c610b8211042a2ae44a780d114612ad636686cf07ee188e31186fc95231a4c2414a8b8c9607fa3f6c14b08de1fb44344a7b80521efa53bc5b1148b191c3404a3b8bda12fa516c41b0c8a06941004a1b87f20ffa509c0870d6e12fa504c3f307da0d024fec64913eb108c3b949f18b860e8c0c049c1866e04924dfc5c302f926d634286a8931f01fc1538419055124de30b861d0a8d015602a8ab49253015451d490d80aa2702441c0551459178e02a85e2877f01541df47e780aa1f9a315c0550c550d3602a834c90a30154428484780aa301a340c0550d01117e02a845e90830b0c153481380aa0a9c12c825d05860e4c22f48078e321b8a402c5c709be13022d0c5a117b11f960c38b3a8f8f24343ed47b789f613023d7c63d0826142a3cdcaeb027a284a3cccae1027e28223cbcadb171a06245c447958d720f44154478b803e2afa3b1c3b105291c5e2e992c28cfb2e0460680d1133119e6244846a8ce7020c258466b8d722e5a2d0ccdd030a2d8a29dc0890361145e2e983b125a911761bb815c86bf007c1af445b8b9e14fa22bc03904b511463bb82e4889300ac0074431936a036a1c6c08d05510e260588124870b023415542ed89d24c5214ec039090909ae1638023046d01660108058828f1ddc38d405da5a6129a02cc271046d015602c805508b6112402e845d0609017602c8e9b0f3601743cc86a70932355c3548055028e092416f8ded06860e94450924280b31ad402c879b0f2e19f433987630d9608b616684dc83ab137c4514199868a0cfa0bfc98f094d051e02a845b08920c12081c1dd01b503a627d8ba0815f075414a40598d661eba02ac0550d660162032c2f104850156032846100ba0154054c6b50d11019e35a82cd00fe0a9a02cc06508c20bb202ac05500ca118402e86890d623b6202ac0551d99015e118834080ab14ec39a80650cfa116c228844901d20f4c02a805700662af402c80a900ce008409240a98f361e5c21840598e6a112422880e907a6019402a80570066020c07880f5034a0e142a440578e6a112422883d300ba19f433585070496081402b833916ee016405780a91b5a37341b38da2815f118433e845b0242048c1c6807d00d700b400740578cd61124102805d0cfa116c22b833f06f600e412c848300ae02a4035812281531e540548a7718d502a63ca8937108d015e33e86790ce619ac5a840558e6a112422880e907a6019422b80a90672015401b803906f50156339866b0bea015402b806508c21e6c3cc87950cf2040c0668083001e051c0488563015e02c405d826b02fe1ba43d4865d13e226fc4fe897302620e24420417f919a231423987a303d627c40bf89be815f024402a80570f361e5c3ca86d3125202bc308851704d61ba446688830999051e3cd87970cfa19cc26e8067045a1b4a081c06500ba19f433c866b0a0e)))) (q (q (ReplayFast.packedGroup 6 0x1bbc10385c9025a2cbc28c8a52825b2f5c2e48211042604a45718631042e25845058109144e16bc3c886f10dde081c09688df11ce1e8c455851f166e1b0c36387e502f21d9a096cbd714160424513838f0b5e2ce4378412997ae282c0848a27071e16bc3c882170422081c0c3860912fe04a43f2812d0ba6172c0dd8ba90d86138c5d741bb8a32025440a882f099504b6108821712fe1bc469586ef17ae084c39488e5140e1ea45d786c30d8a032c5d48797012e3662094cbd714160424513838f0b5e1bc437787aa82131bc46958bd70422084c0dd81bd141604b40c38d891002042439b8129175604ac702412984221c145cf81291c090426108821317ae34ac0de812d030e3624400862f0f1a085c4bf860914161bbc10387010e062eac5cf85a902560e1c084412d97ae06f45058d2b0dde085c1088207042625845718d890c6220043c6834b0e021c0c5988b1f0c0616a41c3812d021338142e985d11be615643598d711136224c6b782bd102a04240b9434b8426085c4b08a0b042a1f9439b86070ebe240450387a9166e1a8434f8d9b15f106f669586ef17ae085c1088213042a06240c5895914023624400873d037a2bcc1ee87611202281c3d48aef0d421a7c6cd8ad8837b084410a821314021c043818ae915be04b470241bb8de234ac5eb866d042e08441098447037635b40de838b0f261dcc400840716be25ac19187a90696233c46287a316060f741eb89d316c52d7e3c98bd71ada1bbc10b8211040e06141ed898706461ea446788c50a0a1e8c1c38ba30e0616845ec876696071bbc10382130ec214145b1838713a71c0c590434b8422084c5eb8d2b1b12200457684051ada1bbc10383ab17661c043818b5716420e1c0968bb916e60d2a0dec1bb0de234ac0de438b8422084c5af818517a906f6108821317ae19b42238773100235b410b82150d421a7c03b81bd19b6011c02689d2837b08441098b03030a2e0a0ddc6f11a562f5c10882131b1220040dd8db119b106ee1088bad04262f5c3788d2b1b12200431e878d1762085c4e5821515422cd410383230a3e1ea446688cf08e606ec5fe86a5198201242d6810f037a22aa0ddc0470716043c0dd85049b63085c4e5821515421a8434f8bfd1b3701dc0238cdb9ad2359c3bb8d608de3113c33a8d9b0dfa36c46dc85a10de236f45b0cbd716c2336a6dec4550cf61cca2d0cbd70422084c2d04db99b62113c33a8d9b0dfa2f5c33d84550422084c6dc818903162bcc378873315e136e66d8844f0cea366c37e8bd70cf611543f286f10e66289a6d8cd9b1b6136d63b988009b633c5c5eb866d0422084c22387731e1220043bb8f129b5b15e46d3c5cf0c01368e273819c9b3f0b241524d9b8d6219b422387850eb1365694692a900012d86108821316c1364e10882150006057a632c081097d269e10b8213134e025458549e3842e08445e389e3019e31926c7c459088e0c126c4c66d088e1dca6c2c3230fb535f650386e890af0c8c28f88569af31acc731498d8b5e26326bac7770e3d35ce3598d718102135c25f4bd78422084c0d68e369507085c10a802711930a140374107893e041a3e3c285046d07ae464846e83cf13ac175817e83cb1f1c3bf416f83ca147c191850b087e06e40de8473150607ac0ee816e83cb0c8c0f381e503c210fc2398a8317ad2ec61088bad0426104c400866d088e1e1259cc6ef0e51289e10882131762061c59c47e58422084c3f24a0b8422084c10a8a0b030e289a5ebc1eb036a05ba5b0cb61030a2f5a5ecc1850c262f626b6c21104260854519818514292ece10882130e7a1ce42d047378422084c39b87e58fca2eca6b2c5791379358e2e384c08ed7185c3b54d5b8c360ffa6abcd5722a9286e30d8a1a9aaf15448284d4b87720d026a3c3b70681350e3428027038934fe1cd85bd030134ee17586e082b30564325820098971aec62540bf817e318a69bc32f02492e3627582f1171934ce2428523028910c621882949a6305442e88f949a5f12fc29084c09a571ac43b487569a531bf41f88d2786a60d02691c4eb0f3d156e002855a9a430f2c1c64d1f86ae1c3a68ec2ff05ee117a68cc3411a2f0e441a14c29882e08ec61482388e2f139c38b922894ef148449b854914ee151a68ac01f249523c629f88f10e85344635c87690eae1d4421387e29a1f09cc12d4d0d8afa1142685c2170422116422380f701e600c41824d098ada057a683c15d02c200dc2c94d05805e03ca600c5790af6389a555c21704224b8a506ca0d1dbd2a6e10b821114ff00cc27d80f2945312240384a0d8bde38ea360c455089e11642238ab30bde35da098c211042a1b02083c2170422084c10a8005000604c44b18947130237ac09589cf141a041c0d58d0513a5283610b8211130208544a3815f13a204fc70a41319bd6360c600801f0046000c00280111aaa39645558a2902623854000837f00a6097c1318e770d22096c1ad88bd0ada121475b85831da504c610a8213141a08440af815d020e2a9c098833914fd28a610a82111452084c50681a91536061471b4aab842a08445148213141a06ac5558d05830e38da600cd83003e008c0018211042a35540b480471c2a057c0ae835b08ba15b46aa81691c2a19ec22a82130cea116473b8289039a2bec75b812b0b1e158c6004d03819e) (q (ReplayFast.packedGroup 6 0xbac3e74cd98eaa019227fc4ff09ee1a0266ac4eb23ed33462f98d729987136c061487f855a21fa660c5cf112221f444e885a993b06cc09c4c9b8be612fa647c821048d2cd696b8b3498ef04440614c4f85d62aa2619c7fb032530c695188d897fb107c18147e7898212f42568a910fce10b25efc5510a7d2f66274879e97af106c1004bd580362f0600e8f98977313a492b4bb38ada21621afc4c306bd2ec626f80fa975f15ec42d4bad841608340994bab97463eaa59ec1dd16792ea632782009747006c00c905087f30fe41544b9f803241aa5c1cfa3003240fa5b9cfc90032420a15ec2bd1209244e2a88cac84d309a448988ce96c7007483d4b61a1e600748264b5fa0fe00748aa4b4989da0bc43e74b3d8b06052a59cc4ed05d607742184b378be6130259ac83311c122e617584ed11712cc608880c0900b28444028600965f21a444887f09643097c0374b1f879a0aa2585c5cf0ec12c0e33286710a012be6550806e95e70ca422f4af1802e007479a4aeb8af611ba571c2e915512b7e156835e95b315ec9608cac957315e42374aa1a64e05f42e0807295370304062862507fd2a5e26d8680950719045ca4a7f8ada10b2456c0c1115a03222d5c6d30b56031253dc213042e030250ac3f507e6285422683f507e6048c0604a798b6215aa529c4bd0c8217e2388c2090e21291620f834294770d641e68d169457107c02a4a278cee166250ac0c90a5a0302505c41708bd135626884d493a7125403849cb8e920fc437e49c1898234bc52249bf883209724c6c6650cce15aa4c3c6710cee15aa4bfc02b04b507fe32281fe92c33fe47fd84e71fed1e2e015878a92530e540be48e78a8a239c2a4490d8652048a473c6150ad50a762c2849705392396184825891bf140c32086470a910b6e16d82d308bd224e1bb833e90af0ec4912483b874a0d02417c037092e162424248138c2a187425f48018b0e15123f8c46f100a15023f2c3cd06811f6e00f80688f5f17b42e587ab94ee13023cec5c70a911e5e0168499090915a61e583408acf15a4337856689ab135434047958fce13023c8c5ed1ae51d862ce853e8e6f1ad4409472985d22cf2391c20d13191c463c687ae869700d41a541bf872606fa271c79309c505e610781788de7083c42b46f1882e33d234fc00317bd196634789288c6301f4486462f80422a0a18bc08d18ed031e03f80c684d71064135410b8646042a096c3170259184600f8a7a8c1330c45bb41c98f1e0722303c6b51b3d17fe0438a7e8bfb020464e45cb8d6e28ea2e4c085157114ee1e5853a8b5f022439145a18d1e29e22aec4650de51466309865887171aec1c541598842056205fc3f9017d04c601b81308997021c54d442d8d26313a203c68f19c90a76349829c880b2b8464d43e581122baa1f0c5b514450f6e29989c087b302243ca43d7874626fa1c2c6bb07090dc601a837087ab18843f843ab88c64c1a1c7c237000a0aa21c5c08d097d0e1e230932e86970ddc1a58cf7067d0d2e1bb833f06860fac1ac431b89da0bc445142bb876e34720dfc683083e0c9c182830b08be02141db834110a20aa2085c51f021615746c241bd8bfe19942fe418b8dc60c4440e41898c321bf20b7c02307a904b636c87da8253184c3b3410997ae085c10882070426085437886ef1a5604240948b610f2204b40c48bad1542272c6c485af100218f40b783e507c206fc0db83e91866323c66e87070d923344661842d19a905be094821103122eb41098bd70de234ac6c48801082604245b0821515420e3c2d7821713961e44377820702de30cc18d8a2a82df04a40c4820717ae08445d68217139604b410a8aa102122d843c8838f04261bc46958d891002104c2d7816f19b218f437786c50d8e168466186130ece14640804189825a04240948b610de21bbc5eb8d6d0b5e0e3c0c487ab0b4106265eb8129040e04245b0812d07b635b41c78217042206144c382130de234ac6c48801080e06241c587910d861b145e087970196025418d8d990f3a0ec441d82ba83131e440bcc3230a3e1c42096c10902522d843c886f11a561bbc5eb82170422081c1098215166a25ac50a8aed0b5e0e3c6c488010c7a04b41ec83dd07ae2c2c5b18b210d921c1c5a48b57152e3352096c1790422084c0948aed17ae1bc46958d89100218f459a840502122d8410a8a15071e16bc10b896b0f221bbc103818906360c8c0968b0b07161684363876116921e8c28c8611102906263c88207145505e6108821317ae1bc469581291b12200459a8aed080a04245b08215142a0e3c2d787910dde081c1d58bb3145604b6109821712d62cd45eb831b06462c2c362838a82531bc46958bd70cda08441098447025204b439e8db4825b2f5c094818904220854109818b14020424578838f0b5e1e4410b89590de234ac377866d040e111c0968ae50a32181439488e7115618bc6da412d842208541098a0115e20e3c2d786ef0e52084c10b821112b2237c47287a3140e06ec57986c30f522bba094c1090de21bbc5eb82170426282c51385af071e04a44b0812d02f22cbc39488df11ca1e8c50387a9166e1b0c3f281bb8c0e1d7a0bcc21104262b8c318821712c2282c1c785af0f22081c28c860514a504b6108821302522b8c318821712c22f5c5058109144e0e3c2d787910de2) (ReplayFast.packedGroup 6 0x19b433a829b011237f2941c4ed08dd4a0634880a89a0b085c1088d04a4fb15ec300422d8cfe19d41165277879a35a2938c66d0cfe1a3c284494d809a25322b8c217042215c25c7c463171d2116084867b0cda0844227867f088e21124c0d2d90345211631883d28ae315c442289a901aa2602422c21704222112937c66d042e084433f80310a0203ca936c4a9052649ae2e383a50211232e4658ee31b6e079c74e48cb88aa08442278459088e08549358ea920c636bc70884eb05e2232c536813f172149ae9348dc31b5605fe17484e702fd49a627481e702fe0b9c7434b8f804e2e3a933c34f067d093e127833ea4cb404c0be4c87990e01da931c6430a91497e2a485470b62191c2cc52578b32239a119c003049a08ca92ac08701f5494627686e284b7096c193825ca4971ac451247e38f0a1f8c3248548a4930e6c19f50138b6e16f42a2501186660492807d0112026139c807524384561c3a891c5b10c3e1a02890c07d010217ea722c41f08320d0a37ec3f70df9209601781628caf00a40ae448f891e448472291ec891f123c8fd85d32245123e2e785cd225110ee2318824885f11a424741e58cc210ec21786570daa079291ec081001d48ee34186caa473008411b5237865a0b72579c41f15e548d629684dca46314b43695227882e0dea787c41f082e3c3a90fc329054d0cde2998336a43b01fc16382a2a31f0afc13e82368fbf1f243ef4eff86ae3bfa8bac32f046d45ce2be853ca2d30fd43b2516787ea31828afc5610a8d457600c87a094170e445054cc58d0a002c662515585d2090a453c2f9114d28ae1c88b1f14564c3287bc7690d6234ac3a886430c2a17da870c8dd11771ddc45d443f8c7610fc40881eca0cb22f44e3835b0fc20cfc1a281369ff73fec825d04b0b9e17448eb504ba3be174c8e74ffba23e445c2e691148b03160487f90f90b9a43da2c0c5810ba617448af4bef83862fbc3278b6516ed3fe653c85469fef0dcc12a4eef90263bba7cbc08d0d760a9a7cac357046934fe69f816091771d1447988ba9e273c4c0de4f93803e112264ac2f5192915de1a1857706813d3643a8f1b916e23725bdcb7b02950fe604483f903513c668bd917f0aa2417a78bc36f0736057278ac5970b2a16cc2414f138bf2185c6254f11835210841a14c9584da32525d4c0f1175203d2787c6b505553c1631083fe992b0afc782868319293c2e01a837704a93c261e5808905450cde19b81209e0f0f041e687729e0b0afc17a8c909e03000c1ab833f1dff30a41a04efd883e0cac22f4ef984e61af411a413782d2005409b4ef7806e1624779c18102b91eae34187ab097d3bbe2d889c08e7f173439f4eeb9a5e066c2604ee787220e5c3854a8989262a243534ee5a3320bc48b84ee185ce0bac8c74edd85be16ba208c65b08213b662038f4c9dab097c11a40ef81de06c2766c68f0f293b1e05d8c6289e7022c27941bf84a606fa271c20f09c51bce3c986f282f31e4c0bc4659806e1962644c07f19111d263598748922300ac48849d3805a274a3d7c6b70f5d3ae62329302963f1ae458f412d8a2604b264dc08b19352cde0458b36905f1a3c41747978d1e1e5a22ec03508b93ad600f8111004e01ca758c46300662e3a756c57d0c013aae3c9878d0dbd3a9e06d85c7074a076c0d84ea38b8e06c20cac46303293a7e2bd88049d3711849334e938d620e1a747c2df1b693a2e3b4874e9d1309cc0b74c95846a325411b4e858ba21802740c52f0b66127a73ec691080e1e5c24c827b0c8e1ab42da85949ae3118c3488d7092ff1a4413d897e9cf30a1401082389ceb02141544e71800e002c41f4795810e13ec019879494e7118c53944af89f612ba736c769269d39a62e785791771397e34590e099131ae46444dd58d6e375272dc7690d99326e35b8c9a966f1adc59b4e53868a4a3264fc273193d393e35a86b3234139362e684e704a12ebe2ce8bae9c2715e42284c978d760b34709483f8d22325a179c76705e620fc4824e49850a05ba56fcadf052139162e891f49c8720840324e3f8ed21b2a714c57d1c5138f62e784aa9c731ec46604e35953a35d2091c333024538c6324873a89e71acc2794e2d91622242714c3671c0538961748e238ba238861d88e1d8eee02ba70cc35701f137563b48dd49c27135c3684749859a1b5c6b984d70e921b426eac70f0e16204c6ea4e0fa5ae22fa706c755252136263b48d891a55382e91592909c131da43874e078eaa2472701c5cd1aea30c42a04dff82d205226fec5f7021137e613982369be307740c945df85d60a52279c4f309f21a0426985df097d22763d8860110fa22726f6c5cf0f3d377e96d8cc09bb317346914dd58b76158a477c2e911dd37460ee8dc59b8a1b9a6e6c35b02c11e562418795028937263ad87429867077461986e69b8b4bc40a54db991ae35d25dbc2eb0ec524465708bb68deb4c240f886f5122132c617492d7104220cc6dc4795899613ec3ca8cb09b830d6c5404dbd85d236e614888d5048536d635c82aa9b630ec467a4bb798a62edc138805904b608e4192841f19ee117a6cfc4fb080d325e54382730472325c11b4d9b86ce09126c4c74f1b0b10743c24c8999120b1c53d4d718d6e1a226b6c75b1a3d345e2758cda99eb4b649124ce585e2036a54bc4d9152d3376156835e99b7))) (q (ReplayFast.packedGroup 6 0x3fc0da895e8d7b1d343444479811606a21c3c217042a01bc038825f09120732176c02902bd093e002866d0422084c33a8109035217da126c21704220934127828f013225dc06a89a0851f085c108821312ba03544ac424f8422084c04b80d1012a2b6a126c24d012a232a126c2170426268c04c8964814f11542278459088e44e2047c0a7042e0844109808f00620934118808301e203cc0d481ab05be137c1d285c7049e4b5474b424f8422084c047824d0462020c0d585c703520e940538031042e03c416f8ea11df6475c70e8ef4849b093423282ed014d0936053808f049a3a4c047824d014e49bc00682ec849b19b410882130cea08c42fa80ab810606aa047c0a7011e1a4c01c8459088e239405382730155069e27582eb11b9023e053845d015608640d3808f1676368470d8dd31c2e387c274801518022842047c0ab014e11740d3867b0cda166433f850315c2084c126824f011e35746a08d5f1a8a13a45188b4f025607aa047c24f051e37cc6ce84e9011d0a3e1278169138e4a7c51888bd1b9636fc1ad8d651502371a127c57b0b063c0a126cd591b6e3ba46f78edf02d215f451841a7815619ec053845d0cda16642a48387034e119422a867b0e66029c05582730d220a3c35441a788ca029c0558a9906ae0d04127833f0d1209340d3800e870f1164223800306122a1a176c6912561011601c8044811f023c01f8a1084af09cc3488256808b1a4c6874041842e08540228041128508ae12f822b147e09120ebc4c310e5029e17680a7055a002435e8211042a075c0af8ba50ada39fc7398e871cf6216423c8bda83af085c108866d0cfe140422c8447060a03dc00486bd070e2f9c0eb89ad05ce0bac74349ad8012001410b8211042a0a4453689ad172220b4920846b08de1224024813f00e235220ebc459088e0c1410982151dc6075c6f78b1314da049c6274387988a3b6c1c38ee2988b13a42768ef497cf116422383050cda19fc2808211042608547508ea91d3a38446f284e908f22c4c5368b91024e04fc5084ba5842208540ae815f06b615b45d28ea906363a725d2c8e1164348b448e46bd842e0844336867f0a021164223830501ee1af46d541a7834e1d3411846bd9b861af46d74aab9b8636bc3948daa83ab0b7c0ea4a2984220854920922b08de091c2b68dcc93c701340258940919708441098b13019e2b9a33cc02900e10bb605380ab055a19b422a82170426113c33f8459088e085428083051a160b6433c8ea11d52418c74e8daf1b020e1c1788b13135a03fc04a8d5311960bb40108a288cf302ac16c866d0cfe029c2808d0b08b2111c18282ad042e084c4f192690cf23b8c7438dc31b2213a41738aaa8cf349a422c8447060a085c10983870cf236ac6b582e915572c4c04a89ac8cf311642238305042e084c10a847905222c4c53689ad105a0254920922b1afe361c12186791a01278e336867f0a02278c77a48cb88b2111c182866d0cfe140422a8217089e08547508ea920c63a746d7838711960bc4176802914da26b40248d5293c7084c10a8edb1cfe36ec27682f1166a2c4c53681271be508c6336844f0cea111c11840a79d921184336844f0cea111c55580a701061a3c34486b104630f4c2fd8108814f0ab4053823113c52aae15680a7046211642238305042e084407889e39b5e36ac35ecd9d05d20a44416922b1066085c10a88a115c645546a08011164108c601680331a8236bc6d58d9d002a2b8a053c4610462029c347828f8d7a1a22118c4790cda19fc066850708b2111c18282ad0422085401b813102ba0d6c118815f0ada0d041d289e3118e2aac1e7828f252239fc74185cd1d210a3e40e881f247e235c1478eaf1aea3aca555c4791556091c40e923f051e3a8475285cf1c652aae73f8e830b9e38ba4f1c66d0cea17dc1e785f484630d6c23c80ab055a085c10a8231045601bc4f18291105a20cc915925d06724a440848e7f0b8e30f2053c4470cda1e1423c867f019a141c22c8305015619ec22a8211042a0dec0538a6d172231ac622813d1c4e1c546338a810e6511e622a844f08b2111c55544758422085423a847902bd278e336867f019a141c22c8447060a11542278ea11aa6418c27582f113c5029e22a844706f6085c10884eb014e3bec6708c4c95570bac178906293c7085c10a8a6d135a011c5f348c7842e084446389e2870f139c2758db6817b2e9414840ab8156116422782dd055a3af474b80bd000a0024006807d00f638dc5558db30d620e1c08483a5052620b49208dfd0b9e3b0c2a4856d0d1221643478eb69bfb3a5c1568293106649746d984ab120713ac76443878d623af42e38e59042e08541c380171aaa01c418e806e870f2cd45ec8e77070e3ada05ecebd1d2e085c10882130186004400180bd0d6221145558ec90b8e06a41d282931066497425584df09d603cc6d940bd9d2e02f457a8108817b3af42e38217042202f475b8bd906d636cc43b890301e52aae33686750bf6211205ece97042e084422c8447070e39dc59a830501e236ca055c459089e0b7405580bd09860ab410b82151bfa3554555802b04f601ba555cebd1d2e2aac013802d24d336cc9348eb69557085c10a80710912126475b82ed262a36cc26f8aaa9bfb396400b82ad09863af474b87b125ae21f4419926c8537) (q (ReplayFast.packedGroup 6 0x6c281c2b515a909366d982e308b2111c22e83030cea19fc04884dd011e19b4283824c814f117410b821511920b8c047829f0cda0844109867f0cea116422388890356200c2338935000600bc53d83030a061374053824d0d8124d633f867b0422084c171829f111206ac40184670212111c047866d042e19d422c821502be057419c859308ca003c01184dd014e0c1428080f1049a2aaa444c2e3011e0a7c0848211042a00140048bc302b9200e444829f0212111c1718231067e0d6c04783a5042e084422c823b000a000c003830501e2200c463ce9d17b636da444c29f0212111c171867b0cda1154108867f0cea116410a833906ae05840ae8ef70ad600bc2818edb1b6e38ec2a38303118e173c76f47739bde06d46c346c19b5636bc6a08d9d1b860054658447589d20b9c9728a2910590b8e14f81090422084c227844708c60b8c23a800903560f4c35b84c124e21a22259c8e3104111d614f8109088e113c23a808b07a6084410a84b302bd12de5f58c1101aa2e1a259c6b708c619ec33686750d121a3c2c985470ad619b46c44475853e0424223844f0422084c0d583d30d6e1304231821502be0b8c336867f0a1211ec34442e3842e084422c8447010e100c22e8304853f085c1088459088e117449a829f010e343a14fc93508ba113c223829f0bde17b41e9834319c211d400480030052056c17144759b660a7c670877308ba24d429b81310bda17bc223844f07a60d0c1ad86c108b20c0c231888912ba003c04084b3096e250c173891d103a48fc23a8a6b0499250e6a98d810026250a4aec5ef088e113c2f683d306860d6c0088943842e084410a92d705c228444108247048a247406a80d31aa6013449e488999c21dcc14f845d126a14dc09885ed0bde111c22783d306860d6c36083870022085c10a8363130a0b823b9c45d126a0a7c10882150ada364c0af800900520b8c73b46c19d3a28346db8eed07622f6a171c5ef088e113c2f683d3068215143eb866d0ee611641818e970bde111c22785ed07a60d0c1ad8db30bde17b4173891d1042207491f82e325ca11d43608bc91ad11b0610b83b11a9a03fc4dc8739137511d62f685370d821d8c6cc429f842a084414f856d02be00dc23a8ec290f7372c2bc8db68f672f2441044759da615e475b42e3a4a629ea14fc45d053e0b8c23a80110b8e18047524475853e084410a800302ba0d6c00884751c0e36fa23ac01112850b8e00885c70c023a0a14fc2150cf619b4108829f06b6341a14fc459088e1174181893508c619ec33682170422084c33f82151a0e0a7c04080c3001e01a4256803702b63a5c73b8db31aaa127c51882e70ae201244d8429f88b2111c22e83030b8e0a7c1718dbf1ad636846ce42e3926a113c22c86b308ba19ec3368455042e08441098447042a1ecc43d815f0876164c17184750cf222244a18ea51566357c7208ee11bee03fc0da895c91132d3c6c1487b8d660ab40048029097a130c6c1887b1aa91ece10a867b0cda0844683893508c611742e384df096e003c034803702b61ecc44488a305ce4af47524889842e2e9474e47b39d064af473d429f842a19ec33682111a0e1164223845d060624d4231821704260a7c6d58d7f0f6612b425b800f00d2056c6a880ff12d2269404c89da8f67118c22e821704220934259800f00d2056c6a88b1701fe297c4f0429f842a19ec33682111a0e1164223845d060624d423185c71392003c25984b7053e36fc6d78541111248ac12382e91b850a7e1268d8d0f663602126c2170422084c126829f14c230b40498b1094c3033c0698bbe93931164223845d060624d410b8211042600dc014815b139236bc6c08d53162e03fc52f8969134a278404c84ad13b5272610b8b931b6e35ac6a08b1714c2269414682b513922f0c6d44a61842a2ccc5308049008e0732599c213051a0ad40498da917862cca58bc21704262c5c4d88093185d2e4e10b821104260b9c58b8b93136230bc06880931146361a49ac45d0b8e19b410882130cea085404789350bee17d42ba87c10012020c03e835b02be15b46a48be6991f171c6474d499cee116422383031a9236cc2e38d8f1d4a36046d0c0190c01363e2e3891d1042497495184a90956137c12685411b1935262e38455089e11642238d9d1bce35bc48e882124ba323e25484ab09be09325f3cef11d4239fc6dd87b38f66247249acebd1d2e04c422e8217042211642238be7126a323c6c3807b1a1f0c142014c8f99c208440988935042a2f9c017815d06b6085c6f78d0f01ee0b7c4718c8e9a1f04c4336867f0a0124d6108821517ce00bc0af856d08ba171c10b8d8f126a03da680c02f042e084420181d501e5338622e8e7697cf04c4108808f08ba171c33f8459088e085446f83031b662f9c73d8bb90ada364c0af8009005229ec6a88d7f00262f625f3c1310b8e085c10982e717ce319c25484c3049a032c6c34c6790ea21f49158c4da5b6311648e88e925c930061d2834297cf171c27484ab145221d25edce7b16432c849724ba59b0e356417380ff136119e610b82150cf10a861508688972319b433a8089032a17ea5a7c0131aa92cee35a82a6919300a401088c894db098c12149ad802e268e1318362934335042768d6092bf38dc2e78ebc9287171c30048cb8b8e1d823a6c2170426) (ReplayFast.packedGroup 6 0x258c000816b02da11c41bf927f12ca014404d809d0a1e0c642618c4b0bee04244b58f07067218144b9874d07be1c42083c15b007a0a6c17680910cf619fc083438786b60d8a14dc0a700fe0854108803708c2003c008815d06b6085c109878702b6117473b89a31cb1056e0ad8040849f097c1b1404180823ada0adc04102b6029c1f2866d08aa08442278675042a04c401b815f0ada0a6c1c380210766042412785f9070a0d0423acd1106b10ece05383cd1d86029c1f28e371d0a3b5a1c3c0a707ca35346af86010b8e174493b8108854300141088215006e057c0988461014e085c682840308f6132c150824e85370a6c0538037032a0854108815f0ada04c41f28d4d1abe369c6ae415b8022056c1768387053634f400d8d4e870f361c00d8e5c85db029c03f829e8537126433c415b8022029c1f2866d042e08441098675042a1e1c0ad8461026200dc0ae8195001e17dc14d8bc30211056e6c380191bdd010605382170422084c10a804106b6195c176815b070e353c3c388c6870f00746a242ed84220854020835b02c215b423688690f620a3e0538013002e005410b82131ade1e1c6ed415b84220854020835b08ea0582020c45d1cee0a3c1d980a707ca19b41088675042a01042b68d9302c2057c004802f02b636fc2a48d9d002a1e849158247048a0b7c12f8263261a36a42fd823906720e120adc28f076601042b6815b10d211ac26f803d08ce19ec33f849f0ae20b7c123922b155e37aa0e6c54b0a89056e6c9867b25a222c4122825f04c637dc6ed8a9911cd0106147803d08ce19ec33f846d10d24b44123804102b6127c10b821113a2033c5dd415b8eba056a020c28f08da21a43ae804102b722c46ce40418cf6119c336859308da21a4968824705be0a3c0e6875d007a029c33f804102b6127c2b888df123e0652020c28f00821ec2147c3b308ce0bb4232828f08ce0ecc176845d042208541c38d411aa222260178d090eb90e1e2328211042a00a40af856d070e00441704387842a0844014815f0ada1174053814d070e36aa176c67b0cda084410a859305da357a147c211042a22242b68d9302be00240148d4508ba354443d88c91a7a238c00c81b5104227fc12380d305be0a3a464c29f014d222644480291aa9222605382e10022003c03f8889118f34f400c8d449113004422e83871ced21ee05383e51c6d1d760538211042a00bc0428d0106b605721d9c46708ba029c1f2867b0cda085c10882150a6e164c683815f06b600bc01483b31c5e35346d288031c9615e4546886925a2091c52f89fe87670854108867b08ce19b429b859302be00bc05383b30eba15e443d888913fe13b47864889842e084c00980171b2e1e1c735475d87660854108867b08ce19b429b859302be0024683835b08ba029c236886510d24a7c46b92d10eba1ae41e6930d10aa0b7c1238e8c87670854108867b08ce19b429b859302be00a40048d0706b611740538d511ace15e4546886510d24a7c9688151048e0ecc6b44803814e0f9410b82130026005c6bb87871c551d7610b821302a21ec400980171b321e1c73744758ada0b8218ec75504850b8e10b8213003e030a14fc2cd14f509362758e3c814f029c1718211042a117418e800902ba0d6c126807b053e3a847308e7f1be636ec00e8e06853f085c10982e3011e093406584c3063a01ec33f866d053e19ec1088631042a00240af856d08ba029c22a844f08b2111c23a8e511c5e37846d5801d19be39ec09888811d0511d605384750eba395400e8de48ebb029c18e829f0212084410a800902ba093403d84750eba0d6c1d28b208ebb36a400e8d9c88eb085c10982e3011e093406584c3063a01ec33f866d053e19ec1088631000a042410a800902ba0d6c0af856d08ba029c1d2875d0262231c1c3880308ea36a44d18d409007337c6d7475d8eba38cc6d38ea48ebb2c846d288811b7d093618e8211042a00240ae835b08ba09340538455089e11642238d7f1b0235ec6b7801d0eba381c6b5475d849a0c7422e8d7f05c60a7c1088215001235bc3ae8d870262111c227845908aa029c6bd801d1b16057c2b680ab0e511d76223844f08b2115412680a71af600741088215001205741ad815f0ada00141c389a31a790c7622e824d05c6023c14f8109074a19ec3368211042a0c743ae8a7b1b0e35fc6c58d8108ea35ac017815f001e11942c9475d863a0b8c1088213053e06ac33d866d1b26164c2a382310cf619b433a856b0e8f1ac46c4431d863a0b8c1088213053e06ac22e824d014e023c33d866d042e08542308131006e003c683815f06b615b475e875d1afe3a0c06584c30e8d1d76008821704261ca406584c30e8e357c4d18e648e8f220471b47299aee369c6c6431d849a11542278459088e0c742308069003e44e218ec21504220b8c014815f0ada195c1ad845d049a0a7c08483a50cf619b42c9846500d2007c6c38d7f1b16360423a8d011ad5093610b821108b2111c126845d1a1e0a7c08482e3049a02ac22e872904220854017815d067208c40af867b0cda085c33a8005001a19e40378499063a1a942c987470eba151a055c211042602aa394c211042a0934017815d06b6029c14f810908aa113c22c844706721ca48318d531caa098c00983628e53200c72887291ccd200e08483a50d83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d43d892d7074a0e9c0c2887d10660d0c04984a9095604fc26284c709be03dc73682df05220ac404b872312d20f844b74455842e084c02081611b66041c04780cb1b060a6c75e8e9707be19ec33a847912be11547614093842e084c10a8093140a025c49d447988f204220b0c3df1c6e01040db81dd012a023c1e6810907be38dc2e381611b060f9614d818d8a1606320b0c1b707be38dc0ee8095011e3af402084b300fe00440b0809909d23ada04ac2170426032c04a8d8287bf010475e821104261164223857507ca0f3c03e8083011e04246c18db305360f7a287c6010afa3b4a285c1b51bd506360db86e70ff60632259c2170426032c061807f011d11ee67a82e90f420e9447d409998661f3c1d28e8e812b026404a4093842608540498a0e88f30e9423a4411874a1d4a049c217042a29740498948831b07740c6926b0821026610b82110426026457280931305026610b82110426026404b895888ab151c736856a863300843e342e38ba630ca055c0871896342a020c0ab00823a5c1f282e31b060a6c18c838b0b8e0ece1f28e3705364b7c6f543199c6e3b5c3368217042219d475e85fb0ba6042409887b106d621f43fc84ab0952064426f809901ee0a5c4d342e381560c6474b423183ba36ca055c0410cda085c1098675051602ac6c180cb108a448415682e30526355441988a11bd502ae1458041053611541188ebd076636cc05585c708eb085c10887b10ea621f416f84ab09be03da22ec5cd1d590ece14d80410765025610b821104262e2c56d809512ed1156020837f1b660a6c1d9c75305d63b221bfc37f0062009c73b8d5500261d4c1748ec886ff06dc2658eb7010e085c10880f301e2137c16f8295105a49040ccc2991da501063368675074a04241bf834106860104002800922422e441d9816d03321154047835b036e19ec22c8d831cb236cc75e83571bd6239c00c856d0f6222f443e8d55191e2b845fe4455874a04241bf8041000a19b433a912100122e441d9816d0332023c22c84471b0636cc75e801b07bf49e41848c8e87670e940848041000a00245c883ab9c6e3b5c1d88e96808319b433a83a50212084410981a90bf6010422383b30aee0e141a1825307550ece3368675074a0424108821306fe06a42fd8465076635e41ef441183ba2ada1efce731c5e0ec474843b3874a0104223823d0aed0dfe084866d0422084c33a85f908f217d218cc21704260b3406542ed89be1e7a150c41106d50a7e00e8600853700646f5428fa5ae23d2115c6b30da108a612f8f94840f0ad414841b9842e084403d80f3000629ea0b6c211042605b20dbc0411c2906661088213010606a20b6c5ef02d7022c0d54161820e1164223930d0aca1184981415b88c21a3c9814131808238dc6d98c331c29041e02082170422172422a844706f6029e1e6834280a315ec5974041820e01040288d548083029c1e683410082122422a844f0cf2001401084752619041e0838d9300a2010424486791aa9041e02880a70ada041c0048003006e00bc0148d591a8a04c414f8d3c826300644d08a10820f15b467080510082122410b8211042a05741ad81311ace19e403b801f04be365c0838e008263084410a815d06b604c4108821502ba0d6c02880410912056c40f88d71aea35a433c801f1b3212cc702415b842208540ae835b19c201440208489014e085c1229291048e097c16f80771a820214078413199c201440208489042e08546b0867900ee007c12f8d911bf6041e259824480a311741478e7710f6014409881070422085401b838702b9041e02080a707ca19b410b8211042619d410a804b009a24ec49e8187030a254455e894480a30104053866d042e0844109821500a2041c0258267009a099449d893d030a251478389570c7a104c0ad8e5d0f0e1dca0adc78d0082081c246848b1bd606e40db850a820f116422e8455007a041c1448211014e085418e92d705be2084122822b06b605740048b3a820f014408392d7104219b433a80a707ca085c10889750426256c0c28991079a061c4cd85f9042a24fc122835b02c2150c4cb812b1bd5041e02080a7042e084410982150092280c50e815b0f0e1dcc18e8107019e35ac0da8d9c82b7397418e81071a050146020826308b2117422a803d04320a2405383e50cda085c10882130cea056c024895b12ea4b5c0c28187132201444cd415b814e0f943368211042619d410a8a03143a4b5c0c281871486293c028c3cd0bf61aec0468050820f084410a888880a3029c40b8821048a090c1ad82df054e0ab40cc82288083056c05383e5042208540838041026200dc0af856d00a205ac6b58dbf1b4a36744588013112218040a885c71b9e0f34084416b808200dc23080a7010a0a84007405184220854020803702ba0d6c0af856d0262056c05383e500a239047258dd7100622c4300889111b6171c29e871d0212152c2a8872106721c347234051820e029c0ad82150422010401b815f0ada04c40288d6f1bee004c30085c70ba204241e68e0480a3041c05383e502b6084410a8041006e05741ad815f0ada04c422e8455089e1164223801500a22acc6bf872925ae362c3008821048e02342e882df261a3662028c15b002a084410a803702ba057c09880a707ca19b410b82130cea03fc0da89591276) (ReplayFast.packedGroup 6 0x499a49ac34f00a9245648a8c3c8f6f021c3db491f8a9224362a281451a66190430a8cbd0319240e33b866f09b9210635a884088b30fac22c48fb8c8214840c645bf8b7e1cca46fc4551cc5232600c8d94918f0be412a48b3879a21361a0884d068522260ee857b1a61220e0d881ab07de318a43dc0e712192146293818c909b0e441c2838d19020152422c3391449115e3498456907f1ad41648c8b05520a9c11d8c5f064e1dca40bc58d0319200e29992308f5702341df43d983561eac0d7415782ae06c21eac089169617c41ec83d107aa06ba3fac03709051f9e996901e8fab004c37344b38a9212cc2a347c786ee2dda3dfc3411a320152388c0890f82117c2b446f58726061205ac20d0c1e04ac05a42698fea012c13445ad8c7a035436d86f4825b04b406a840f0e2113c628986d9025a4bec278459b878a1d64211834283e3002400180c882e3102c31d81f0809301241c185ad02e112c6220844d061110f632085068873105c118443780160034258404180822a020b9c437087210f42cd81728f5f1f543dc87a70cc610e40b8412987d204a23c0c6390a2222aa080c20b0c26040428c43db8c760c52058c6770cde02c491a816d07b61e023d5c41b04091e6e2ad885c8f0f14a40c643a38b860e8c399413f8f0e04fc5268143148104fe09e813f17e91e1e5c08a1d02822dd23c0c6b30d991dce1f5841903091d76348803506ee1d3618b84ff0d111cde34183a08e53139c17492d48e470d9c2c181488e3b149c80847138af21c4a388ca6703e11bee0f9815c8de3098c7984681a17643042bc90be8cff15ec86d467b8926063233cc2df0ceb098c00b831c8cdb0ad400d8aa88cb3355c8a8464ba32e15448354631a3a6173c88d462f90661ff40c844cd909a1332315c39b264d121e32084868c4f1a4c2168d330c820632304c97d03ba1e02083c15f02ca16f40834127805e049a125c68f006e092c25a858f042620bc32085c91a6617740c643f98c8a192c2a443bd877a0fe217ac2c105ea0a8a302c4eb1e9a12aa2f1c77707620ba405745cb876202ba1fec62707fa0ffa2e4c545150615222b8c465256115ae0168461003e0c641428a5b0acb126401680728a874b3c121450f87d60612020c0411dfd142e0208f0089ff010466244f380822bca26ac0412245132e0208efc8967010477744a580823baa23cc041138111d602087aa88bf010451544598082282a22ac0411ce1113e0208a96888f010441f43e5808213ca1f0c0410fcd0f7e02084fe877f01043d743b38082135216dc04105b506fe02081be8577010415d42cf80820b3a1d5c0410de10b5602082d4874f010468e437f808230a218bc041198d0a6e0208a7684d7010418b423180822e22116c04104d5085e0208608842b010439b405580820152109c0410cb10846020888283c301042f141df80820efa0dcc0410c5506de02086fa833701040cd4199808221420c6c0410d010616020845e82db02dc69b416b810607dc5964161803e1efa098c1210fb2487a093c1f3106a04260af8107872a0602055c5cd0c0102663cd8b26812f15ec5874095801201c2049c4e71495023e2e684a88083010433f8675012a004404984dd011e29ec083807b024e36ca049c09501260a6c6c14095812a171c1088213012e05ac020867b0cda084433f86750c62137204bc09909be010433f8675012e137475e808f0372240c6d940979c6e026426f80950b8e0424227844706ba0f4c35b84c10102021c04b8d82813319d433f8041013213746c180950b8e084410987b110d204c4761816b036e02ac6d984cb15d63ada098c6750cfe010404c84dd1b0605b471b80970cea19fc020809909ba1ec443481b70996066475b40998132024c75e40998082130c45940958132360c02084d7012a0104261927b1d79025604c8d83012a3b0c0208217042600440b08db3026238dc0b6808f268105866f58015003a35543178e58826302646c181b703ba049e6f580cd042e08441098459088e085400a801d1aaa39643c38ae11d2e0c0c73b82e715ba049c51040998536025476180991d6e19d433f8041012213740b68e370996025a04cc0951d8619d433f80410122137404c813102c20e341d283b28263025476186750cfe010404884dd02da1acc2f68c41021215b41d28131010e26cc26041619d2e19d433f80410122137404a8ec302da0eac1bf8130813319d433f8041012213740b68e37000249fc26182ad0a16028204ac09505360262055c18d1c6d026628781b6812f06346d94095808219ec33682110cfe360c04b8099012a023c08380ab0c6238da083c1b7042e084c9a08a7b1c6e01ec118408f845a023a055cd83036e026404a81dd1b6601ec04b8ebd0082130c10b82110022000c07984df24f2129204cc675012e360c29b866d0422084c2fb85f500fa15d204ac5370129025e0498d82812b084c1088aed042a28cc33d86751bd6158c0958bd08127135c020c1b7042e084c02080930d6e326c71b80951b66025c6c1808118ca030c25e85c70022137c04c87cf1d2e0b9c6b88e76812f02546d980410126326c1f28e36812b024c02081b7010e132c0558a130b963adc26f85c704a23b0a049c3df08aa171c10b8213008205846d98107011e032c6c1829b036e38dc04a81df03c23af474b8d390422)) (q (ReplayFast.packedGroup 6 0x67c3fb863f0a1a14b42cc813b0332053c20d8185061e01241e38c19185630245fc8b0514aa1e342d28383182218e405a43c78b8604a457f404991fe24043d38a070dd23014528899d00922fda0f2c735085228c43248823031a16645a5850d0a5a04ec26481998332194c0f288c50f461d7c608863b170d07960f2863b132a1ea460741e5970a214c5b8419983322bf45ff8995181e302c60886130b4a138a0ccc1e5033230945f5812d170d07965bf8be9025a305a0ccc6350b860f1c47c85a514ca2de45f28cd71325040600387690e121ac408086990d1104063b487090e561ac43658e09108a0b740cc84cf020206342f38997098210a4004816507ad06663b48e090d621c241ce88450d961e6437787350cfa190c286852d03ca28c431a8199181a2e046018c15183e18ec4a34199833218cc31b8b7c833306643b58c11184a30245f584b708d213c20cccbf316fe2fa46058199182d18d6104820f12e90796321850d107a19f43b48e090d621c241ce88450d961e6437787350ea2168c0cf872503ca18d43be89410f1e252c38c8af717e21a945f9494b943a306a0f2cc0d1842300c60a8c1f183a079431c89478b4a0f1a321c83d0ed21ac436582dd1c121c241ce872b0f3206343218751066213724a0cc2b0e322fe241ec7690d621b2c16e8e090e120e743cc89971a56362420e866914010b7635882dc8cfb1da435886cb085215144a045a38832015209fc09109b90406355868f195e1da4384872b0d621b2c7048799073a1bbc39a84cf09a6310459b818d0992179c4cb850f098210a4518832f0012021c0af8845027e20f47f880d50cfa168c4df894b020204ac1788be8907b3fbc340867c857b2d4c689883d057a146244cc963168a2cfc5a18b471682147c319876a8de72ac40958cea8203252c08089931812300c6028bff0c261bca080c94f128e14743c78129020224045038899183a18cc607494f93322654510899e92972bf457d895b15fe2c0458286330a22083c1e349479832307c6088c250c1e1bca49dc12b13d6277c4f789cf0c6628a2487c96d025627b2485c5190256346a379c6330de520464a7893b1296251c5108954833f067c2644269864609a23bec77d182a2fcc5bf814312c11df650e877d1216243c3d188110b86307c5fc8b87096e30440a18170943b30846158c13184e2c1c2cf878f0a2604024b0cc1b16fe2fa42d68c0a927b258480781b51f223e3c7c687291f11033e5738965019e2c4a3c1cf2b1eb613b47ab476b8b3e0f1a352c5a50201170e306875e878f1e3c30683c688b3185c2fb866909b90cc61e282da800f1da47048709073a1e641f98007066206141e28104878f20543d1875e820b1da43588a250685001e3b48e090e120e743cc800d020a118c34286b10d96001c92182d502de1aac29484dd0c2e1dac20e8996820b0fcc35882c3030a0f1c3a88a311b69001e3b486b10d961c2439584630d0a1e64704839d020a1a94355849b000e0b6c26e82dd8cca185c6c440078ed21c2435886cb08ca1184704839d0f321cac08286850d4a1aac24d893d0016001c1f9844505ba136c05b844f00de143c3c1875108b2170a352c7990ed21ac436587090e5611940058461000e38241ce86a5065a4d0c26d84d9016e113c49e80710a1e28742e14199828604b2082c6b10d961a1408286ab03320cb49a18289089e269c3c18750820b11840824a33870208fc20483689463109c02a4a0185b61372134c381047e09a24a0c6b10ed21d444cb86170c8a06942fb493d8b6a1fdc41189968fef185c31f818c8f3339b435887690d9a14ac38487990e56362430b818c8f331ac43b486cd0e1238241ce86ed0a1e190c3a883c51419143e4cb8d2b0f06143a06ac7f7129624f406a8940813302643cc814302822802515d0a925c23e8a2e1c9f10b860f5c6698645031928a62888100944318cc288878f02011a5634a8688943b1ac43b48a1d0c860ce43a84a1d867234aa2fdc63f0b3219bc2fd4a1b814e117e22f87e4942702241e585af0f7e0aa2507c5cf1a4528361a883550309282e00f8e9a8e0f17c45a5885f079e1f0438380a508461f8a304c2f10c1128162ef82eb14073c6c416462f83460ec431749178102008c0b789170bf908b636b822d00cd27864f2913293b7009c03d811117512746193841f04920c12335c0390d260962212d155245a4a4a076c46501120f541e8866b001e06c4076842517f526fe82089bf2091272686c90d50aa240fa3b3c60d0ecd27065928b550e322d6a4dfc579208902560028094934f002c3428417137d16b620785ac86270c4c0238ac68c6b18cc31a8c128e4b1c94206840917d925364d3894d139d269e0258047154d192e325919a8713017c1c449a588261df24d1c3f51d8d268601a899b86ee096a4cbc6b11d1526462768ad884b70cfc12d834284bb178435984b284b7096c12e8cf70ee5261604383be9307163c01b8107820e15124bbc0c314360312298c5230a6203ca4b9c01d1e6525be27a84bc92d712647ae455d8d6615724b4c79b061a0fbc3b2487b8a4e21ea29ec5790a790de618083788457135c115495f8022111a4aec52d0d9d25660c282cf12af09fc11b495192a23cd40098f9892a3006400a8f1c92930dec1368184928b3d9c00a907a928713b466d493f86da) (q (ReplayFast.packedGroup 6 0xe7400386890d22211434c87b50d961cac16e80b50f32040402483f30dde1cd42d180b7013202fc067812d085210743a58785030a18a418781b707ae01dc09580d101aa034c503804b106e254a069c901113e05b456681df143228e456486030a72061c2eb404b8f72281c086883700962ab2068c12b01ee08340b8817301a2042c0b68901140e20dc15e8cfc81a31e0c068883701a608fc08740d1919a231423987a3021a0c4c0b680d1173505ce4878837118a1e8c0b6819b021504ae330865f0cba05cc408893b02e204ac4b341738a3a147c28a8ce6825b033c70487690e121e6435886cb0e56001c16e8845025a265a095c6610256226428d8511057905c64a6804d02562262096c7c1073a0cc409686690bce1372096c18d099e0902094c64508360694101410f82e22c62069ca93195204ac59440cf9c121da4384839d0f32026419886b10d9602fc1f9872b000e0b7405a85a3016e0e943448691108a1a643da810100921bbc39a8143132e171c3fb863f0a1a133c2c98599169604ec1e28185061e0b0c067814f199603340698129021e23e44848171025a2a4c0958ca8825b0e04096823f06d105c6637812b14e904b6204840d190904a65a98b6716d22d144b68b591632285c30686390b4a083c02587af0625043e485812915a1034e3c98171106e082c46688c50f4604a408581df0de6078c095860f0f022b5a067c0f701a6082c067812b0c1e05cc085893d037603543c9819913e2230c46688cf007a2424239819f025a0e041058369047e14144dc81c1021d067e64c8cbf0b4a1e020b9c20b0f1e0fa428c88f91202241499a8a07106e05cc2828381197632846248639254a1dfa0b9c12d1976104c5d3412d8812102c2068b9c819f077c28c88f9120229945038837019d034e069812d168e25c45b38b1b04d22caa0a1c6491b09026635880990286265c3248d88828702643b487091c120e743cc83f30d621b2c395800705ba02d42d180b70d12211434c87b50202012437787350fee18fc3a5819f0a1a164c2cc8537169604ec0a181730216077c30781c9029e078c2ac889b112e28d4503883713f2320c1898ad083c716a42d28ab0839303dc0e441df99d6346c65589ef04d231c20e4c20b0dde183c0dd8321033223343dd85590b4a31740f289d683772f7467689f9190634d420780d10b4a1e341ed41738276184c28c88f911fe240453289091072281c0b98837019e156432a85a513aa316c66b8bbc819f33f45e98ca9019e27b20b9c13b029e106c0c2830f0dd205cc6378a33195105ce2ac85a90b4a2ab20a1c13b0dde050c0a7841b19960614066830f02e22d4c5b38b69168a25b45ac8a170c721694025860d02e505c637488c3119a231499a84730f4606ec2e18171021506ee4b3894d021905c65b68b2b081a18e436a877e82871bbc07b80d3025a042c4b88b6703ca2c6a096c75f0b86194c5ac8b4d162a04b457440d391f224045328a07106e2d4c5948aef12da033e068817081331da43848e09073a1e641f986b10d961cac00382dd016a168c05b88450dde1cd406980990a1a19a42678d890e96067c06781431382170c4808a070482077c18786e916d22ca438c8b5c82871da435886cb0e121cac16e80b51c120e743cc83f30b4602dc04c84cf0cd2362406986ef0285033e3b486b10d961c24395800705ba02d4704839d0f320fcc05b867d1b121a2434888450f6a040402484c30dde41a406781438392060c2a285f6819f03dc067902b23e647fc17884eb1625033e07b8143241640dc27480ce8287050c81884e717c625945a98b2304d22c4a0a1c2f109da2c4a04cc7990ed21ac4365809905ba1c24395818d0bce17ac0f08e09073a0cc422c40998ed21ac436587090e560b74704839d0f3206340a1850f061e0b4c16882c309ba265c3ba87690d621b2c384872b000e0b7405a8e09073a1e641f985a3016e03dc069878f074a1a2434888450d321ed40808049055a1bbc39a8b37094a1324002800900e605944a889f102da24140dd809904160fa40e481fb063e098413185051e763c9c1b081e305de1054373431fa0ce418482e8b391fc107ee7ef9057189e413a0ddd03d0de240ea0b6c1bb0b8604a45ab4143885219144cb40b78a5a0cbc0b680b7024206340c284dd03f604fe013925481a738243b48709073a1e642d186b1000e1a2442286990d961cac16e80b502020124085813f031a18a4069413f8ed21ac436587090e56001c16e80b51c121e6408080490d121a641ce8691108a168c08587b50a1a19a42678d890cfa1d2c07b813f1a4a320c65c8bdd1a6a050c38c85ac827f0c840cd86e9119a213c09f410b99d2329463489e704d2344a069c7690e12001c35886890d321b2c39582dd016a0404024810b19da27e46928d1b19061694288804b063e034c21783470219042e3b48e090d621c2400386890d22211434c87b50d961cac16e80b502020124085819a827f04fc0f2c6d901a63fa20cdc9d713e6270c4dc8469047e1b648c4410b86420664466884f11862214289810b027f31c463c8c5d0b3e012c217410b8a261b6406984ef0216128409f41998a261ba2080c69b256102d629088fb0336265a024c7690e121cac35886cb000e38243cc83f3073a1bbc39a81010d121ed434c884505ba07943a889970b46) (ReplayFast.packedGroup 6 0x231e3aa91548a27151c2a285c70ada4962057d11503be43cc88088c70a6e06f488f911d015e444c279c1d909ce4462057c68b2236447c2e6911d08c202a488c910f0eee0ba405782f5075e0ea47fa8033074a30041a0851307220d5463f84f3099627444fb8d2d184609840bc48c7a23a44040ef9115222e231c8899101222e119488e911f0d121ad48879119119b0ba446184e706b6237460092dd1181231e88f88372152231c2e385490ada1ed435a910f22321a963bb86a4918f20dc854911f222a1ed435a910f22321ddc17486050c2a3fd42b680330b920512055c7970ada02aa462c07f0fb5230e1748247114f139c41dc9d910391e264fd83648d970d1441d41df914e43cc0ef889e87774ac4006845e83bf1ac42b880070ed20c4c20b8ee7077606143768e5b0d96077c16d87890d5512162a585c70a8d0f7e01983df0909229e87992b1014e0cfc1a183c51136227e345911a91371ac40038351141a1c143768e5b136a0b6c9a148998ae2445a44bc4891d6922160ae8c7502c504de44392a9026d214e6dc88648de31bc46ba484f89be29fa2e2ca0d068116862e282aa8a670aec1e085328ad713b4178854281bf008414284070ad616842b280df066d0af6139893f06ae142c7ca8341057a2a1a41ec69104e61aa47408b50907309c401580590b460952391c1690e450f7e1ef8482906f163c01b890d0969208e4c68b9486ff0cfc1bf834086cb48a427383649023176c8af47f7810a3fca2dec00300222272038c5bd0b7201c23fac38d02520d723e8d2f703091f3608d802b04ea01ba0c3c63f030d05f633b817c8f7733c40d843df8b0a0f7a2ebc5d722f11ee615a826e8f5f193439d47a7a59e09122fcc6690bf234ba3ccc4e70f3d1e4e838801d22891d1e4cb864d0e8d1e3e1648e748f1b4c7c0d047878ada137c0f74783856a493a3c0c4190609125624a818c8eff137c46e477d948a24d23bac525189513d60408976882b13d420a43fb8d9e1b2c1fd81888ed716e42d98544821304240b2443d887a12d2339c02f0ce51d7e07a80f7005e4dbc100474b86b625fa395c7b70d0612ba317c1b50c5d1c9624980870642063449b84ba8e3f008c0eb4231909a10bc1db83c1046209aa379d0e51eee05a484946f191b21fac6ff46e9873a241a36ad22d22a91a9617486148d371acc04583e509791a661d887630f9a37c223cc6b309a6133c3fb84788d2b1a3c2b84681925249240be43a18d1e1bac1d0467d91b235d2330c08712dd197e16f81ba8cbb06340f0858d0a91195651d80a70ca70fdc42242e587620b9219dc1f301060c340d4833b07ea33ba177c6930a8a0bbc2a446499bfe24844de44978d1e34cc24b84848c8b15ec5dc4643a5a2313223ac08b0bde11d231ccfe3002a3cb2172c5d105c918d61d280ae8c530d0c1f5833e86431784190462789a6133c0c6461586ce18544be461786ce366c30aca9d0e3d183e307801b00263d3a307cfab002e3c72306c957030907f63fa81fd0b221e1a24bc497031909be174922f252509b6136826f030917ae1f8870e8bcf0f040c245d7a30617348bd45c585ee0bfc02a87731ce9170e1fc8bd6881f10bc20745b5876e06122d6c5bb0a8916a632380f285df00e417745598a42137229cc341068615dc1c8844106b107362b681cc8a670edc04288410309037604684b280eb0024002807500de037419483e2814b0d0c65980a48a5311041dd87e30149146e00283cf10be326c2f989a3035d14662b688348a2b09d4107451393fa27d40a2450f8a8e0d048b381ae8a1b13b452c85de89fb0054278c5790aa226aa277c4e903b1138e2bc8b2e8993171c97044b7803e075a252c02f01f511ce1cd805488b30e6c0c04439810603ea217c393084f0e6419f43c78a5a047a18ec445078d075e231923c81870b9c18e40c18182030c15681d6884b13ac17592d4883b13b414c43c987920cfc1b6818488370d0c3ab834107ee0e440c244099a5e102425f441589fa0632207c287030910366ba87b111b51026269818c87d30ec450243d7873e4c9a1e3c33317510e7e1cf8cf8871300643734383a1a22c348e54369936e2f7a1b0cddf03450d1e2e78bde85f70bec0c24331883603c2197c9c70fc204da070c6bb06ba1f4451680e0808f278c4d4804714d10406197810120190cbe77282e705d645f2190c5d903190c7e01b8ef702c90bbe30a8cbd05dd0c4e87b8006833f067c19f40ed8be203b2187c39312910bd6275891482d719a40b542ef8072189a16ec3c31e210af620c82d484d3118c48b42418a520e2211fc63d1349083e01888c6841b01fc17a420b8062229a101c021231d07ee1db8d2683cb008c64441e3804224420efc3930871072630b88fa838318644e541bb8d222e620cfc029005e15146668d3e833700d41bb816282e749040b9846c830f16d40c64173a4564bd40a4804d048905c60bd8329131e0c2a0b6cef30b3104b600e8baa82571364062410f8a662572080c101204104361998184821741f4174906a82030ba480a40d58dd60632069c72b0b89034613180cf856a109205fc681017e462c2bd9190817f15f42c19186816f152c00340b58d16483204cc01d2101012e34591e08093109c20c8750800f01243b48709000e1ac434a40499c121da4358884506861da470486b10e12)))) (q (q (ReplayFast.packedGroup 6 0x19361e787bd0c9a1d623dec7c1079e22940d84735856a313a03cc2e700f1055604585f308c6146c3e083cf001e05540d840438a6e010a28ec57d22ad010e17f91510086147423182ff0e6a021c35b87f10022493485791530af6263c97392a308de137c6b187bc8fe3021c17f86b70f62138c8ab47359166450232cd2a325ce15e43f8456f8a96001c32c451d80860bfc35b8ecd22991246009847a847f0ba4484875280870bfc801823f05fe1cd48a888b32282010c8a9423f85fe1adc3da914c80870b9c276898f25ce0ae496b8ab908de11ac06c80db0ade010c28e849110d64cd411f86e30c8623024abd2d7067b20844198c4485ff0bfc3c8833c80e30444038433d85fe1d2417f8957067a2d8c8cb92d710422654131915523b126562318d151ecd255e17f874912ad25be173898f09da0ae4081495785fe0cf44ab896f003a1e4483d496f932a1e4480f91d921aa253c4b7499785d21d1a4cac791132a406423d9032932b4b5c5a48821106631148da49798dd614224b7c9211ae617b47b092d7131e3df219ec2ff0e920cf2402c01d20d513d66b984d709e91f6e35b8804867b0bfc4ab833d003a1f6c4b6d19d123b4b5c4c791e28fb7007404086b70ad71ec4271433d867a0bfc04089570d6e118c68a8af112dd0cf635b895705fe15ac19e801d0af60204402433d92ae1adc17f833d210115ae17f89570d6e0cf40408463204a436c4b687db1ed90cf604084e325a215ac19e83671fc62474835456b922e138a19ec7b115e2248481f42ff916615aa17bc979009215ac4ca801b010e26141e6930d05be0bdc17f92d71042091c1ad833d141a25da4cac56b0092255c35b808700361ec427192d7104226524b7c7b112dd265604383cd261a0b7c17b82ff048e0d6c19e8a0d12e9264e2e384df257d26261d292e08ad701242b58989130a3f024c7c83310420ba44849224931315ac4bcc04912ae2f0435b80870f62138c7e3456b809215ac4c29197056a41ec4718833252647622b5c04912ae1adc043801b0f62138c96b8833233a0ad494991e28137059c04d80fd00ed012611e80490ad525de34591da92eb1a2c8f3496f89c642023d3c4df0f4d259e34591b68ad725bc2b58bd5043d15ae2b58957125e465c2f685490ada259c508496d802e098c061894f0f6225b48de456b92ae15ac4b7c23d202a3e2c080866c8ad725bc00d8223044a3f0c2b5924f0af23eea4b7c21f12dd25c6345919a92df1ec48ce896d90d22ae44b3c4ed23310e8e1d186ae854f05c415349658d163daa4abc9570d1e4aca4b1c68b20452586345866d1f89257600d8fbc8093023435b83cd163e4c34192830b0882110c6408049067a256e3b4835892af1d548e388b3121a464a10fcb35043e030a3aac01d20ed1d1e3aa897c89831adc3a384c092ab1a2c8e44953805a12da4a7c2631312390a497c01b1f6d248601484b68fef0dbc19f474185e21812279c683253e25e222fc07f1f2505fe05791150d221a3c0bf87410fee117c88591072206445488281d9221a0f3434583132211117e88a80af0d221a3c0bf87410fee117c88e84f31241245e00e87b091df015415544f3a23e13cc88b445f8d1e23bc1e6868b122e117c189912e922f0c4c896445f879a029c1ad845f010a0c4c8958ffd063715e418d48ef879a1a2c18991268fef43c487e90f921ea43ec4778579245221a496880a706b6117c94887f68e8302bc3a0869122011e2617888dc8e8343cc48b817f015e4454490868b223e446c88e91190eee1a0c3c48ff50b420d44396833f06821c2c1b783a50eb642a43a08a4925ce23d23c4c2f10f120bd22d0c0850a6616841a049218d1e444a48bc17f21e61a2c88d8769119b0f3492580a682ff4454057817f119923be87f90fd21f243d40ec90fa919b1a443479101223a4464889910f119a447a0bfd115015e1a3c348817f21e6440488e91192226443c88b84e705d215e4914854310c6087c477417fa22a02bc0bf868f0d22440488c9113221e3fd4321891710d2171c4f4922882ff02bc3488685124234540bf90f32202447488c910f21523e9c1b387b882ff4454057868512423454347869121e61a2c88091192226443c88d8fa71022001c3dc82b50abe0d6c0bf865d067e130c24d86eb1991248605790f30d22440488c910f12423d221cec73314460e7419f47998b9a1e6244fc017129916762ce8bde8d3b15f4623440d89ce1eb20efc4eb125d02be2069115015e44740ef84f3223d085635a803105fa021434e8c3f1e1e085213bc03105f209da057d0f322261034057889f222925363cf884f0c01227e749911f129a1d7444f494da23a14dc8548e7d0afa3d2462380170b39252e508894993f61e7a4a3c4e712832414914447780fe11da44cc11d13a5103688b840d113202bc88a911308ca02a488e911f221e268485491190b06139c524843310ca0bac46b8ff51aea00c449ec35b04b5103688b911d113243cc057889f22321ed488f803905de0c5c2b6835b16c210323bcc779095524ee0c6849307bd24d600e92d692430ba433a491789d2245663384aa922327ec42c490f8b9a49f2486c7a115c648ac10f9154921716740d04909874a28f2482c9fb095524062bc86008aaf11142ab48ff8eaa366a0ecc4e703b123ee13184e705d215e42a148f984c6) (q (ReplayFast.packedGroup 6 0x330a050c4f702ae04143e0835b0092009c13080a102963f04127843682970124082802709ee09841a687c106b611ec96b87a121ae208497a857b07ce091c0a584df05250d3613087c106b6009c1a64437804e10da050c7c106b602848cb87b923b102863e0835b069a0ad41ad87b90f620dac44887c920fa435c2bd83e724fa22d467d84a301410d36861857b25ae0f9c3d0882109be4bd4123814b05270b7c0ed843884c31f04013808303e609840b08111069a2744078415780860124082829302ad10de1a6816082af1f0442f83cf004e3efc0b0868b02ae474a1a6c111003e1f0442f8391079e009c0418eb515f2127424d81f3061a10dc1a6857485271f041ad804305261ee48e8429380864652130c3cf10be020c0f98cf307ea15d2082c10515e20124082801b003a09845b184651a2a3e62082c0490fda17cc27b829300860124415810525ae2084304804b1ed22044003855f23c6098c33a894b1b360b7c26f90d7005e197408a92728527010c024882b08ca3454082c60925ae20cc8cc8fc3056a1a2c14991e1074a0412415d19508ca4b5c410882b1a2a3d94131915523a120ae96b88331f7e0ad494991d08e9f139c4c792e724ba25022f9c0490fda17ca33fc25f112d17ce13091970bb74b5c4c791d889ef20342f9421189ee1a3c1ef82110bb6187c35881438e9e050c3ab45f38092102c3f69192881711ec8e3426184c217cc20546318af219fa2f9c01d008605fc83c880d20ee17cc83e440b808605fc130840b0b9e18c448085f323c51c1e75690de8c630984406890d238d130696b898f23a1102e021840b20f21ec444891d5120214f427880b70c610bfe23d920a84c30124130801d0fda41aa130c70704c2010c0bf85cf00921fb44b58043009205fc3f682ff0066225444d42ff8b9e431475691a684c3010c02487ed04c2130402487ed00861ec417f47078092010c0bf882b12e60124021817f13321fb401788950e0d26663f6804302fe173c4b5c901233922563478cc1112a22c44b54707808601240bf87ed1616152c2a8870692e7010c024817f1056012402187ed2362098427887b1235e0bfe44882fe905720ac44dc7ed0f6221f4839823f101a41b2415d06f0fdb021450d4751802e25ca1e8c1db1d4503b61e8808908ca17c40768ac48e0f001c8d243d58d6239b472d84c30dca20aa076c3d501d901e627580788c9b1b9469d40498092010c0bf885f0f820f3c326839124960fdc1ac464d8d62108e3b48a2482af1ac444d876908461d42076c0ed02ae003a052cac50be21c1c42f87c1079e02941c8864c84c320348d0423f89ce38f210ed31702050126130821d009208fc4ca90210c13139c4a5423f808608747f3801d0c124b5c4109017047e40b2130c21d00921a5480d421d84c2087457842f780fe286a130c04905ee233410e82f70f4248ac021826104c6253c55d8609235909860218f750c1209847af46558d16436210ec21d143601fc5ea8655043a1fb446680488fdb029c1ad80431c1a47423aac58306ce1fb210ec6550092010c3aa801d20f241ac10e833d0b8e4b9c5d985488eab195402480430eaa233496b833d218e2d248d6475583060124666865500861d54466c4e912951d568e884ed142238342b6835b19a5195632a8695009119563aa82f78092182434a92d705ed18263f286b9119a1da432a406589d61822024c0650092265600e8fe28fe34c8c6cd45f389ce17cc4c7406580922d8c02480430fe2019210ec4e905ce0872484c103262e2baa435c2250446493a403c68b21c91fc600e87ab09d2173c95f9080843b02f4255821d10ea48ac55d47ab803a41e23a4c02d09321a3c44a406580ca01222f9d25d1c7901962f98065101a471a032c24d10ea48ac11180648be7010c205c80d23850126205901f0092010c20585f3239d19363b783588be71ec496b88c10be6029c1ad8e0d23b117ce19e91b919be13a419e91b505e2201c706440b8092102c02185f30b9e2404585854b0d16001c81c45f3a06215e44d5854b000e40bc2788fe68817010c205804889831a2c8d7440b88161ae41e680a706820d6c706868b0aca130442245658b9e2f62260c7692411102e96b833d0f6221f420584e91c79102e3d8889105fe46bc8d884f120dd0bfe003854b0a7a46c208ec01f080e1e5c2b28647023a141a035c461003e01aa17bc33d23250126024880d23890126021880d00910a6e34591d28093470c585854b000e2552021c0430f22010c4c280491756012414d82f71f0e401c4c788e31fbd0bde4ab829b808601243d5914082f313b4508404380864544024c2f70be62cdc64d829b0092021c021817885ef01244c282ff0086445a024c0490f22010c17f804919a2445a0bcc4c112ed010e17b8cd1008502ee42e80bb0f35010e02190f300860bdc0bc8ba11ae6264c88e41798c9a010c5b0804302f20bda130c4ed00f105e688c8ba109be1d247fa807985d22cd403c87b101861e8470682b30816230413092c91a7605e406c47498e92443a17bc2f7175621ac3f88b3709be28442bc82f722ad21ae43582f70fe22cdc27d914c90d705543f8c04305ee43ca28dc57b0fd903be2f98b37010e118c28d83cf01de0712326c0430d6e3b34889437d89da0df419e4155966e022c2f986b702aa19323dec3671c19) (ReplayFast.packedGroup 6 0x1524411854480cb084c03c8011005a2afc2308477094205fc04c88050d3205544f0836711460194590801d0762420a0aac02d0d260bbc12d858512520554016869304b60dcc2308477061206ea109c079002200b455f83c901be01e4250817f13c20124801806504261a62032c09900ca454a1e4c02d0d260bbc12d89a1269a16141b6892902aa0f240c283f70a5222640f04995a0fa00547b449839f86006483e49739f8e0064840496ba0be00647da40998132455a402c805228107fe54581ff0a9125a6899801b1f69255e7b688bd2101210e4218f4892833dbc00a908292773d0400a903e925f4c3c7ae48e59bc63d5246acaf1146d228e4ca9002912b3d540098fb4825b2e8c0968f98910723f489948739f1600647f1482b90563ca400e8f269057005c00a8fde8d7f4c4479180191e791a66857801d207d12d62e986988257006c7e3407980f204ac2308483204211ec80a4129904220cc6de40798d2a01e4095882b00820d5c01083410d7e12d409489828d7f2a041ab8341082e08f41bd842f1dce3e5435f87b4905704ac03c84a1087a20ac86d90dd21ae1d0410285d3218620f4854482b9056478c27582f108f638343e7919d06b6212488e483d8d6a11c2415c36725ae3834410833d12fa366c8cc858f85be097c240c6b5105510f62c780370a8a239c4c385b9087a1202415c2c919211f4659a88d501851ef695d9290884b13ac67240798d2a1a3c03c812b08c2408423d842480f304ac230868f0f7a02a403c916b08f6452203cd1e300f246723dec4a104961a3c23080a90fa21ef486e820521851f464ab91988f9b163c01b84b50a8a121c5ca466f8caa42ba24bc66f0cce161424b479d917a420a329c36d06e60f2432981848f3705bc07c835304d91e3e64a81fb030911f61e580890a7607ec678432d8be22b141e787c119661d6214ec2eb172d09e623e9158825704ac022832c840b0814175856d0f3a1812022c68f08c209cc14e8039008a096415e893f0d1209e43548ef906a6132a196c695065a403470791832302069c8be4229855a08a206fc461005a008406f800e8efb00e4177825b0ada0d6c6e8412b8d2a04aa332c40510790f6633283d889270e4c3e843a189260e8220dc59b08350c76193831c8e0319943804737925e4502353c6b50b4119ee3be834088131acc20443c9a69a0f22243c63f090d188635a878e8aef17bc2a44155803e1f3206ec6bb01b903be077815487b7186c61a404984320122104c20907b50c5610483148a6b197448f83878b0a0e1a241c68f015111f634591e888e32124509841f0b5d0bb645281a8825704ac176832d8d1e1194054917085c70b8c32e867a85db1284176817f065a1a3c232842581524052196c2ef0ada1a3c01c825b06b63744250824b08ca02a486142ed8d1e00e412d82ef0b16128412582ed05c61ed2176c68f0072096c1b9836d05de301c2c5829d092606342ee865d126e1c0429d827909050b8e54885070a4a1e6c39b412b884a1284125812b1ffe44fc85582e302fe0cb42a4847f0b8e0bb2196d13f1ffe15b489e913b040b13ac44a88e9140904ae250824b084a04ac0bf90b923060b8c806412b884a04ac26f82050cea1522102c425025611c423e858b0942092c3478507196a310c2938525040a119435386ab0e5a0cb414481610a6a0d0c19f83c3141914d660383ab0c410cb6222832d06f61b4c381833e840b109409584a10b16141c23e85850d1e20aa095c47f0b16161420384a104961a3c451865d031a1bac24986a714c61aac396800900060a24222832d066608142bb853502560e9426188830b8e21cc15a8fb488ff1a3c2a2854908fe16e42f285dd0cf5228e20384a1049616142c588a314c600241ec83a103190f662ee83d90a8d228e2c585850ada12841258493031a226e2ee85470a9642e47aa906520bd120e24186a30dda2392241c6d30d52282416d9236884b1284241842502fd1c0630c84d50a8d1096349803904b60dcc1b682ef0b162684250842508e2141c65a8c430a4a32dc2a3889b15121aac38087d114121b4a44dc69300720bbc2c2882a884b1a4c01c82ef0ada101c12d835b1342109486e8dd11e5e22f47f5442584b60d6c4d083b10ba6225c2128ff11fc622f479648979ed241f445e90d6912b35d461d81a68f370dcc1b6879a90570e74544481185d61812310c34122d2499404a81a889071a4c01c825b06e60db41778c070b1616144d088110906124c0c685dd0cba151c1ce8621035a0ee43e8825909961aa2408c6930072096c1b9836d05de162c2c289a1094211c428385251512288c3cdccaf0fa20d546a542798e66288c13c84568eab1a2c8bf46758b8e1e7a1ecc62107b119762ee915e85c70ec4171461d834e29c44c5420794e2081a2f9c07d0cca07442ee83d88aeb07743aa45439e7a282c7d0404f82d2013a27bcfb71a2a3d7224ec29f20f910e63478cc0886f007400b8f36820b1a2c83f4049820a1c4402443878d1e162c49d426185d2139c2a14049820a0294024421189be150a050c79b0c4225a2038c40709320842024c0a1003a006c0088049020a020c5788f99004e0444345807116bd0286050810504c20d367ae829388f63da2130c263070e1f02127c46124b5055e27382e91145052e30e856280e3001c038856303a2))) (q (ReplayFast.packedGroup 6 0x1de241bc6911341208e03e82fe807f00fc1f3481f89da0bac484403f89da0bac01f8aeb262e03623f5c4ed05d610ca150c01305411f3600c90528f3b0b7c0e3479589da0f9a3c7c5791ae9084e109834286e300c41b8837703e62c2441a47898b061a923c3c4ed05e210ca1f4c4ed07d11df627687888e77416c87f92e11f651cbe82c90fd25c23ec2392c4ed15711c762768d3a8daf0f2c36b470f8abe0d44397870c8e0324048ab46a9941a1fdc0c24695803213c233ac1c10da110d621a81508c47174448045df80222e3a1ffcb1d0ce50f6e471898e82bf1acc04384150c4e12f2072c0870d6612cc2ec8ba109ae10542c390130fe6058c0af836f01ca0b6c06583ff07b60fd41a0458ba1e642bc801896f09da0bc48a0884d01ba0e942e392ca8a73173444e453590ba42e224bc56d06b6380a23fc2eb0cd9103e2e6877708a2213c3bc4387804a217217fcc3d09d60bac75385de858f1e5c3c38406841717344a6411d8b9a1812073c083008a19cc0a280f303ee3c52061c0c3166a097c29a407180da01963cb8499080e01944bf406d808a1e5c24c84071cfa25fc13d81bb02a60474643404588fe118434780a90416011401980e70d1e247c2b6806d08c229f403886bf12d9082e073820b013225b2105c0450066039c347891f0ada01b4038d181127a082a036c04500661a3c48f83870b16125c07380df093201b4038809923020b1c31182ff23610b1e1ce82c70a72074c1e1840f0d59188e02280330d1e247c07380df01320e1c20384df0cea457a1a6cf7921ce22f484a420b92ae436a073c4610d1e02a407380df008a00cc2308a7d12a21a3c48f83870ada082c1a680830bba074c2a38c610356076c31190c308f6435a33ec6e50dbd188e06f895106ce37121a6c0450066039c105858b01be1a3c48f856d0c461a541a64623a1a63d945429078869b037c022803308c229f4347891f0ada1aa41b38951069a188c33e88970e1e36c4826467d86ce22f47b78f1d1e6a3da4471867c8d53437486190a91f4640fc2e9861787624b82105c045006611840738a7d0d1e125c06f891f0f6a15b41c3820b1eaa42e47da905f20ca22f42a5835b0a8e0d0c2e385dd074a4b84880420b927e09cc543820b057a1ccc3548301030a0d4c77c452986b61bc2241c93f06e61e3a073c4610906039a082c3670de1039e082869501ce0114019868f123e15b430b826f11aa0a4c13185290dbb243486b4617a282467c8618f5d04c6185630b8777233114a61b38d9b112e208440f87eb11ae37fc6ba9082820b04142c580e70d2a1854441804500661a3c48f83870ada45e48c1917d0a52226c8804615a2e204160738695008a00cc347891f070e19c4380856d04b60d6c1b986150dba041232ad097117a43a20e9c0830bba0ee40e981ae820b17cc44b89650e1e195437881048e1f1e7486e46dd8ac20d543874623a33e41ac8cc90c30de23d7230ac68f0066096c1b68493030a0be433545f39e9e454c8ac90af0de24142163c2c70a71125601982f9063a19aa073c0450c2a1e5c2b6807101ce4504137d15322b21a9485740e78f2e1a3c0738045080e137c038856d0932282c2c586230d1e1b7415a868b04de434c86b90dd0cde0ba424a851702fd09be347836704de1a948f0891b092a457c2f9810a84df09bc8f246dd9f463f243528fc28c471a3c8cc919f21861ddc1b386171aea097c46986ab06221b9436e4615808a282c347879701ce01c40368fb50b161a3c8b8913323060ad4345917f092a457c82f85f382fe171c317406d8932101c3cb868f008a00cc12d806584f606ec03680648b7f1c7407841998a0a233c0cc452987621ec447b85288b17011401984970d1e13ec2578a630b161c922c2ce310f5e051229ac2ad247114a63bb8b6a84fb09f491c40e7808a00cc07345078c461b3224ac045006614d2073c0e7123d0f7e359879481cf162c2c28045092a0f7a032c0e700ed011623b8065203a1fbc022424b88c202a2022c24b00ca011406f91951eca0cf44509078808b092c022806522f112d6010804088ff1a3c41b424b849611de35987b485df38c4931873a85c717bc04584b28497092c032914f05c601948ea42e385c6019423b80a5203a01948e890d322f2475c17883670eee091c30a881d0ada0c443bf847e85c711dc01c869304b60bbc2c5858500ca118414d82e30d1111de032914f02fe01948ea8065203a11dc03291d121a645e41b387ab1c1911de032901d0d260194869877d0612005c7b2827b023910f63598688884b16fc35443099f7e006c8a742f7a162012485e407986120d0a032c2f700f201941e4c0df12a10c2660381ac85ef01940968078858f084c20b837b08960f4a109c33f0c520d6422183d280cb01e403289950942004446a8041087a24ec31c821311ca0bdc4a08309058e0e84421856910923c241a7841f06f50e860ee85d317190c2603c806505ee250410984a100222354020843d127618e44978101096a210c2f983090a9215142f289870a0e11fa184c01111aa01042c2858b0742063217bc21300ca0bdc03c88e50942004446a8041087a24ec31c892f02020f24341832d06110f2623092b08613210c0ee833d0572109406b803f1ed1084e03c8065008a2352032c079002200b455f84a104261f3406f806482ab) (q (ReplayFast.packedGroup 6 0x39407688b302fe05dc30488b30fda40142ad913716920bda0bbc0b9007e03943f688b3014e0d6c1bb81770f424014705913685db1794176461f8f4a15b438b40e581ca12848ac861f107a00fa147c28f0c3f05fc2f9d27901250a3e0428465249a0f2c2b481f31a320c340d485dd22d20fd41d3869e81cb453c05c803f01ca17cc14785ef81ba171c42683a50aef455c801913311761df2147c5f301ca02e401f884d074a03742e385ef0bb205c439d40e581ca453a0b9c4430aed03962f980e4827f03742f085d902be1c3c35340e5817200fc072915701ba171c42683a5145a0a3c85b913f0b060d9c50887a109be48ac0b9897d1ea60b7c09f40e5817200fc42683a501ba171c2f7861f005e0394397461f817200fc42683a501ba171c30f828f851e100230fc03f017221341d280dd0b8e17bc01780e50e7517ce05c803f0b63119494045af889a0d622adc7ed1166156c1e6887122c61eb485842158d220852268c4d10cc105360a688d48b5337d47a8441d80fe10722ccc5e50a0105de27384a1129205da2bbc45306de177a0b8c6bb1ae60b3426b806702e2031a1dec85324510c6e2918076843b3c4c1ae40b98172454a070c36702e502e601f91510172453c18d900301c2393448d91590e2243ca070d14f043a038218dd14f0fda03862bb91588173454401f86bb1166456405c90af0636038480184ed04a217448798edd12750c6e01f86bb011a44cc8ab83670cb20bf646c878e81c31aec17e80e122ae16bc26f92eb21e502e601f88b322b202e480184ed063644cc178893a863722cc8ac86bb006a065449d801105be16bc18d40b9807e22cc0468463249a004405c831ba2b2454487985d10e0102e6231808d249a1aec1e58d2103e606a41de80b919e50876459871102fe029c1ad87ed043a156c18d819d047e44f43de90088637401489b831b22c50876459871102fe0f34438821c8533160c1b388530531162e6f6817e8aef07648ab457189ce226a220c6bb011a1104226830b187d156e27384ed200910763e68fac843b42d46d190b082ef05e450884e7200903ae321891510d2244201fd153007e4502069c76b0abe05dc2c380d2814711941be80a3043902ee2af8800807f00fc23380bb0942139c2ad81c30ae21074052817f199a1d3c2bb82eb0b1605ec07590aa8b1700fc20a841c8aef228c304441d8ab615c405d900305d6139c8579159083a455a2b8c0bb007e1d3c41b89e10c1115764fd87288ab702ec01f855b08ca345409686088ab711943a78609110600c423ac011248e183a0a1c6b10a92050c2a344358eee174c3bc441d8b0610ca20ac6910ae10fbe0ee84ed05d64c6423743db8a8e315c2a443bf8bde151c2a485b10b32191c2ae437d810e4932050c465014109be1bb87a5068615b448441438286187c3b48a78843b11942f780a18142151a0f5c6b305c507461f783d2814711942f780a30ab502ee01f914f017642bc0e8801111aa2e3c80182eb03d644cc2c5837d0bde27a20f5cb8f200613b4015843b22ae43cc10e841c83a3453c85781d1086a00ac8ab826f000a0efc0f5915884df2e3c21d9003128643ca0f5c58325ae23643a58d7483a3453c8578f4f03d6400c4c281d122b244cc3c4915683d713b466d90f30bde151c2a4854b0ada419482841d1a2b242bc01891570b06455c3d888db11a635d205dc0bb12423eac01f915703a244cc1ed905083a326841bb847506860e940e889851882400c2b6850c83a343cc1bb8629005245641e983e908323fdc3f9900300c22e3a05dc8d508f620dc89940a3817607442bb80a30b0e105201fd15322a207ac01f9141215e15ec137914f1c9a496491491590b9e2194879929f11ae0f3c3e0835b22ae1ac442a426fa15e15ec2d49133008609ba2d4c57b0056455c2d48011000a1ec44d58b2f1aae236c35b83170f5e45622d4cb8f0876400c40f90f28adf076c67f41eba2a216a4273892903de45642b781ea8b53453c8a085a9007d177e506833e80b707cc02d45a9841e44cc021894d0bbe083c21ac47b2265083e1bb897e80b700a432b8cd302ee016c2d485928337018432b403fa2a6450401f84e712522354508403f8c56066c8a79151215e43cc2bd803f2266010c4b6843522b100fe8579151007e021c2bd8a730be600443ed419b8c56453c48f9003129a010c899887112522422029c56d06ee1e940cd81f902ce014c12f8893041e0e6c3148184923f118c043802f001e004487992d7106625b448f913292db010c42b9158923f00bc1bb88ce8c57453c48f862b22a200fe7a79003215e13b401f443d88c610f2315c62b22a11ebe1ad878e8c5703bc857857b0be644cc137c26f22ad17ce8ac90af0af63d3c2338a730b2e455c3bb802520a217cc0b4835b17421ebc565862b067d247e077891f129b456480184ed05d624ea48fc0ef06e2247c3c084df1299255e01781f324aa19cc19483050786107c19d451986b614624a6d13322b20ba449d4781805e118c42e81f30116495433980ad02261e040d4493b925210cc8ab4929a2a215e48ab491f88c60e1a296c52d039219ca48dc5cf0c8904162c1810492130e94286472989ce12ac43a922b0e5223a491148d386b6233e348825a913700546f6489983b615b43d2484fa47e21dc17f41578b060d9c0ab47798762) (ReplayFast.packedGroup 6 0x384c8e84053863e05fc066823d03220abc0298f811c9a1a2c7a2875d1f05014e2e780171bda1e845d7860109ce11a43e1805321d90abe90d8f850ae242920c8c5cf0af2067442d84e711161fe491f85d50d1610941d882e50ec6068c3a181910ef60acc157861305e5109614f90a2863f00c488a843723aa188c46985791ef6425c27e86550eba483a04bc31f100a02e420e805b069a109404b919487c309dc1f04097921e025c8df4425a18e433486781d921950efe2c187ad12f637121d5c34b21dd0c7e05c831f069b00c44bb834b84ee0c5a02dc08300620dc41bb805b038a350c27f834a863f02e420e83bf0b2e00c413b83bf062e020c18f81bb04f625fc16f835b06da0eac25d812d09f219bc93e85cd0cda085c7ee431f806209dc1df831711aa0c7c337857b24fa1e8437385cd24824a7c9148cad2146154490c4317862e109427f431f8062020c46a83bf04ee1a441a682df0602434c336893d0af60f5c7df831f0bbe2a3c34586f2863f0db41d5831f03090d3634881c704b227341ad83ab06e60f84249834d100e0c7e0e781af0352171c0ed831e869b12bc1a682df08ae15ec33685031fa90d3634881c7139a0eac403857b0699140e7e98f1f0de23e6a1a6c217069913e63368fbe8977044400f8af8895f3dec874909702d215ec45a44878222007c03744578cda3e9221ec2b50c5d10e686f920123fe44942e88eac885b0ec428143178d221a2418b842586e60db41f0441d88c635e213bc69104ed0f861d585c487a3109435543bf86ee25fc1b8439f8a2a061218fc57b16f5056e782854682a30bdc05440e59c6a091a01bc0e50ab600da032c0a3077d00de8a881cd00ca056c03281cd08c210e40a88037063e05fc2c0839f07a2400c5c68a0f03ba2eac462869887a323546f684eb20050e7e8a7831f80ca1aec3da81cc806f054421c81cd006e44cc250817f200613ac447856d085a2fbc3d2851d215d01960e6880d00c9085e2be8dc507a23ab201bc151087201940e6914f006e43cc8998e7d11aa1aec04683e109be085c16f90af0f9e400a01bd133006e065404686bb0d26085c1f08377110a13e422b8061006e085c1bb888516ca0e7c18f4151887201940e68033083a05fc8a7868f19821d2446a87b0815b15f40568150887301940e682f704950ece1e58d21065f16a41c242f78d0611c2120c693113901960329150823b20a446e4065823a0194120913322b2173480184eb0e8202643cf4241a2820194899914f039a11ec096895311a9047603281cd023a09048a084a102fe00cc8ac913310ae4b6c21c4241823a01948a081cd048212bc21e85e921fa02646d84241839a12bc21e8241087a0bdc1d98d9f065d0ece2e385810d661eda17bc43d07660cbc27d82f71d610ece2e385810e5613ec0438eb10b22162425d83b3004910f624a9164865f05fc2f191628483429c71290b4823b450408e81cd006611840e2801100ca0904197843d1c52455a21ec5cd1d5a44f2197d13f132e45ba120d0af039a11840328033023a44cc25081c500220ba420881f3010600cc18681a9090e0cba08ec1cd00ca0904827914b2262450c08e90ad229213ec2be83670de23b62120c1cd00ca090421e84af0bd212548b145e98afa1a92257c495226d10f60e6843d2162125634783de887b0734032914f023b13ec08e4241806611840e2801122ca44fc27d82e9023a42dc3a3916e823b1e044ab4065839a10f40328495023a452c8009149215a13ac2be81ee823b455c24a8693023a15f48ac8e0306b609045bb411d9fda42dc175811c80cb10f40329141094216040bf81cd095e455c2ca91588b6716f474d459587623432257c4a102fe12bc85b90b50762103a257c0390d26266a032c43d039a00e43498461038a00442d98595007211840e280110d2614e401c869300ca12ba2d9c19b215d165629c916e895f15f482d8f53127a22f20cdc03908c207141b8837703e6066c22b443da29e0734349843c892b1a4c1bb87c7048339145b7416b927a35d2073c0390d263ac425784fb010e2a4412d85b306ee05642ca84950bfe18fc12084ba815b30c46ba405f8072020c23081c50d2612bc27d8a9101ce096c2d9805f06ee16542f481f702d602b40d545ef87ee256a25bc02b096d04be2e683b110ae20cc3fe92a303220d240978db08b530c942bbce450615156e022914c883b00cc35d84fb0f6e121c78943ffa54e4c7420043a18c8217d2197c61b0be90bde5d08024839b05348a6417787fe0c1a0a6c0e522a503b60b488b5039a0cba072c03f01ca03b450d807f025903b60bb84a101da039405c803f029a0bdc41e817f22b2278445183a10d310bde01f80b901ca03b40bb814d094211948ac82f702fe174c4f088a30e82026217bc011011201a446a414d89420bdc8ac814d02fe1c5c34c85830131053600884650112053217bc4a106ee45641a188491996187c0bf417781ca00fc0bb8a1b116610720bbc0e5017200fc0bb82f7229e03b405c803f0d76037442684710b8e0e942ad80b9007e21341d280dd0b8e03b42bb455ba01642dc89f90ff09da0bc496542f781ca004405c8465007e0bdc4628029032a0c2217bc03f017203948ac80ed02ee17bc2d44177802211948a7808d029b112446a40ed81ca00fc05c846500220532072c0b9007e))))) (q (q (q (ReplayFast.packedGroup 6 0x183c7e3827500ea02e2218c43723a20c2401584ed125a058219bc13b066e246c40f919486f301b420e81c7079a1c44438817f0c620bfe1bc87aa838f01b420e8431086a10e417f81c723a213bc8f241c786ee00d4276872510c61d740e3831105be237413c443980be437221ac57b081d10c621881a7081d10c61e688710c62103e66f817923a10c5e7b487eb1edd0bfe3ae897483bf1ec435984e2834f15e4318919d02a6478a0b5c4e90f59054e17584ed10e20e9421888990a1901c617588b901b2036c37187a90c7a104c53381ec80db01c400e907700e22bc40a9806c80e301c480d8071101a409c812901f12c61d7423b8ff108ba4072038c2ff02d610740ef807123f647dc8f691a3062e0bac28b817f23f218740d382b5117e23042078fca80e305ac17f81df083a01c4345843523fe47bc8fe85cd0eba1c1a21acdd9238501c621a875d00e1077e0b591c5083a05ac17f81c3238e473421c868708e2470c0de848f03bd10e614586911bb2393c3444435a35248048fa90e305d61ec43d08d1725ae19b443e92c9225220cc4118fd082d711dc17f843902d6477c8ec91cf23ba465c30e8811034e0ad47fd88bf11823f04207c2b924ba4b6c411416b85fe11dc21c80390d2610d40b5840f087e173422890d70eba012a228c8110c0a430c16f87c6887f09e43ae90dc881f434c3ae829a82d715f43d08ead0f620dac4688ffb112205ac62391e5233e103c23f807d1f9105ae8e8816b23ad10e6349824a886b478c8ea8dd923d50bfe6b8880d2386471c8e284eb1bda10d43d092d70f6205fc8c992c9106621f417582ff0cda01f47de4435a3861c442c5442583b24092207c65b109d0f8635d808d1d3d0f5e5d089931ae50f5627487dc875725e436743a1811a1aec2b5437989d2223a19bd1d123b2246c86b41b389d2292a06bc5d3254d02763d8886910b205e490540018b8e000493f87a1259203fc15080d70946076c04e81b3035902d672780b482a701143cb827b12fe126473e815300ee32bc490833683cf1ac427582eb07aa0ab44c581e7105a130c45b864d1c7d0d3621b8752863f03fc150829101ae0ac421f4037806e415a18bccd5205102a623280a885e7174c21e42e587621b02157c01b1f9102b68df91c120ea02b48674241808a464a107c4e71405082e27388dc83a307cc0d4419b8b8e3722073c6b3016b1194731405380a61ac405a40c1803a005c79c40b989e6096205ac0310d2209dc329825a815b139c00e87ac812f00dc8a940718d16481202fd0d321ae076486d405b96060e82029c2150062014c349805f00b616140389055213e41c484c909d211e025c0bf81bd0159025e018868b0696426a038c05300621a4c2c2805b00be025c8a291bb236a46e48d58777069a05fc0de85d3016a01c48648f6107ae05a456740b58d261f1c1bb837905f2177c4b3409780be4764029805b00be00dc1a6817f037a00c43498585012e477c8ee80ad8ba60ec43bb84351c3a137c36c82df152234b4351866a812f016c8e7405f80a6017c02d809702fe02b483580310d2602d42e7908307620d8466082b50ffe4b6c0c9876303b60b7c3e380b9081e411c7cf857d00f62ec444740b9913e150a05ad0952122425c3bb85d10b96165416f87c7208502b6029805b012e05fc018869300be02d405680310b9e007412040ada35a46c48d9825b06b60ddc05690c6816b00740bf80310d2638e400e91d70ba202d48698ead23a902d61d885d10d261f1c1bb837905be0be42ef876310621a2c479920d0802482204bc053016a00c423081c500b61a4c83c8097210502d6029805f016a00c423081c50022082c02d80b90d2603040388f6e818300c48f58b0d06b61d3413c40b9833600c434583aa816b016c038805b017200c48eb8f65016a03048e840b58062016c13b831701690306349857d0de20d6c3a6829a8173066c01886930d16439412d836d06e60f8204bc5cd0b79017e0298693006200dc8a3916d20ae016c8b085cd00be05fc1d88cc10ffe4a9c2d98fae80bf45ac230803103360714859801108b9016e02f80e680a7014c8e2805b00a6464a02dc41d00a60734018809700b605fc24783b10172421c84585951c3a410416f8377038d02e600e80b906ee10e48e5859521a102e61d891cb238e00c43ce8e1c80b7025c20e8053039a016c05c908721164214820857d0b9a380c47484508173007405c868b01821174018834b24050306018834b1cbd02e6018868b069647c204bc41d00a607348469207003a025c247868b240a3ab43ae90e2812f00c4345834b2409014e20e8053012e45148d591b90f2646d427387ad0d1643243ae91b6812f107404b805302fe06f405c91cf055e083c1d885d3018207440c8909d087a3f620e8d099087a3f5a060cd1500f6044400f892b0182269c0e8420f855e485490b909f09ce00743d6820f21d50abe8ef85d3055e484c7bf84e7002e1e7a157d1d90323139c21a4053812e107402980b902fe46548ce85cf0af20674273829f20e5014e20e80970172014c0c8817f0b9e00c415791eb05ca428400e843d175e3f6c8768d1506ee1a1412d42e589ce197c28b42af8af2067442d84e7111648fc8f2865f0ec5064688a8191242242542e8801d087a1a2c93e8fd5241a439c68a837709fd06468eb85d10762) (ReplayFast.packedGroup 6 0x13c7b1441387b601142fd815487eb008c020807b08ca49341ed85c707860d0c0b7835b04be091441083e521a60fbe8ea91d10f12475a1f2c729132a4b5a1edc547131a04ea1dac04524ad0de60228abf07860de401d437da6de0f0c2f2872686f30dd41a1433780f64932191c3c306850c5e7e2801920fd0bfe7de801920ed0bd683d80191f810bb65cf8fb6856f4a9c6ee845a8567009c04180f103e62be20ffd0db03fe4752158c01500263e72157c7570eda29e2153c5cd17bd0a964e481a121b90a8e8f2853923a10a763ac84290359047617484e706ca209c08e857f0ae6131426388aa84eb206c13a4267a5ae20cc41082e9252645543a982b705621a3413383af0a0909d63d8889103421f742a6854f09ca138440c42658f1a023a0a5c9030295066696b88bf10662084174915525261ddc3a988dd04ca099c15b86df075e06620fec68f105e1a6c1f284d303f909be1e085b484830afc11b8327054507a63f8869c81c707a438f8ba101c617f2113c4f72029089609492e724ba251a106d19509ce46620ffc029087507b64108a1e83d32e842fe8ca71ae507760f9802f02b9071e17484e7017906c63188540835f4b4496d8dbc83530b5430641a7848a090c1ad82df0855060e0a992bb22a905ae19f92270681059e094925d02a71734910413d8cee14b209dc04507b5040e03d8c7681d70abc8ac404f802a013a06dc04524bd02e60138486816f118c1be40178432005a029c05300d902d603f82a6815b22c44488bde814b01140e6409d89d203aa036c097002f005c03689630eba3fc2036c06d002e1074022901b203a409481084e711461eb2038cff90a91005e41b809d00da029400b80b5030607ac86b84ed05d601c42b685490b8e434c2558b9705ea21d431b841303da4b2445b880f01b22f8438e407189da4a0c431865b062201c2052c09d00da005c05a8415014a20dc86b40a5999a09bc85490dd07d2436a04ec017013a20dc861409d8b6201b200bc0ad013a02d403680170ada160c2a485c723c6160c27682eb23aa02f41128d22802f0274056806d016e02940c180b50172478c207801b002e3f0c3c58316817313b4175928311721434431865b247e0c4406d80d913161b8c0f482b301720ed43f5873d24b2475205cc51f064635f442540b7815a027405a806d02fe02e42b685830a92171c081920b016e2f62081c1dd053a475205cc0b5015a05fc04e83ef02a647448f285d3177102de00e90a0815b01b40f5809d016a01b40568583223a478c2c18099128502b620a80ad223247941d886c11f8612dc7b4801713662e82056c4ed05d64a0c431865b020644743f5911e813b02d403680ad027a02748ce813b079621242b480891a320dcc1ec80b70ada15242f288a502d606a205bc0b723a902760368045027a070c05680b5199a05fc8ce81dd08ca02e4177809d0ada15142a485c7034e006c00e8017214a059c2749301179e0e9439c83410fae2f320d3c2ef03ba1ec4619887d074a0d043eb81a70366482c2768bcf0e722f320d3d2111a46486a04ec1dd02760114232809d0036007400b90a502ce13a42e98bc50bf62f1a0b3cf7908be3f5209ec06d03d602b48ce806d01ba21342e383a5223a026461940ad816a01b4022858302ce128427488590386219497881af05de06c405b80450276160c5dc85c707b60fe42a382ef015a233400e822720e613a42c1813b0eee0ef40d38c93027a2a7c56040b7909202dc5dc41b18b0604ec0228ccd02fe077459e8bcf178a0d6c38a85fb067e2f2c2a387050dd106be02281c30b0604ec23280a5269a07fc0bf87e303ba2cf45e78bc506b61c5419f834317961ba438286910d7a151a0b3c06d02ce16c48ca41a789da1ddc5e7416781ce01b20a4c07d142a352a05bc5c70a92301c29d40b5829201b405b813b02a602d4036804502ce069c8e38045232608148e641a781120f2c424856907b234641b9816b05da06ba0b5c3f5030a08348b4416780da054c1778045016a12840e18ccd02fe16c40b381dd008a13ac5e787772352345c00e908c82cf01148e34153882a01b205ac0b5029301b4022883721a102d605a806d016f01148e540b580da052402291c303d6054c1778045199a02d400d8017016e077412081670762471c1758777173a2ed4258915a82cf01148e640b5808a02d4889804525ae20cc0b382b5189e068c9004167808a471c96b883319b62edc26f8ba11fa102d602280b482a7011423280dd109a023435d84710b8e0e940a98c330022005c2248f6282a701148894149808a02e48e180450f223ef44ae91c70e6a464a05cc0a71d720f3435c865304a60b0c15240b79e9612dc7d440758d7611c2036c06d00ea407c20e91cf23b2477405b91df017243542c1840d077a1d2c06040b98eba25da05bd1dd16c6476405b90d506ee054c0539196816f05ac8e74075883a01b403a9025203a408427381d9033a409c7fa886f1fe22b6405b896280eb01b420e81c700ea1eac05c809909de10fa05cc4e9003a15ec0f7908280eb071c20e806d06f2069c03a80b910de0bfc0bf40b9a1ae434c86181e70cdd01d60368379034e119c20e81c3038e006c09d8597066e05fc3e083cf10be4d341ad836d086213a432288590a36171c43281db035a4bc40d883f50292002403e818502ce)) (q (ReplayFast.packedGroup 6 0x32c0d483c306860dd4932804f26de1eec37783db0bca0ed43b58083088a19dc09080950b8e0d6c11e8101048e20841f283f481970d4c6a5407186ea0592026c071008a013488940a7857e09fc7ca407180e2029c026911f00e24464065911b06ae063c1a08821103a0e94973925d0baa251c88a80dd0b8e100488e40cba23e446437780cb222a213406e82310d7607ec1d285c70312052488e40cb8dde4464250851302aa261c4c68a7905921ad426a89370da1013603880a700e2032c02680d700e105e62a58d1e81af05e402780451f7a41dc8e491cd06ae0e241a087fb074a4a9c06b85c701ba470a0dfc32b0ee505e6027804505fe3ef47b19077239a471c458838911b61f8409c91cb0ada1ddc38d86f70df24a32026c071014e01c402680cb896a05e2026c071009a032c027907f1e6a3e643d9818e819701340658070831f2a041ad82450b1e091a065c04f01962134118818f03f60f047e38fc51e3a3f247e181051f2a3e8c15f86a88197013c4a887b10dce21a443e88db0fc2032c8e991d71f7e4744540813906b615b46ba91d481971b9c3f0836b0ff2032c09c856d24522b4c8f283a501ad013603886ef009a05e60228e79014e080c1a9834f030a0f041a1884d06ea05542fd83da809b01c4053804f12a201340bc40a794360f3405383bb000a181c0df8c8a82f31bbc0bc907920fa420c42680dd04621aec0fd83a50b8e06240a4908082f3013c0bc83890fc204e42b6818f081e40740d3c6a7059210bc1a78234831f213406e83a5099105e63778fbf109a037411886bb0bda0e940e085c71f863f247e381498eee100447682c9090222dc36682df0cf90136027895100e20134304907c809b05e40278951036a05241c488e30f621f843fd882110d204e42b68cdf2452069c8f280d7074a063c1a1835b048a01347b441a78fda40820bcc04f12a202ca065cfc901263f0a059c6091f8501c6038910f00e201148c9804f00e20bb40598fb7019641aa038c071209a013c7d38019034d01c60388133808a013c17f840a819739e41428319068a04ca038c0b3019605e4038409b830a0b5413e40718042013c73c828506320d1415681e5013601c20f2ccb11f8505e6010804f03ca006483e898f044a4b9c0bc907883cb013c7e1898f044a4b9c7df8179930a3104439856d2505032e06580b282670ab404d40cb8196013c73c828506320d14156817901362604841409b836a0e240a4836b0fc212243e4809b026505e64c08fc88197013c5b98021009e0c6415681a3105a20cc45b925d02f2006483e8093019641e20bccfc301263efc065cb8f10e61df44b940b38166443c05980450196464a0a4c38905c21f842b68138819702cc065804f12a23edc835919907121f843048139232a15b44c28179202902ce0a480b282b709fc1688f9482930794027895100e2032c0a4804f12a2056a09cc1b50a8a15242a585c702721b2c970418f826a1bfc099415b86d61fe43d092f50f6221f443492d708f6013c7658fc3036a478c0a187230b8e17b4970818f23a20eb419e894b0952131c272815b08da13842b9831482b7123424582088293013c4a88292819705248878149008a464c0a4804f1f6e41ac06588e3068a20840ad4149829207960278951008a102a0f0c2e915020d5c1ad834124460e949224149829202ce02780b2834f11ec88c41498292013c4a8847b23c24b5c4108a8106ae0d6c1a08245074a097c56a82ad04690526027814912a201c20a4c04f12a24b5c4108149068a056e1a0833f06b6105c12283d304be0fb411a414988f63da437387e1175a0dac3fc87b111b611ec7e181b5251a152c2a985550dee151c2a285c70ada4b840c782e114220ec431d848b10ce47aa065c9511f6e41ac7ae838911c606d43f08821026604e42a585470a8a171c2b692e105c230040268a9481673e9c7a48491223101c623d907c809f01c4027807d00460f2c0fd8c5910924874120841f0309013e011804100e2032c232804f0c220f6c2f280b281970f3c5a585f1158a1ac4157404f804601c4232823d009e21740a483790851013e011804100e208f455f804500760f6c2f283b50cee0df407c835302de10bc12f80e303520bbc280936f07860d0c0d3841f104203dc3e280fd009d01c61678e49019607940658aa500460104232816f05b210bc0ad8337021a33340c2833506664d1c54d84db09b2002403881e10b0e041a0adc16f085e097c06586b105b20df44978aa5004601041ed87a1245609141ad8343078a07040c283350d99013e8358f5d009e430a086c375078a0d0a065c02300820554209858d0b0e05bc07c82d9089e10bc1a9818102b607c406587f302190df61be82cf808a038a059c3b50ed6404c03e8e79050a0c641a78077059e02cc16e437d9c920df455283fd085110ae7b2809d1e5910a6011837f069e25621fec37d08ca008c02083c506860d6c1ba83db0b8e05bc16c92b104be1a5c12293471042130c92e84a907eb41e44508f6486fb008c1bf8353069e0df44ac415b9ab6056a1bed36f088a008c1bf834f008208f41be837902aa104c1ba858d0b0e06040ae800900460b6422788ad07fa16aa1bed36f00461194022804100f6493420983c306fa0fd41a183b506b6107c33b816f04be140412280f7104203f43e2907721a2) (q (ReplayFast.packedGroup 6 0x3f1c174857901c9030e07080df01c201e400080c301e6008483e812925ce04ba061c0e10042030c5b981368187038403c800101e6008406182ff0fa2406a061c02102120c6415680210942030c4708317003220b441985511f864904951834913221c940ff8fa6821321cc96b8129206e13c481a40f380422e3a070c079000203840799083092a41f417489510f624b5c1b5875311822084419865b1d560ebc1d483b122aa091c1c082e91bd23e6479a8fe3210217a418f40f381e604740a240f381e6000c4a880470ace01e400080e10f624b5c44888c1104220cc24a86b302120ba48aa92930ea6097c1568235156a1b9436f87770e7a2f7c8f341098d1e161411e817b1ed247848108101015a1544972873d18e503ce4a8800101c24b5c09487d10d663b3481040e1827a420c09e8109000600140088079000241dc070823d2102042c83e8e230af241343f580e508663f8c1ad84df03e60cec92a80f302ee0f0c08c830481c3420479a903f0c6203843d0414588f6479209ec0790212004423d809c82672f7c0d891c8823b006400a8f2482132544084811c825f41dc84087251fc50476658907c821301e44a88cb10139035e78e8fc71f4604147de409d9ed247848e384fd23c501e603c810900f2038c0004079800201e40108b8f008e0bd4061901e80f3011c83d804723be011c03c8f671d823b1408e8fc080f30ac400c8f20800300048cf8079232a0d5c02391970b9a41ac020834100420e947ae88b1112223dc04e81a080f3465402391970b9a466c03c906b008e465c0b78285015a3d7203cd06b232a466c153889105da1ec2000c00100f2035c70c8fbe81af01040108f650922474203cc00100f2420c023907b01ae010204acad524560ab494b8f9480f3000404a8e1906ae01040088341074a035c03c8fc881af17341ab8341074a00441b5890b0baa02762a58d6d0e8502560008e19008e00041ab82f51f820d041d2807980f208a456a4001812a04f400040958002035c04e809521061734011907d035e21f461e8e9b1fc502560118095025e4b5c09491e0825f025400a80df1ed502560978095004604da097c12f01be2502097c01500460a9c951812901be3da2000c0d701be000483c8fbf00323afc8eb8ebb1eca47540cc91d08003035c04e800121060f242e692d70d1e16f4094907c800300048f4831708c204cc01087d12046022488d812f23c104ce8f48fc51d9e3b4418b82191ed6099c8f040018792011c04a8fc90002037c7b740018aa202b48ae92d71ff648ac41989ab0d1e04cc0009026826715b440588c10066051415184df05d21b8c123871923d5035e04e80d7026604f683c8e491eca00540b7825f118e4742099c13320ee420c011816720f904ce048813323923b4476791e9027a153c2a681490fba1ec427284e110fa198c266808e829300547248f6a827b27140d0890b09be13a44458015204648fc43b8f6b24ea023c16f84c315bd04ce09991cd0b9a02b47248f62826715440118133121604de96b812923c904ce00a81331c922502099c551138a139c7248f6881af027406b91c31f7e41e48e9869523a9035e06b907721061734099907721061e6483e413392a20c6415681c720f9035e10c80d723920c5c7688ecf04ea47a206bc0d7002204ca06bc0470aa204dc73c8319068a04f43e8890b239a3f2481387b1119226ac448911f0af6035c152413d855a0bfc5b980190b9a071c7e1413792a204ce04a91cd1f921a548f5409d813a04cc084c023008e037c0844133808e027406f91df1ece3b147608fc105ea04768ec819923b9027608e809c82430d3c140411d9c92008c0238109928a32c48ec409d808e473c02391df008e41ec04e80d9808e0bd418c82ad15c6476204ec0471ece47147e0809d21aa036408e810881b3011c7e0823d203e1f9c4ee80ff01b20ae419e411da38a47748ec82e909ce230c28c84328213445c7fd861681af035c0658cf3078606a206bc34f050608e204ecaa323b9000617388eb000102562a8890a811300cc0e24079a2ba48ac6e08244809f154409b8912809b17340564047809e01340658079008e0f2c2b4808908fa0bdc4248d1906ae4dbc0c282bf04823c2411783a70656301c473876b0d5501e61e78b4b0be22b142878c6100f1011e02380450266464a03cc08300f1011e02681eb008e013402780952336142c54084b506ae0d6c1a082ed233a46641069195233e144c1de87ad0abe15b48618549034a042204ac04d012a0d5c1a083c3096a032c0f091e31ed241f455190d702e6056c0c24095808e013c10c8ed11d9e47a47e291d323ce47843bb811c808f01340f586ef009a032c0278045047a0bbc04a800500060084023919d233208348ca906b233e3d7408285130eee430c4c3898d0a0205dc0bd810118d5011e17786ef008a08f404e82e9008e475c8ea83ef0eee434c06b817b038640742768c6a81af028467985c70c69011e1748045047a144c394898718c2171c2a483db035615b42c380a1029e098424f817b023e011c215409da0fa47447b491e3013a408455190d719e607cc0508107038217942ee8587073a06343758531027a29ba04ac04d0dde032c027837f069e06a49b783c306861eec1ba808307b6171c04a919d233246548cf8741202902561bf834f009a) (ReplayFast.packedGroup 6 0x2074188877f17410196050812300ca02f2069c08702be176420440a188ca00040508d1511aa102c00084650142345446a807b02460124087817f01a6035c08e81170981047600088d50289045e00088d503223da483e88b125ae0dac43e88330ff2174c1d88a4b0ec6064c26f82df03b61292087c46501423454091804901a6035c32e84651a2a01ec0b9802f03e6041c2b6858d0b0e06040c686fb022a0d6c33981d50805035e097813d05d21e243bb90d30aba0d92069cf6d23aa478c131810e81430004096840b000204b40918049014205fc09980d308f647448f282f320f9034e7df8fc903223f0a05ec001025a012408e40a182460004096804908ca020c32e80d7004e05040948135014207cc06985c70bca063409b8117056a19cc20184df05be0a4405e882d23ae3c6c8e84135809204d415a90d721a64374174820f25250506000812d1239035e000812d0092009442e891d025e035c0a0813d827a41f20a0c0cf0f12098c7a0413d9ed22a8c86b40d79f32035c7e141379f7e1ca47e14135800204b40948fa2826747ac8ea8fc705e64202097d0831ede2a8c86e412986ce4b5c0f683be8213119409481230212345402582e912c10426091800100860424025868b04f2479c3598d7305c6171c2f1911a82130424091412988ca048c0948d150096012400082e90d1609e414d895523ce3f14103820a8253048c4aa804b00920ba44b2868b04c6474c8f491e7114e4552084c04b021203444b2412380020a2c085411d88f604668f29119085a3f0a087c72913f60982085c03f229904260008fc50d163eaa070c8c124a101ae27382e900d620b443a829119ba129a06cc4e910d221f44828858815b4ab43ef928c80d748ac920846b0cfe090a023c07b1661000611e804700021ac403c806b079a0b24310860706860e3c20f809d864e0c2a03cc35700f23754002804080f30d5c3b4870b000e38644308313078a052c736872d05a901ae0358079013709a40704079800201ac077804701360084079809d00f2192c17690c32336443c8358fb723320e240da87e1253e04d44de8b8f0282383480a4079800203cc01080ad130606bc406807905fd02b623d91e120fa435c3d88551112245cc8f1409d8002026c079802100d603bc02382f5013a192c7dc911120e2432446483450472097c47f91b8813b011c17a810e81372544000806b01de1ac4023809b013a192c7ae919b221e41ac7db80ad0faa06d446485c70fc204d41a281692186166c19f810906b60b5476a8362813b00044a8809b101a027204dc047021e465a03cc89101e6048435881b10b8e166c04d406b800201ac06c8047047a203403c8095a32e465404a919281e70484086809b954a026a06cc23d000201ac142816f00f22034090831905aa04341e282d11cf21ac4023841b0686171c422876d0d8a17dc333839d0d5e122406c80f30c0211ec31891c681e70bfc3f48b8281b301ac142816f01b101e6090831905aa0434168828502de39e401086b10f82038c03c884500121b1457c8ce307c60e8a035c0010d62011c08c802301f205bc1a9834f04be0474035864b125e203413f81a9078a03cc3e0841b06b6171c12293230a7d01ae08e811900460004091880d013a01ac0854123823a04640b7825f01f20d3c1a9802300021ac43e083cf06b6203413f81a9083604342e3824510424a8c099907d20f241dc8408157207d047608e8047232d04760238945021d0466000804712a2203408c864b232e0474079c0f31616443a08ec1190002011c8cb864b12a21ac43e0885f079e211445488cb05390466000880d12a2046404ec47b013a41f208cc951021f011c2ed410b9cae3d92084c34f0fed03ce8378f5f235e468427e91b081c70f3c5528cf3010601e2061c10d0351029e64086f4812b4674887820d033901e655287c110be0f3c3dd834f08420dea035c99500f22544421889110fa093411f863900f6093c035801520ed000604a83570002029c1648f951a8e0d0414185e6812b000416486b5012a3e5c1c681fb018608d4141826a81870d3c0df8ab4812b0004646804700020b2435a8095045a038c07981091ff62544373929f0186042c1a3907d1a463f8a085d0231a464782084c0e301e6000416486b5012a011c7fd8f49209a02b488d40f3808e000416486b5012a08b47fd8951203e473c69191d881c7069c00040c39eca41e405691d2812b0f2c63d406b812a3cd2000c06b00021acc06187b52325030e03580470002030c8cb919f06ae03e417686b32332038c8ce80870cb223646e0878e81c7466480a8a3f1c19030e00080c304d2030c00080e180460382061c06b20d6000403580470186159c32580e301e6037c8c940f3818601ac07940e385da41ac07186b3047a3edc8cd91931eba3b340bd9015020203fc15080ad135e137c2e383c70971038e8cd84f12339038607185fd02de0b643598e9b01c103ce8cd8fb70d2a4672061c04700d6465a03cc1af132901ae00080c300f2008c74d808100d617f40b782d90d6603860878122818700040718078812b3dac7b18d651ed901e6000847700f2030c1ab8a8106820d6c1d2923320f901e6061807906ae0d041d28a8106b62dcc04a8fc880f3030c03c804100220d5c1a083a515020d6c0708095812a4572070cfbd1f86)))) (q (q (ReplayFast.packedGroup 6 0x217c1e78d190d0e106c69585ae80e71a1c238802d00ba40543438471005a118c8ca813d005a1a1c238846508c2464c8cb919f09de467202ec07308a60174088801f050e0aca039c00b00ba003408880f103ea007c03983411a3206140e783f3008d01ce005805d001a044407892750c9e1184231801f032e040c290850080bb1a1c238846501a2055c02e8453060901760ab868708e21194068801f00ba0c0c0c283b9039e1efc023405d8d0e11c423280d10016003400f832702360c940378073018a4d0455085c10c4a01740bd415b88c2464a02ec4c309120b7c343847108ca0344231867309be06e40e48835061a0d6c1d2815b22e201748bc415b88c22024016919282af107c19140d18d0a03420a7c93f06e645d40c24145927e0ddc4498839068502a68139021084a4072032c1570152408c0a280652019043e23286b30d12213406e810f03821bac267923a81af061477385de8153035c0a781570d6a02a442682310882016c087849b0dd6133c35786cf0e5a0a5c09740a981ae02a417b8157096a228c0bf8141008a408480d815f204d055e0a0804502ae403400080970d16408c06b80a905ee409441590212036409c7fa815b02bf17cc80e415b81ae02a417b8ff50282409c810884d01ba016c1d285c71f160ffc7f14157808a01b449f814f0d2209cc1e8815516a21dac297849e82ab241c2d68732829f01b406b84831501035e06b814b857a01b206bd00d005a405202cc37f127e035c02c82711e16168c33d41498a4a01c206bc93f04e200ac06b8058828b10140364141882a403409ec0010092025a09ac93f026a32541374137847208ec16b826c826b325430382c505f5027620c809c8263152c0038f18825f02341c288410bcd03fe80680ff1f69048e2dc8562823b0dc40364119888600a41b7817502c631540ae410f811a01de2598131064208c43b5901300ed03f607e853305960e9c1c240fd9f2e0aec1c640f5842a01b2021c001008503962b385971e3202fc49840d795f2338c0be87d881a3078c02940cf927e0b5402c40c7810603d2060c0492281027e0009140811300048a68049239901c625f8ca30979017e52984be80b7019c64b84d71ae62e8430c80c702e2044443d402d80d6017c02d806b013e0224038802d08c20584067868f07be0302067c049000200745b0908320fa215c11186d480e3033c578821f00e1033e34783df0d1e2bc401980c1809224341514089813e01ac02d8089019e030400d84070f2e15b402480d1043e409a068c47709be087c0f7901c81833e2c43580c0819f016c035809f01120124068801b028a016c035809f01121e5c2b6840709f6137c06b805b00d6027c044804901a2101c26f84990d1e0ad41749293105a22dc37086e50d56097c06740d783de4742068cfc9080e1e5c23b84df0ada07bc7df40898002183c04480c101a2098c3c180cf2041034610f8f2c8183087c7c540898002183c02484610182098c06882b5019e47944c0808922310346000860f121a3f0a060c033009211840008f6f1e3a0ad434783df1eca0d847a48089804a022204fc06b0092016c0228461013e0304016816123be476488b82e9080e137c23b8517239d030602d806b008a476406088f91ecd027e024804501a2027c15a91df23b20ba49498407105a137c45b88dd23b9034602291d91ece03447e0409f808a3f02035c001012d016e02d8001012e017e02f806b00e311ec810406b8002228a032c0010d16025a02fc86b043d016e03281230092017c8e691c500b6118c8e591c705d217a471190d1222602dc00886b300d63ef468a8ba11ec6137c13180d680d70ba404382b5252620b441988b70f96237426f8673097a03f4261809e80b7017c8e28049239a0a2c11e91c30b9a472c03590d1005e471c17485e31c3a444c1d2808303e60c340e8805b0c3619cc18385f5065218fc0388304817b00bc314834302ca20d40fc83d280d717340f482231d59017e000805f08c601ac05e8d1501ca00bc23a890d07ae478a072c0490c6203941748119021e3d042f48f6e82333db4087cba104c60842072d1e321ae3da41b38ba104c61e9a05ec087017a02dc008890d010e02f405b801103be478a05ec049017a006c36e8049017a006c360890d074a478c08c8367042d02f67e38fc91f8617a47d1406b810e118c02491df23ba4764174806b1f8234547b38263017a090a035c2e9056a1ee4949835b105a1acc45b834311ba0e9426f8d631c39017e024828b047a043c03591d723aa15e408e91d107de017c17480e5005e388c219835b222a137c37d88350ce60c1c2db81130b260c1431f83c3061904760358001061224348e8406b821e0124097811d00d6478c8f285790b9a127208ec049023a47ac8f28fc90af20ad49498a57245104762e6811d1f8e478c15a81c6826700040bf412f821e012409791eb23ca23ec7b7412f8b9a04bc131818323c615e424e412f9eda07647b4411d8af217340ec849c822f15ec1f3856f1b89043e02491df239e47748ec82e902ae139c0c888c321aa10cc28c911682131fcc37d83d281af20ec8aa40a187321aba032c10908ca000409180a100ca345446a81eb123a035c00088d5009204741d887b115aa23dc1568d73033608aa06bc4651a2a012488f8f492232098c1749155017b) (q (ReplayFast.packedGroup 6 0x55e006823d08821aec02182970616055c195850682eb1aec006804306de04bc0c284cb064a05d20bbc00d047a016c04686bb0086000411880dd004a06540ad83210ed6161c2a2819f0b760dbc35784cb025d05d6283815682e30b0c006823d0aed05be006823d076505a639886ae82cf404c1b78587104904e600680430a12087201bc169006e003409c823d00b6059c00686bb00024204096862308e241320b4c0370d76118c2d39076806f00dc83c4165801a08f4197838c8273040c83d4037820641ec0068001006e1a2c83e81392102076471485cd0e821fbc7f29089208201fe35a807e827305940064103a10204e4081800d008a059c83e907720fe41e42738299207e05cc35a86a708e23f8c82685d30e81059e0068001006e059602490828273023435d8103008a00340008037009241dc83e908320fe12cc42685c721020e9420088ed116e1df409f8fe2826b011483b4103801a0004345803681eb15142fd854680eb19a433b83b4801b003409a80f500190066441805d12d100360068019027201d48bc816502060d5c3f291830f3245f2081c83d001a0a2c08141658032004402089e080330064006c00d22f500668bf8019220201d48bc85cf027201d48bc917d09ce0da482f4019a0be01d40b2917f001a006402385d70b3905967da8755045a44ca0b1c6b50b42110c229844b1a320d442ef80d7074a0e5c3ad870d0a9623c209cc28b027100360068161808a45da03fc1730b41003641e800d22fe01fc8be807522f21824008804080ff45f403a817f22f201fc8c1809310fa27843d8407f80ea45e4273807522f2286c03f8162801b01140b0800c82c725a44a54161a2fa3234116807522f2139c08dc895129503167da92e120bd01d603a80c522f6031402d86bb011a12cc2e381eb22023ed408d905e82bf1aec1fd838a82b7133c37583fb1a5d055e1c5808d0d7619d415440c5826a03d203ac0750a6e04d40294075818a0a2c03a81038206001c88040c5811a0a2c0819177107e00440624139820645da08dc989109901660108058822f006409c411180020c22076c2330169005600a80ec8107020c12741038d1e092c8b840e581a24402071c047220103460239182815b0d9c2c18d7480d3174404c927d239501461f585ea80532034003d17701a2001c4f08d730b8e24048c040079f6a44cc0149171000e460c2e8843d20bd001e4b48fb522fa00a48b8913300a242e40348537021a030c04386b322660ad40038dd520be04c44098345141a02b409184c30dda3322028c6b30f2a1ec4806808700a100a64b4802907c242e2034d00d00d213b48be4029a266031400888fd12d200a40eb406988c644cc07280e3002201a447e40e5810225a4071c7b110d22ae48c040d1a2f245dc8be84e7033a4602062c3a12301030e345917f005a25c205fc7d70312151a05cc69520bd02d6018806c815f3d8c83b83832389025601881c480ab1b44366852b186d011e3e086b110be0e4402385ef1089011e02386b111be218400086b1065a03bc04a917922fe038c2e3900d22f602bc255880d00a902be43c929f17be417a023caa510be1f041c88023018605bc358832d10c2159c55280010e220f3c3e0830f269a055c098804725621a3c16c8001017e165c6368ccf18720a348b840958d62217c3e08391079e34ac3ac87570b361db43b78359012a1d9401181a8812b0f3c0d686510f0901ce89986c11f690036345800c80df17940fb87268017002c462405d9a2a002e724800a80ab01548c284eb2311015627684e92319011e232846101c900360a6913480171194068805d00aa0254037800b001a0444039837a801b00b4230800d0d0e011c1bd8417083e0aac8c94047827a118c34280af08ca011c86a8ff121ba434c34c83d4808f11942318047203e473c274857523b9011e232813d08c63fec0de84610af6165c499400b80de025402a802d08c61a1402e80af06860e9405a80c5001604f4232919f202a465c44490c280170d0c314833f00160034023831d088a02e44ed8473022d031602e806f016a0154016815a816b0d0c314800d003e0f04062406f80aa017423280d10016007c08d810306a20e6c1cc839100de04f41098687059a02d208dc44b08860154231868500ba02bc232833f06820e4c04b813d037a0f4c166904b124e248c10d8924812b017404a811906de040c19f4095801a1a1c08d834306820dd404a88ef0551046e02e811b012b017402a8461005a118c23280948237003400f83c1076e03160c2811b05822a6a02ac46308ca03448bc84630d0a0174057805508ca034480680c508c2173c8bb89e117b1015602a804700ba114c2268445001a0b6c08bc111003e2a6a023c117067e011c1ca83930171011e20b801f108e06141f68046822f0444005800d07d6040c3b983310309040e1cd83990171015602a80c588ca03448bd405588ca0344230805522ed01ce005800d00e5015623280d100aa42e4231868500ba02bc062834306b6246c806811113c2002c006811680ab118c342805d015e031423280d108c245dc1a1837506820e4423280d12302067426f84e9201a49d402a857906be2202039c41f084203c202ec07300ba031623280d108c645e202ec05d08ca0344039900d08c245dc274917b13c20f543cf91830b8e) (ReplayFast.packedGroup 6 0x1d605a806d003200541bb80b1042501be0b0806f1d1212840b0806f00da02d405080c700aa01d406a80cb8772032c06d82f9020603b61b685de81b701ec02280f101f604542cc80da81ab015413b85c4818f02840b080b500de01b403d805d016202f41b980c70b8a044c17c8ba8818f0584037806d00ba028405e836d06e60b6c2508019016a1194058817f002a01ec00783a506720f4c1f8870b0d22031c12c82df002a01148e691932396471c2e98e1c818f01ec4e886a103962ea205ec0b500da006400a833f0c520d0c1a8810307a6155c12a40b180320054022889306ee02cc05e80bb02e60d541a1816d26de0f4a050c04501420732037c16100ee128403780c701aa05fc03b84a100de0354036833f0682006400a837307a60fb407683f1089a224c2e1804500e603d438581cd0ac21a44079825905be464c0228077003202c409a82f3239902c67e885d3016103ce4e8827b0d421b4c63e855901ed035644980d4818f05840378077094220dc06380d5857a01ca063c1610d2220dc0378077094201b405a827704b60dcc50680738032104a037c0770942002405a806f06da233a037c0770942002403680b500ea02fc2268d4b06aa18a40e983b907e60fdc0aa806f00e6031c12982490d5a0f443b580d4818f031c40181bb024901ce25080450a021bac03940bf80aa02fc0c240cb87f228b409d40bf801209dc03640738032011403985210a8a1f5c369407580aa224c1bb837103e63c5c314839e8013015400c893f01960af416a826d030a002411a8f0b134202fc195891880ab0f0c9a540098012006415e80cb127e0b541368235017e0f6c03a85dd00aa137434186d304b6132c12c4009819624fc0048003006200d41ec876505ba02de16a826d046d01de20e807681471acc04380a3096502c67e88fcf1c423f32051c0bb01450296002800301f501ce3348a268033006435888df003200048be804522ee460455281430b8e17b48bc84e7095621d49208a49217204340798429023500660528015082a01248b8801901221ac403983a50186108c1a14019814a012420a8fb50f2245e400a9171003205048be81e70ea90066022917700320382051c0a301fa161c4c28015008a02f41bb80c30399028e05185d90bc203f405b80210b0e1acc4c28087002a34a40b380bd106e0dd416a86d10d9a12b405886ed060a1d7a08cd1d70c124792087c25710fe3142083c5bf01f5040e17c8301030903f62f080d281d7017407540e18c1245f206ec03114f9035e32e80bb060e22bc428858d0bca1522059c3f90b1a041a053c015008a464c0169176813b453c02491d6811b44cc016914080ff01142fd80da80d70fe41004069900a00b44f04015813a029c032807f00d601a42508103003a003404680150092000423290dd21ae17cc0a8817e813b01ac059801d014e019404e800d011a00540248069094200048f090d9051e47a2059c09d20fd029e0818069011a01ac00e88cc813b1a2c035408d8d6a023400a806909420034000804508e205fc2e980a721a2472c8e381730139029e03580a1808a255204ec6a70e820192046c00d008a022200ac08d014201a404e80150205027602291cb0c12478a00ac08d001a1b9c3f087a124561ec446d806b009201a42508001008a0d9c4be801505be029c8e691c70d6a019c6ba8471013a15b408b817e814f003404687a1245625f416f836700d218244668f6900ca021401383be81430d14046800d00d6088451f8362813b01140598fbc811b01ac00e803680d701ac0064069807601a40068001029a0034024806923ae47448ea87ab0eee023403287b105e20382046c00d05361eac8ea808d00d2021401386a7025205cc869408d801a012403484370536475c7b28263006e47448ea810521a633640b986a700c901de02291c280d3011401d91c280b70bc430289fb0f0d00ee0068001012e003401b803b047a016c35d805f027e037442682e30b8e0e943458fc525c2446a02fc03b01fa112c2298443001a023435d804302be11c41a885df01ae01a41cb87710e1a017c2b181230d8605a2034c44b08a6029c213403b801a08f4220808d0d76010c0b787d3014221341e0803b00ee01c403482c30d92035a034c7d3014200ec006823d011a1aec021816f00ee01c409c866708f221340a48037003a3e5c36682df013a043c1ad833f0e0604640db86af091201a42e3835d09be4b5c4ff882121a225f48e540698fa600347cb82df021e0d6c050803b02de010c35d808d00ee04e408c80710cce11e419f81b7109a0e9411e803700b60004515836723d64774034911c8233193c3fa410f801a00dc00e888c80ef19c42fc403b909a0524006823d0882016c04686bb0002097403b8025032a00ec0b9812f052e1b3c05d862680ef003411e805b011a1aec03b816f001a08f422086bb099e055c62583ab023205c409740a1801a08f402d80a1021e057e01b801d0fa61a2c4aa89770742479a0abc677099e312c11886810a4e0c6a0a4c149099e1dd20a4c08d0d76003411e80710d8e1bb47cb838d07820c2a050c00d0fa608f402d80010142009401d819481431f4c04686bb02ca0f040ab8f9701421b1c0a48c4a814305941e08157001a08f4220812f02ea05bc3e981770086057c26781390cce127c19f839d0141))) (q (ReplayFast.packedGroup 6 0x4060802d232a00b48c98579005a00048a0919f0b9a0a7c8354045805a00fc0228085233901160008099008a286c8ea91cb23d61e648f14045805a4672021c40500a500fe022802d007e0154021803b23250156002803b232d010e01d8579008600b4000823d08c6450474a919f1eba13dc74c8b8f0036188c887805511b2030c8cc878f028e02b41ad872121860c8c0ee85df00c6018437686ae80ab15e497392a3151a11bc29e85410b4a1444316860310d90116002803f001a011402e8b8f0042014c899917720be45ec8b88fb5000e4404077918322fa24d4028c83311b224e4474878e808b001401f8f551ec63d9c0298a730d22003c7b4801125660d6c96b82fd1edd00fe01f8f6d000a2e3c8c0802100a500fe016803b233900be16b823480570dac1ad923f021d007e00282bd00a500662e7889d0066405200bc005232d00560008736801f00c464f4009802e4032002c00500120af400a802b02fe007c007802f00de006401f8fbf1f9206447e3403f800a002415e8015005605fc017800f025a01bc0a6801905ca0462015c00500120154015845301d900ae00a800f000a002405f8355010d007e002801f01ce474200fc4a1001e0024002806f057a053400c814b006200bc83e91e51f860bcc1a5817e801f003c00ac0e70009003e037801f000a002415e814b00ba01d4232803100f6003c0a6802f002a01fc05e837300d6029416f82f90b8a0e941a6401f800a002415e814b00ba01d4232803100f6003c46a802f0942005403f80bd06e601ac05282df05f210442e24015800a002415e814b00ba01d401880d500aa032a002c02f005a007c8bc8005002a01a40378609005e00b48be4005805600bc016801f22f200240378015096a010454083571c32142c7ca800506820e9401f80b3008a019406c92db02020a52022c417002a00244e8801901ae041c1e9815900a22e542a4403f80120d5c0158f95085e05aa015c02f00120ab401584b505b2010402b895115e900ae00f801500d200bc016806c803f00bc0168009003e00ac01f8011008225a201fc2ad005e00b40f580090032460c01f8ad5012e0e9402b804080571acc01584cf0dd61b3a015c015003e00ac0348019005e00b404b81eb230600fe01692d71f6a20cc01682b503464402015c02b002a00640f580a100120d5c0b5402b801202ec190854922be205a00fc0090d6601bc00a8e191ae6135c5d0806909be007c36785250642157c5178544803f35cc2ec800905a6007c190855f0a8a061c38486c51ae6176400483210abe15140c3876b09ae020470c8015003207ac05086b3008a1abc038805d0511007e00a801903d6028416d82d31742135c0048e190d66498433b84d10a461494053923b0006007c14481810d5e1fcc381816a801301dc004805b005600fc8f3868b22ad00fe037800900ee016c0158059002a04b401f868b00960a6c41b840d21b1016e004807700b200bc016801522f24604061808d004225ac8be8019005e00b48c1806f08ca139c102819100b5002603b802f005a01640398009112a01b68bc80e100dd0026232800900da009404a407f803201fc2e4407380b200bc016806f003201cc41b918322f24604880819122f901ce02c80728143110c22583d31a31021e6a580be80ef0164017802d002a011423280772302479c8ea80a30d16028406e810a80ef016403b80a3010e0a6c744914e81470054022804b1d12042a043c06f09ce028402e8086814300bc037806500da0364175879b25b60a541d2934a810f01bc23280dd11aa028408e87ad0cdd01de02c802f005a01bc00c801508ca460c8bc80c3011a45f40118e4909ce064410288e500b7440403287ad0a69016600a805b010e01640618076810f00bc016841d1f6901de04d809680b71acc23280910d12016c04384b30b8e1a440f5802f005a00648c191010762031202dc4650d661a240f5802f005a01bc00c80650d22460c8c0910107d245f202cc1eb01360282017c059005e01bc00c801508ca45c48cf919d23321ddc41b86910376430c34482df0b061acc1b2919480b3016400a802f22e1016602c80b5002a016c7ae407580da0dc403a405b802a46648358015233a00648cf806f106e1a44861825b0b0614a202cc045127e0af40aa866516a21dac473402b819e0164138802b06023fda017c02f06b600040378015007e08f40618015000201bc03b8f5d047a00648cc919f00d241ac02d80b100ca009c8ce8015233201bc063820d010e097409480d30146430a063c0151f6e00648cf806f0532430c52382df01ae443c1c487e1142215b408b40b1a5222074188877d2339016e00a806f0032467c8cc80771eba1194048805d003e089c053919500b6467203bc00100de00544d6803e805f01dc0378001047a005401f80c3002a00648cf8343074a08f40378015233246740178065020213b43c389fb21c100be00a906b01220d0c314833f00de0064232805d09ee041486180bb005e116408440a7808a1acc04084d7174207ac038852709e901de1a183a5067e0d1400c801500ee3edc8cf919920d6443c8ce88c9090a0ffa03bc1eb0002005439b806f233218248ca406f80de08f4053406f80de01dc0b040a180da017403a8019002a01cc10983db06da0dcc2ec82db0456006437e81c10681) (q (ReplayFast.packedGroup 6 0x4aa406488e51939003e00280010016386478c905f013645e416c917b08b6224418c88b11ea9002e0078021002a00140078001001645e47da917b074a005c445888710ee4aa400c918301be00440a9917c801f00040058fb5001e0e94561917f002e221c954801920be00148c18f5522f201348bd4019800a0004023813106824404729905e802f001400083a5158645fc005917922f6417c153834701c900560028001001645e48bd804122fe00548c185d7002e222c153905e802f002491f88770baa0a5425587450db645f200ac0050002002c8bc8fb522f6011c0989101002a417a007c0050002417c00591791f6a45ec00780470262440400ac5cf056d003e002800120be3d548bc917b2306175c00788f50e861d6c7168001054e06840bc917e801f417c4508f548017001400580090d6600048bd800f23020054008880d01be3b348be817b0202460c7aa80ff0eee388c880808b03fa056c85c811f0afa26ec71889b0802b00140009181001e45fc7da80b922f5003e0008fb50dde12d4540804b1eaa0d6c8be800522f611dc8c080110f1e2f2446c400d805a0022005c28b001300243f78017003200240068001001e025c008813d015220f40028009001a00547fd801b08720074389894f23aa3db42b2800b025500768e88e6923c5006e128864509da474200cc0050032473c004800d0002017c04b4019800a003c80f84a10012003409e91df0002025c0088019002a06cc43e891720f5006641e8008801f0014004800d027a003c00b86b508e216847fd80151a320e9497080370011003e007801780760022007c005001e004400b8fc1239e0014004800d027a477c00091510dae019c88b82df23b229b495d8092802f003c00880170012003409e80190cf2019a00ccfc91f7e3f1c0ec8fc2802f002400680010299005600481330019004e1398691193e2a1c49f82bd07a2132c1a9802e801300148cb80090026027c8b84013800a00c4029919d1eba00d4861906b0afa004c0018c9f06b6192400f919a80270014029827320d600d486180311eba111c11c804100720d148cd804f002100260028e99002e002400c821900a6001c00a80131eba01248cf91950b9a1d84300859f1d2a1f743198fb7101621f4047860b098a20543d192d7104223dc536868b23321b6c39f874507ba1d9a00cc0050032004c10c8053000e3d7400d90148033001400c801100260864029800708c6005c00480150092467c7ae8263233a188c2bc8615221e0e1c861401980320014009821900a6001c7ae801b929e466200cc4952029004e002803d002e0864029800700120054024919f00264654055801107aa011480a4013800a086402980070092467c00480150026405496b88bf08ee46748cc877d0021004e6cf80050432014c003803d008a005a004c0050432014c0038049233e005c0048011233a004c80a8019232a46644a98ba10eee0bc47ae84df031629b200cc005233a086402980070092467c2e687412331004e002919d0012004434784610432005c4b88053000e01248cf8091019a03a402e803309ee46543a8826303d20064861817f105e05cc0f981270302466424b815c8013001410c8053000e005c024919f233a46640ec83d72329001e10c800900aa001c880801322f2004401391808027004c004801100aa2e846b984df0b8e4afc8c0401393ca00240088055001a00ac7da9171230646048be92d700a1002623b868f22f2004c02a905f003a00a48c18fb522fa17346ec85b30011004e82f8477012245e402a805700360864009880d230610f40bf917d058e08640128dd90085015e0069170802745e410c85cf0b9a004a02ac00522f500a6002821922f6011c01491008087020c004402b8432001c071401381a205fa008c013005a0042009c0050026014c8bb401380863ef40009177000a004401880351ec602bc009802a80970014000917f00f2460a021c0011d1245da01fd2d9021d00d601a8054802300448c94031800a010a008c005001a00048a6801100be470a008c005001a00048a68089238a1ad44aa8471222617440b191cb203602242e68741238d003e0078031080a012c018800f002245dc8c0805d096a45fc4b584f120bd00c6002804b00a645dc002804b00a64604025803f0022015c018817e80af00140298006806300140298011007e012c8bc8027808e460c0ec917c801f0014025800f00a63d52007c04b1eaa004401f8f63004e3e042bc800f06b60ddc44b4027804e3de42738455001e037435f837707ce3d12013c0311eca009c02ac377193d009e01881d91b46009c79f80471e8d009e273895f07cd0046002804b007e009c7bf8f591ee23dcc0298031001e111c1bb80111efa10347a14027800a45ec0028053004204840138271028a314c57c8103029e0952025c005005a01148cb8045007e00140258f67000a04f40428001004e01747e0915123ba47148ef801b0d6a41ec09490d500aa0aa48ec82cb0be633cc0bf4055800a04f400083a5079605fc7fd92e0809700148e74045800200fc02280550096470c7b2809d00ba0444311883d2229012e01f804500aa015c09e86b500960164238813280b300046d680eb1edd012e00085cd03b2058c025814c80af00fc02280550002453404485cd0d16058c8e44055805a) (ReplayFast.packedGroup 2 0x3400180070001000e001800500a5000e10c80018012025c0008003006237e416c800b06e6254401f400b927e04dc1a980b68007000c0094001800a025c000917b0016008c04d82d901f245e41a28e1922fe417c78c800f2202011c03e9183054e099444384c30632)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40753 : (runProg 6 (evenMask 217) (s40753,get4 s40753 0) p40753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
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
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h73 h74 h89 h98 h116 h118 h119 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40753 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3451,Z7083,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z773,Z4904,(R Z7793 u119 119),Z773⟩,⟨(R u32 Z1573 32),Z5375,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R (R Z6226 u74 74) u123 123),Z2348,Z2348⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123),(R u65 Z227 65)⟩,⟨Z1029,Z4983,Z1029,Z1029⟩,⟨Z1813,Z5581,Z1813,Z1813⟩,⟨(R u112 Z2487 112),Z6420,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z356,Z3877,(R (R Z7413 u34 34) u98 98),Z356⟩,⟨Z1191,Z5082,Z1191,Z1191⟩,⟨(R Z2024 u119 119),Z5824,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2984,(R Z6640 u119 119),Z2984,Z2984⟩⟩,⟨⟨(R Z617 u74 74),Z4774,(R (R (R Z7595 u34 34) u98 98) u123 123),(R Z617 u74 74)⟩,⟨(R u32 Z1418 32),Z5202,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2208,Z6054,Z2208,Z2208⟩,⟨Z3236,(R (R Z6879 u119 119) u123 123),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R (R (R Z7133 u34 34) u98 98) u119 119),(R u65 Z64 65)⟩,⟨(R u50 Z898 50),Z4923,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1604 96),Z5407,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2387 112),Z6268,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R Z272 u5 5),Z3756,(R (R (R Z7288 u74 74) u119 119) u123 123),(R Z272 u5 5)⟩,⟨Z1083,Z5007,Z1083,Z1083⟩,⟨Z1871,Z5683,Z1871,Z1871⟩,⟨(R u116 Z2672 116),Z6462,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z403,Z4192,Z7453,Z403⟩,⟨(R u32 Z1219 32),Z5122,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),Z5855,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3052,Z6724,Z3052,Z3052⟩⟩,⟨⟨Z658,Z4799,Z7652,Z658⟩,⟨(R u96 Z1457 96),Z5239,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z6106,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3319,(R (R Z6915 u74 74) u123 123),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z153,Z3564,(R Z7179 u74 74),Z153⟩,⟨(R (R Z957 u3 3) u17 17),Z4940,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1643 96),Z5513,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z6322,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z294,Z3825,(R Z7330 u123 123),Z294⟩,⟨Z1124,Z5035,Z1124,Z1124⟩,⟨Z1923,Z5712,Z1923,Z1923⟩,⟨(R u118 Z2770 118),(R (R Z6541 u34 34) u98 98),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z522,Z4737,(R (R Z7502 u34 34) u98 98),Z522⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5150,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5958,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6769 u34 34) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z688,Z4843,(R Z7687 u123 123),Z688⟩,⟨(R u89 Z1503 89),Z5280,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2286 112),Z6144,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,(R (R Z6994 u34 34) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z181,Z3644,(R Z7218 u74 74),Z181⟩,⟨Z991,Z4960,Z991,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5559,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2469 48),Z6370,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z332,Z3860,Z7367,Z332⟩,⟨Z1149,Z5061,Z1149,Z1149⟩,⟨Z1978,Z5749,Z1978,Z1978⟩,⟨(R (R Z2810 u51 51) u53 53),Z6576,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z561 u73 73),Z4757,(R Z7542 u119 119),(R Z561 u73 73)⟩,⟨Z1377,Z5184,Z1377,Z1377⟩,⟨Z2168,(R Z6014 u119 119),Z2168,Z2168⟩,⟨(R Z3180 u54 54),Z6822,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z737,Z4877,(R (R (R Z7763 u34 34) u98 98) u119 119),Z737⟩,⟨(R u32 Z1531 32),Z5312,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,(R Z6182 u74 74),Z2332,Z2332⟩,⟨Z3417,(R Z7040 u74 74),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R Z7093 u123 123),(R u65 Z24 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4909,(R Z7812 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1577 32),Z5380,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z6236,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R u65 Z237 65),Z3699,(R Z7262 u74 74),(R u65 Z237 65)⟩,⟨Z1036,Z4993,Z1036,Z1036⟩,⟨Z1818,Z5585,Z1818,Z1818⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R Z6436 u119 119),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨Z366,Z3881,Z7420,Z366⟩,⟨(R Z1198 u119 119),Z5091,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2028 u119 119),Z5828,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6690 u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z628,Z4780,(R Z7601 u119 119),Z628⟩,⟨(R u32 Z1426 32),Z5211,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2224,Z6068,Z2224,Z2224⟩,⟨(R (R Z3262 u119 119) u123 123),Z6889,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3514,Z7138,(R u65 Z116 65)⟩,⟨(R Z904 u17 17),Z4927,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1608 96),Z5416,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2401,(R Z6288 u123 123),Z2401,Z2401⟩⟩,⟨⟨Z282,Z3761,(R (R Z7297 u34 34) u98 98),Z282⟩,⟨(R Z1093 u81 81),Z5015,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5689,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6478 u119 119),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z471,Z4512,Z7460,Z471⟩,⟨(R u96 Z1235 96),Z5134,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z5861,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3078 u52 52),Z6734,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z665 u73 73),Z4816,Z7659,(R Z665 u73 73)⟩,⟨Z1475,Z5259,Z1475,Z1475⟩,⟨(R u48 Z2255 48),Z6114,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3323,Z6937,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z159,Z3589,(R (R Z7186 u74 74) u123 123),Z159⟩,⟨Z967,Z4944,Z967,Z967⟩,⟨(R u96 Z1647 96),Z5528,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2433 112),Z6340,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z298,Z3829,Z7336,Z298⟩,⟨(R u118 Z1128 118),Z5045,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1946 u34 34),Z5727,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u118 Z2780 118),(R (R (R Z6554 u34 34) u98 98) u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4742,(R Z7510 u123 123),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1328 u25 25),Z5160,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5966,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3141,(R (R Z6783 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z694,Z4853,(R (R Z7738 u34 34) u98 98),Z694⟩,⟨Z1508,Z5288,Z1508,Z1508⟩,⟨Z2305,Z6160,Z2305,Z2305⟩,⟨Z3375,(R (R Z7000 u34 34) u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z185,Z3651,(R (R Z7225 u74 74) u123 123),Z185⟩,⟨(R Z1014 u52 52),Z4969,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1770,Z5564,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z6392,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z340,Z3864,Z7376,Z340⟩,⟨Z1161,Z5066,Z1161,Z1161⟩,⟨Z1990,Z5766,Z1990,Z1990⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6594 u123 123),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z567,Z4762,Z7551,Z567⟩,⟨(R Z1381 u25 25),Z5189,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6026,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R u118 Z3189 118),(R (R (R Z6844 u34 34) u98 98) u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z741,Z4882,(R (R Z7767 u34 34) u98 98),Z741⟩,⟨(R u32 Z1535 32),Z5333,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,(R (R (R Z6193 u34 34) u74 74) u98 98),Z2336,Z2336⟩,⟨Z3427,(R (R Z7049 u74 74) u119 119),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3465,Z7099,Z35⟩,⟨(R u112 (R u96 Z813 96) 112),Z4913,(R Z7817 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1581 32),Z5395,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z6246,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z247,Z3706,(R (R Z7268 u74 74) u119 119),Z247⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4997,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5624,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6446,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z380,Z3886,Z7427,Z380⟩,⟨(R u32 Z1203 32),Z5106,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),Z5832,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2998 u114 114),(R Z6700 u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4788,(R Z7616 u123 123),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1440 96),Z5227,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2233,(R Z6086 u119 119),Z2233,Z2233⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6897 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,(R Z7150 u123 123),(R u65 Z126 65)⟩,⟨Z926,Z4931,Z926,Z926⟩,⟨(R u32 Z1632 32),Z5453,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),Z6300,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z286,Z3778,Z7312,Z286⟩,⟨Z1098,Z5019,Z1098,Z1098⟩,⟨Z1905,Z5694,Z1905,Z1905⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6488 u123 123),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z478,Z4652,Z7489,Z478⟩,⟨(R u96 Z1242 96),Z5141,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z5868,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z3098 116),(R Z6748 u74 74),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z670 u73 73),Z4820,(R Z7665 u123 123),(R Z670 u73 73)⟩,⟨Z1486,Z5265,Z1486,Z1486⟩,⟨(R u112 Z2269 112),Z6124,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3327,(R Z6957 u123 123),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3614,(R (R (R Z7205 u34 34) u74 74) u98 98),(R Z164 u3 3)⟩,⟨Z979,Z4948,Z979,Z979⟩,⟨(R u96 Z1651 96),Z5537,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2437 112),Z6350,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z309,Z3852,(R (R Z7353 u34 34) u98 98),Z309⟩,⟨(R u118 Z1134 118),Z5052,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6559 u34 34) u98 98),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z547,Z4746,(R (R Z7524 u34 34) u98 98),Z547⟩,⟨(R u89 Z1337 89),Z5167,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2146,Z5978,Z2146,Z2146⟩,⟨(R Z3153 u121 121),Z6798,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z706,Z4862,(R (R (R Z7744 u34 34) u98 98) u119 119),Z706⟩,⟨Z1512,Z5293,Z1512,Z1512⟩,⟨Z2314,Z6168,Z2314,Z2314⟩,⟨Z3388,Z7008,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z189,Z3660,(R Z7231 u74 74),Z189⟩,⟨Z1018,Z4973,Z1018,Z1018⟩,⟨Z1796,Z5570,Z1796,Z1796⟩,⟨(R u112 Z2478 112),Z6400,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z347,Z3869,Z7398,Z347⟩,⟨Z1167,Z5070,Z1167,Z1167⟩,⟨Z2002,Z5788,Z2002,Z2002⟩,⟨(R u50 Z2957 50),Z6602,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z590,Z4766,(R (R Z7568 u34 34) u98 98),Z590⟩,⟨Z1394,Z5194,Z1394,Z1394⟩,⟨Z2193,(R Z6035 u74 74),Z2193,Z2193⟩,⟨(R u118 Z3201 118),Z6849,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z749,Z4888,Z7773,Z749⟩,⟨(R u96 Z1549 96),Z5353,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,(R Z6200 u74 74),Z2340,Z2340⟩,⟨Z3434,(R (R Z7058 u34 34) u98 98),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3498,Z7111,(R u1 Z40 1)⟩,⟨Z883,Z4919,(R Z7850 u119 119),Z883⟩,⟨(R u96 Z1600 96),Z5401,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2377 112),Z6260,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z267,Z3713,(R (R Z7274 u74 74) u119 119),Z267⟩,⟨Z1071,Z5001,Z1071,Z1071⟩,⟨(R u116 Z1854 116),Z5670,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2662 116),(R (R Z6455 u34 34) u98 98),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z389,Z4076,(R (R (R Z7449 u34 34) u98 98) u119 119),Z389⟩,⟨(R u32 Z1212 32),Z5111,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),Z5837,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,Z6708,Z3018,Z3018⟩⟩,⟨⟨Z648,Z4793,(R (R (R Z7648 u34 34) u98 98) u119 119),Z648⟩,⟨(R u96 Z1450 96),Z5232,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u123 123),Z6098,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3530,(R Z7170 u123 123),(R u65 Z130 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4935,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u32 Z1638 32),Z5488,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2409 48),(R (R Z6312 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z290,Z3821,(R (R Z7322 u34 34) u98 98),Z290⟩,⟨Z1116,Z5030,Z1116,Z1116⟩,⟨Z1918,Z5703,Z1918,Z1918⟩,⟨(R u113 Z2725 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z484 u9 9),Z4732,Z7494,(R Z484 u9 9)⟩,⟨(R u89 Z1281 89),Z5145,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2084,(R (R Z5915 u34 34) u98 98),Z2084,Z2084⟩,⟨Z3109,(R Z6757 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z678,Z4824,(R Z7671 u123 123),Z678⟩,⟨(R u89 Z1498 89),Z5269,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2279 112),Z6136,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,Z6975,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z177,Z3618,(R (R Z7213 u74 74) u123 123),Z177⟩,⟨(R Z985 u81 81),Z4952,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1655 96),Z5543,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),(R (R Z6362 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3856,(R (R Z7359 u34 34) u98 98),(R (R Z323 u3 3) u5 5)⟩,⟨(R u118 Z1140 118),Z5057,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1966 118),Z5743,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2797,(R (R Z6568 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z557,Z4751,(R (R Z7530 u34 34) u98 98),Z557⟩,⟨(R Z1359 u74 74),Z5174,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2159,Z5994,Z2159,Z2159⟩,⟨(R Z3157 u121 121),Z6811,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4868,(R (R (R Z7750 u34 34) u98 98) u119 119),(R Z723 u74 74)⟩,⟨(R u32 Z1521 32),Z5305,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,(R Z6176 u74 74),Z2326,Z2326⟩,⟨Z3397,(R Z7020 u123 123),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z193,Z3666,(R (R (R Z7249 u34 34) u74 74) u98 98),Z193⟩,⟨(R u116 Z1024 116),Z4977,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1801,Z5575,Z1801,Z1801⟩,⟨(R u112 Z2482 112),(R (R Z6412 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z351,Z3873,Z7404,Z351⟩,⟨Z1180,Z5077,Z1180,Z1180⟩,⟨Z2014,Z5815,Z2014,Z2014⟩,⟨(R u50 Z2961 50),Z6620,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z612 u74 74),Z4770,(R (R Z7589 u34 34) u98 98),(R Z612 u74 74)⟩,⟨Z1403,Z5198,Z1403,Z1403⟩,⟨Z2203,Z6044,Z2203,Z2203⟩,⟨Z3223,(R Z6861 u123 123),Z3223,Z3223⟩⟩,⟨⟨Z767,Z4899,(R Z7780 u123 123),Z767⟩,⟨(R u96 Z1559 96),Z5361,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,(R Z6208 u74 74),Z2344,Z2344⟩,⟨Z3445,Z7074,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R (R Z7085 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z774,Z4905,(R Z7794 u123 123),Z774⟩,⟨(R u32 Z1574 32),Z5376,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R (R Z6228 u74 74) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u65 Z231 65),Z3677,(R (R (R Z7256 u34 34) u74 74) u98 98),(R u65 Z231 65)⟩,⟨(R u116 Z1030 116),Z4985,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1814,Z5582,Z1814,Z1814⟩,⟨(R u113 Z2511 113),Z6422,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z359,Z3878,Z7414,Z359⟩,⟨Z1195,Z5083,Z1195,Z1195⟩,⟨Z2025,Z5825,Z2025,Z2025⟩,⟨Z2985,(R Z6646 u123 123),Z2985,Z2985⟩⟩,⟨⟨Z618,Z4775,(R (R Z7596 u34 34) u98 98),Z618⟩,⟨(R u32 Z1419 32),Z5203,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,(R (R Z6062 u34 34) u98 98),Z2209,Z2209⟩,⟨Z3253,(R Z6881 u123 123),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R (R Z7134 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R u50 Z899 50),Z4924,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1605 96),Z5411,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2388 112),(R Z6280 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z276,Z3758,(R (R Z7289 u74 74) u119 119),Z276⟩,⟨(R Z1089 u81 81),Z5012,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1873,Z5684,Z1873,Z1873⟩,⟨(R u116 Z2673 116),Z6464,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z404,Z4296,Z7454,Z404⟩,⟨(R u32 Z1221 32),Z5130,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),Z5856,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3074 u52 52),(R Z6729 u123 123),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z659,Z4805,Z7653,Z659⟩,⟨(R u96 Z1458 96),Z5242,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z6108,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3320,(R (R Z6922 u34 34) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z154,Z3566,(R Z7180 u74 74),Z154⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4941,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1644 96),Z5520,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2430 112),Z6324,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z295,Z3826,(R (R Z7333 u34 34) u98 98),Z295⟩,⟨(R u118 Z1125 118),Z5036,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨(R u118 Z2774 118),(R (R Z6542 u34 34) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z531,Z4739,Z7504,Z531⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5151,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z5960,Z2110,Z2110⟩,⟨(R (R Z3130 u53 53) u57 57),Z6772,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z689,Z4847,(R (R Z7733 u34 34) u98 98),Z689⟩,⟨(R u89 Z1504 89),Z5285,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2287 112),(R Z6154 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R (R (R Z6997 u34 34) u98 98) u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z182,Z3645,(R Z7219 u74 74),Z182⟩,⟨Z992,Z4966,Z992,Z992⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2471 48),Z6371,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z333,Z3861,Z7369,Z333⟩,⟨Z1154,Z5062,Z1154,Z1154⟩,⟨Z1984,Z5751,Z1984,Z1984⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6586 u119 119),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z562 u73 73),Z4758,(R Z7544 u123 123),(R Z562 u73 73)⟩,⟨Z1378,Z5185,Z1378,Z1378⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6016 u119 119),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3181,(R (R Z6839 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z738,Z4878,(R (R (R (R Z7764 u34 34) u98 98) u119 119) u123 123),Z738⟩,⟨(R u32 Z1532 32),Z5328,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,(R Z6184 u74 74),Z2333,Z2333⟩,⟨Z3418,(R (R (R Z7043 u34 34) u74 74) u98 98),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7094,(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4910,(R (R Z7813 u119 119) u123 123),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1578 32),Z5390,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z6238,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u65 Z238 65),Z3701,(R (R Z7263 u74 74) u123 123),(R u65 Z238 65)⟩,⟨Z1042,Z4994,Z1042,Z1042⟩,⟨Z1825,Z5586,Z1825,Z1825⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6440,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z377,Z3882,(R Z7421 u123 123),Z377⟩,⟨(R Z1199 u119 119),Z5097,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2029 u119 119),Z5829,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6692 u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z634,Z4781,(R Z7603 u123 123),Z634⟩,⟨(R u32 Z1430 32),Z5213,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z6070,Z2226,Z2226⟩,⟨Z3264,(R (R Z6891 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3515,(R Z7143 u123 123),(R u65 Z117 65)⟩,⟨Z920,Z4928,Z920,Z920⟩,⟨Z1624,Z5417,Z1624,Z1624⟩,⟨(R u48 Z2402 48),Z6294,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z283,Z3762,Z7307,Z283⟩,⟨(R Z1094 u81 81),Z5016,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5691,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6480 u119 119),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z472,Z4536,Z7471,Z472⟩,⟨(R u96 Z1236 96),Z5136,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),Z5862,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z3092 116),Z6735,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z666 u73 73),Z4817,Z7660,(R Z666 u73 73)⟩,⟨Z1476,Z5261,Z1476,Z1476⟩,⟨(R u48 Z2259 48),Z6118,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3324,(R (R Z6949 u34 34) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z160,Z3594,(R Z7188 u74 74),Z160⟩,⟨Z968,Z4945,Z968,Z968⟩,⟨(R u96 Z1648 96),Z5529,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R Z6342 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z299,Z3830,(R Z7339 u119 119),Z299⟩,⟨(R u118 Z1130 118),Z5046,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1948 u54 54),Z5730,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R (R Z6555 u34 34) u98 98) u119 119),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4743,Z7511,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1330 u25 25),Z5164,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨Z3147,Z6784,Z3147,Z3147⟩⟩,⟨⟨Z695,Z4854,(R (R (R Z7739 u34 34) u98 98) u123 123),Z695⟩,⟨(R u89 Z1509 89),Z5289,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2311,(R Z6162 u123 123),Z2311,Z2311⟩,⟨Z3378,Z7002,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z186,Z3652,(R (R (R Z7228 u34 34) u74 74) u98 98),Z186⟩,⟨(R Z1015 u52 52),Z4970,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5565,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z6394 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z341,Z3866,Z7382,Z341⟩,⟨Z1164,Z5067,Z1164,Z1164⟩,⟨Z1993,Z5772,Z1993,Z1993⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6596 u123 123),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z579,Z4763,(R (R Z7562 u119 119) u123 123),Z579⟩,⟨(R Z1383 u25 25),Z5191,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6030,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3190,(R (R Z6845 u34 34) u98 98),Z3190,Z3190⟩⟩,⟨⟨Z742,Z4883,(R (R (R Z7768 u34 34) u98 98) u123 123),Z742⟩,⟨(R u96 Z1546 96),Z5338,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,(R (R (R Z6194 u34 34) u74 74) u98 98),Z2337,Z2337⟩,⟨Z3428,(R Z7052 u74 74),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3467,(R Z7103 u119 119),(R u1 Z36 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4915,(R (R Z7828 u119 119) u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1582 32),Z5396,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z6248,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z261,Z3708,(R Z7269 u74 74),Z261⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4998,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1850 116),Z5631,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2617 113),Z6448,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,Z4056,(R (R Z7444 u34 34) u98 98),Z382⟩,⟨(R u32 Z1206 32),Z5107,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),Z5833,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3005,(R Z6702 u123 123),Z3005,Z3005⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4789,(R (R Z7643 u34 34) u98 98),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1444 96),Z5229,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2236 u123 123),(R Z6088 u119 119),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6903 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R Z7154 u119 119),(R u65 Z127 65)⟩,⟨(R Z930 u81 81),Z4932,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1633 32),Z5459,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),Z6302,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z287,Z3782,(R Z7316 u119 119),Z287⟩,⟨Z1100,Z5020,Z1100,Z1100⟩,⟨Z1906,Z5695,Z1906,Z1906⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6490,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z480 u9 9),Z4676,(R (R Z7491 u34 34) u98 98),(R Z480 u9 9)⟩,⟨(R u96 Z1244 96),Z5142,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z5870,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3101 u123 123),(R Z6752 u74 74),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z671,Z4821,Z7666,Z671⟩,⟨(R Z1488 u25 25),Z5266,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2273 112),(R (R Z6130 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,Z6958,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3615,(R Z7207 u74 74),(R Z165 u3 3)⟩,⟨Z980,Z4949,Z980,Z980⟩,⟨(R u96 Z1652 96),Z5538,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),Z6352,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z310,Z3853,(R (R Z7354 u34 34) u98 98),Z310⟩,⟨(R u118 Z1137 118),Z5053,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1958 118),Z5738,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R (R Z6562 u34 34) u98 98) u123 123),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z548,Z4747,(R (R (R Z7527 u34 34) u98 98) u119 119),Z548⟩,⟨(R u89 Z1338 89),Z5168,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2152,Z5982,Z2152,Z2152⟩,⟨(R Z3154 u121 121),Z6805,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z707,Z4863,(R (R Z7745 u34 34) u98 98),Z707⟩,⟨Z1516,Z5294,Z1516,Z1516⟩,⟨Z2315,(R Z6170 u74 74),Z2315,Z2315⟩,⟨Z3393,(R Z7012 u119 119),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z190,Z3661,(R (R Z7234 u74 74) u119 119),Z190⟩,⟨(R u116 Z1019 116),Z4974,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1798,Z5571,Z1798,Z1798⟩,⟨(R u112 Z2479 112),Z6402,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z348,Z3870,(R (R Z7401 u34 34) u98 98),Z348⟩,⟨Z1173,Z5071,Z1173,Z1173⟩,⟨Z2004,Z5795,Z2004,Z2004⟩,⟨Z2958,Z6604,Z2958,Z2958⟩⟩,⟨⟨Z591,Z4767,Z7569,Z591⟩,⟨(R u89 Z1397 89),Z5195,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2197,(R Z6036 u74 74),Z2197,Z2197⟩,⟨Z3207,Z6856,Z3207,Z3207⟩⟩,⟨⟨Z761,Z4892,(R Z7774 u123 123),Z761⟩,⟨(R u96 Z1556 96),Z5356,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,(R Z6202 u74 74),Z2341,Z2341⟩,⟨Z3437,Z7068,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3500,(R (R Z7128 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z894,Z4920,(R (R Z7851 u119 119) u123 123),Z894⟩,⟨(R u96 Z1601 96),Z5402,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2378 112),Z6262,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R Z268 u5 5),Z3715,(R Z7275 u74 74),(R Z268 u5 5)⟩,⟨Z1076,Z5002,Z1076,Z1076⟩,⟨(R u116 Z1863 116),Z5671,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2663 116),(R (R Z6456 u34 34) u98 98),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z391,Z4084,(R (R Z7450 u34 34) u98 98),Z391⟩,⟨(R u32 Z1215 32),Z5113,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z5848,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6712 u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z652,Z4794,(R (R Z7649 u34 34) u98 98),Z652⟩,⟨(R u96 Z1451 96),Z5233,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2241 u123 123),Z6100,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6909 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z139,Z3531,(R Z7174 u74 74),Z139⟩,⟨(R (R Z934 u81 81) u114 114),Z4936,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u32 Z1639 32),Z5502,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),Z6314,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z291,Z3822,Z7323,Z291⟩,⟨(R Z1119 u54 54),Z5031,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1919,Z5704,Z1919,Z1919⟩,⟨(R u113 Z2726 113),(R (R Z6537 u34 34) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z4733,(R Z7497 u119 119),Z512⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5146,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z5938 u119 119),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3115,(R (R Z6760 u74 74) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z679,Z4825,Z7672,Z679⟩,⟨(R u89 Z1499 89),Z5271,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2280 112),Z6138,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,(R Z6980 u123 123),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z178,Z3619,(R Z7214 u74 74),Z178⟩,⟨(R Z986 u81 81),Z4956,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u96 Z1656 96),Z5547,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2463 48),(R (R Z6364 u34 34) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3857,(R (R (R Z7360 u34 34) u98 98) u123 123),(R (R Z326 u3 3) u5 5)⟩,⟨(R u118 Z1141 118),Z5058,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1970 118),Z5744,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2807,Z6570,Z2807,Z2807⟩⟩,⟨⟨Z558,Z4752,Z7531,Z558⟩,⟨Z1360,Z5177,Z1360,Z1360⟩,⟨(R Z2161 u34 34),Z5996,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3158,(R Z6814 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z724,Z4870,(R (R Z7751 u34 34) u98 98),Z724⟩,⟨(R u32 Z1522 32),Z5306,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R Z6178 u74 74),Z2327,Z2327⟩,⟨Z3399,(R (R Z7032 u119 119) u123 123),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3668,(R (R (R Z7250 u34 34) u74 74) u98 98),(R u65 Z221 65)⟩,⟨(R u116 Z1025 116),Z4978,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1808,Z5576,Z1808,Z1808⟩,⟨(R u112 Z2483 112),Z6414,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z352,Z3874,(R Z7407 u119 119),Z352⟩,⟨Z1185,Z5078,Z1185,Z1185⟩,⟨Z2016,Z5816,Z2016,Z2016⟩,⟨Z2962,(R Z6622 u123 123),Z2962,Z2962⟩⟩,⟨⟨(R Z613 u74 74),Z4771,(R (R Z7590 u34 34) u98 98),(R Z613 u74 74)⟩,⟨(R Z1411 u123 123),Z5199,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2204,Z6046,Z2204,Z2204⟩,⟨Z3224,Z6862,Z3224,Z3224⟩⟩,⟨⟨Z770,Z4900,Z7781,Z770⟩,⟨(R u96 Z1560 96),Z5362,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,(R (R Z6218 u74 74) u119 119),Z2345,Z2345⟩,⟨Z3446,(R Z7078 u119 119),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7087,(R u65 Z20 65)⟩,⟨Z775,Z4906,Z7795,Z775⟩,⟨(R u32 Z1575 32),Z5378,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6230 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R Z7257 u74 74),(R u65 Z232 65)⟩,⟨(R u116 Z1031 116),Z4991,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1815,Z5583,Z1815,Z1815⟩,⟨(R u113 Z2513 113),Z6424,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3879,Z7416,Z360⟩,⟨(R Z1196 u119 119),Z5086,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R Z2026 u119 119),Z5826,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2988,(R Z6648 u123 123),Z2988,Z2988⟩⟩,⟨⟨Z621,Z4778,Z7597,Z621⟩,⟨(R u32 Z1420 32),Z5204,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,(R (R Z6064 u34 34) u98 98),Z2217,Z2217⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z6883 u123 123),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3510,(R (R (R Z7135 u34 34) u98 98) u123 123),(R (R Z87 u74 74) u98 98)⟩,⟨(R u50 Z902 50),Z4925,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1606 96),Z5413,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2389 112),Z6284,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z277,Z3759,(R (R Z7292 u74 74) u123 123),Z277⟩,⟨(R Z1090 u81 81),Z5013,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5685,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2674 116),Z6466,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z405,Z4352,(R Z7457 u119 119),Z405⟩,⟨(R u96 Z1229 96),Z5131,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),Z5858,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,Z6730,Z3075,Z3075⟩⟩,⟨⟨Z660,Z4807,Z7657,Z660⟩,⟨Z1466,Z5252,Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z6110,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3321,Z6924,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z155,Z3572,(R Z7181 u74 74),Z155⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4942,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z5524,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R Z6336 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z296,Z3827,Z7334,Z296⟩,⟨Z1126,Z5042,Z1126,Z1126⟩,⟨Z1928,Z5724,Z1928,Z1928⟩,⟨(R u118 Z2775 118),(R (R Z6543 u34 34) u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4740,Z7505,(R (R Z533 u3 3) u9 9)⟩,⟨Z1307,Z5153,Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z5962 u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6777 u123 123),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z692,Z4848,(R (R Z7734 u34 34) u98 98),Z692⟩,⟨(R u89 Z1505 89),Z5286,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2292,(R Z6156 u119 119),Z2292,Z2292⟩,⟨Z3357,(R (R Z6998 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z183,Z3647,(R Z7220 u74 74),Z183⟩,⟨Z995,Z4967,Z995,Z995⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5561,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2472 112),Z6374,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z335,Z3862,Z7374,Z335⟩,⟨Z1159,Z5064,Z1159,Z1159⟩,⟨Z1988,Z5752,Z1988,Z1988⟩,⟨Z2840,(R Z6588 u119 119),Z2840,Z2840⟩⟩,⟨⟨(R Z564 u73 73),Z4760,Z7545,(R Z564 u73 73)⟩,⟨Z1379,Z5186,Z1379,Z1379⟩,⟨(R Z2185 u74 74),Z6020,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3182 u54 54),(R (R Z6840 u34 34) u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z739,Z4880,(R (R (R Z7765 u34 34) u98 98) u119 119),Z739⟩,⟨(R u32 Z1533 32),Z5330,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,(R Z6186 u74 74),Z2334,Z2334⟩,⟨Z3424,(R Z7044 u74 74),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,(R (R Z7097 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4911,(R Z7815 u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1579 32),Z5391,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z6240,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u65 Z239 65),Z3703,(R Z7264 u74 74),(R u65 Z239 65)⟩,⟨Z1044,Z4995,Z1044,Z1044⟩,⟨Z1827,Z5597,Z1827,Z1827⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R Z6442 u123 123),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩⟩,⟨⟨Z378,Z3884,Z7422,Z378⟩,⟨(R Z1200 u119 119),Z5100,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2030,Z5830,Z2030,Z2030⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6694 u119 119) u123 123),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4782,(R Z7608 u119 119),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1431 32),Z5217,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2228,Z6074,Z2228,Z2228⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6892,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R Z7148 u119 119),(R u65 Z118 65)⟩,⟨Z921,Z4929,Z921,Z921⟩,⟨(R u32 Z1629 32),Z5422,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),Z6296,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z284,Z3763,Z7308,Z284⟩,⟨Z1095,Z5017,Z1095,Z1095⟩,⟨Z1899,Z5692,Z1899,Z1899⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6484,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z475,Z4628,(R Z7483 u119 119),Z475⟩,⟨(R u96 Z1238 96),Z5137,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z5865,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3093 116),(R (R Z6738 u34 34) u98 98),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z667 u73 73),Z4818,(R Z7663 u119 119),(R Z667 u73 73)⟩,⟨Z1480,Z5263,Z1480,Z1480⟩,⟨(R u48 Z2260 48),Z6120,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3325,Z6951,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z161,Z3610,(R (R (R Z7192 u34 34) u74 74) u98 98),Z161⟩,⟨Z970,Z4946,Z970,Z970⟩,⟨(R u96 Z1649 96),Z5531,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R Z6344 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z300,Z3831,(R Z7341 u123 123),Z300⟩,⟨(R u118 Z1131 118),Z5049,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5731,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R (R Z6556 u34 34) u98 98) u119 119),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z544,Z4744,(R (R Z7522 u34 34) u98 98),Z544⟩,⟨Z1333,Z5165,Z1333,Z1333⟩,⟨Z2140,Z5970,Z2140,Z2140⟩,⟨Z3151,Z6794,Z3151,Z3151⟩⟩,⟨⟨Z697,Z4860,(R (R Z7740 u34 34) u98 98),Z697⟩,⟨(R u89 Z1510 89),Z5290,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2312,(R Z6164 u123 123),Z2312,Z2312⟩,⟨Z3384,(R Z7005 u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z187,Z3656,(R Z7229 u74 74),Z187⟩,⟨Z1016,Z4971,Z1016,Z1016⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5566,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z6396 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z343,Z3867,(R (R Z7393 u119 119) u123 123),Z343⟩,⟨Z1165,Z5068,Z1165,Z1165⟩,⟨Z1996,Z5784,Z1996,Z1996⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6598,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z580,Z4764,(R Z7563 u119 119),Z580⟩,⟨(R u89 Z1388 89),Z5192,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨(R u118 Z3192 118),(R (R (R Z6846 u34 34) u98 98) u123 123),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z747,Z4885,Z7769,Z747⟩,⟨(R u96 Z1547 96),Z5339,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,(R (R (R Z6196 u34 34) u74 74) u98 98),Z2338,Z2338⟩,⟨Z3430,Z7054,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3488,(R (R Z7108 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4916,(R Z7829 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1598,Z5397,Z1598,Z1598⟩,⟨(R u112 Z2375 112),(R (R Z6254 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z262,Z3710,(R (R Z7270 u74 74) u123 123),Z262⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4999,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1851,Z5649,Z1851,Z1851⟩,⟨(R u116 Z2659 116),(R (R Z6453 u34 34) u98 98),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z383,Z4060,(R (R Z7445 u34 34) u98 98),Z383⟩,⟨(R u32 Z1209 32),Z5108,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),Z5834,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,(R Z6704 u123 123),Z3006,Z3006⟩⟩,⟨⟨Z646,Z4791,(R (R Z7644 u34 34) u98 98),Z646⟩,⟨(R u96 Z1445 96),Z5230,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2238 u123 123),Z6092,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6904 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R Z7167 u119 119),(R u65 Z128 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z4933,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1635 32),Z5463,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2407 48),Z6304,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z288,Z3783,(R Z7318 u123 123),Z288⟩,⟨Z1101,Z5028,Z1101,Z1101⟩,⟨Z1907,Z5696,Z1907,Z1907⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6492,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z481 u9 9),Z4708,Z7492,(R Z481 u9 9)⟩,⟨(R u96 Z1245 96),Z5143,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2079,Z5871,Z2079,Z2079⟩,⟨Z3105,(R (R (R Z6754 u34 34) u74 74) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z676,Z4822,(R Z7669 u119 119),Z676⟩,⟨(R Z1489 u25 25),Z5267,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2274 112),(R (R Z6132 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,(R (R Z6961 u34 34) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z173,Z3616,(R Z7208 u74 74),Z173⟩,⟨(R Z983 u81 81),Z4950,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1653 96),Z5540,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),Z6354,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z320,Z3854,(R (R Z7355 u34 34) u98 98),Z320⟩,⟨Z1138,Z5055,Z1138,Z1138⟩,⟨Z1959,Z5741,Z1959,Z1959⟩,⟨Z2795,(R (R (R Z6564 u34 34) u98 98) u123 123),Z2795,Z2795⟩⟩,⟨⟨Z555,Z4749,(R (R Z7528 u34 34) u98 98),Z555⟩,⟨(R u89 Z1340 89),Z5172,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2155,(R (R Z5990 u34 34) u98 98),Z2155,Z2155⟩,⟨Z3155,(R (R Z6808 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R Z720 u74 74),Z4864,(R (R (R Z7746 u34 34) u98 98) u123 123),(R Z720 u74 74)⟩,⟨Z1519,Z5303,Z1519,Z1519⟩,⟨Z2316,(R Z6172 u74 74),Z2316,Z2316⟩,⟨Z3394,(R Z7014 u123 123),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z191,Z3663,(R Z7237 u74 74),Z191⟩,⟨Z1021,Z4975,Z1021,Z1021⟩,⟨Z1799,Z5573,Z1799,Z1799⟩,⟨(R u112 Z2480 112),Z6404,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z349,Z3871,Z7402,Z349⟩,⟨Z1175,Z5072,Z1175,Z1175⟩,⟨Z2007,Z5810,Z2007,Z2007⟩,⟨Z2959,(R Z6614 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z599,Z4768,Z7570,Z599⟩,⟨(R u89 Z1398 89),Z5196,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2198,Z6040,Z2198,Z2198⟩,⟨Z3211,(R Z6859 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z764,Z4893,Z7775,Z764⟩,⟨(R u96 Z1557 96),Z5357,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,(R Z6204 u74 74),Z2342,Z2342⟩,⟨Z3439,(R (R Z7072 u34 34) u98 98),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3501,(R (R Z7129 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z895,Z4921,Z895,Z895⟩,⟨(R u96 Z1602 96),Z5404,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2385 112),Z6264,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z269 u5 5),Z3733,(R (R Z7276 u74 74) u123 123),(R Z269 u5 5)⟩,⟨Z1077,Z5004,Z1077,Z1077⟩,⟨(R u116 Z1864 116),Z5679,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2664 116),Z6458,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z392,Z4092,(R (R (R Z7451 u34 34) u98 98) u123 123),Z392⟩,⟨(R u32 Z1216 32),Z5114,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),Z5849,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6721 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z653,Z4795,(R (R (R Z7650 u34 34) u98 98) u123 123),Z653⟩,⟨(R u96 Z1452 96),Z5234,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,(R Z6102 u74 74),Z2242,Z2242⟩,⟨Z3317,(R Z6910 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3533,(R Z7175 u74 74),Z141⟩,⟨Z936,Z4938,Z936,Z936⟩,⟨(R u32 Z1640 32),Z5505,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2411 48),Z6316,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z292,Z3823,Z7324,Z292⟩,⟨(R Z1121 u54 54),Z5033,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1920,Z5706,Z1920,Z1920⟩,⟨(R u118 Z2764 118),(R (R Z6538 u34 34) u98 98),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z518,Z4734,(R Z7499 u123 123),Z518⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5147,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5954,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R (R Z6762 u74 74) u123 123),Z3121,Z3121⟩⟩,⟨⟨Z680,Z4830,(R (R Z7683 u119 119) u123 123),Z680⟩,⟨Z1500,Z5273,Z1500,Z1500⟩,⟨(R u112 Z2281 112),Z6140,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,(R (R Z6992 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z179,Z3620,(R Z7215 u74 74),Z179⟩,⟨(R Z988 u81 81),Z4957,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1657 96),Z5549,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),Z6366,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z329,Z3858,(R (R Z7361 u34 34) u98 98),Z329⟩,⟨Z1142,Z5059,Z1142,Z1142⟩,⟨(R Z1972 u98 98),Z5745,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6572,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z559 u73 73),Z4754,Z7532,(R Z559 u73 73)⟩,⟨Z1368,Z5179,Z1368,Z1368⟩,⟨(R Z2162 u34 34),Z5998,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3165,(R (R Z6819 u34 34) u98 98),Z3165,Z3165⟩⟩,⟨⟨Z735,Z4875,(R (R (R Z7752 u34 34) u98 98) u123 123),Z735⟩,⟨(R u32 Z1523 32),Z5308,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R Z6179 u74 74),Z2328,Z2328⟩,⟨Z3412,(R Z7036 u123 123),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3670,(R (R (R (R Z7253 u34 34) u74 74) u98 98) u119 119),(R u65 Z225 65)⟩,⟨Z1027,Z4979,Z1027,Z1027⟩,⟨Z1809,Z5577,Z1809,Z1809⟩,⟨(R u112 Z2484 112),Z6416,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z353,Z3875,(R Z7409 u123 123),Z353⟩,⟨Z1186,Z5080,Z1186,Z1186⟩,⟨Z2018,Z5819,Z2018,Z2018⟩,⟨Z2965,(R Z6624 u123 123),Z2965,Z2965⟩⟩,⟨⟨(R Z614 u74 74),Z4772,(R (R (R Z7593 u34 34) u98 98) u119 119),(R Z614 u74 74)⟩,⟨Z1413,Z5200,Z1413,Z1413⟩,⟨Z2205,Z6048,Z2205,Z2205⟩,⟨Z3234,(R Z6865 u119 119),Z3234,Z3234⟩⟩,⟨⟨Z771,Z4902,(R Z7791 u119 119),Z771⟩,⟨(R u96 Z1561 96),Z5368,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2346,(R (R Z6220 u74 74) u119 119),Z2346,Z2346⟩,⟨Z3447,Z7079,Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R Z7091 u119 119),(R u65 Z23 65)⟩,⟨Z777,Z4907,(R Z7796 u123 123),Z777⟩,⟨(R u32 Z1576 32),Z5379,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R Z6232 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3697,(R (R Z7261 u74 74) u119 119),(R u65 Z233 65)⟩,⟨(R u116 Z1034 116),Z4992,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1817,Z5584,Z1817,Z1817⟩,⟨(R u113 Z2516 113),(R Z6434 u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z365,Z3880,(R Z7419 u119 119),Z365⟩,⟨(R Z1197 u119 119),Z5087,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R Z2027 u119 119),Z5827,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2991,Z6652,Z2991,Z2991⟩⟩,⟨⟨Z622,Z4779,Z7598,Z622⟩,⟨(R u32 Z1425 32),Z5206,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,Z6066,Z2219,Z2219⟩,⟨(R Z3260 u123 123),Z6887,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R (R Z7136 u34 34) u98 98),(R u65 Z115 65)⟩,⟨(R u50 Z903 50),Z4926,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1607 96),Z5414,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2390 112),(R Z6286 u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z281,Z3760,Z7293,Z281⟩,⟨(R Z1091 u81 81),Z5014,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5686,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6468,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z470,Z4452,Z7458,Z470⟩,⟨(R u96 Z1232 96),Z5132,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),Z5859,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3077 u52 52),(R Z6731 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z664,Z4808,(R Z7658 u123 123),Z664⟩,⟨Z1474,Z5254,Z1474,Z1474⟩,⟨(R u48 Z2254 48),Z6112,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3322,(R (R Z6936 u34 34) u98 98),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z158,Z3579,(R (R Z7184 u74 74) u119 119),Z158⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4943,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5526,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z6338,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z297,Z3828,Z7335,Z297⟩,⟨Z1127,Z5044,Z1127,Z1127⟩,⟨Z1933,Z5726,Z1933,Z1933⟩,⟨(R u118 Z2776 118),(R (R Z6544 u34 34) u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4741,(R Z7508 u119 119),(R (R Z534 u3 3) u9 9)⟩,⟨Z1327,Z5155,Z1327,Z1327⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z5964 u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3140,Z6778,Z3140,Z3140⟩⟩,⟨⟨Z693,Z4851,(R (R (R Z7737 u34 34) u98 98) u119 119),Z693⟩,⟨Z1507,Z5287,Z1507,Z1507⟩,⟨Z2295,Z6158,Z2295,Z2295⟩,⟨Z3372,(R (R (R Z6999 u34 34) u98 98) u123 123),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z184,Z3649,(R (R Z7223 u74 74) u119 119),Z184⟩,⟨Z997,Z4968,Z997,Z997⟩,⟨Z1765,Z5563,Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R Z6386 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z336,Z3863,(R Z7375 u123 123),Z336⟩,⟨Z1160,Z5065,Z1160,Z1160⟩,⟨Z1989,Z5764,Z1989,Z1989⟩,⟨(R Z2865 u52 52),Z6592,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z565,Z4761,(R Z7548 u119 119),Z565⟩,⟨Z1380,Z5188,Z1380,Z1380⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6022 u123 123),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R Z3184 u54 54),(R (R Z6841 u34 34) u98 98),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z740,Z4881,(R (R (R Z7766 u34 34) u98 98) u123 123),Z740⟩,⟨(R u32 Z1534 32),Z5332,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,(R Z6188 u74 74),Z2335,Z2335⟩,⟨Z3425,(R Z7045 u74 74),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3464,Z7098,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4912,Z7816,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1580 32),Z5393,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z6244,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z244,Z3704,(R Z7265 u74 74),Z244⟩,⟨(R (R Z1063 u5 5) u17 17),Z4996,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1843 u52 52),Z5603,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6444 u123 123),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z379,Z3885,(R (R Z7424 u34 34) u98 98),Z379⟩,⟨Z1201,Z5101,Z1201,Z1201⟩,⟨(R u48 Z2032 48),Z5831,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6696 u119 119) u123 123),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4783,(R Z7614 u119 119),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1432 32),Z5225,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,Z6076,Z2230,Z2230⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6893,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,Z7149,(R u65 Z125 65)⟩,⟨Z923,Z4930,Z923,Z923⟩,⟨(R u32 Z1630 32),Z5425,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2404 48),Z6298,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z285,Z3764,(R (R Z7310 u34 34) u98 98),Z285⟩,⟨Z1096,Z5018,Z1096,Z1096⟩,⟨Z1901,Z5693,Z1901,Z1901⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6486 u123 123),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z477,Z4632,(R Z7486 u123 123),Z477⟩,⟨(R u96 Z1241 96),Z5139,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),Z5867,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3094,Z6747,Z3094,Z3094⟩⟩,⟨⟨(R Z669 u73 73),Z4819,Z7664,(R Z669 u73 73)⟩,⟨Z1481,Z5264,Z1481,Z1481⟩,⟨(R u48 Z2261 48),Z6122,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,(R Z6955 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3613,(R Z7203 u74 74),(R Z162 u3 3)⟩,⟨Z971,Z4947,Z971,Z971⟩,⟨(R u96 Z1650 96),Z5534,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),Z6348,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z308,Z3832,Z7342,Z308⟩,⟨Z1133,Z5050,Z1133,Z1133⟩,⟨(R u118 Z1953 118),Z5732,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z6557 u34 34) u98 98),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z545,Z4745,(R (R Z7523 u34 34) u98 98),Z545⟩,⟨(R u89 Z1335 89),Z5166,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2143,Z5974,Z2143,Z2143⟩,⟨(R Z3152 u121 121),(R (R Z6796 u34 34) u98 98),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z705,Z4861,(R (R Z7741 u34 34) u98 98),Z705⟩,⟨(R u89 Z1511 89),Z5291,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2313,Z6166,Z2313,Z2313⟩,⟨Z3385,(R Z7007 u123 123),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z188,Z3658,(R Z7230 u74 74),Z188⟩,⟨Z1017,Z4972,Z1017,Z1017⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5568,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6398,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z344,Z3868,Z7396,Z344⟩,⟨Z1166,Z5069,Z1166,Z1166⟩,⟨Z2001,Z5785,Z2001,Z2001⟩,⟨Z2946,Z6600,Z2946,Z2946⟩⟩,⟨⟨Z588,Z4765,(R Z7566 u123 123),Z588⟩,⟨(R u89 Z1389 89),Z5193,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2191,(R Z6034 u74 74),Z2191,Z2191⟩,⟨(R u118 Z3193 118),(R (R Z6847 u34 34) u98 98),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z748,Z4887,(R Z7772 u119 119),Z748⟩,⟨(R u96 Z1548 96),Z5342,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,(R Z6198 u74 74),Z2339,Z2339⟩,⟨Z3433,Z7055,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3495,Z7110,(R u1 Z38 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4917,(R Z7832 u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1599 96),Z5399,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2376 112),Z6258,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z263,Z3712,(R Z7271 u74 74),Z263⟩,⟨Z1070,Z5000,Z1070,Z1070⟩,⟨(R u116 Z1852 116),Z5652,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2661 116),(R (R Z6454 u34 34) u98 98),(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z386,Z4068,(R (R Z7446 u34 34) u98 98),Z386⟩,⟨(R u32 Z1210 32),Z5109,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),Z5836,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,Z6706,Z3009,Z3009⟩⟩,⟨⟨Z647,Z4792,(R (R Z7645 u34 34) u98 98),Z647⟩,⟨(R u96 Z1446 96),Z5231,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2239 u123 123),(R Z6094 u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6905 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R (R Z7168 u119 119) u123 123),(R u65 Z129 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4934,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5483,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),(R (R Z6310 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z289,Z3820,Z7319,Z289⟩,⟨Z1103,Z5029,Z1103,Z1103⟩,⟨Z1912,Z5701,Z1912,Z1912⟩,⟨(R u113 Z2724 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z483 u9 9),Z4720,Z7493,(R Z483 u9 9)⟩,⟨(R u96 Z1247 96),Z5144,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,Z5872,Z2083,Z2083⟩,⟨Z3108,(R Z6756 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z677,Z4823,Z7670,Z677⟩,⟨(R u89 Z1497 89),Z5268,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2275 112),Z6134,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R (R Z6972 u34 34) u98 98),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z174,Z3617,(R (R Z7211 u74 74) u119 119),Z174⟩,⟨(R Z984 u81 81),Z4951,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1654 96),Z5541,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2460 48),Z6356,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3855,(R (R (R Z7358 u34 34) u98 98) u119 119),(R (R Z321 u3 3) u5 5)⟩,⟨(R u118 Z1139 118),Z5056,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1960 118),Z5742,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2796,(R (R Z6566 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨Z556,Z4750,(R (R (R Z7529 u34 34) u98 98) u123 123),Z556⟩,⟨(R u89 Z1342 89),Z5173,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2158 u34 34),(R (R Z5992 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3156 u121 121),Z6809,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z721,Z4866,(R (R Z7747 u34 34) u98 98),Z721⟩,⟨(R u32 Z1520 32),Z5304,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,(R Z6174 u74 74),Z2318,Z2318⟩,⟨Z3395,(R Z7018 u119 119),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z192,Z3665,(R (R (R Z7248 u34 34) u74 74) u98 98),Z192⟩,⟨(R u116 Z1022 116),Z4976,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1800,Z5574,Z1800,Z1800⟩,⟨(R u112 Z2481 112),(R (R Z6410 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z350,Z3872,Z7403,Z350⟩,⟨Z1177,Z5076,Z1177,Z1177⟩,⟨Z2010,Z5813,Z2010,Z2010⟩,⟨(R u50 Z2960 50),(R Z6616 u119 119),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z600,Z4769,(R (R Z7588 u34 34) u98 98),Z600⟩,⟨(R u89 Z1400 89),Z5197,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2202,Z6042,Z2202,Z2202⟩,⟨Z3222,Z6860,Z3222,Z3222⟩⟩,⟨⟨Z765,Z4897,(R Z7778 u119 119),Z765⟩,⟨(R u96 Z1558 96),Z5359,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,(R Z6206 u74 74),Z2343,Z2343⟩,⟨Z3443,Z7073,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3503,(R (R Z7130 u34 34) u98 98),(R u65 Z62 65)⟩,⟨(R u50 Z896 50),Z4922,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1603 96),Z5406,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2386 112),Z6266,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R Z270 u5 5),Z3738,(R Z7277 u74 74),(R Z270 u5 5)⟩,⟨Z1082,Z5006,Z1082,Z1082⟩,⟨(R Z1866 u98 98),Z5681,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 Z2671 116),Z6460,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z401,Z4100,(R (R Z7452 u34 34) u98 98),Z401⟩,⟨(R u32 Z1218 32),Z5116,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z5852,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6723,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z654,Z4797,(R (R Z7651 u34 34) u98 98),Z654⟩,⟨(R u96 Z1456 96),Z5236,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R Z6104 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3318,(R (R Z6913 u74 74) u119 119),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z152,Z3543,(R (R (R Z7178 u34 34) u74 74) u98 98),Z152⟩,⟨Z941,Z4939,Z941,Z941⟩,⟨(R u32 Z1642 32),Z5508,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z6320,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z293,Z3824,Z7325,Z293⟩,⟨Z1122,Z5034,Z1122,Z1122⟩,⟨Z1922,Z5707,Z1922,Z1922⟩,⟨(R u118 Z2769 118),(R (R Z6539 u34 34) u98 98),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z519,Z4735,Z7500,Z519⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5149,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5956,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6764,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z681,Z4837,(R Z7684 u119 119),Z681⟩,⟨Z1502,Z5277,Z1502,Z1502⟩,⟨(R u112 Z2285 112),Z6142,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,(R (R Z6993 u34 34) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z180,Z3642,(R (R (R Z7217 u34 34) u74 74) u98 98),Z180⟩,⟨Z989,Z4958,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5558,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2468 48),Z6368,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z330,Z3859,(R Z7366 u119 119),Z330⟩,⟨Z1148,Z5060,Z1148,Z1148⟩,⟨Z1977,Z5746,Z1977,Z1977⟩,⟨(R (R Z2809 u51 51) u53 53),Z6574,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z560 u73 73),Z4755,Z7539,(R Z560 u73 73)⟩,⟨Z1369,Z5183,Z1369,Z1369⟩,⟨Z2165,Z6002,Z2165,Z2165⟩,⟨(R Z3179 u54 54),Z6821,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z736,Z4876,(R (R Z7753 u34 34) u98 98),Z736⟩,⟨(R u32 Z1530 32),Z5309,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2330,(R Z6180 u74 74),Z2330,Z2330⟩,⟨Z3415,(R Z7039 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3672,(R (R (R Z7254 u34 34) u74 74) u98 98),(R u65 Z226 65)⟩,⟨(R u116 Z1028 116),Z4981,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1812,Z5580,Z1812,Z1812⟩,⟨(R u112 Z2485 112),Z6418,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z354,Z3876,Z7410,Z354⟩,⟨Z1188,Z5081,Z1188,Z1188⟩,⟨Z2021,Z5823,Z2021,Z2021⟩,⟨(R u50 Z2966 50),Z6628,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z616,Z4773,(R (R Z7594 u34 34) u98 98),Z616⟩,⟨(R u32 Z1414 32),Z5201,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2206,Z6050,Z2206,Z2206⟩,⟨Z3235,(R Z6867 u123 123),Z3235,Z3235⟩⟩,⟨⟨Z772,Z4903,(R (R Z7792 u119 119) u123 123),Z772⟩,⟨Z1572,Z5374,Z1572,Z1572⟩,⟨Z2347,(R Z6224 u74 74),Z2347,Z2347⟩,⟨Z3449,Z7082,Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40753 ok40753)
