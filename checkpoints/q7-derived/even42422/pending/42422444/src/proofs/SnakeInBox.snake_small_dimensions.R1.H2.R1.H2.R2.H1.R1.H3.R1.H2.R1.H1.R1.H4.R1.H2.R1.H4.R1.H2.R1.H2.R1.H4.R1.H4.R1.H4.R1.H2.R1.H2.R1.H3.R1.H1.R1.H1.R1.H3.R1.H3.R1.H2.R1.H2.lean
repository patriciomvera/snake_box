import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s34104 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3408225) (lf 9224263840848648126502) (lf 1138821)) (node (lf 1433647) (lf 7379481334988652527632) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 9371846809433940754486) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 7231763262812585050120) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 954852740864573456) (lf 9224480033421971603530) (lf 1171471)) (node (lf 134153036538020) (lf 7379409283991684235292) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564368581) (lf 630578723279699976) (lf 14564368581) (lf 14564368581)) (node (lf 136905775554793) (lf 8559928838321111941132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330573028833030774792) (lf 1116985077504344104) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091037) (lf 9297996775047603634216) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 891801246435426318) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708849987774) (lf 9076545759876487626766) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 810742502000967812) (lf 1135017068199903304) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 179226167328839) (lf 7600869301964008489006) (lf 179226167328839) (lf 179226167328839)) (node (lf 942187) (lf 107760797122610) (lf 942187) (lf 942187)) (node (lf 3424553) (lf 909835981346619412) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188989886728896521) (lf 3244399) (lf 1126007667169984562) (lf 1188989886728896521)) (node (lf 104465350049934) (lf 7527172381168909221904) (lf 104465350049934) (lf 104465350049934)) (node (lf 61028197556239) (lf 9372026955618059157562) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 1125974681820758024) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908618) (lf 927831143637172248) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655849) (lf 9371765730346996776988) (lf 3825655849) (lf 3825655849)) (node (lf 16577716439) (lf 909815644542287880) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979483) (lf 738667312084975628) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119859250954378) (lf 918829992434565166) (lf 119859250954378) (lf 119859250954378)) (node (lf 12819292335) (lf 7896161319033439420456) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 141298384551956) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 891790798927478798) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 1144031964036055126) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 9371783754641110941742) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 1044942876494856260) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 135247849963540) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812294652559497) (lf 3408249) (lf 134148204118066) (lf 900812294652559497)) (node (lf 11879686313) (lf 6346436649659320827928) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 9298276015816687157320) (lf 5436465229) (lf 5436465229)) (node (lf 136355885252788) (lf 747672312316477448) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 114908697059465) (lf 927831143905607708) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524441) (lf 7600959365160463040542) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 747686058225090572) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663447770) (lf 9076842996352382992396) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 10551960982613844549646) (lf 981883685752750132) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105535) (lf 9371729710346070769708) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 1157532867380150308) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 882795691481792532) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335497) (lf 5829873768000938803216) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769540) (lf 8855401021365870575662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 1157560357452955718) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3342661) (lf 90167335862308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552835723) (lf 3383707) (lf 8560199086184591867974) (lf 112711552835723)) (node (lf 31339638579237) (lf 7527082313574408159256) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 9372081013107238862932) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 8560199052099731406856) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5704687637) (lf 1080953531370700830) (lf 5704687637) (lf 5704687637)) (node (lf 8389107771) (lf 7600842277067709333544) (lf 8389107771) (lf 8389107771)) (node (lf 1558312547588472923) (lf 1107974028415385612) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 16980549821) (lf 738668407570071566) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319057) (lf 900822190994817082) (lf 1319057) (lf 1319057)) (node (lf 178125984563269) (lf 7896125292435443646508) (lf 178125984563269) (lf 178125984563269)) (node (lf 106390194915959185433296928) (lf 141298384650278) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440927) (lf 1125991174495322132) (lf 3440927) (lf 3440927))) (node (node (lf 163834346455084) (lf 7600815242275805528080) (lf 163834346455084) (lf 163834346455084)) (node (lf 1053962173263995018) (lf 7600959377255090946100) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16980517037) (lf 141304022384750) (lf 16980517037) (lf 16980517037)) (node (lf 3375437) (lf 9224416962136467374116) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 9463472261) (lf 3514795) (lf 9076843010646034153510) (lf 9463472261)) (node (lf 3154436111) (lf 9371729694952907980816) (lf 3154436111) (lf 3154436111)) (node (lf 14027432133) (lf 9371900852629469298742) (lf 14027432133) (lf 14027432133)) (node (lf 111225898279995991730552880) (lf 9076437670186895654920) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 43433863667727) (lf 1134996725959720976) (lf 9224480049914646020200) (lf 43433863667727)) (node (lf 65424633258023) (lf 7895963154052764991516) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416773) (lf 88519813005320) (lf 16443416773) (lf 16443416773)) (node (lf 136905775325369) (lf 747674506507747340) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 972878685320454280) (lf 810742501865848876) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341791) (lf 7822320299542938452008) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1044923633766301710) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 909805195020877838) (lf 1056889) (lf 1056889))) (node (node (lf 161631296618535) (lf 1135019267223158860) (lf 161631296618535) (lf 161631296618535)) (node (lf 117661570236615) (lf 7379517380278345973806) (lf 117661570236615) (lf 117661570236615)) (node (lf 1925283) (lf 111059332055090) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 1107994367903711252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110510650499205) (lf 3375473) (lf 1098987168514752562) (lf 110510650499205)) (node (lf 3288719377) (lf 9371846788543219826704) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 9371864833728054919240) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 7305649318299359805448) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354310794) (lf 1116982327987077144) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639449) (lf 9298077833243826683932) (lf 3825639449) (lf 3825639449)) (node (lf 2023639) (lf 88519813742600) (lf 2023639) (lf 2023639)) (node (lf 68727731871803) (lf 891789696731332620) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164982626875768844) (lf 981880387217866798) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 17114325167) (lf 9150548923247225389096) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 141300532297748) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 9076707889463073259534) (lf 3293449) (lf 3293449))) (node (node (lf 26940786647049) (lf 1135043456478969976) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125765) (lf 9150485876150976970798) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361843598065704) (lf 107760797466692) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3350935) (lf 1126035154961088532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171595) (lf 3506553) (lf 1126034055449444402) (lf 1171595)) (node (lf 16174686377) (lf 7895963151853741735960) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 9298113888429124780108) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 909801896485994504) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114910844559497) (lf 1116982328255512604) (lf 114910844559497) (lf 114910844559497)) (node (lf 1531963) (lf 7600977379558972555294) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 76974471397388) (lf 14564384981) (lf 14564384981)) (node (lf 1144052309766652090) (lf 738668406630416398) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1826975) (lf 1144013272338382900) (lf 1826975) (lf 1826975)) (node (lf 2105533) (lf 7822230229749414133804) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 1157536165915082788) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 90167335747604) (lf 3424537) (lf 3424537))) (node (node (lf 101716168319113) (lf 7600761199080276983824) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 9371927869829187059758) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909419) (lf 111061479833674) (lf 909419) (lf 909419)) (node (lf 3260743) (lf 8560172045895129923620) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112710479126669) (lf 734170311808974864) (lf 1044943972583931974) (lf 112710479126669)) (node (lf 64324987412501) (lf 7379535382582227583000) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855378520966094717072) (lf 9298239996915272777818) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144050661371592886) (lf 1044909887723470856) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 46732801187861) (lf 774711505823563816) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 9150368779262130241576) (lf 4094009373) (lf 4094009373)) (node (lf 1810651) (lf 141296773791758) (lf 1810651) (lf 1810651)) (node (lf 69827243728991) (lf 8560027918612425900046) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 29140078370853) (lf 963872585778118714) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 7822347323339725979692) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105567) (lf 1157533967026012198) (lf 2105567) (lf 2105567)) (node (lf 3178789) (lf 127550328553492) (lf 3178789) (lf 3178789))) (node (node (lf 3288703013) (lf 6420241635954756255760) (lf 3288703013) (lf 3288703013)) (node (lf 51132458688581) (lf 7822338320538517733428) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573144236) (lf 5239505895649074839560) (lf 138554573144236) (lf 138554573144236)) (node (lf 3490125) (lf 882796790993535014) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221601413) (lf 3228003) (lf 9224471006431507546150) (lf 13221601413)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 9298059835337991585850) (lf 14832738445) (lf 14832738445)) (node (lf 16174948529) (lf 74770146295816) (lf 16174948529) (lf 16174948529))) (node (node (lf 1216014783430770703) (lf 756694357796782104) (lf 9224480056511715786868) (lf 1216014783430770703)) (node (lf 12416639143) (lf 7379472334386467536924) (lf 12416639143) (lf 12416639143)) (node (lf 1540295950055702615) (lf 738665114336788488) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 9445854497302812360920) (lf 909804095509004300) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698373277) (lf 918828892922937388) (lf 14698373277) (lf 14698373277)) (node (lf 8523341879) (lf 7822338313941447966760) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 1098956383061966862) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 1107963581577969678) (lf 2105593) (lf 2105593))) (node (node (lf 127005875314855) (lf 1080977171206242382) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 7896026214343152943150) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 17247879218) (lf 15638257831) (lf 15638257831)) (node (lf 3326251) (lf 1098989367538040852) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 111058056986674) (lf 92919001391241)) (node (lf 7583703085) (lf 7896161305839299887120) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 9371873840927309676616) (lf 122609439662223) (lf 122609439662223)) (node (lf 13724918087124272185396) (lf 9002749773083725561864) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 44531361898509) (lf 756694358065217564) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 9372026939125384740892) (lf 8120639513) (lf 8120639513)) (node (lf 16577650887) (lf 1157562552315494408) (lf 16577650887) (lf 16577650887)) (node (lf 67627683373115) (lf 1098955282677383180) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 12684861581) (lf 1144009973803499566) (lf 12684861581) (lf 12684861581)) (node (lf 516153) (lf 9372026945722454507560) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 17247879188) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 1098956382189502478) (lf 3211535) (lf 3211535))) (node (node (lf 89464347826477860678582280) (lf 6346364587667236257808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614601) (lf 9371864819434403758126) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 1157562556342026308) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 7453232293481722200100) (lf 3473729) (lf 3473729)))) (node (node (node (lf 24740957921293) (lf 3309947) (lf 9002902928456405270596) (lf 24740957921293)) (node (lf 3691421747) (lf 7527046284777389129752) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 9372081008709192351820) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086666477846582) (lf 1107960283043086344) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 7674638256168252850312) (lf 774708756708950046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8254873651) (lf 7527046293573482151976) (lf 8254873651) (lf 8254873651)) (node (lf 14564368585) (lf 1157532865769537548) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 891790796242714638) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 927841589735833654) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 7822239236948668891180) (lf 1450145) (lf 1450145)) (node (lf 9371950412022486253726) (lf 141298250924068) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3375389) (lf 91262820859924) (lf 3375389) (lf 3375389))) (node (node (lf 6789194545579406164104) (lf 6346391609265000529936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246156383649867) (lf 9372062977818008420398) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 2056427) (lf 1157560357721391178) (lf 2056427) (lf 2056427)) (node (lf 3457353) (lf 7453376408669798318116) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552835717) (lf 774708755769425936) (lf 9224480031222948347974) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 7896107267041817853976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1786068) (lf 9372063014101892137072) (lf 1786068) (lf 1786068)) (node (lf 66528440393833) (lf 1098953083654619144) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905055) (lf 837761900606865448) (lf 14429905055) (lf 14429905055)) (node (lf 12685107373) (lf 7822230227550390878248) (lf 12685107373) (lf 12685107373)) (node (lf 1827035) (lf 1157516373229092878) (lf 1827035) (lf 1827035)) (node (lf 115457138711704186634616894) (lf 9224110705267177717774) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 160532187676709) (lf 1135009371618508858) (lf 160532187676709) (lf 160532187676709)) (node (lf 112163609419908) (lf 7896161321232462676012) (lf 112163609419908) (lf 112163609419908)) (node (lf 2105565) (lf 91266847391777) (lf 2105565) (lf 2105565)) (node (lf 3309861) (lf 137447141163028) (lf 3309861) (lf 3309861))) (node (node (lf 33538124849165) (lf 7527046280379342618640) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249052440094493458500) (lf 9371900851529957670964) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 69826572574827) (lf 630578717978099720) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539285) (lf 91266847490086) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 22541666230281) (lf 3178857) (lf 1044942872669356082) (lf 22541666230281)) (node (lf 104465417232550) (lf 7527091316375616405520) (lf 104465417232550) (lf 104465417232550)) (node (lf 61028197556295) (lf 9371873833230728282170) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 1044909887320129544) (lf 7852679219) (lf 7852679219))) (node (node (lf 96217938911371) (lf 819744752580083736) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577388711) (lf 7600842270470639566876) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415303) (lf 882780302412906504) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 1107962482066096140) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14698373259) (lf 810743601377476654) (lf 14698373259) (lf 14698373259)) (node (lf 12819325111) (lf 7822347321140702724136) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 1157562552718147598) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 9002893891570336563214) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981531652258) (lf 1080980469741125716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 8043618181331607306286) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108013067185733798) (lf 891820489163980868) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3277107) (lf 1099005860212703252) (lf 3277107) (lf 3277107)))) (node (node (node (lf 756688309946753156) (lf 3277173) (lf 127550731649074) (lf 756688309946753156)) (node (lf 11879702701) (lf 9372080975723843518480) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 9371909869724328706120) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664330421) (lf 7231871349203642138632) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849072136) (lf 819744752848519196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 7527028273677414498334) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 76974471151628) (lf 8120901719) (lf 8120901719)) (node (lf 139105067032763) (lf 909804097925365772) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1302559) (lf 918833290969448500) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 747687706754334756) (lf 6375989279) (lf 6375989279)) (node (lf 3375377) (lf 9224470993237368012814) (lf 3375377) (lf 3375377))) (node (node (lf 92919941079177) (lf 7526956208386795044880) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 9150512897748741242926) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621465800) (lf 1157552660871446598) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178821) (lf 882795691481907236) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1207006484530069517) (lf 3473789) (lf 9076843027138708570180) (lf 1207006484530069517)) (node (lf 7717969971) (lf 7379481339386699038744) (lf 7717969971) (lf 7717969971)) (node (lf 16174948559) (lf 9372026966613175435342) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 7453376393276635529224) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1946361877) (lf 837759151492251678) (lf 1946361877) (lf 1946361877)) (node (lf 137451705696443) (lf 6715398561528040243240) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564270233) (lf 1157536164304470028) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 1098956382188765198) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270353) (lf 1080963977066709046) (lf 270353) (lf 270353)) (node (lf 1613893) (lf 7896107278036934131756) (lf 1613893) (lf 1613893)) (node (lf 778273) (lf 1157562554194542628) (lf 778273) (lf 778273)) (node (lf 3490077) (lf 1044926379994693652) (lf 3490077) (lf 3490077))) (node (node (lf 8560118009301034123400) (lf 6420223621556246741008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113813212455051) (lf 7822239241346715402292) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175161517) (lf 1157560359734657128) (lf 16175161517) (lf 16175161517)) (node (lf 3195211) (lf 909817292064899108) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7527046280383705464964) (lf 837759150552727568) (lf 1107996566927294538) (lf 7527046280383705464964)) (node (lf 103366442524836) (lf 9371873814539030609944) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327135043605) (lf 10805583892) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 639588114242846732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14362787998) (lf 954855490918711336) (lf 14362787998) (lf 14362787998)) (node (lf 12685058205) (lf 7527091329569755938856) (lf 12685058205) (lf 12685058205)) (node (lf 1794251) (lf 141296774037518) (lf 1794251) (lf 1794251)) (node (lf 140204310257855) (lf 7453232281387094294542) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 99517413499013) (lf 954873083104755784) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 9372026947921477763116) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 1157560355305472038) (lf 1777825) (lf 1777825)) (node (lf 3227943) (lf 107759522054164) (lf 3227943) (lf 3227943))) (node (node (lf 12684992677) (lf 8043555114444149587984) (lf 12684992677) (lf 12684992677)) (node (lf 14027432139) (lf 8855274924974350483510) (lf 14027432139) (lf 14027432139)) (node (lf 69826438094895) (lf 639585915219591176) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490139) (lf 8560172046994641551398) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 1335429) (lf 3440993) (lf 909818391576526886) (lf 1335429)) (node (lf 3288719399) (lf 7527055287578597376016) (lf 3288719399) (lf 3288719399)) (node (lf 14832738507) (lf 7822338321638029361206) (lf 14832738507) (lf 14832738507)) (node (lf 62129856913489) (lf 8559928836122088685576) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 25840603766799) (lf 981874338628845584) (lf 1099005860212752488) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 7600770212876601507868) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443449557) (lf 1157502079175065608) (lf 16443449557) (lf 16443449557)) (node (lf 136905775554777) (lf 639588120282644492) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107194376) (lf 1134999476013858856) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564735) (lf 9371783751342576058408) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 1157533965415399438) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 9224119712466432475150) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 1144024267454660680) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 7822230230848925761582) (lf 118211393167559) (lf 118211393167559)) (node (lf 23757471850) (lf 108862456250418) (lf 23757471850) (lf 23757471850)) (node (lf 3457321) (lf 1044943972181000212) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989886728962057) (lf 3285391) (lf 909835981346619442) (lf 1188989886728962057)) (node (lf 1450033) (lf 7600959357463881646096) (lf 1450033) (lf 1450033)) (node (lf 52232104501263) (lf 9298276008120105762874) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528306159669) (lf 6125057697579801018376) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 927828394321764490) (lf 954852741401444376) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655833) (lf 9371783744745506291740) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 1157536164036034568) (lf 1827031) (lf 1827031)) (node (lf 69827377979451) (lf 9002749775282748817420) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119859250970762) (lf 927837191689322542) (lf 119859250970762) (lf 119859250970762)) (node (lf 12819292319) (lf 8043735271623384268840) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 17247387668) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 9076689875064563744782) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 1135026963804553306) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 7600959373956556062766) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 1044942874347372612) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506487) (lf 137447141654548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597722763) (lf 3424633) (lf 135247849963570) (lf 9597722763)) (node (lf 11879686289) (lf 7379454317788934766616) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 9372062992111659581512) (lf 5436465225) (lf 5436465225)) (node (lf 138554908508340) (lf 9224119709167897591816) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 114910844559503) (lf 954852741669879836) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622825) (lf 7822320294045380313118) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 1157516373094875148) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663447738) (lf 1125976880844750860) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 10551960982613844549646) (lf 1080962877555081268) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1548473) (lf 6715425585324827770924) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 891802890870751265) (lf 14967070879) (lf 14967070879)) (node (lf 3522833) (lf 891802890870751252) (lf 3522833) (lf 3522833))) (node (node (lf 128105521160359) (lf 6420169578360718196752) (lf 128105521160359) (lf 128105521160359)) (node (lf 7969930299079227113608) (lf 9150548926545760272430) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 1157562556476244038) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 1098968476816916516) (lf 3162439) (lf 3162439)))) (node (node (node (lf 86321394720901) (lf 3441023) (lf 909835983762571334) (lf 86321394720901)) (node (lf 33538661834789) (lf 7822230218754297856024) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 9150666042126304673878) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 909801898902110216) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29139004497941) (lf 1116982328389730334) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074925) (lf 7822203205952626606120) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185290) (lf 1157560353560641548) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445872513900345000124) (lf 7231862345302922264590) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351843) (lf 918836589504331834) (lf 1351843) (lf 1351843)) (node (lf 178126521434181) (lf 8043699245025388494892) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827037) (lf 882796790993436705) (lf 1827037) (lf 1827037)) (node (lf 3473695) (lf 107756703334420) (lf 3473695) (lf 3473695))) (node (node (lf 163834346553388) (lf 7822176171160722800656) (lf 163834346553388) (lf 163834346553388)) (node (lf 1053962173398212746) (lf 7822320306140008218676) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16174915757) (lf 1157560360539963508) (lf 16174915757) (lf 16174915757)) (node (lf 3391821) (lf 1107975676206366756) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 11074084997) (lf 3539297) (lf 1098969576329035814) (lf 11074084997)) (node (lf 7449468967) (lf 6715425569931664982032) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 9372026953419035902006) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161131920359472) (lf 9224011622776840503304) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1215997190170869775) (lf 1144003925214478352) (lf 1108019656671527022) (lf 1215997190170869775)) (node (lf 93696104730989123407855654) (lf 9371702679952213475356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 141296371138568) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641238745) (lf 76969169551372) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550660253) (lf 819749701120606252) (lf 12550660253) (lf 12550660253)) (node (lf 8523341883) (lf 7896107275837910876200) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 1157552657113350158) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 1044913185855258638) (lf 1056881) (lf 1056881))) (node (node (lf 161631833489447) (lf 1144026466477916236) (lf 161631833489447) (lf 161631833489447)) (node (lf 126457663258823) (lf 7527091332868290822190) (lf 126457663258823) (lf 126457663258823)) (node (lf 15705358498) (lf 141300800766002) (lf 15705358498) (lf 15705358498)) (node (lf 3195179) (lf 1126008766681628692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001325701) (lf 3408241) (lf 1107994367903711282) (lf 92919001325701)) (node (lf 7583703087) (lf 7600977371862391160848) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 8855365006862502707272) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305913909) (lf 7453223270889304653832) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 1134996726496591896) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 9371864809538799108124) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 141296371875848) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243696219) (lf 909804095509250060) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 10478164998020239958036) (lf 1080959579020197934) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 17114325151) (lf 9298140890235679752232) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 111061479538708) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 9224281842053018107918) (lf 3326217) (lf 3326217))) (node (node (lf 31338833158153) (lf 1144050655733727352) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 9371846805035894243374) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 141300398407748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 747687701452734500) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13624270987) (lf 3187075) (lf 1126035154961088562) (lf 13624270987)) (node (lf 16174686353) (lf 9371702677753190219800) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 9371900864724097204300) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 1044909887320375304) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6493974569610265067656) (lf 1134996726765027356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624059232307) (lf 9372026940224896368670) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384969) (lf 141296639819788) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 747675606019375118) (lf 2072701) (lf 2072701))) (node (node (lf 14966579343) (lf 837769597188259894) (lf 14966579343) (lf 14966579343)) (node (lf 1515697) (lf 9371756731943835041836) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 1044925280483049505) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 1098968476816801812) (lf 3473689) (lf 3473689))) (node (node (lf 128104447385737) (lf 7822122127965194256400) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 9150666020136072118318) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255266891) (lf 141300801060938) (lf 8255266891) (lf 8255266891)) (node (lf 3293511) (lf 882795694300626980) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112711552868493) (lf 734172510832263184) (lf 9076843028238220197958) (lf 112711552868493)) (node (lf 33538661720085) (lf 7527172385566955733016) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602709) (lf 9372026973210245202010) (lf 14698602709) (lf 14698602709)) (node (lf 1117028512710705334) (lf 9003056017858387312648) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12282224793) (lf 783718705078321192) (lf 12282224793) (lf 12282224793)) (node (lf 8389107757) (lf 9371729708147047514152) (lf 8389107757) (lf 8389107757)) (node (lf 16846135515) (lf 738678859104550926) (lf 16846135515) (lf 16846135515)) (node (lf 69827243663455) (lf 738668411596603406) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1315079681447624741) (lf 981886984287633466) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111478853765) (lf 8855364991469339918380) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826977) (lf 909818394999078950) (lf 1826977) (lf 1826977)) (node (lf 3195173) (lf 7382384660) (lf 3195173) (lf 3195173))) (node (node (lf 4094009381) (lf 6641602564839673528336) (lf 4094009381) (lf 4094009381)) (node (lf 42336231399437) (lf 8043699249423435006004) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957100478636) (lf 630578715964833800) (lf 131957100478636) (lf 131957100478636)) (node (lf 3359055) (lf 891803990382493734) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 13221798021) (lf 3260771) (lf 9224480013630762303526) (lf 13221798021)) (node (lf 97318524477583) (lf 7896017190651223769104) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 9371846811632964010042) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153054011328954544) (lf 882780298318872584) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 96216999387275) (lf 774708756306296856) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802102669479) (lf 7822194192156302082076) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384967) (lf 1157516372826439688) (lf 14564384967) (lf 14564384967)) (node (lf 9445854497302812360888) (lf 1044912086343385100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550660235) (lf 927836092177694764) (lf 12550660235) (lf 12550660235)) (node (lf 4228243487) (lf 7896125290236420390952) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 1157559254183215118) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 1125977980355887118) (lf 2105585) (lf 2105585))) (node (node (lf 819750800968704162) (lf 1117005968225271886) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 44535120453701) (lf 9150404811357684154414) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 141303619682354) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 1107996566926999572) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110511187435657) (lf 3506545) (lf 1098989367538040882) (lf 110511187435657)) (node (lf 3288670225) (lf 9371900831738748370960) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728646) (lf 9371900862525073948744) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104933028053) (lf 9076536749378697986056) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26939175854089) (lf 774708756574732316) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639157) (lf 9372062967922403770396) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 725157614727577612) (lf 1777753) (lf 1777753)) (node (lf 114248139087094465260372026) (lf 1107962482066341900) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 14832345229) (lf 819754099167117364) (lf 14832345229) (lf 14832345229)) (node (lf 516145) (lf 9372062974519473537064) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 141303619682324) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 1107963581578461198) (lf 3244303) (lf 3244303))) (node (node (lf 89464347826477860678565896) (lf 6420151563962208682000) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906183) (lf 7822347324439237607470) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 909835987185123398) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 8560036937906308562980) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42333143965709) (lf 3375485) (lf 9076689904751377694788) (lf 42333143965709)) (node (lf 3959857203) (lf 7822194189957278826520) (lf 3959857203) (lf 3959857203)) (node (lf 7583965201) (lf 9371927887421373104206) (lf 7583965201) (lf 7583965201)) (node (lf 13798705064518622036022) (lf 1125974681821003784) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 7674638256168252833928) (lf 783715955963707422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751533025091634) (lf 7822194198753371848744) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885013) (lf 891801246301208588) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227422780) (lf 909805195020632078) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270367) (lf 954863187500105782) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 9371765739143089799212) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 1157559255659610148) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 882796790993436692) (lf 3391773) (lf 3391773))) (node (node (lf 8560118009301034123428) (lf 7379409277394614468624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1486246157188956235) (lf 9372080992216517935150) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925323) (lf 1157562556744679498) (lf 1925323) (lf 1925323)) (node (lf 3490121) (lf 8560181053094384680996) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552966797) (lf 783715955024183312) (lf 1044946171607187530) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 9298059816646293913624) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1786070) (lf 9372081028500401651824) (lf 1786070) (lf 1786070)) (node (lf 66528440393817) (lf 1107960283043577864) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12215107736) (lf 900812295390167080) (lf 12215107736) (lf 12215107736)) (node (lf 12685107357) (lf 7896017203845363302440) (lf 12685107357) (lf 12685107357)) (node (lf 14967070923) (lf 78068681285646) (lf 14967070923) (lf 14967070923)) (node (lf 115457138711704186097745982) (lf 747675606824828942) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413531813) (lf 1144016570873266234) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561655931012) (lf 8043735273822407524396) (lf 116561655931012) (lf 116561655931012)) (node (lf 1810593) (lf 91270270533670) (lf 1810593) (lf 1810593)) (node (lf 3326245) (lf 891820483057057812) (lf 3326245) (lf 3326245))) (node (node (lf 11068316686594672459788) (lf 7600833256674315042832) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493458444) (lf 9372026952319524274228) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574799) (lf 7231754255613330292744) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424599) (lf 1098969576328544294) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 40133852274697) (lf 3211625) (lf 107759522054194) (lf 40133852274697)) (node (lf 96768768655502) (lf 7822239221555506102288) (lf 96768768655502) (lf 96768768655502)) (node (lf 43435743043599) (lf 8855419042361449857082) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255365235) (lf 74774172827656) (lf 8255365235) (lf 8255365235))) (node (node (lf 113810124955787) (lf 837759151089598488) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974287311014) (lf 9371729701549977747484) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384967) (lf 1157532865501102088) (lf 14564384967) (lf 14564384967)) (node (lf 2056315) (lf 1125976880844013580) (lf 2056315) (lf 2056315))) (node (node (lf 102265185861770) (lf 819750800632234030) (lf 102265185861770) (lf 102265185861770)) (node (lf 12819325103) (lf 8855364989270316662824) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 90170758299668) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 9076680867865308987406) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 1117009266760155220) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 8855274920576303972398) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 891820487016497220) (lf 1908841) (lf 1908841)) (node (lf 3326259) (lf 1108013059601661972) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900803498022609028) (lf 3211639) (lf 1099005860212703282) (lf 900803498022609028)) (node (lf 11879702697) (lf 6346382606463792283672) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378695822) (lf 9298140907827865796680) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138555110105300) (lf 7305658325498614562824) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 82209907429036952849055752) (lf 837759151358033948) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 7379481342685233922078) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 141296639574028) (lf 5973401625) (lf 5973401625)) (node (lf 140204578791643) (lf 9002920912068589207564) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1288063580436160526) (lf 927840490224205876) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 1564857) (lf 7600842279266732589100) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 90170758414372) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 9224480000436622770190) (lf 3408145) (lf 3408145))) (node (node (lf 128104447402149) (lf 7822104113566684741648) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 9298086850338686091310) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621465768) (lf 108862456578118) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3195205) (lf 891802890870865956) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1207006484530167821) (lf 3506557) (lf 9076897070334237114436) (lf 1207006484530167821)) (node (lf 7718002739) (lf 7527055291976643887128) (lf 7718002739) (lf 7718002739)) (node (lf 14027448465) (lf 9372062995410194464846) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 8560181037701221892104) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3556974613) (lf 900809546275553310) (lf 3556974613) (lf 3556974613)) (node (lf 1548349) (lf 6862972514117985091624) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1157552656979132428) (lf 16711884953) (lf 16711884953)) (node (lf 16980599005) (lf 1107963581577723918) (lf 16980599005) (lf 16980599005))) (node (node (lf 1319071) (lf 1116992774085738550) (lf 1319071) (lf 1319071)) (node (lf 46734412161093) (lf 9371846803936382615596) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 91262820859937) (lf 761945) (lf 761945)) (node (lf 3522845) (lf 91266847391764) (lf 3522845) (lf 3522845))) (node (node (lf 8560118009301034107016) (lf 6641584550441164013584) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1053962173398221003) (lf 7896026217641687826484) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16980467917) (lf 1157562558757945448) (lf 16980467917) (lf 16980467917)) (node (lf 3244363) (lf 9076707901557701165092) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7527046286980976582794) (lf 900809545336029200) (lf 1126010965705211978) (lf 7527046286980976582794)) (node (lf 1098981675520925860) (lf 9372026936926361485336) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230532) (lf 141302814277665) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955258445950812216) (lf 6124958620587021942796) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 963862690173468712) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 7822239234749645635624) (lf 16980091061) (lf 16980091061)) (node (lf 2056411) (lf 882794047180668942) (lf 2056411) (lf 2056411)) (node (lf 1153061709118619870) (lf 8560036925811680657422) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 810742502202319010) (lf 981894680869027912) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1468220762757857351) (lf 9372080991117006307372) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105553) (lf 1157562554328760358) (lf 2105553) (lf 2105553)) (node (lf 3260711) (lf 1098986069003108372) (lf 3260711) (lf 3260711))) (node (node (lf 11611185293) (lf 9371720687753653223440) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 9150422830154240180278) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584177088541573166) (lf 6051171642093026263048) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3539291) (lf 882796793812254758) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 1335435) (lf 3473761) (lf 9224281855247157641254) (lf 1335435)) (node (lf 7449485359) (lf 7600842263873569800208) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849485) (lf 9371864823832450269238) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913457) (lf 639585921259388936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43432789811215) (lf 1080953530431176720) (lf 1108013059601711208) (lf 43432789811215)) (node (lf 1499191) (lf 7379454319987958022172) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 725157614459142152) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554745) (lf 9076437672385918910476) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416393353) (lf 1144006675268616232) (lf 12416393353) (lf 12416393353)) (node (lf 4228341815) (lf 7527172394363048755240) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 909815644944941070) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 882783596854001678) (lf 1056895) (lf 1056895))) (node (node (lf 30239724216359) (lf 1080976071694614604) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486189767) (lf 9371756733043346669614) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 111055640870945) (lf 1925351) (lf 1925351)) (node (lf 3506473) (lf 108859033698324) (lf 3506473) (lf 3506473)))) (node (node (node (lf 84122371432581) (lf 3309935) (lf 1044943972181000242) (lf 84122371432581)) (node (lf 3288719405) (lf 7822320286348798918672) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 9372062984415078187066) (lf 61028197523471) (lf 61028197523471)) (node (lf 64329148440629) (lf 738665109035188232) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 927837190414786698) (lf 981874339165716504) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639543) (lf 7822320292945868685340) (lf 8120639543) (lf 8120639543)) (node (lf 16577650887) (lf 1044923633363648520) (lf 16577650887) (lf 16577650887)) (node (lf 68727732068443) (lf 747674507313201164) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 33537050976269) (lf 954858789453594670) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325175) (lf 9371900844932887904296) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 107762944606228) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 8560199055398266290190) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174537) (lf 1117024659922944112) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 7822320302841473335342) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361844068098120) (lf 1157552660737228868) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391803) (lf 1108019656671526932) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155211) (lf 3449251) (lf 137447141654578) (lf 1155211)) (node (lf 16174686381) (lf 7527028270378879615000) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 9372081006510169096264) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 882780298319118344) (lf 2023543) (lf 2023543))) (node (node (lf 114908697043081) (lf 981874339434151964) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 9150485867354883948574) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 76969169657868) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 9076897039547911536652) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1302671) (lf 1116991674574110772) (lf 1302671) (lf 1302671)) (node (lf 1548465) (lf 7379508371979579588652) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 1157533966891794468) (lf 14967038159) (lf 14967038159)) (node (lf 3424531) (lf 909817289648668692) (lf 3424531) (lf 3424531))) (node (node (lf 128104447402121) (lf 6641530507245635469328) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 9371909855430677545006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255299691) (lf 1044946175029739594) (lf 8255299691) (lf 8255299691)) (node (lf 3211591) (lf 1107975676205875236) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95117487743109) (lf 3473791) (lf 9002920943954426413126) (lf 95117487743109)) (node (lf 29140480991253) (lf 7379517368183718068248) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 9372026971011221946454) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371723990) (lf 9002920909869565952008) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 46731190542357) (lf 1134996726899245086) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 7895990182247599030312) (lf 4094074909) (lf 4094074909)) (node (lf 14832853195) (lf 1157562552583929868) (lf 14832853195) (lf 14832853195)) (node (lf 2089087) (lf 7305649321597894688782) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 927843788759089210) (lf 1368227) (lf 1368227)) (node (lf 178126521466949) (lf 8855355984270085161004) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827033) (lf 882796795087323174) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 108856349179924) (lf 3490079) (lf 3490079))) (node (node (lf 163834346553390) (lf 7895963147455695224848) (lf 163834346553390) (lf 163834346553390)) (node (lf 1679437) (lf 7896107282434980642868) (lf 1679437) (lf 1679437)) (node (lf 16980222125) (lf 1157562559563251828) (lf 16980222125) (lf 16980222125)) (node (lf 3440973) (lf 1125990074984284196) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 13221568645) (lf 3162467) (lf 1107976775717994534) (lf 13221568645)) (node (lf 7449600047) (lf 7379508356586416799760) (lf 7449600047) (lf 7449600047)) (node (lf 14027432077) (lf 9372062982216054931510) (lf 14027432077) (lf 14027432077)) (node (lf 16175145169) (lf 738665108095533064) (lf 16175145169) (lf 16175145169))) (node (node (lf 1216014782356914191) (lf 734172511369134104) (lf 1126034055449444462) (lf 1216014782356914191)) (node (lf 11437512784544570728498) (lf 6420241642551826022428) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1098999269854716100) (lf 738665108095639560) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905641238713) (lf 882782497342128140) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698143901) (lf 837764099630121004) (lf 14698143901) (lf 14698143901)) (node (lf 4228309039) (lf 9371846801737359360040) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 88520216395790) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 78072707956750) (lf 2105599) (lf 2105599))) (node (node (lf 161631833538599) (lf 954876381639639118) (lf 161631833538599) (lf 161631833538599)) (node (lf 126458200129735) (lf 7600878309163263246382) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577798375) (lf 127554154201138) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 1044946171204288532) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110511187370117) (lf 3441009) (lf 1126008766681628722) (lf 110511187370117)) (node (lf 3288703017) (lf 9371864802941729341456) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 9150512912042392404040) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 8560027915313891016712) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 1144003925751349272) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 9371873816738053865500) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 1157559253780561928) (lf 14967038151) (lf 14967038151)) (node (lf 69827243696187) (lf 1044912086343630860) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 10478164998020239958028) (lf 1116988376039227438) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9371806279240076607646) (lf 9371927866530652176424) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604059) (lf 141300800765972) (lf 8523604059) (lf 8523604059)) (node (lf 3293453) (lf 1044913186258354190) (lf 3293453) (lf 3293453))) (node (node (lf 57727112224777) (lf 1144052854756982908) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 7822338317239982850094) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 1157559257807093828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 7231871364596804927524) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1663115) (lf 3219847) (lf 8560181070686570725444) (lf 1663115)) (node (lf 8855234388183685070992) (lf 6641602569237720039448) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448785) (lf 9372026965513663807564) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 74774173073416) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674566190327676371080) (lf 1144003926019784732) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8254890043) (lf 6641602578033813061672) (lf 8254890043) (lf 8254890043)) (node (lf 16711885015) (lf 882794047046451212) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084829) (lf 78068681179150) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14966841503) (lf 900819991971561526) (lf 14966841503) (lf 14966841503)) (node (lf 1515681) (lf 7379517379178834346028) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 1157552658589745188) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 1107975676205760532) (lf 3490073) (lf 3490073))) (node (node (lf 128104984289417) (lf 9371648630159615164432) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663051) (lf 9298239972726016966702) (lf 1663051) (lf 1663051)) (node (lf 1007723) (lf 1098989370558283850) (lf 1007723) (lf 1007723)) (node (lf 3342663) (lf 9076680879959936892964) (lf 3342663) (lf 3342663)))) (node (node (node (lf 95118293049477) (lf 734173610343907344) (lf 1098987168515080262) (lf 95118293049477)) (node (lf 64324987297813) (lf 7600959361861928157208) (lf 64324987297813) (lf 64324987297813)) (node (lf 14631485652) (lf 9298276025712291807322) (lf 14631485652) (lf 14631485652)) (node (lf 1144050110474928310) (lf 9076842994153359736840) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14429708441) (lf 810740302842593320) (lf 14429708441) (lf 14429708441)) (node (lf 8389107741) (lf 7379508369780556333096) (lf 8389107741) (lf 8389107741)) (node (lf 14967070923) (lf 738668412871671822) (lf 14967070923) (lf 14967070923)) (node (lf 69827243663423) (lf 9002749776382260445198) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 160531650773029) (lf 1080966176089964602) (lf 160531650773029) (lf 160531650773029)) (node (lf 117111747289221) (lf 9298086849239174463532) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810649) (lf 1157536166049300518) (lf 1810649) (lf 1810649)) (node (lf 3227941) (lf 134148203626516) (lf 3227941) (lf 3227941))) (node (node (lf 3020201997) (lf 6715389541134645952528) (lf 3020201997) (lf 3020201997)) (node (lf 51132458688525) (lf 9371864822732938641460) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554170245292) (lf 6051162634893771505672) (lf 138554170245292) (lf 138554170245292)) (node (lf 3391829) (lf 909818389160411174) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 882795696314450053) (lf 3309923) (lf 891820483057057842) (lf 882795696314450053)) (node (lf 105015105872015) (lf 9371756716550672252944) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 9371864826031473524794) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 891787497707831304) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938927759) (lf 783715955561054232) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292327) (lf 9371720694350722990108) (lf 12819292327) (lf 12819292327)) (node (lf 16577667287) (lf 88519813251080) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812229816) (lf 76973196083212) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698143883) (lf 1080958479508570156) (lf 14698143883) (lf 14698143883)) (node (lf 8523341871) (lf 8043699242826365239336) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 1107974028549603342) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 8560172033800502018062) (lf 3219847) (lf 3219847))) (node (node (lf 1035923583082487970) (lf 1135020366734786638) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 48933166964805) (lf 9371765740242601426990) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 141303753916466) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 1126010965704917012) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110512261177481) (lf 3539313) (lf 1107996566926999602) (lf 110512261177481)) (node (lf 7583703081) (lf 9372026932528314974224) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 8855401035659521736776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 9224110701968642834440) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907356971112272592904) (lf 783715955829489692) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 9372080982320913285148) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 1157503178955145228) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140443) (lf 1125976880844259340) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14832607389) (lf 837768497676632116) (lf 14832607389) (lf 14832607389)) (node (lf 499769) (lf 9372080988917983051816) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 141303753916436) (lf 6376054815) (lf 6376054815)) (node (lf 3293455) (lf 1125977980356378638) (lf 3293455) (lf 3293455))) (node (node (lf 97318121824421) (lf 6641512492847125954576) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 8043708253324154880046) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 1157536168196784198) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522881) (lf 747687705479266340) (lf 3522881) (lf 3522881)))) (node (node (node (lf 42334217707533) (lf 3391869) (lf 909834884250943556) (lf 42334217707533)) (node (lf 7717953587) (lf 7895981166252251250712) (lf 7717953587) (lf 7717953587)) (node (lf 14027448525) (lf 9150666037728258162766) (lf 14027448525) (lf 14027448525)) (node (lf 13798732086116386258998) (lf 7453367386077380771848) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 417813) (lf 810737553727979550) (lf 417813) (lf 417813)) (node (lf 16845873339) (lf 7895981175048344272936) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 1157533965281181708) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498824769596) (lf 1044913185855012878) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270365) (lf 963870386754863158) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 7527172396562072010796) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 1157560355171254308) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 891803990382395412) (lf 3440925) (lf 3440925))) (node (node (lf 8560081976655523119240) (lf 7526983229984559317008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1486246157188972619) (lf 7379517383576880857140) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16846250187) (lf 141302814326888) (lf 16846250187) (lf 16846250187)) (node (lf 3539273) (lf 891802893555384356) (lf 3539273) (lf 3539273)))) (node (node (node (lf 6346382602072256233604) (lf 810737552788455440) (lf 9076843030437243453514) (lf 6346382602072256233604)) (node (lf 134702591025317) (lf 9371846792941266337816) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 9372081032898448162936) (lf 1744981) (lf 1744981)) (node (lf 66528440393785) (lf 1125974681821495304) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14362591384) (lf 918826693899681832) (lf 14362591384) (lf 14362591384)) (node (lf 16980091067) (lf 9371756729744811786280) (lf 16980091067) (lf 16980091067)) (node (lf 16846151899) (lf 88520215904270) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711701987074490430) (lf 7231871352502177021966) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 95119098552453) (lf 918844286085726280) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561924366468) (lf 9371900847131911159852) (lf 116561924366468) (lf 116561924366468)) (node (lf 1777873) (lf 141298385141798) (lf 1777873) (lf 1777873)) (node (lf 3162407) (lf 909834881834975252) (lf 3162407) (lf 3162407))) (node (node (lf 11879686309) (lf 7822194185559232315408) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493409292) (lf 9372080995515052818484) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826572574767) (lf 7305541231908302716936) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359067) (lf 1107976775717503014) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 40134926016521) (lf 3309929) (lf 1098986069003108402) (lf 40134926016521)) (node (lf 104465417232526) (lf 9371765723749927010320) (lf 104465417232526) (lf 104465417232526)) (node (lf 61029271330891) (lf 9150566947541339553850) (lf 61029271330891) (lf 61029271330891)) (node (lf 7986896947) (lf 1098953083653881864) (lf 7986896947) (lf 7986896947))) (node (node (lf 113811198697611) (lf 900809545872900120) (lf 113811198697611) (lf 113811198697611)) (node (lf 1515577) (lf 7379508363183486566428) (lf 1515577) (lf 1515577)) (node (lf 16577667287) (lf 891801246032773128) (lf 16577667287) (lf 16577667287)) (node (lf 69827377979507) (lf 6125057699778824273932) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 119857371906186) (lf 837765199141748782) (lf 119857371906186) (lf 119857371906186)) (node (lf 12819325087) (lf 9150512894450206359592) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 141298250317844) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 9224254820455253835790) (lf 3416479) (lf 3416479))) (node (node (lf 26940786663461) (lf 1135023665269669972) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 9150422825756193669166) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 1157533969039278148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 1126027458379579412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294115631236) (lf 3252619) (lf 1108013059601662002) (lf 900812294115631236)) (node (lf 11879702673) (lf 7379400274593406222360) (lf 11879702673) (lf 11879702673)) (node (lf 999912930287337614) (lf 9371927884122838220872) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138555110105268) (lf 7453232278088559411208) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 79724190736521) (lf 900809546141335580) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622745) (lf 7379508364282998194206) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 738678858970333196) (lf 5973385289) (lf 5973385289)) (node (lf 140204578660539) (lf 9076707888363561631756) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1288081172622204942) (lf 954862087988478004) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 1564849) (lf 7822203208151649861676) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 882795691481792545) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 747687700647411732) (lf 3440913) (lf 3440913))) (node (node (lf 97318121824393) (lf 7895891089861657165840) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 9371873826633658515502) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110232232) (lf 141300532625478) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227973) (lf 909817289648783396) (lf 3227973) (lf 3227973)))) (node (node (node (lf 95117487743115) (lf 3539325) (lf 9224471022924181962820) (lf 95117487743115)) (node (lf 11289920815357227335731) (lf 7600842268271616311320) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14027432137) (lf 9372081009808703979598) (lf 14027432137) (lf 14027432137)) (node (lf 136905775440087) (lf 891787500392595464) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5704458261) (lf 927831144039825438) (lf 5704458261) (lf 5704458261)) (node (lf 4094124085) (lf 7379481348182792060968) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 141296640311308) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 1125977980355641358) (lf 16980598973) (lf 16980598973))) (node (node (lf 1319069) (lf 1135007172595253302) (lf 1319069) (lf 1319069)) (node (lf 1459212463857270853) (lf 7600977387255553949740) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761937) (lf 91270270042150) (lf 761937) (lf 761937)) (node (lf 3359007) (lf 1098969576328445972) (lf 3359007) (lf 3359007))) (node (node (lf 3959808045) (lf 7379454313390888255504) (lf 3959808045) (lf 3959808045)) (node (lf 981897982156300426) (lf 9371765743541136310324) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15772262573) (lf 141303619682414) (lf 15772262573) (lf 15772262573)) (node (lf 3293515) (lf 1044925280886259748) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7527046286980775231620) (lf 918823943845543952) (lf 9076897073632771997770) (lf 7527046286980775231620)) (node (lf 134153036562613) (lf 9372080980121890029592) (lf 134153036562613) (lf 134153036562613)) (node (lf 12544308438262711230484) (lf 141303753916449) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955258445145505848) (lf 639588116256112652) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092846089) (lf 981877088682983464) (lf 48932092846089) (lf 48932092846089)) (node (lf 12684992669) (lf 9371765736944066543656) (lf 12684992669) (lf 12684992669)) (node (lf 16846119115) (lf 882783600947789838) (lf 16846119115) (lf 16846119115)) (node (lf 9445881521099733975230) (lf 747675610851360782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 774711505958748292) (lf 1080973872671359048) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 179225630408775) (lf 7379508373079091216430) (lf 179225630408775) (lf 179225630408775)) (node (lf 1712289) (lf 107756703334433) (lf 1712289) (lf 1712289)) (node (lf 3309863) (lf 1107993268392067092) (lf 3309863) (lf 3309863))) (node (node (lf 12684992653) (lf 6641611572038928285712) (lf 12684992653) (lf 12684992653)) (node (lf 121509793849541) (lf 9371783759039157452854) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503521126143666798638) (lf 6124958618387998687240) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3318163) (lf 8560181054193896308774) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 10872766596) (lf 3490145) (lf 1044926380397887526) (lf 10872766596)) (node (lf 61026184060967) (lf 7822203192758487072784) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980237) (lf 9371873831031705026614) (lf 13758980237) (lf 13758980237)) (node (lf 13577380161132323012656) (lf 9002650693891923230728) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43433863553039) (lf 1116982327450206224) (lf 1126027458379628648) (lf 43433863553039)) (node (lf 34638307680295) (lf 7527028272577902870556) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443482325) (lf 1157503178686709768) (lf 16443482325) (lf 16443482325)) (node (lf 136905775456441) (lf 738667307118788620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877001) (lf 783720904101576748) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 7600959370658021179432) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 1157536164438687758) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 891790796242960398) (lf 1056893) (lf 1056893))) (node (node (lf 1324087980348211239) (lf 1117004868713644108) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023060679) (lf 6863008546213539004462) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 111061479538738) (lf 1892515) (lf 1892515)) (node (lf 3522857) (lf 1098987168514752532) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 108859033698354) (lf 92918464454789)) (node (lf 3288719401) (lf 7896107262643771342864) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465358) (lf 7822338331533634011208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867093) (lf 7231862342004387381256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837191354318991) (lf 1080953530968047640) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639465) (lf 7822338307344378200092) (lf 3825639465) (lf 3825639465)) (node (lf 1761479) (lf 1157552656710696968) (lf 1761479) (lf 1761479)) (node (lf 68727732068411) (lf 882782497342373900) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 10478020867438799912972) (lf 963865988708352046) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819226783) (lf 8855401018067335692328) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 108862456250388) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 909805197436993550) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241161) (lf 1144046257687216240) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 8855337970971087274030) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551554600) (lf 107759522054177) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473723) (lf 1126034055449444372) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13624254603) (lf 3473785) (lf 1108019656671526962) (lf 13624254603)) (node (lf 11879653521) (lf 7822176175558769311768) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 9371873843126332932172) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 891787497708077064) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114910844559501) (lf 1080953531236483100) (lf 114910844559501) (lf 114910844559501)) (node (lf 9150418326558640242840) (lf 9298059819944828796958) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 88520081686540) (lf 8120901657) (lf 8120901657)) (node (lf 1135045110511911098) (lf 9224479999337111142412) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1564831) (lf 1135006073083625524) (lf 1564831) (lf 1564831)) (node (lf 1548449) (lf 7527082324569524437036) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 909817295487451172) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 1044925280483049492) (lf 3408153) (lf 3408153))) (node (node (lf 97318121808009) (lf 7379400270195359711248) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262138234951729288) (lf 9298140893534214635566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 1157552661139882058) (lf 7449960523) (lf 7449960523)) (node (lf 3227975) (lf 1125990074983792676) (lf 3227975) (lf 3227975)))) (node (node (node (lf 95118293082253) (lf 3539327) (lf 9076707920249398837318) (lf 95118293082253)) (node (lf 64324987412517) (lf 9371765728147973521432) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 9372081014206750490710) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371723958) (lf 9224281838754483224584) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 46732801155093) (lf 1144003926154002462) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107765) (lf 8855220874082240544808) (lf 8389107765) (lf 8389107765)) (node (lf 16846135515) (lf 88520215658510) (lf 16846135515) (lf 16846135515)) (node (lf 69827243729007) (lf 7453223274187839537166) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1351717) (lf 954865386523361338) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 9371864818334892130348) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 1157532867514368038) (lf 1827025) (lf 1827025)) (node (lf 3522847) (lf 111055640870932) (lf 3522847) (lf 3522847))) (node (node (lf 1417261) (lf 9371702673355143708688) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 9371846808334429126708) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573144268) (lf 1157562559697469558) (lf 138554573144268) (lf 138554573144268)) (node (lf 3457357) (lf 9224480012531250675748) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 11074117765) (lf 3195235) (lf 1125991174495911974) (lf 11074117765)) (node (lf 7449468943) (lf 7527082309176361648144) (lf 7449468943) (lf 7449468943)) (node (lf 13758931085) (lf 9372080996614564446262) (lf 13758931085) (lf 13758931085)) (node (lf 16175145137) (lf 747672307484491784) (lf 16175145137) (lf 16175145137))) (node (node (lf 1216014783430656015) (lf 734173610880778264) (lf 1126035154961088622) (lf 1216014783430656015)) (node (lf 11437512784544570728486) (lf 6641602571436743295004) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1761367) (lf 738678858701897736) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 891789696731086860) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550643851) (lf 900814494413422636) (lf 12550643851) (lf 12550643851)) (node (lf 4228309023) (lf 7600977385056530694184) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 141296774529038) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 1098956382189010958) (lf 2105597) (lf 2105597))) (node (node (lf 100617059377319) (lf 981897979403911246) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200178887) (lf 7822239238048180518958) (lf 126458200178887) (lf 126458200178887)) (node (lf 15638257863) (lf 141302814277682) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 111058056986644) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261111941) (lf 3457393) (lf 1044946171204288562) (lf 110512261111941)) (node (lf 3288702993) (lf 9371873810140984098832) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 9298086864632337252424) (lf 122609439694991) (lf 122609439694991)) (node (lf 13724936103172250681396) (lf 738665113061720072) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 26939175854093) (lf 734173611149213724) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 9298113862040845713436) (lf 8120639529) (lf 8120639529)) (node (lf 16577716439) (lf 1157560353292206088) (lf 16577716439) (lf 16577716439)) (node (lf 69827243499579) (lf 76973196328972) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736230924) (lf 1135002774548742190) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516157) (lf 9150666016837537234984) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 141302814277652) (lf 6376087583) (lf 6376087583)) (node (lf 3326221) (lf 9076842997451894620174) (lf 3326221) (lf 3326221))) (node (node (lf 89462576903014139050622984) (lf 6198790635077291409424) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107132035271) (lf 8855355985369596788782) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 1157560357318737988) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440961) (lf 7305658340891777351716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155085) (lf 3244411) (lf 891820485741428804) (lf 1155085)) (node (lf 32439284441139) (lf 7379472332187444281368) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 9372062994310682837068) (lf 7583965257) (lf 7583965257)) (node (lf 13798732086666477846614) (lf 1098953083654127624) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 7674638256168252850316) (lf 756694358199435294) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8254906427) (lf 7379472340983537303592) (lf 8254906427) (lf 8254906427)) (node (lf 14564384921) (lf 882782501436162060) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084797) (lf 882783596853755918) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12819095695) (lf 918834390481076278) (lf 12819095695) (lf 12819095695)) (node (lf 2105529) (lf 7527091331768779194412) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 90170758905892) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 1125990074983677972) (lf 3522841) (lf 3522841))) (node (node (lf 128105521160329) (lf 6198817656675055681552) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033081294923) (lf 9372026949020989390894) (lf 50033081294923) (lf 50033081294923)) (node (lf 876619) (lf 1157559258209747018) (lf 876619) (lf 876619)) (node (lf 3424585) (lf 9224254832549881741348) (lf 3424585) (lf 3424585)))) (node (node (node (lf 112710479093893) (lf 756694357259911184) (lf 1107994367904038982) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 7822320290746845429784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1753300) (lf 9372063002007264231514) (lf 1753300) (lf 1753300)) (node (lf 2039929) (lf 9224416946743304585224) (lf 2039929) (lf 2039929))) (node (node (lf 14429905049) (lf 819747502097350696) (lf 14429905049) (lf 14429905049)) (node (lf 12685107381) (lf 7527082322370501181480) (lf 12685107381) (lf 12685107381)) (node (lf 16846151899) (lf 747686058359308302) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634747966) (lf 9076536752677232869390) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 160532187643941) (lf 1116994973108994106) (lf 160532187643941) (lf 160532187643941)) (node (lf 116561924391109) (lf 9371873825534146887724) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810641) (lf 1157552658723962918) (lf 1810641) (lf 1810641)) (node (lf 3260709) (lf 135247849472020) (lf 3260709) (lf 3260709))) (node (node (lf 4094009357) (lf 7379472327789397770256) (lf 4094009357) (lf 4094009357)) (node (lf 44535388872717) (lf 9371873829932193398836) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554572898476) (lf 6124949611188743929864) (lf 138554572898476) (lf 138554572898476)) (node (lf 3424597) (lf 1044926379994791974) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1122313) (lf 3342691) (lf 909834881834975282) (lf 1122313)) (node (lf 855780697969049742) (lf 7379517363785671557136) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523139655) (lf 8855364999165921312826) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255348851) (lf 909801896485748744) (lf 8255348851) (lf 8255348851))) (node (node (lf 113810124972175) (lf 810737553325326360) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577454263) (lf 7379481341585722294300) (lf 16577454263) (lf 16577454263)) (node (lf 1777879) (lf 882794046778015752) (lf 1777879) (lf 1777879)) (node (lf 9445854497302006923448) (lf 1098955282677137420) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698373279) (lf 1116987276527599660) (lf 14698373279) (lf 14698373279)) (node (lf 8523341855) (lf 9371864816135868874792) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 1157560353694859278) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 882783599672721422) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981128999074) (lf 1144027565989544014) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259987013) (lf 7600896323561772761134) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 141304022384690) (lf 15503777959) (lf 15503777959)) (node (lf 3506477) (lf 127550731649044) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110512261243017) (lf 3178869) (lf 1126010965704917042) (lf 110512261243017)) (node (lf 7583703057) (lf 9372062961325334003728) (lf 7583703057) (lf 7583703057)) (node (lf 936862535504150670) (lf 9150548940839411433544) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641074869) (lf 747672308289945608) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849072140) (lf 810737553593761820) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 7379454321087469649950) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 88520081440780) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140411) (lf 8560199054298754662412) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 990895282853224588) (lf 900818892459933748) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 7379481350381815316524) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 747687700647411745) (lf 8523604047) (lf 8523604047)) (node (lf 3326223) (lf 9076897040647423164430) (lf 3326223) (lf 3326223))) (node (node (lf 101716168335525) (lf 7379382255796850196496) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 8855364992568851546158) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 1044943976006484038) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 9224119724561060380708) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 1044942873072304196) (lf 42334217805837)) (node (lf 3959873587) (lf 9371720692151699734552) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 9298239990318203011150) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672231) (lf 8560172030501967134728) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 18388238356) (lf 819744752982736926) (lf 18388238356) (lf 18388238356)) (node (lf 16845889723) (lf 9371720700947792756776) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 909815644810723340) (lf 16711885001) (lf 16711885001)) (node (lf 16980599029) (lf 78072707710990) (lf 16980599029) (lf 16980599029))) (node (node (lf 270361) (lf 981884785264377910) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 7822320301741961707564) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056863) (lf 1125990077601628196) (lf 1056863) (lf 1056863)) (node (lf 3473693) (lf 909818389160312852) (lf 3473693) (lf 3473693))) (node (node (lf 8560118005452542083208) (lf 7822131135164449013776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120410416455883) (lf 7527091336166825705524) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980517099) (lf 1157559260223012968) (lf 16980517099) (lf 16980517099)) (node (lf 3162443) (lf 9002902910864219226148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7526974222789667537028) (lf 819744752043212816) (lf 1098989367538335818) (lf 7526974222789667537028)) (node (lf 134702859460773) (lf 9371864807339775852568) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327672045637) (lf 88520082333708) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077785) (lf 9224479997138087886856) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14362787992) (lf 927833893154439208) (lf 14362787992) (lf 14362787992)) (node (lf 12685058221) (lf 7379517376979811090472) (lf 12685058221) (lf 12685058221)) (node (lf 16846119115) (lf 78073983025166) (lf 16846119115) (lf 16846119115)) (node (lf 140204578889951) (lf 7305658328797149446158) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 99517145063557) (lf 927851485340483656) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 1157559255793827878) (lf 2105561) (lf 2105561)) (node (lf 3211559) (lf 1044942872669356052) (lf 3211559) (lf 3211559))) (node (node (lf 11879686285) (lf 7895981161854204739600) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 7600896327959819272246) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856700463) (lf 8559919828922833928200) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391835) (lf 1125991174495420454) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 40134926082057) (lf 3211631) (lf 1107993268392067122) (lf 40134926082057)) (node (lf 855780697969049742) (lf 7822257235954015617040) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534031) (lf 9298239979323086733370) (lf 52232104534031) (lf 52232104534031)) (node (lf 8255332403) (lf 1107960283042840584) (lf 8255332403) (lf 8255332403))) (node (node (lf 113811198828687) (lf 918823944382414872) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 7527082315773431414812) (lf 3825655861) (lf 3825655861)) (node (lf 14967038151) (lf 1157533965012746248) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979499) (lf 738667308058443788) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 119859250970780) (lf 900815593925050414) (lf 119859250970780) (lf 119859250970780)) (node (lf 17114325179) (lf 9371873823335123632168) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 91270269943828) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 8560181040999756775438) (lf 3449251) (lf 3449251))) (node (node (lf 31338833174565) (lf 1117010366271782998) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 9297996778346138517550) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 1157536168062566468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 134148204118036) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294652502148) (lf 3277175) (lf 1126027458379579442) (lf 900812294652502148)) (node (lf 16174686383) (lf 7379409281792660979736) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 9372026963314640552008) (lf 1712209) (lf 1712209)) (node (lf 1135043461982617780) (lf 8560036922513145774088) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 114908697059469) (lf 918823944650850332) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622837) (lf 7527082316872943042590) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 1157515273583230988) (lf 8120901717) (lf 8120901717)) (node (lf 138004481663163) (lf 9224281840953506480140) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1288081174635479071) (lf 963869287243235380) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1564833) (lf 8855220876281263800364) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 882795695575695396) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 90163309215764) (lf 3457297) (lf 3457297))) (node (node (lf 128104984289447) (lf 9371630615761105649680) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 9371900848231422787630) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129196200) (lf 1157559257941311558) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293509) (lf 1044925280483164196) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112709673787531) (lf 3359103) (lf 9224480030123436720196) (lf 112709673787531)) (node (lf 1482805) (lf 7379508360984463310872) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 9372026969911710318676) (lf 16174948557) (lf 16174948557)) (node (lf 136905775440055) (lf 9002902895471056437256) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3557007381) (lf 954852741804097566) (lf 3557007381) (lf 3557007381)) (node (lf 4094124061) (lf 7527055300772736909352) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195851) (lf 1157559254048997388) (lf 67626341195851) (lf 67626341195851)) (node (lf 16980549853) (lf 6125057700878335901710) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319065) (lf 1144014371850010678) (lf 1319065) (lf 1319065)) (node (lf 1459212463857270853) (lf 7822338316140471222316) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729169) (lf 91268122558502) (lf 729169) (lf 729169)) (node (lf 3408159) (lf 1107976775717404692) (lf 3408159) (lf 3408159))) (node (node (lf 1342130966965370924) (lf 7527028265980833103888) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1053955576194228362) (lf 7527172400960118521908) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16980517069) (lf 141303753916526) (lf 16980517069) (lf 16980517069)) (node (lf 3342667) (lf 9076843009546522525732) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7527046286980976582788) (lf 927831143100301328) (lf 9224471026222716846154) (lf 7527046286980976582788)) (node (lf 134152768102564) (lf 6346391615862070296604) (lf 134152768102564) (lf 134152768102564)) (node (lf 102762974726248130400518164) (lf 725156514947497992) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955257345633878072) (lf 7231763265011608305676) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774804) (lf 1080956280485314600) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091053) (lf 8043618178033072422952) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1157532865903755278) (lf 1810525) (lf 1810525)) (node (lf 1153061709118423230) (lf 9002758783581515202574) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 810740302977712260) (lf 1117002669690388552) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 179226167279687) (lf 7527082325669036064814) (lf 179226167279687) (lf 179226167279687)) (node (lf 9445732885817342951584) (lf 107762944606258) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326247) (lf 1126007667169984532) (lf 3326247) (lf 3326247))) (node (node (lf 846773498580074636) (lf 6715398548333900709904) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13758980293) (lf 7527172402059630149686) (lf 13758980293) (lf 13758980293)) (node (lf 13503584176538449985582) (lf 639585917232857096) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375457) (lf 891803993067012134) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p34104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c1a491c30f26188413e4bfd9a6a19c469747958ba6161438987110e1e15ec2dd85b902e646242f74793a1fa059c2e885d30b0a1c343898c0b0e1e303c381857b0aee013c0fd8b530bde2ff411882eb03e6103c3c987950e3a1c8441588590daa1574303860b180e166c86083caa1fb470c2e885d30b0a1c343888c0d0e26302c3878c0f0e0615ec2b88355069204dc550851305da1b5442a871d105643f431d8bfd231217bc602817308962bf411a859f0c15470e3868711181a1c3c6078bdd0c7a18a48e190fc97fb1c341a0834905b22ff43888c0d0e26302c60085b90b3a47166c782d11bb5470e027870d0e2230343898c0b0e1e303c38185770ae247040b381fb16a617bc11882eb03e6103c3ca848d0e42302442c86270a161b528e0c70d0e2230343878c0f069e0d241418bdd0c5246e66a991b91a6546fe1b091bd8b061ee48dbc84b101946d6389870f0af615c400985e90bde174c2094c078e1a1c4c605857b0ad20d4c1a0821d08722e542fb8c06a1fb1c341a4857106aa04dc550895f0af615a469991b721fa46d40038dbf0092013468984351b9e106c60351bb84fa2f728dac70d12be15c41aa834f069234cc09b8aa1236a001c87e8d5305062f748dcc2651b2543f6386857706aa0d3c87e800b181204240728a66a36f337c3868353069246e46a951b599be1c344af857b06aa0d4c1a491b70092165c06791b5032e28740dc805103fe2d4a8dcc1ff03da2d4a8d9c70d12be46cc00391b79aee1c341a983410092344c10b8209172946d6689870d0af60d541a98cad01a202b450e51b38e1a15dc2b88355069e0d248d9800b21fa003c0848d33026e302453380e5154146ce6c9870d069e0d246a9827b17ba46c61328d32a35f370c20c8de0a35b012409151ab828a04728d4c045000d43961f590e4a34f15ec2bb801100120f2a8d2c3eb03da02b44f851a3831200843ba872790961c9a8d0c70f0e1a446627d86c08eff1dfc88c837ea33f129c1c7519d8092001a8cdc26d02e1466669880d51b21465e386854b0afd4656120817303a1464e38484b90a5215828c8d175025d043e0878006a2df011403c447f8ac245bc23f47ff8ac21bd48b287fea31b057428d918c90bf217c4308852a31f0574179831906ad42561a5833b2129463629f857ea317115c29f918722fe15fc1eb84d106e933466668cd106ad46261b3851d0825461e28a851706e9346e68e8d1b06ad46163d68336a14f160c85381e0a2ff115c8bf857e95832b04043808515752b0656080831745459e8b38336a30705cc0ed518182c605940e8517f875210d28bec04500e945ee392880aa2f31c143848b32a2ef1c7c42151758ac21d4c42b880095b32bf418a8ad8a2e73484093517190ae1e4a8b7c8010fdb215c3f648078e46201c2b0516d8aca10d23cbc50f03e60fd43cb87e990121fa28b5c29f0c9a45a619b86f522cf1eac8b2c86110bd1e7642b879ca2c709cc19b879d10ae1eb28b0c4d70d2d457e2e885eca2bb17442f54cbf84820bdc0b98cbd997e32f41ab515b84820bdc0b981fe9aaf355c6ac8356a2b304bc13987550f3f21143cf515782e6455617b827aa2a716442c5515185ee09041ab514f86ce0f2a8a6c5d10b1534863ac83370e461eca68fcd1f1a420d5a8a5c3d121c343840f147318e6221343ec48518ffa2142883c583220e06228a4c0910e661f1a8a3d09f0fb1451604887790e6720f439951438b1e3f7237ac7050de9450642b8752a27f1c2c304913d866e20bc41887b0a27720f442747eb905221843f551398e261c3c3868c5d0bea315a89bc6170b0544d6888837c8f971ff43e550b5891e03e238bc717216944ce10081e4a26308240f2512f82de44b687c877498c7010c87f47918e261c44631471b8e361e42895c79106c21c6c3e05129800e002c0ff51278b9e44961ea9123a1c20792890d0d906f9447e0c6911d8e361dfa88dc77f0702446638d87cca22f21343985115894e03e2889c7130e2216e42dd839103360df40c491118f961ff43be4c638b42168c631510f801a001a874d0e90b051f6e41e87da8ee71c6c3b9510d82e2442e87c8788a137172484d51098b06441e3bb884d101d4416108818ca207377c20c8dc0a2030e5c1be50ff8022001a861c7110e1a430a87ec5770ae2004c24650fb891218ea87cc84b0ed143de388870f069e0d2487ac2790c7943ce38c83d2a1e342943ed479990461e62877c0bd21db010c05250eb8c9a2f42874c81521cf437c1ea50e587a6438e86a8360a1c31e3c86fc7fd0fb91c663ee85830e32205284ec20b0e2a4272597c7130e221c345998b2f0bea2ba286ec41907aa436e1c090d9a16e1f6286bc3d306ca43563eb90d390961ee2868c7110e1a433e2528664a19b0a1433390cb9bbe0a246c850c983360622863c57b0aee15a41aa834f094e0e341c780f701f210e404d8007005a0422862c2850319430e25486648e2b1e2c38a8777031143060048589217f010c00350bd8c2a160a85dc583070242e640790b7909a1f1285ac78d03c542ce2c190a703c942c641e878ca15f1c5c856c8110b0542ae2538472a137426c854c583214f1e34852c83d1021428e0c690a18f16427e4268776a13b082c2e481e4a137082c0f250998416063284bc20b1ba942560b28216a127113c11a85a10c11) (ReplayFast.packedGroup 6 0xd4c1a080810412085c5e7521182ae040c05d91df8e92211439e472382ae212439191dea41f083c6ba47a190c21e82906c57b0ae20134209520b90924826404874ca40f08ac30552059ace36b41cb9097a12e35ba6d6cd69041636f26b3cdab0416359a656ccad073236b2901c04b000d47ae2d091eaa40336e46e384191ba947fe31482ab14ce156c33f51fd85da04ba8f2c7130e1a112c2208c5894cf18a45334c9ba3ca326c6ce839d1b4947be388870f0c7547b6389870d23da16748f751ed8e261c348f68c3ea3070d4c1a79182a3f71c4c388870f0b7216142f447218e421cfa3fdc7250ff547e6414875d90c21d728fbc10323a604ba41dc84d107547d60dc817ea3e7164c33350cf8e221c341a783410536164c867405d80ba001a8f2cc9b073e47928f8c047000d47be2d18b3082ff058c0bf51ed8b3e2c328f5c01d194d47a6387870d0e2231d43898c730af615dc1e58c450b3a006c65351e783fe17ba8f2c3991b71478e38987110b821c346388a7b166230fc2d1801f194d478638987110af615dc1a9834f03a20f0c2c885b8a3bf1d3407f51dd869e0d2413c51cf877a0dc23dfc7bf02dd473638987110b2207142dd51c58e4a1d0a8acc009000d43c685c85829aef05548ac427384e61e743a34c4f8af60d541a9803501a5313638987110b2206ec2dd4c158512081a516c4b90cfd262e2c190f107a11c7e388870d189e1c4c626870f06920d042f7871f1316179c2c285d122b616ec58b82d90b3e471460a498b8e3e473c387870d13161c446278c510af60d541a98bed23ae18a466f91cd02fe35dc0dc80d3195a28b4056919d1a2535de6ee870d06a60d0410c8d7704162ec28e6c70f0e2647342f751db86c247663df816ca3af1c44387863c8e3f013c38787130bde07ec38f801723b21c3462687030af615a41a983410bce174c8eb8aab00ce28b40ac823708a602ec8608741043a10e43918bb1188e20cc2fb8606a3b31c443868c4f0e1e31441a783490c4218a41418beca3a71d4c42b87468e3f1c443868c4f0e1e314438f862923a62fb238fc70f0e2617bc0fd870d06a60d3c8ec81db0e3e2c5a8ecc70f0e2617bc027870d189a1c0c2bd856906a60d042cd85e70ba6475c5558067145a056411b84530c1620cc3918741016e020410e84391762021c62351d78e1a1c3c628870302aa144c17686d510b61c8c3ac812c8e3f1c3c38985ef0e221c346278c51189a1c0c15782350b3e1c7c0338aab0a260bb43c986d50abe216430591d58e4220ba38fc7110e1a313c3898c4d0b3e08d415787030aee0d541a78a2d08a6182c416871f108619fc263810914ed474e387834f0e2617bc0fd834923a3188414151cf8e1e1c4c2f787110e1a313c62887030aee0d541a78349239e01b455591d3001204248e88a7717da131c15887930c42003c14151d38e221c346278713189a166c2ce91a718514746388870d189e0aac3878c510c521c0c2bb8355069e473c0368aab02121e4c2638a76a39f1c443868c4f0e1e31443898c4d0e0615dc2b88355069e0d248e6800b02f205d45f68b17021204dc31482ab0b3e29dc55584c70f2547361a9834903fd472e38987111bae354c0e585c09937327c64d8397194d1f4642388310fa147260078006a38f0d4c1a791c183a607640058006a3771c4c38881730b8146c63928786a1fb01340034c0f81761cf438f8749020130361bf8c0b86c62bf686987c2954308dc229860a94cf0b9c36a479385da144c33f86d50f07210425fc85710a9081e389870f0f26179c2f490fd0e1a1c446068c0b181e1c0c2b883550692081c57e82af046a46c425f867f1082210c38e871f10aa20b4305855d08a61b5450e82ed00d62a8225fc78302ce1c4c38787930bce1c343888c0d0aee15c425f84c3181230041b390f709191e0e8d8870d0e26302c1038afd046a1c4460682af21fa1c0c2bb8355069e1e0c33f855f098e182c533882d02121c7c00b8781036546c6387870d0e223034607834f0692188431491baa2af42a40f147838e1a1c4c60582350e223034157870f0f26179c2f490fd0e0615ec1aa83531086211c38f8721105a1e0c30581b308a6005c50e806b01a534d61b287c10ee605c2103c7130e1e1e4c2f48711069e0d241038d350c792e56896818a8f7f1dc42d7c7fd0f7d081e38685af0e261c3c3c985e9069e0d2410391c717b9081e3868711181a300426187131816113c38790fd181e1c0c1a983410c520aac6eb867f0b7216444218d771bba1c7c416860b040e08645ca45af8f261c344af91570b5e162a8abc70d12be1e4c389870f0bd2179c8d890fd0e223034607834f1bae18a48ab8bdca3631c44387857b0aee18ec2c583670b5e470287ec7930e1a1c4460687131816257c387857b0aee166c2cf859d15fa30048d885e90bce18ec87e8367078146c6386871318161c44606859d1802167c57e859b0f26257c2bd857706a60d3c8d881d9079246ce2cb858aa3631c343888c0d0e1e303c3898c0b0b3e2bf41a787930bd2455c5ee86291b2646c40dc91b2a3631c343888c0d0e1e303c5ee86292362354a8e3c1730505470e392874e954304dc55051c1878243f6388870f06a60d3c2c5863d0b2e05cc0e950f586ce18ea69ac17304f11e4e1a48793069e1c4438790f52381301e01780068f27)) (q (ReplayFast.packedGroup 6 0x475a0a0c85d02821c943b3471d8e261c3c2f44535a27a182a152c0af0e221c34612859f160502ce00280af0e261c44387870d0af615c42b4835506a60d241a0804d0092033c09b80b30e3e112c8eb85ef22b6179c2c285d10872087416c85bb032a433c10386670a6a056411b82a500a6330c665828919c50a9605787110e1e1c345598ab515462a2c5568a9b054a0b84182859f0bee44fa29ac0af0e221c3451b89e71412167c0c28d6e897312e44e6805713f512e60298055152902ce1aa804d0af60d4c02480cf000a1c4c388870f23de462425c85e9016618f225cc57b0ad2161421c838a81670d4c1a485dd03fe456c2c591bb0166164c2cb90cf040e12e48f68d6f1bb20a246c744b9815e1c443868c43146e47ac59940af8e261c342b88355069246e40578137156104f63dc8364827707fc2f440b18e261c3c2f740af8e1e1c343898c7305da144c3888c710e060d3c1a480af0e3a21540588a670daa47445f940b1815e1c7442a87e30e1e1c343898c7305da144c8dc89a70e2231c4381857b0aee15c42b4835506a602c4005813b0daa18843138c5f09721c7c2f385d3091a0d641d6843323ca0fd4029813d146912e6389870d0e1e31cc3888c7105da02bc38e88550a261c0c36a862718be04ec058800b2372269c1b3920d000d04ee057871d10aa1c3c386871318e6144c3888c710e0612e409d8a6717e512e6058800b23721c4c38689a70af60d541a9803d027b4674067413b81621c3438981730372072c5bc813b0e261c344d38049238d04ee3868713237215ec1aa8353019e28d40288cc3242632d2059c00b02e600f2058c0af0e3a1c3438984b90c4202cc09e91b90e1a1c4c2bd835306aa034c51a870f18e6144c0aa80af0e3a1d4c25c8621016647f4029871f0276317c2bb80b1229d02ce389870d0276317c2bd835306aa46e40698a350fc61c3c63985130aee15c4059848d06b20d9c38f8053089a0fd225cc7130e1a02bc38e88550e1e31cc17685130e061b52059c70d0e260d541a78577021229ec0718bf30af60d4c8dc80d3146a30fc8f180b302e601445bc413d987e1c34389857b06a60d548dc80d3146a15dc1a781091916006c53d413b8e1a1c4c42a870f18e60bb4289871118e21c0c31386d481671c34389857b06a60d548dc80d3146a15dc1a78c830036042453d40b18e1a1c4c2bd835306aa46e40698a35015e1c743a9870f18e60bb4289815501620d9c38f8053025902c6626857b0aee0f0c2bb8355069e042425390cf01ed02be387870d0e2631cc176815523721c4463887030af615dc2b8835506a61d1c42080af17e602c453d84c70562040407f801701ca034c62f8a350032006c5988c3f0276059c0b98b7900a204f41e580b3091904f6117835906ce1c7c226879682771c0c1a9834f06920a0c0ed80b38c42166c33f40b1908246e438687110e2631c4381857b06aa0d4c09d8c65097202cc51a80d3244600c40198b310b820abc66d80b10cf902ce38687110e2631c409d8c6501660abc09e8b3081671c3438980af17e604ec63287ad02aa1c3c386871318e60bb438188410e2231c425c80b3066e20042bb8355069e0d24084813d0a6a002c90f82830c4219fa29ac355069e15dc08480ab0e1a1c4c4d3803d000e1c34388871318e212e43878c730a2605548dc87030af615a46108acb0a6a0c4c2b08bcf089a111c38f8c59241a02741ec83ad08693086389870d01d6081c1828113184104f61aa834f0aee042438687110e2631c425c88010e1e31cc2898155134e1c0c01b802b187e11442b091930a6a31ac5658115000d04ee38687130f5a1c3c63982ed02aa1c44638870301da03bc5658207054a0c3c19b870d0e2602bc5f9875f02aa46e42bd835506a602cc51a80cf010204ea059d1b90e261c34119822f1662456c5bc40af8f5a1d7c3a3870f0e1a1c4c63982ed02aa46e43888c710e0615ec1aa83530556487453d813d0aaa12e463280ed01de2b2c103830f066e050c04080cf146a02cc389870d066602bc0a180ed159502ce38687130e2231c409e84c3187e12e463285550e8e487453d82ab0f5a1d7c3878c7305da05548dc870301da03bc5658207061e0cdc0a1823301662cc401b8c82827b1c34389871118e21d1c90e8a7b05561c3c639862904be210439d8155134e1c0c2bb8355069e19fc91080e90212317c00b921f000e04f49118a35244a47d405d5225a3721c4c386844d08a21c7c61f8367241947d600b91b90e261c341a98349068208cc117822916622de45e78037187e07fc22891f5016a020410b5223806200cc8f6413d86aa1c34389871118e21d1c90e8a7b05561c3c63986290e06210433d87ad0ebe0bb40aa91b90af60d4c0588c6501da03bc5658207061e04ec19b8081015e488a058c8010ebe1c3c386871318e6144c0aa91b90e2231c4381857b06aa0d4c325820701d62b2c29a8561027a02040589223819e28d2910c70d0e221c4c638870f18e618a412f91d71a65487e016802b23d948761558155098e038c07f4bfd97fa34ca8fbc15723ed486e388870d0ccd43ee388870f21f51ebe19b81010f5e1d264228748a43309e48eb51b9808a1c4c38689a70e1e31cc3888c71069e0d24003800f04f22fcc31491d7237132b66568dbea42f1ebc19b52158b1e16ea909c7130e1a) (ReplayFast.packedGroup 6 0x9c2bd8571078612346228c6100360394645474d804e1c3c386857b0aee004400783c308ee32b4622406d8e1e1c344d68045000e01bc0368bcf16f50406387870d0e2231d40578017020216742cf8c45166a1d3401b803514fa28e40ab82b1098e114c3c38c0e905f009c387870d069e0d2455a80e501c631845fa8367050605cc03f47878e1a1c3c057871118ea04042ce8c450b3e2cd401a8a390f0e06e410f4787809e02bc386870f0e2231d4080859d188a167c59a803714fa06cc211c0270e1e1c341a783491a660a0c68e8bf504ce348a0d9c0270e1e1c341aa8571069e0d2409b8283156a038c5fa41018e1e1c343888c7508462a8c211874d02020ef40d9870d0e1e2ccc51c8017184220d43db8787105e20c4423871118ea1c0c5f98b35006e072c53e84c708ee19fa610c0af0e06182a5f9c1b10306087a599c4230e1e1c344d683550af60d4c01480cf16662f3c02e8b7a979f1c3c38981e70bdd2cce387870d135a29ea2aec0e50a1a47da0d9c017004e1c3c386871118ea02bc1aa857b0aee15c41a9855f0aba114c2258a3918a2033c01a803300d601a40278b3514fa2dec55a82af05d247dc0728b328203108c3a680af0e1e1c3438183550af615dc2b483531a160f046dc8849020218242298445089628e462e8c51019e100421a41018846009c6eb874d002e1c3c386871118ea0d3c1a4882f106a20c43db8787020229f401b8b35055e06cc0b38b799a5e0a0c1368bf482031d2c63d870f0e1a1c4463a82b1098e04023a6c0af0e1e1c3411a8237166a00d451c4423802e009c387870d0e2231d40578703188a113c261842314fa1d346eb8d0b1b7234bc3a783a50fa6202441988490c12424c11b8b35006228e2424c70f0e1a15ec2b4842516f11d3e013870f0e1a15dc2b8835908f22cca3a6c70d0e1e108c53e87110e2617040e280311472087e2bd856906a60d0410f44238e1e1c343888c75188a130c057844f002e1c4c3818157056204043a6874f10121edc42487d50cfe0e941ac84230b82072c23bc0270e1e1c343888c750aee15c41a78349050612345fa862b18c1108e387870d0e2231d438182b1188a130c00b8157020202bc227874f0f6e1f541d1880b0af615a468584770ac2108c5bcc43b18b911de057870f0e1a311422780170e2231d42618157056204043a787b70faa0e941ac87030e9a2024424867f004e15dc2b8847716671234630421f8876087c387870d18ba02bc5e985f70e1e1c3462e8bd3010e343a598c833153720243a04a8b846e114c05b4a2d9092210e404874d0f0b055c0804027945a166c310870f0e1a1c4463a870306aa15c41a48a9b002e1e1409b8ab502aa009c53e82b1098e2a2a013c70f0e1a0d242b883550f0a04dc55a8155145a2a6c4218027002e166c38889ad0af600cc51c863b000e2cc40298c51009a4622598c0af08a608dc38180bb0e822a56404883315411e165168a9b1086009c8e680170b361c3c386871118ea26b4057870306a60d040278a9514fa00cc01b8a39166a056411b8453055e02ec3a080071012010c3c28833042e06c4304820b17a52a56387870d0e2231d426382b11536005c0ab8621145a166c54a4843804e2b2c1a48a2d15361c4c38885c103960d4c0ff91fa804f2a6c516859b0c421c3c386871118ea02bc3898703166231142e084c30056009c53e8a390562210a598c70f0e1a28b42cd86210e2231d40578703005a00a453e8a390562131c421c67f108621144168aa0953715ec2bb834f06922a6c87d91d7078602cc5658b03801e09e2565c70d0e1e26b48d44ab38e221c342c6866495371c3c388834f145a1c4c2e085b90b2218f48ca91fa94f7017c0034a2d8e1e1c343888c75135a02bc1aa85770ae20d3c1a48a2d026e011453d810914fa2a6c622859d194e006c51c8063000d2a6e387870d06aa0d242b88a2d026e01144d691a7000d29ee1a4857106aa28b409b80450e1e1c344d69158945b1c343878a7b17ea1c4463a89ad015e0d542bd857706a60d3c87d8a2d02120f2c53e8c4523d2167464d8a39194e02cc068801f00862cd40ed8177000d28b687d870d0e1e2ad40aa871118ea02bc2bd8577002e28b415884c7153616742cf8c45166a0f0401a80b31472013c11b8453181d2a6e387870d0e2231d451684c70562005c54d8ab4945b005c87d870f0e1a2ad40aa86210e2231d405787030af615dc53e8ab3078200cc01b80b314722cd4027823708a6167c15780bb0e82129c4048c67109228b2559c70d0e1e29ec55a86210e2231d40578703188a113c2ce84c315662cd411a82af0cfe210c422882d0c152ace386870f14fa2fd44d6802b0062001c51c870f0e1a011466d915b00a22dea558c7110e1e43d2551c2af05622cd401b8a7c953705543108a958e062a2e33f884910121d340804a7b8e221c3c51bc25f0c7928d62c6858a8f7302bc387870d0af615dc1a9834f03b60f2459a836da3d631120bcc51323fa1d6436a40b382f202cc389870f06da17ba31fc4a701e90db63dc87110e1e0d3c1a489cd000e0db400982790c7d27361a7834902c6486242ac00d075a0dc23dcc57b0ae2104c2e9871c82f302cc1a9834903fe058c0bc47ad88ea18ea3cbc1570562131c07f920b0cfd1d6642d875390121d62392c7130e2248520bcc00702f2))) (q (q (ReplayFast.packedGroup 6 0x303e3ec85ff103f213440f4bfd9bbe082c6bc4bf5a2360632594c59d16512fce6f190fb1b5d205e40b858297a7203c2c14bcf891e0e025e4c1b30b0e15ec2bb83c1221e0f225c9c61b0c3e3652354c6af0d52009a59fc1b31597051409146a78d5a1a9c013481187ca0f4a3c6cb350e1a44e43518c5283bf173c8a541b395961614389870f0bd2077c0268dcb0b9206cc107857b008a1614389870f0ae2079c0f085e70f1a104c41e8811167d2dee386802717921aa45d04b3f809a374c87d91371b9d2cee59f85f31675077e2c287130e1e17a40d985cf0b0a1c4c38781e70bce0f940ef83d10fba1ff43c781e1041e46620efc1e7159606cc2e7842108362dec6f08dbd0412164c6ef81df1b212dee210841b1aea165c6de41b3809206cc0268d0696f30e5c1b041b38366161438e41b3808a079c1e685850e261c3c2bd85710bce0f94209804903652cd62fc85f7015d06ce2e787110e1a0d4c1a0821d1a1e2b2c68c8b3507a2106468190fb0b1e165c2c98cf11a2e06cc10586e717a12cd62e787dd0ffa1e3c0f182d119f128ae87d8de493ab280c515808913a92cce0c4861b22112b2e2c2870f0e1a1b0c08c86c0956b160c85c837c9547103c2f34a95974630c42fa8c2a94fb104c2f34a7b9582288a51cc01b045e014490849ad8e1608d42d0860a9093171c2fe83d1108f437c412482f8a821c023fdcb9321d62f0a0efc28905a2063485081de878f119c12580d0878b0f142ba83c68fab117428b857e8f731c2c304478788ca033a31cc6390a3e1b8a09bc15d026d1dfe17686d282831414383852f02a60b84354830902821b4a3b3c00d239d1d3e265854508ae15fa3a6c5b10b6600f23a1c35b08920fd21d0c4bd06b60e823a0c13f09c21fec3b3473f82aa0ba4028812e88ef1c1c285862d0da90d56133826d1ec901b602383dc804f009c565874f0012003c3a140278e9e009c387870d06a60d243bf806d001607fc23b8b7b1aa607b466f406d8ae215ec3a78355082601b4025874c86ab02bc386870f18a2112c3bf871118ea1c4c1a98349068217bc0ff85e70b0a174c1aa8a390e7e00d40e581b9188a08642ce909717a51cfe3a7870f0e1a1c4463a80af0e262cd42dd859f0f710d563bf801700da0204387870d0e2231d4057870306aa15c41a48159046e02e43a0873f101220c4419874b154216742cf8c45166a00dc8ad8a7d17ea0ac4263810301c604dc55a477f8e9e1c3c386871118ea02bc389857b0aee1dfc62887870796179c62285d30b3a1ee66e38da507d6336a3c3c59b0e1a1c3c3bf8c510af60d4c1aa80d3147205643a7806d010202bc389870306920d042f78aa103fe179c4198c4d0ba6202410c874117a62a2c6b383eb1ada082c6e5477f8af60d4c1aa80d30e9e01b438787130aee15c41a483410826012c2e9877f085a029410c859707160f2c626813a8eff02bc386870f0af60d4c1aa80d31472114c11b81590e9e01b4040871118ea1c0c2bb834107861e1c622859d19362a846268833043220245e987411ace36b41cc80b88e9f01b43a780490e991d3e013870f0e1a1c4463a83550af615dc2b88353069e0d240068011002604dc069828302122ad451c8bf514fa038c6998c8b0c56006c630836b18891d36387870d135a001a211c77f03150eae38987110b1e0eac2dc436da3b20d8a058c1ff082617ba036c0b100da0db421183b507561d0e013870f0e1a0d542bb8571069e0d24141810908ee12345fa8a7d0e9a34ca211c36d016201b4013870f0e1a1c4463a80af0aee15c41a9834f06920a0c3a18bf50b3e2cd40ed83ad006e108c2468a7d0e9b039c630436d81621c3c386871118ea02bc622859d06da1d0e0138dd71a9a1c3c386834f06922de21b6c71100da1c4c3a641b39a26342c3388d168163059c03680270e1e1c343888c75135a02bc38983550af60d4c0588a3901a2033c005836d188a16748e5874303661d362c785b88e8729ec1b8436d804e1c3c386871118ea02bc1d683b5006a06cc59a859f1bad02c603680270e1e1c343888c75015e0d542bb8571069202c40058acb026e2ad41b683ad076a12340d98c611bae34cc66f80e90b3e01445fa8b3502e62dea1b6c70f0e1a02c400b80af08a601b41bb871118ea1c0c622859d09860e8c54a87d283671c3c386871118ea009c0d9874f1b4a19c40808dae81631c3c38689ad0162087e00791a883672ff4080c59321a102c6386870f06aa0d3c2bb810914fa059c0368027015e15c41a481370e9a2ad407280e318c22fd424680b100a2014c5bd8c5102e60d9c59a872506d902c61ac870f0e1a1c4463a80af069e0d0464187430032311459a8367197e02c2036c70f0e1a0d542bd857706a60d3c08080d1147201b40848a7d0e9a06cc3dc821f07911ee6036870d0e1e15ec1a983550202034451c871118ea02bc622859d0f72342c65380ad19b51ee6386870f0af60d4c1aa810101a228e410fcc4d043d1e1e2bb857b07861c4c38887b923c217023a6ccbb191602b4674406d8e1e1c340368ab5009e15ec1a983550202034451c871118ea02bc2bb834f021229f43a6878706b21d0c62287d500322cd44178ce91a52212469847d58202321c64f884919551d0e2638453046e05642ce801b01760e943a187b70fa91e1e386870f06aa0d3c2bb810914fa) (ReplayFast.packedGroup 6 0x342067c161019d184e38986129907173c1e9410982be04220c9c165032506560b281948d331c4434c419782ca065a0ccc16503311c0638687008d2f1c4434b46958e221a52349c7110d251a46388869082fb058c0be417b82c605ea0c0c16303011bfe38686fe8dfb1c3437e46fb8e1a1bea371c70f0dc50f1e0b083c698eb06cc90d4781908a1e023dac3370ac245ec3da47ab8f560cda639c3370f6e1ed2610c1450145208602180bd00f110f60248c20886f160c8528820844310f42b384368437086c19e822098e331340d987130e2216ec8e691e098df171c1e84c6b891e109a632d0b70ed530ae3b4816c901b20342c147198e320f5426e8c2b08e531862e390e898af00341e44c5589ba43a2428c7110e1a02bc62d859d18611f7635988510fb930b657484191a0d30ae24790ba982f13742394c1595fa0dfa605d0d907a904f6425813c97930e5c5c6cc0b06f92c9e57e8360963b17142e58dca963702bc389870f182e1a8c62b478d8d521e3239bc14523591cd600491a88cd306cc861416b84ce05aa1c3c7a90e6d081e8a2818c84071ff439a41b386a60d3c2c381b3040e080c2c785972381080e10381b30b0e1614389870f000e080c0ba85e8840715a42bd820301020e1c21d82070b0a06cc6348587000e1644389870f0ae20d4c1a781db001a002453e4387964e0e1c2cd8c15040f080c040857b0ad20d4c1a48341040e16442cb843b043a2c9c16c8669163618246308b1d1bb519a61038591040619a410385970ad215ec1018081087606cc2c28c6916362ba43bb4669841e3752103c20301020d4c1a78341042e081c59383870b1e164c2538c5918c90e1e1018c590ad215ec040843b06a60d0410b81b30b0a1c4c387870d069e0d2416c8c6915d22ef45dd8bb7172e0e1c351858d171a379a1c3c6691add081e1a983410406020410b8585069e0d241c38c590c122f241c28593053636548d082d9040e379a5e4c3530682080c040821718b218242cd8bc8870f0d4c1a082030102085c1a78645053630ac62c8609070e1fea615c6450b36166258dc5970b222f223e2c6710ca51dde3898b1b0eee168c2cf8c2a8eef1c4c3888c550b4230b2334c20315d216148d087110e1a16646dc8dd51bb6371c2f886a107aa1f6442687c50eee0e04882848f050a19a25c6c29b171931a627c83e2971b2e34388870d177a19245dc483f904620fa103c2d1040d319e389871115c22ee42cf8bb6963f02bc62d859f163d31966ec829b0ff531866dc84251ba9317e2bd857706d20f02304c7110c112c6e38987111635306e0cd910695d32ca460d8dbc8dd342a489846098c121ba4574859d15b93166104920e982b06cc2c391c68f231c443c88c14986f0e0461ad0b70f152ca621084251b692b6e20d8bf48f231c4456d87911651306e20d8dca983300ac07b4c1595b630dc2cf8b0a97fb05c43b4c583236e1da2596c7110e1a02bc637859f16592fe6389870f015e31a43518c1a97ef0e042fe883d0f8d2f1e389870d15292e1e5c387c6907b20f44104bc590961da40b64bc38b8a186c373884e9783427c3dd4ba9a37a0d925cfc84d0f8a0e02427c6b3215e213a304c7130e2218225cec7c7173317143738b87907a20842ff4b7b98b62ee42fa8c5495b71c4c56d4b3f8b9242ca593c70d0b0a1c3c88c42038b0a46841014ae58f960e0256dcb270f2230d2565c7130e222b92374c59f0b422ea2304cbcb15ce168c5d3442d89f211ca101cc5903660d4c1a082030b2e164c10c8609085a0d041a7829b1a1e33c468b8cf90dce3052304c1b31a3210b62168c20840731641a4834105b2080c304859515962b6c59f8353068208743748d1695b731641a4834105b218245658b3f0af615a421d8cf905a2203a565cb3f1a1d182659f8d18884f051407c420398b20d241a082d906a608645e18bc10406163430481b30b0e1c4c3888acb084e2e745cd859f238e2b6a213c5850e261c3c3548b7b0d462f345e385f3084e2eea5bdc5850e261c44387870d0af615dc0578bd10b3a2e1a565c34906820b641a98219178606cc1058bc519e11826387870d1b1e425c1688ba1173e1a8427c8b98840731641a4834105b20d4c10c8bc117860d3c2cc829b0b36080c3748d9505a2182410346e98dce13e45bd420386820d4c10c834905b231641e681b3041633c46b086e905a2080c1eb8aca97832f0468c4b87970e2eaa59fc4f9167d2f0e6878bc183662f12572cbc315ca167c5e04b878bce0ffc1e0480f966a1c4c3868c170bea30623f5c80f21791ba62c287130e1e179a304c5850e261c3c3868ba1173e1a845cc842787ae179a101c341069e0a6c386820717fa080c6ba86e7166a3062103c7130e221c345cb8ba1173a2e6c5c386490be6377a101c341069e0a6c389870317fa082c1018d910512081c5fc8bf70dd2111430487eb084d204e409858298bb44240c54c598366161c2c287130e1e15ec2b883530692179c2f4800700e2104c00981fe978b05145e280a098a7173c387870d177a2eec628c6a30d42449258ecd8f05a22e5a58dcb1b163a16745834c45841635ea61fc6e70bfd2f160d985870ae20d24003811b00c604da3fdc7110e1a1fea5c8c7130e222ee45db859d17451fee3fd8bc50c92191c5c84bc58e1a1c443fd82070c962f12610c1450151)) (q (ReplayFast.packedGroup 6 0x370c6d883971bb52ebe2bb857b078215a492c843324ca2e9c64d87130ae2499c92d926b18a6108468190ef08261c7c2f98baea4d715dc2bd83c10ad2496421992651b722f1c5d38c9b041e48146819269837249a292dc5770af60f042b49259086649945d38c9b08320e5c629909724b6083c0dc8d0b24d343bc05852678aee15ec1e085c91b3a369420c8b9110a20f4464387db0d3a42b2932d2591b56372c6de8dd5072e49946a8926706c2173c387870d0f7a16bc3ed8583190613743528de10ba21b02352c6a50d56009a933c7130e1e0f941f585ef03f63372932cdab1b7a0e5c92c8dcb0b9e1c4438792651bba498c51b87710b5e1eb63d68362946f1c443878a3702dd498e0d99262a4cb49942d785830c323642932c7130e1e0d841b183e508ea17bc0f3846f091e46543b885830c4a05c2058c7130e1e15ec2b88353069202c2931c1a3033606546ba5261a4be2cee59d8b4099a30d4c1a783490682336c66a839719a1497e59a87130e1a2dac2fa8b6ea4bb174c023840707bd496e0d98195240949662e981b30e261c3c1a983490bd2179c2039257909a07fa5e3c609166a1dda5d3c7130e1a2f1c59a8ba70be62eaa92ac1ed18552c9e1cb8b2695fb2bf41be4b27964e0df2929c7e30e7534ce69980d51b2549462e983dea49f0ae434b524d89aa133c237524b80260dc267fccfb19fe15fa924c3910b79491e15b829aa48b08f4069524388320f42920c0f901e6133c084523f81aa3de260dc209183548f6144818aa477123c91cc47508dd48de247847508d948d6247923389f611ca918c345069609f2917c0d51ea948b627d90aaa44f0bdc11c8356a19307840f390c902f9306e60d9226a457004c85887db03c20f440f3841503020e2c15d9229875a0762913c17d03ce429a430d0ad0b061f6c3e588608ef720fc3bd521f8b22487a912cf05073237fa911c1e703c5488620d83d0a43f06ec0ca5167a2ce1bca90ec48f071d486e13a817ea4330e44247838ca2a345443ef521589ba42aa909c71b104d483e26e8473091e44da89ec3bd227901fe253919f071a115c03f520d88ea11c203fc38d08e60ecc277407b80fe000403d520b801200fa903c2b90d2947fe1c8819b23b5218620d88608e2f1c5c3b651fd850a1942430c86106f947ee7e091f781aa3d228fac4dd07ca320a8f6c4a308e547ae7dd80d51e8547a685685830fb616bc1e991e389ba478a8f2c48f06fd478e238847506c9478624483728e8314bc3a051d989f611c28e8c4a70719473e2478472a39b123c2374c17891e305a8e5c5bd0b720b0c34a51c7834637da277c4e709de15fa8e0c4cb08dd46ee0088370a373121423851b7a1f2452a8dac48908dd46a62c891a8a35b160c20d8ae4a353070c1488196a3134624148810901ea05140a48438a33310644c551958f960dfa8c9c1bf0329464608e815d026615fa8c4c591032e03dc0e18108a2f7080c3c74cdfa15a337c406517385ba1ed28b5c36100b2458639787c0a2b308f410c51518e3607828a7c3a70715452e0d0816ca28b083c0f0513d801a0dca89cc45506e144de20c83808ecb1d9419b511389ba0f52431d17710c543fe104818ca1eb43c41bf50eb899a1a52871d10b03c1436e1338170a1b343541e850d185360adc07a50cfa15a082485881e0a187068488350bd872e0dfa85dc20903c142e61ce837ea15f19c431850a582be056c07a50938836436c1e84de3809205140504d7785aa0b5c1ab4d6f8a4a359e18081369083210425f86d09ac302b402c4d2984be1902691c39906fd347669e87b49a2f06b40b64cdfa16243e466f4d138332065c100819b03c233e6885816c99d3438c1e84ce38e36337e0b68ccb83c2066c100819498d3011487f46538ce22f4c41d865294cf004c1ba421f82c6087a51cc013030121861e8885787220f941b8484d82c6162a425c3ad0075211620d838090730c448b5474182a61d020aac155232120de0aa91729063114451c417982aa05e2411c2e51aed1e4e38387928abb13042ae481b8e1247fa40cc1b3222520260268c688f2f1c243cb43a188920e823a1c5090e851dfe383877e8ffb1c2453347f98e16481a3dbc2bb22a119fe384867e8cfb1c2433e412d82aa04b2095c1550255049e0aa812682530554094412f82aa04ba378c7050de11bce38286f28ddf1c1437740b582b202d233dc7090cf502ee0ac80ba816f056405b460b8e16182a081c157020503fe0ab80fe8da31c1c36846d58e0e1b52369c7070da5181e38586068eb71edc3ad47d390121fe23d4c8090fa51d9640487648f371ea43cd472f8f521cba395c7a90e551cb63fe872c8e531ff439447e790621f9a06bc84501ad1fce42287f28fdf21143f747cf908a1f3a3fbc8570fed1f8e42b87e28f4b215c3d247f590c21fd240ac8231071202e426881a900b212c41b4803909620622c1c8150b0515864058560900320142b047b3900615823d8c8010ac10cde3d983368e8b1ec419b40d78e8a035a65fc6e70b8a17fa09fc153027d02e60ac80b88287054c0a149ad889e26b2417c70d105d18e6387863899771c448b0478782c21e1a65ac01306e511de1738476951705645454aa18e162a82656c00f2369329e15d9194991711748c44c87966a44e2069c16101a503360b080cc8197058406540d182c2) (q (ReplayFast.packedGroup 6 0x2ca662c8818963f36b46298dc296371c4438981b30b7616e42bd85770786072c0584a238232171c3888713036600bc2dd819b0b720e4492c857b0ad210cc3878a7d1546072c87783bd1636082c0c48a230efa1dd46ce8d031a8a16bc87c8b2906c628dc5e58c5317762ee43138de4963700bc38981b30e2216e42dd8a7d154615ec2b49259086643bc08c85c71ad21064678820f155b314c5e58d7a95471c4c387857b0aee0d4c1a783c303a2103c0fd85ee94fb00bc63887f982ca31a208cc7110e2606cc01785bb033616e41c8857b0ad249642198353069236d43fc811903fe29f459a820f1a0e43bc8768ca3015600841be872b0f9929f61a49259005e1fe41a9811903fe079c2e48db50e221c4c0d985b9072215ec2b48433144635b46388a2f185a0df461a81e0945f05946314a238e221c4c0d985bb06a60d3c0c1881903a243bc6164119a4b200bc3fc8d491b6a1c4438981b30b7215ec2b484330e1e15dc2f785e90ba2374c41581ed19b2103c63883c31ada43bc004820b185a0462415c7130e1a49823fcc5c91b6a1c4438981b30b76066c2dc83910e1e15ec2bb8c4d039635b41e1820b03121df43bc87cb21620dfc247810f0bde0d9c237410f83ce0782017c1b314fa1ea4017858a806b082c853402f94fa1ea408792591b9615ec2b4843306920d042e88a230bba00bc92f81dd05b2203a017d25914fa1ea408785d11ba6372c2e48dc70af615a421987130e1e00bc5d38b91175e16740578d0b179900be92c857b0ad210cc53e87a9021e372c4158cd91446177451785d10aee0f2401780350ff229e602480a4945f371c0d987130e1a2f1c62f819502fa35b46a4820b03da2cea511d25914fa1ea408785d11ba620ac6e585c91b8e36d42bd8569086606cc38987110e1e1c342bb8353069217bc0f381ff24960e441e48a23032a35b41058c6703c22ebc3c590b7213e0dfc0c6848f0c9619946e84a2386920d4c389870f0bde07fc2e4819b22b606e48eb8d6d1b9e082c30b91068ff3374c3fc8db49057496453e87a9021e372c6da857b0ad210cc389870f0aee004420785e706e217441e48dd321de1fe66838c2d041e04623d4c7130e1e1624551813a821f043c6ea8a7d0af615a492c843303661ea4000882b1a1e2ba43fc8c691446065462c8c669447337492c8ae90b9e15ec2b4843303661c3c38683530692496c6f08c5318b206e46a881ff03da337c5b6869d16dd20ae02487a890370f942f747f99a1e37546de857b0aee0d4c1e48cab01a20dc41ce840f144602b466e47a9821e375453e857b0ad24964219857706a60d3c3d48d0f15d2001c00680130792076c3bb47a994fa15ec2b49259086615dc3d490ef0022103c1e483708f5315ec2b49259086602941a9910f01a5043e53e92590af615a421985770f522e9c1e4800d021e108420c8d0321de0124003813b8e261c3c1a9834902c6162409d410f94fa06cc389870f06a60d2408785d10bce17a420792568e3f06e40ca410f821e082c2bd856924b210cc64385770f522e9c1e485c714fa06cc388870d0e3e065484b8d7b24ce2c7a38fc20f040a08342bd856924b210cc64380170b8e0d643868035006e1fe493380af145e206c229804f081e02e438f873b0a1e1f8c1fa481b8e221c343818571069202bc62d8a2f14f2056422980b905622a6c19b82ed026e2ab23fcc20b041e005c386835306922dac68c8d7b0bea43bc0dc8ce503fe35640f68b6e821f29f42bd85770ad2496421987a9174e0f2400680170b8e1c4c388870f0e1a1c0c5de8bb717762ee43fc8c670c0a00d401b8a0514ba056415884c7179604640878b9705c20c2c3d7410f92460b240f2810f0f1e2a6463490df19ca014c1e841198e1e2eec3868bbd12461a8c3508b97176a046400347f98af615a492c84330b8e1fe23d4c5c724b215ec2b484330722481420c87a917221fe66298bcb1bb51ea6902841914fa0d642bd856924b210cc0d99269212e06543d4926516351ea6102820d18f6321c388870d0e0615dc1a7844f0bea1fe462d8833106a20ac41684c30f5212fc8bb83a51036005c5f7918302122dbc53c82eb056231ca58dcddb06920d0458d52698af615a492c8433190e481420c83910b8e2f1c1ce88510bea49945b592678d3a1a848744b6b8e260d4c1a48cb1041e082c68c8d7b21de06e467281ff1ab207b45b552658e26264492dc1b3229948161c8857b0ad2496421981b31b7248145c888511b5a17d40b2914d06920d046e18b1b85b22c6a902c5c70e261c3c59a8baf0b3a02bc5e68bcb1b86342e34e8cff8d4642ca5e5c7130e1e17442f385e907ca079c68581e0975f2cd438987110e1a2f2c2f98bd094fb15ec2b49259086615dc1e09265174e29f45d74cd18ba221325d7cdc71b6a0e5c6cf4a7da4ca1c4c3878a7d07ca2ebc20c8cd11b4a496c6ed85d10bcd33462bb857b078215a492c843324ca2e9c64d8bc7172248149348cfe975f15dc2bd83c10ad249642199265174e326c6dc8d9d24d62e441f5842119a243bc6814a7d8aee15ec1e0856924b210cc9328ba70b92326c387870d175e499c2e88a7d21de33fc68581e505921b0a685c70f0e1a1e3c86f8c8309ba1b0267fc5770af60f042b49259086649945d38571041e49ac67f83971a1529f62bd92590e261c3c2b88a7ca4cf) (ReplayFast.packedGroup 6 0x1c4c3878583101a337c2d790f903ce05bc51b85ef1bca0f944c583650c562eba33cc41d0b9202bc013802f03661c4c38781630b1617446d88dd30cf2160c40b85af223a1c746ed86cd032a06e4658839f06c20f941f585ef03f63392366c02f015e10740b181b30b1617442e48679004e205c88e871d0d9a42c46e987130e1e15ec2b88353069e35ec10581e103ce17bc65683e5082605f460d898b03b2346420a90ee8e3b1c94626819b1af61c0e10581888d9b02bc20e802f02c606cc2c585d10cf2172485646798d9e19de30e8d96883b02bc0d9870f0e1a372c6f085d10d860b2420e884d1aa110762e786790e3a079c0efccf903c502be0138b1d015e372c6d5841d082a077c6a886790d9a079c33b8d308d9b05b43b8882b0ed919e6017819b24c61ca233bc7130e1e17bc1f283d10fae434c1b2847508f247bc6ee41df8af615a420e843903be1816021860382c647220efc57b083a105401380af1b56372c389870f0ae2337420983eb0bde079c0ef82d11b21107601781b3233d0b3e0f0820583ce206a0bac7130e1e15ec2bb8571082602c40ba85ee805300a4069417395422cc4545413ba37a0d8a057c69b06920d0416c80af0cee2c746ca8dd117260b4430186cc8167439c3c740af804e00bc0d9857b0ad2191405780b10166467c2538427087102ce0d9857b0aee15a41a78341053605940ca919f094e10e41c68043180e46241e540af8c8a009c017834f068202bc14d8c4d036615ec2bb819503720f2c8e840af805e06cc0b190c6804f06cc1a7834906821ea42c585d105b219e4322820502760a1414d8195083a1b9c01380b3015e364a059c02f0e261c44387863d016647740b9840f0bdd02be373802f0366162c2e1870d0af615a41688ba1101e10e405782cf1b9d107633c82050c3600bc0d987a90b16170c6e5919f082a19ca09dc2050cf2181401781b30f52162c2e8834906820b643888199083a04ec6c882d117f643ec3388ddc883b19e4102861b0c0a00bc0d987a90b161b9c3fc8b3504161072102c6790c0a06cc3d4858b0ba23784381820514551c0e0d987a90b1617446f082851456009e33c8645004d19e601781b30f52162c2e886790d9f04046f3467983661ea42c585d106920d0416c85c30cee2e4c6ef8d951ba20b4433c8285033235e410586cd8f2a19ca33cc6771bbe0d640138bf28cef04040174605805e06cc3d4858b0ba20d241a082d90b860eac302867582023762302c02f0756363c6ed82d10c3e371c6ea870d0dce2e84301cb350ce50b3e63180b2840b1c440d9870d0cce00bc0cc87a90b1617442e186710c2a2ebc013841d17a608145d781b303320eac1a9834f103e0b3c3fd8cbf0706374c856860903a648ac1f2924a859f20ec40581b3059e061432792190b5110762e885c31af619cc6b642cf8dce3112102cbaf0e261c443868b7a815f1b9c30d802f036619cc4098415107e487432a4027805e06cc3d4858b0ba2170c1d58205004e374426f8dd2804f00bc0d987a90b1617442e187130e1e0d4c1a783490682009c6f386150ce2205c409880d175e1dcc38d883f1006262c32883e50bde21540f38cb103c2345c2fa8d570b4a0e4492540278e261c3c30b84df18fa205c38d8673166a2ebc20e81e50cf219dc16780270d4617cc5e640278e0602bc01386050c061b3436787b48ce7160c86f88170e361c4c387898b07aa0f9435492230bdd137e30b86710dce0836328883f102508160d9870318f6371c6ec8ddb0c361b9c40980af004e20fc36686cf0ca2195433a8673091e081420a838e840b186c856883d0b06437c4c583d5197e112c26f820d040a1ed2415d0df21620f5435481e28ff30eac388870d17a202bc1a9834f0b3e1674575922917551e56389870d0f2a2e820bac17500161c941e547958be62e6a2f8c5f10b051ca63928dd4827735d414287110e1a47cc86541198b9e262a017c1b30ff200bc09d858a805f1ca41a987110e2606cc01785bb069e16e492c87f916360ef40e881191aea372c2e7819b07221c342e8882b195a06043ca90cd1b7a4734211482b9bc236f46ba819b03ce364416881e30f1642dc84f837f0316123c55990ca8ff3046492c802f1b7a1ca46ba87f91a1e1c4438981b30b7616e42bd8569086643bc55147f995d22ca2394d25902321c4438981b3005e16ec2dc857b0ad210cc3948ae91a1e29f46278a788e5304640178c4d1aa231c492c8dcb0e221c4c0d985bb03360d4c1a487290ff207fa394c5cf0e261c3c2f783e5081e0f4466e87d703da2f1208cc02f0e2606cc38885b9072249642bd856908661c3c1a983490232288c3948c4d03fe17bc41583e5155a206620c8818955b35140f68cd49033171c3c6d12107a11ca6017871303661c442dc925914462c6c1de81190b76066c1c8857b0ad210cc3948b1f1032082c2e387130e1e330c649837d0f861f1c39390b10fb600841e883d507ca015426e85e703c617443c68d7a90332c7c017871303661c442dc83910b76066c08c8a2324b22c6c1de87290b8e15ec2b4843310322ab258fc02f0e2606cc38885b9072216ec0cd81191446496458d83bd0e52171c2bd8569086636b45e58b1e8e53171c389870f166a10646b48c9f19aa06243be87790e52437c858802103c207940f380550bd2320c2e886a9235d))))) (q (q (q (ReplayFast.packedGroup 6 0xa943bb4175a4b215ec2b48432821f02c41c881b30e261c442dc40b1804e1c4c387835306920d04058810f02ea17a42f3840f03fe313410c417582ea043c38981b30e2216ec0cd9259004e1c341a983410b860864626818f0cce08146e88dcf1a92185440b87731a5a0eae136816e840b1c440d9870d0e2602c408785bb004e0d4c1a08219031e199c1ac820510361a7a102c71103661c3438980b1021e16ec013835307560d0410c818f0cce17440ba8de51bce46bc35041758162043c3d4871303661c442dc85bb004e0d4c1a0885523ae456c631821c821f02c487d810f1bae08140ba802703660d4c1a0821d013a467a102c10f24b208146e343698f8e0df20bad259021e371c0ba82058cee08143e3837d1b7105d608792591b8e02c43d48175082a08143b68369000d15de65f8dd886d3004c0088d4d19b634bc1a7c1ed233505d605887a903661c4c387835306920e2c0038013234e0da48f340b1804e06cc2bd8577069e19a4354882b0cea10541c7838b02ea0f2c003802706a60d0410e92590086024c05881b9101e03bc01c46758d4a4964087834f1b8e19a433a8dd68d4b4964087834f1b8e08143de8da50e221c3c3d646758cea0b3a102c5cf004e0804389870f21621f6c0f0820507a119d630a86748d4318541674669821e0d3c3348677a4b24802334c10f069e49646e385cf004e0804389870f0cd217a451585e68cd315dc2bd834f0782043c92c8dc70b9e009c100870f0e1a15a42e884331bb630c46288c2e869f009c1a98341069e31c410c434f8cd20f944158c4d0e2606cc38885bb03364964387834f0b8617a40f3867723b6173c6a446778b9e367a1a7c66907ca1c4438981b30b76009c415818f189a4964387870d069e367c6a08d1303ce17a42e886671b621a9c3fd869e869f1c4438981b30b76009c415818f189a066c92c870f0e1a19dc0f385e90ba2199c1a783610f7a1f042d790b10fb61dcc51b86a10d4a37446e787298c2a160a350cde50e52160a1a7d25906a60d3c1a483411a92355c6aa861b0d3d19de013820122560782334c7110e2606cc2dd80271056063c626819b0e1e1c342f785e703ce170c2e886670cee19a492c86a11ba2352430a8c2a8d43009c1008353069e0d241a081e10f1243e40b68d570d423552353d2591b3e36bc6d886a18c2a1a7a33bc82b189a43da334c1b31a26354a152c18f0ccd043e334810e8203166c92c802703661c44387870d0af615dc2b4835306920d0463a86650c761a9c2e88219031e0b6423582a51ba6040487d83c1086646bc3bb45a58b9e288a1aec1a302da44b40c442cf804e0804389870f0b9e205c4c5871b059d043e08787110e1e0d746f385a51bca43ec6d8863b0d4e11d42e183630b5e19dc2c145a5821e0d746f386a1004e0804389870f0c2a19c42e790ad17a642c4405883b03c216a42d281e7033617bc1f2898b1bc2203c2f991fc8d4f06cc4e6858a8d4349640878dd306bb17448d0410f86ba1a8408782c90b9a0d6440d90a92266009a087c35910364964087869f1ba219c440886a694570f940f38a23a2a20f42087c3591036173492c80270402205c34f871b1b9e043c42ac7130e1e2ac42f746a7a4b21c443868c2505a21a9c34f8d8a8d4321541ae42a58d420a9242ac59b004e1aa40ba83530682001c024821c9057009c1a9834104311aa61a9834102ca08620bac5770af60f0492c91a702e90a9615286a916591a8638987110e1e20ac35486a1183e308c2cf8b0090571c3c5fc882b0b3e2cac3518afe90571c443878c6d0d46307240dc6170ff5203e0d983530682065c10c435d90360d7234ec5dd0b1519ce389870f06a60d242f7924b06e200440ff435d9a661a6c1a48341101e19cc0d9838d0e221c3c31d846b21f61c3461e8c3b0d3a0d72407c2d90d521c3c3868c130d423042339c673101e206e30b92590e221c3434f8dd10ce2310c408c6e71b95203e1ac92590ff61a7c87d8dce8ff7186c5f9469f8b9a160c40b90df0e361a92339c69f0ce6186c1aec5cd24b2009c100880d0b06205c86990df0e361a946cf8dcf021e1c4c38785ef23de0f9423a835c8d4b173401382010e261c3c0f081e503ce1aa440885ee8ce7496401382011ba2172c3fd86730d4e1a9489247fba4b2440c6e8469fa4b2185c34f8dd10b96440c339469f8c2e009c10087110e1e1c343388c4118861a7c67f47f9872e2ad23ebc6710c9d1f1627c90aa8f2b35446aa8cbf1ab11c962e285828e3b17240f046cf8f960df2366c5c91569009e92c80268cf318543e246098422062220ec8ff120a17d447540af926217cc49540278e1a1c3c013802f8ba24462013c0270cf210742e480af005e06cc389871106a60d3c6d88dd31ab2182439285b9076a074436786770d99182633c80af1ab2107401781b30e261c443868353069e376c38e8d7b03a6082c0d1860915ce2cbc57585f318ce0e0c3328acb0c8e379a38ec67903660d4c1a781950e3a076a394c6150d9d1c760138679016206cc0ca819b02ca02bc6d88d591ba610742e487130e1e162c366871d07ca17bc0f3816d0eda42c40f0820f2182346238ec0af004e36c433c8d591ba602c420e85c9005e1c743de87c10fb61dcc1e8816f146e2ebc3118de48e3b06cc2bd856906c20e441c590c108711b360d981950336) (ReplayFast.packedGroup 6 0xd1c3e48c9494cb15c41a6815b02ba0d440af8c75150a074433b815d02b62a042b8834d02c20d1c0508a97010633d43e4c27904ca2a722b8c34d02c2056c0ae835102be323c00c80f30ae22a0454281d1031e02843e48a968ae3057c0ad8c8f01e600641a6816106a2038c2b88aed157a07440c780a116fa1f260418cea8ae30d341a3827882ef32dc3e4816102ba05dc06c89c682ef15c43e48a65196e3144666834d02c20d1c1a8833f02be05dc63f8b1f008232f463a8c53031e31620bbccb702ee1f224e6c9cd025d05de06c817694d3434c87c836301ce05ba532c16102be066c00c804118fd1f260af857118be299414c815f02ba28f40ad8a3f18f629a40b089b70ae2317c5328c5b14b2063c5218233198e31c463b833f19c2187407a848f179629d4253831719a60dfc3e4879904ba035417282a7106d31ee000815b02ba0b2408d4c7581ca038c3ca4c5b800205840ad8c5a98e3056c0008c6782ba04722b8c57102c2057c0208c7f18be319c0ad80f5069a0cfc636c4a90535319e0b0815f15ee299400c8a1698bf056c0af8c5e8ae333040ad815f0ae2317e14280f298b7080404180a1196515c60cd815b02be03d424784a70846334a0bbc01718a233341a6816102ba0d440af89c7147a00645428c5304023164142818f03a233040bb8187196e2a743be80e70ae131660af815b01e5314e0ae815b150205844e3800118a53146000834d02c2056c0ae835102be004c006801118fe31444e38a81147a006454280f303a2063c629c0a118a62a5a628c011196e03646284c53810632ca628c011002632dc19f8351069a0d1c65e815f04f2331c1328a5e989f0e7c1cb8c9c989b0aec1598196988b003c0fd8180988301240a287370a37046c28d8136876b0ed41c54c3d87d645aa61dc2b302fd30d601f8039099611941ab4c31884a4402617c5c7248530b63c291df017130ae04183138626050a612c44d0a121eca611c4d109920e32610c1f903ea0a0260fc3250a8e307633187008c730bec31c4c138ba62132608cbb50c26119c01e4bfb8b2216f25fcc5950b152fd614a819897e706e40058591243e05fc0878027832e0c84159802686d3023c3998368854b002c15282bd02fd0a9601c878705492fbe1e5838c979b2f345e8cbd1084210948114bd1a062106c8134bcd9e1a3c1c20c8f089797150435e86fc8fab14f43ea4bc787d643641b245238a4604da5e2c521026d2ef60c082bb02f92eee00581c902f92ede1cf8360976b118c3094baf801606e45cd4ba7a04a0e6480c4ba18a3a0d5a5cdc17d05ee05fa5cbc1bb0b22065a5c9c6670cda133434c454b8a961bfa5c8c39906c12dee37286c896df0b040794b01960216a25b6c53f0a8a11ca5b5c4f708e52cee0e281948fab132c3ea4b3588420f52597c421165b0f543988090965709041788280965311e41b14b1f82c2057c00581b900712c7616c811a963746dc3ba4b018f96207257fc58515d317b42f4845f0c252b9e2648acb8a8a0d5a55ac4f707c12ace33092069563133434b4aad895211ba551c305053e4612545c51300ae29f609687590da519ee15586290cf529e61ff9250946f136c16281089457002409b4a2386620cbc09389cda3a603fa4c5c4db0d3121562c385ba90a313dc238482b881e46ea410c5170a3a11c2149c07d00ee090c06841c383860a4c0cb4027804e489a03fc02700fd206e013919089df009c2774811804e35da3eac0270fa91d3e013874e901f009c8c5480b804e46323dbc0270f6d1fee013918e8aff009c8bf4357804e15fa140c02706ad09fe140834304fd1efe32685fe8f7b30d41be4437886e17fa3d6c71702e11ea60f391568f2b1efc1b14791862e1bca3bbc53b062e1ed2389c4fb02391c462c4870f8d82045c361470d8e421d5a354c1a703111a9e009817c8d4b0b4485946a18092308234fc4b1053519de0c780f28ceb00244104673a1be1dc2334c76902dd15ee1f5898a8aef32fc30d84368ae316bc1b14569a21244121a9c1a108450d2602684f907c10d060f2917b01210b3e00d9210854b002c0dc803e821f002c15240b18ea21d7409f402f900a2032013d25901621c3c3868027005e374a080c28917e9009e0139259021e02c46e3861b0c2e37440808dce804f173485690b124b202c42e680270402362c102c2d103c906ce89183d082eb068c0c440b182ea06cc058839123a105d6013820102ea173c1028bcb1b8508160ba869f021e36e430b861b1b7e04046e041759056043c058839124b206cc0ba920106f210641cb839d1b5632ac2e78673081e003466e82050ba217748d782a51aa207b466f881b0c2e04046ee42a5837205f2102c02706a602c41c887130e1e0d242f481ff0372203c01f80ef0f2105d601382010e261c3c0ba85e90bce079c1f285a482eb20ac0138353068208740b2810f01620e441a481750bba19cc64d90c1009244a20bac5d10b9e20ac0ba810f01624964013820103661c4c388870f0e1a15ec2b885ef07ca16941e887d90fbe207c38d81e5059e104c15281ed040a004c0be81b9031e199c2b48dd50aee376a2b4c391073a21446588cab0dce32ba167c02706a60d0410e810f0162103c8608c9a854b043c058839119b6339442886ad059d08162e8810f01620e44013820103661c443868d4d0f2a)) (q (ReplayFast.packedGroup 6 0x158c2b784329b2f0e645c64cc18bfa33040ba441188220d5a2d3cc3b0b4d3656122824b00f1364e2e785cd1e5535161cb8d449b2313242464d8f85de09ea3bbc1530eed362e2e488169af70efc01e4d79803228326bbc319050110161fd84049aeb0ec401d4acb9ad2206a511c3e314462b2a689cd3101aa344a6b6c5630aca12326b4c56f0aea12326b3ced101aa3c1a6a9c46f1aa611ca6acc0d51da5355e78682671e61355614c81969a0f341c76c82651e1d33360b78ccd1a0e3c3a6a9c51509193546178807a9a9b1f041b24d499a663b820fec1fd03ee0a026a2c3991c05350606a8df89a6703547644d318b9e3c22697c4cf007d34b62e485cd1e6934861cc836287670ecc68fc49b0719346e28a851d07c1346626986908ef7173c1ea46798ef619e2689c5cf1da5343e24b846e9a170e646064d0784ce09b47664d0389ee2ad434fc69f07c533fe269846e99f312c41c64cf19e16339606a8ed4902b0a1412e476f902a1dba670c3970275337e16881e2880b10141ab4cc38b9e306a3bbc7050eed2fbe0ab8bee90731c1441c453582b214d2141c15905052a062e38a8080ff163c03f481b808a206a152c1b9054930960ac8c2495470b745514cb18c2a42ba418c4c5106105e61768178987708dc66147b984561ee2545c2b5187515c61ff857085d70bac5454c9b8c6a32c263cc4c71935316e2298c7898b3163462d4a858b1a3162532c51314c9075e2e98a8483ab075c1a581d48cef0eec33b49cd8ba6273239fc0470e7d070e2c681c2956b175455a4cdd8b9e0f423bfc5130efd336e2cb838e876b163c1da476b86561daa66cc59707192fce58f8bf293170b144c54ab3899a2aca5e5c31f179533561cf836299a705948d94ccd82de099c1328ed89987114c05b8b3118f1195630d8654998320f43bc4cbd8b2a0a640cc4cb38986167433e4cb185f60afc657c6e30ada1a62656c5190dc532ae11c82169947003c0fd817c8f7317dc3dc4c9f9e3e3cb420c8f24831f08ec190818f042d32762a086fe8d7f1afc16c4c9b856219f229ac23708a614d25fec1ed17f900d62e480348aef17142bb4c93a13e095c0c64c87895211ca63fc4a508e531f690985fe98f70d4419f821c98f308dc3034c778eb204b22ebc5d70b1531d60ad815d023d1956373865498e3174c023840707c1319e244847098bf072c0be4283855a0a0a62dc6810b71316634085ba98a70aa42ae4c518842083c2d247918a761e42420c8410cfd1fce32c870085070064119828302051ece02780ba851b1eac3d0828c89231ecc3f984908e8b1c843a24bef85461d940a14b2d83da05b2573ca7317dd2b1e2c3919c958b0e5c87a4ac3857a13540844abd841e17242fe4abb8a3e359a55bc0cf2416034254bc24301a52a161ff83e0950310841088b2c94e70e3422b838e8f5b16043d64a6d85ee09e251fc2ff047207fa511c3e108aa0f8a4e6c3f90691271e2e886d70d8d1fbe1d6838c8f2b00048d5476b8a9e1bf23b0c5c90b051d7e31d82bf0c851cfe20083dc8d3f1154410847315ce11c233bc48106e518fe00490be8ae329e42afc53f07c1156e0dd85bc8aab0d340ad833f02be03cc34f80f486db0e4401d4335a25a05b2198c399065f06848ed4187873203f20bbc15b02be18fa0a8c6810c7904a664185cf21c102c6058812a81fb05840ad815d02be000407e89c7136e04a40728a25214a11ac08e412982c2056c07e89d302be26dc0ae89c700020cfc852812908d6289428684c101e605440c3813f0a76046c0bb8a2885071d2490b41878ebe1d848a08749025e0cd407f41778cc62f2a0a8c32f06622732094c15b18cd03f60bb8009001e3144000834d068e0d4419f8571191231e46928d1b050600642af80fd0ab614343ca836d05520b941178a23106d03f60008177001e00242b882830abe322400c8347069a0d4419f8d1b18a203f4094815b1a4a15e42b984c1098e1e541b68ac3158a0b9439f848d0c661d4c3108ac710b61b5207ec00102ee003c00485710506157c644801918a234941a3834d06a20cfc68d8c7902b605440ae815f0cee155426080fd06c61e541b687bb05ca08bc39f80f501e6427c3a88753050a1d7419b8c2b062e061c68f811d02360a642358bcb186519de0008177001e00242b882830abe322400c876a8abf322400c834d02b605741a8815f150a074433b815d02b62a040b080a10abe2a5a094c177001215c4644828300320d1c1a6800f06a231e40ad81510ed62adc0e88c59031e2aec1148279157a04a451182a905ca34823b5c347069a0d4419f8d1b02b6057c0948a230ea21d5407a875d0e92123c09f80ff0a720aa40b7876b216e0dec2538d268abf020c673428382be057451e800102b604742af850d0505157e0af815b14de0cce23580f48507056c0ae800102ee047427d800f069a0d1c2b9815f0666188414186e314be18b4539433388ea15c40af815d147a04a43ab87210eaa1fbc3a8875d02b628fc000847d0aaa157c2378a6d02860ccc05b4a6d82b6057408e84f902be28fc2b5857d0102021453684a70869299617686d08ae305dc2b88001001e056c0ae811d02be057451e834d02b60d1c07a846b14de03a413c8a5e8ae331442b880d51afd15c606c85708f931a042df4571800205dc007800914ca00642b8834d02ba) (ReplayFast.packedGroup 6 0xe7464b436d869a05841a8815f033607641b68422995332a46d981871b7532a620d84251b912c7685d8a83a14243fa1ecc15b02ba2a640418a8281fb056c0ae8347067e1c4c58e406182c205741a3835103fe018407e801107b1323e14d80f2990b17248a240fd80c20d441a381ff02c2057407e83d9808a01da0c3c4190842340207ec3d906a20d1c0ff804f03ce15e42be80010012321407e81770786061c6d940fd86a20d1c0ff80090002323c26e81e707b232140278177000215e42b5816102b615f41e1843301fa028c1cc8d011b76173c1078421016702cc0f04ca583a216f2647c351068e353c0ff4c85991e32846448ca90b9e321465281710ee21db486f90b11ae60f52652c265192932160b0815b082a10840518c84989f08241ae4ac1807207141e0406180c20d441a381ff081e0f666bf80d51a4901861ac815b02ba15f42b9806108262b041eb83d902392b0603085dd0ae615f41ac8809082529ee00f89ba80e305840ad807093a708240c4406183f601820cccc4f194a0e646db4071958201c4500808913a501c60b0815b14f50186030807119d60f9420385e3033133ae1ac857d0ae60f34209807100c246446754da58ad605840ad857d0866028a6b9c1e309ba0b2463a4d4f8af215ac0ad857d103533ae2b9857d06b20f34209806100e207ec1f28cea99df0e643c64ceb82c2056c1a8833f043202840f38ceb1b4a33ba675cd4f18a233aa677c5cf19de31446548d732296442c85d4cef9a1a3214677820b21c6452a6d2c1e7065d35ae10584190b4906660f38d47065e46440cc432f82c2057c6d241999942351c1a6835103a235ac1978391073e0e646e281991b6549461cb8c0ca4930fac86b41998b1e16f20cbc19704760662921c3c1079200341ba522b848e034a914c5910331461e77c8efd08323bda1c1c4570e9e0e0c1e083c9001a461a913c4c90a3e0d5a8b4c5370e0a08dc2f9916890bf1adc37e4271853e093c13846a38a661a8c378885f0da1433686686f08fef0f3c28187b10fee138a911c89b000d487612181fe8fa71f4c36852198ade04da3c1c7830cfd14962928136a42712a4919520b85f204da5e2c2f91789121e24384709aef0acc6bb52078b1e162a902c01302fd477668d91dca403039441851ff903e32fa3d3d1d50f4d47f615e80f2a3e718a43c94a6988ce184a011c727034229a401151ef864208fc14051e78bd6179c8efc2ff0a3e1b8a34fc5850d3e0f828eec4c91445476e28a84c90a7a0d5a8ebc45b0715474e31d82fb04f146be8d78372a39b05948e5c4cd0d0646ea1e9c3eb07a5472623185e6a3870c7416c51bb8d1e136c07b80f5236f0c8c14d51b385b20c7408e51b18a8e1b228d7c3750faa11c28d5c53f06ad469e49b893b06f224fa5d0c37306e213245d0476f8b0e472a317c76f0c5d46860b1827e880310041b8519182ca001a88fc20b223e362a8c7c5931fbd0d4e1cc835297df0c3c5f748398a6620e229ac70b0a692fe60b28bf89bbf42fc6ef4d038baa340a152c34b05491f5e30a87d682f31c1c0bc47b982ca1cd2222c4450f7115c62e98570909700344254ab5809a2ad26e1c04d1b850ece2c783b299f3164c67c518d801202f401e518b857a09ea8c4c09109ba0b2409c8122a3071b5c360517f9d92002c6fc516b9e86002c70a515f8b2207140cb5151801605fa87dc165240517f62fe90faa2931b5c8af5133851243fa5fec5c917f9418e2e785c920c544b636b85e8a1f742dc84f837d21f60622895c1e70bd9370e2ea8dc2a25340d492e8eb2a24b09cc0815123872e068c2115121872219bc2df40278b22009a88cc1cb1945443e36b85e6a207171c2e59044a203151c37d4aff8dae271c3618aff105f0cf441746e58dca1b2287dc19b249143de15a829aa1eb0cac38050ef807e00ec12381d28cab171432a45fd8c0217f2853c6d7214e271a876c6d70c85439e1449104a1c306ec0be50d9841e0792094c3eb03da04a26dac25f1b6a1902866c5c50de934a63378d288cab204c41f8654a1970b4471a50c9804e31ec90f471f963e1c7a863c6810c81430610590c8989b1a04332471f975e1c7c0dc810f032e05fc11c8321189a0a0285fc61d0c3e423a857c61b207d009e90f81bb02fe009c0be50a99e26185c78750a78d82425e18f870084ef09dc0c04fd78c8618ec15f8ab09f530e441c44f2b8baa162a78fc61d0c3e3ea26f3cfc50c363f1a6f2cf110c363c4a6f0cff70c363fd26efd0430c3641126eec2691fad152e194854a8fa30bbc13e43a38fa20e8a208c40d08211fc62e388168eb71d6c3f84431886210ac1ab4ddb841205d26ecc5c7084243a26ebc5c70b050cd60d1820b0669302e05d91c50ac11f9620d8c0b10890e961d287cf0fc9375620a80a8945b28b463c4bcf882a2f3a6e9c77521f237026e8c1a316590cd619a817490a7214c3694dc79b8e20323e9c7d310b5373e8e1885c9b7f099474b4835872236fa0d8c1b1236220d2429c8530fea138a6e5d14906f9371e8698b789b8713f41f14dc184ca05ba57ec39915f936fe055803c811b1ccc0464dbd841e2fde2128bf69b731ccc0484db58cde16a2372c6e50bfd2e4616f855c95fb2bf45c84db1872e38b26d7c61d0c3e3f9a6d6cfbf034e3eaa6d5c39906f9369601d91ff0071367e1cc8b289b3b))) (q (q (ReplayFast.packedGroup 6 0x12240304a9584120d02541c8950f2e24b253fc5870762475c6ba4a3b89ba11b2030c06108dd062688d818892eb25d42c5406180c246ba511c061174127e6030922693e701848f749c980c247724e1c06114450e0e03083828d3f018434f484b80c2476a408c0611aed10460308410804f0184013443180c210c2407c0611a051016030840483fb01840fe47d580c230823dbc06118691d3e03087d48e2f0184595407f80c201fa277c06109dd1afe03088108d3b01843a745dd80c2203a2bfc061232d15f603087b68af301842bf435780c20d5a140c061050115de3828311242d15ce0358a968ad7004c0be920524960dcc2f185bd0b8216342698637057e1a522aac581178d108e0a2842707b303d41c2c2b702110dae030800d075a129c1c4838d06d60dcc855882108aa12048d5437b894613c4239436d8ba22fe21b5c38506e10d462529232869b0ffc53c800106e10d1e1ff85d30bcd0cfe86f8c2e865f002c62f41b38b9e06ca0c7c1ed0e2e2cb20c3c3eb190505de88690ba82c30b245e1415f8fbe33720aec0e314dd056e108857680e306840b7406180e205dc0308d4f198d01860bb806102b60574675406180e233d40af834d068e0cfc030817718ea0b24038856b02c215f469d8c950b9e07b405681e313f21e3c3968d61079e10e40c3415f869a0cbc1a3806100e215ac0b0815b0afa057c079800d109603d401c8435091e063c67a8d830b9e0f64849434d868e01c46c3432f8ae615f41a3804f08260cfc030817700e205840ad815d1b0e35fc69d8cf5023a46941f581ed00020cbc64a433f868e01840bb80710af205840ad815d0afa15cc1a8833f163e361c6a78c951afe331c08e804908260fac0008cf521c202b41e58d8d073e288219fc16102be0cfc005803903960d3219fc15b02ba05dc08e816300020cfa1a8c163068e0184009817d06d606ec62f833f868e05dc038856b02c215f41a8833f1b0e353c6ae8555192a467466384351b0633d410b841b041202b4502436b868e0184009817d02c601c40ad815f01e636348ce818f19ea0d3458f8d0119290d36038834d06a235742aa81d906da360a1a3c17702b60574026811c8667020c0438ac883332a0c898417789ba01c40ad815f09f2361c2e78d0919ea03d4247807102ee1f946c140fd951e28ec0738a9280e301c40bb8d2680e305dc03880fd214a123c27c80011b4a13741b540fd80e213741a6815b068e0cfc0af80fd01ea03cc24784a905360594003804505b2066427c836a83330d1c62040fd89f601c607e81770ad60d340b0815b02ba15f419f815f023a01340248001086a03d4079848f09520a6c199803b06f6164463d819919f601c4689437b82b6057408e8c75068e0cfc16c800522990cce2bc81610afa057c56083c281fb0d340b0815b068e0cfc0af80fd01e6003401c80f509520a6c0b28191066631d48a682d8866713e40af815b01ea123c26e833306d7272406a84231a550cce07e800d02be056c07980f5069a0cfc254829b02ca467207ec15b02be0dec199869d06f60d9c2bc81770afa0f241b589c90ad60d4419f8d4f01fa013421a8061043a035464485dd196d0dee556834d02b60cfc0af8c8f0af205dc2be869d07920dac4e48391069a056c1a38351067e057c2c880f5091e27442e180fd008a0134000837507ca176c654821d21920dec0ca82790f861f1c2db863d21f21f6c1e88cd71a5637341a78d4686d71a741a6815b068e0cfc0af80f501e612a414d816518c60dac23889d118820d1c19f86be86d7056c1a6815f01ea12a419f80f3053605941b5919c8d3b03f434e804913911a7604081770ad615f407e815f02b603d425489c3079a10d420d848f0002058401d80450d3a03546448cb7015a173c0c39092938701344e149d587fe0dc24e8c16522a5272606a8ce693870354695436d82c2056c0af800b01e603d401c8285091e072c1b649c189122ab22eec16102b60f6405689d487b305840ad83d90bba270402b89d1011227a24e0c16102b605744e18089138117760ad815d00aa02140298a7e87b3061c02983d8830f05840ae89f300ae2722030c351067e15ac2be8d250866366410e8c971a2a16540308b1f02c615e490f83c90c26162c6d986ff0bba492c0cc80711a0a34340c38a949b67018464b8d151b4316546684d9982c2056c02480a29a4b325c68a84a519b601842b5857d0872349490f809d01f9349664b8d15094a336c2ca8061163e15e457380610026058c2b5857d233a10e268ac69d1a13012407e4ceb80920472650c20f0aed30fe210820f187d108e2e787e48333108c0cc8d988d3b03f40308c9718f6487c58f869d1a0a32846e28ceb02ee36ca34ec5cf02be056c07a848f192e018463d921f1a4a000458f85790ad615f40bb84350792349c34e91e119f51a762bc8b1f0afa487c0bb83c902be056c07a848f19f600041b9815f02b603cc1a6834704fa48140c8869c99f715e42be83c9084601c468a8d0919f61874562469d82c615e42b9848d0d3a492a693c0d51a4d35ce2e781e09a4b079c0ad815f1b0e33d42e780f5091e349410081e10f1642dc0bb88451b05349667a8061192e2c7c64a921f1b1a340667581771b0533ae2bc856b0afa0ddc1ce8435079201c264bc34d02b60cfc0af80f318da03d2211c1991b42) (ReplayFast.packedGroup 6 0x1ece1f29148878305e405883c08e97255c4a0824f12d513860d18e2a8783353c342868d0d1e0b0c15f82b9053a0d0c1e0863309c223bc47688f9121a039c70844e182c61d1c270890d18be254c0738e1903463832270c74705d6059443a893b09c224f422382331c1e13040728785116e1d2c09b87210f650f062c4864309120f0422e91c8921b058c62f8289121a38ca62fc16502c6388c1328e0e8e8f058c3a341799b0605e2457c01b10dd13860b1893311da231414481a31c6505e62c3838b0162353c342868d02ca058c16182bf057213840bc88af11de21bc00d879d118a2e44132890d1c1d2e4672283971c8d243613282891c3d23160b28c5e82f305940b1893311da03fc0bc879d117636dc71f48bb834638e41cb8e3a915f05940b180ff02f21e741328e190fa7068c707479d9c5236c471344e19a9e1a340b182c3057e0ae44a688f3126e03fc2708961049e1d1e6c68e2489c30afc1a1833b05b21b5c34d89370c42260417384fb12f614143e984e0828323dc479837911f503fe00c801f10f502c66a7868d0d1e0bac00180050b12161c16182bf05720b141a1833b18f60e2c6c180b1113a226444b889101fe18cc0a0835702f2093c91182d924660b7e27882718a8e1b020bccd99174e36320a0c589024f119c23085e681ff31ec44e82eb02ca058c66b88a306ae119c23088a7113e16841ad8ff91cae06847e440b18d1e1a346a78c7b0c42058c16182bf05720b1414e834306960cec48681e703fe019c027806b1b0e0b6405886330282232c0bc80ff0e8e45043ce81271176358416e8270824f0b940934179898213144bc414191da24dc45b893d003e2e42058c62105d6162432185e708ce0f1c1ab80810162212c07b40b188e6152405882df0282038c0bc4141917623140a088ae9b0f162436b8a690bcd2436347868d1a9e31ec6c1858707161a142c482c3057e0ae41a1833b121a48cc27d91d90c661b042a38700921b0b64486893311da24d449b801f1b0e36346d981a31b6f0a247364db382ca0b447214d8d82ca3632486c90d11de23cc478824f174e391472383971c952e9e5d38da5873a0e7c80a4d9982c638947dd839d1f7d24360b281631b3224344a5896102d2007c7128e330512388a6ccc16502c636644d1801f049e243c0b48dac9b3305946c381691216093c6c6ce370346392a6c3c1632196389263dc2eb08ca0f2463d83569b07000c8f04d7f91d605a44834d3b92ba03da4d1c8ef003e25324aec2eb1a760d5a465c0e701c6230a16fc94111aa050449a40b192ba251c45589a311ca25c44658507061e0b7c07180b09aef0bac0b1804f03fe04dc449805711190f06175835718f60f026bac891030a22525c8c897172224d26b0c90b00ce22e26aec90700ce22d26a7c2c505861a3c15c82eb000600fc01c846506ae351e07b8d3b8a9203ca695c16521ed349e38582350f55349607c80f50632491a2b4c005063615a268dc1650435345606a8eda9a1b374c0c54cf585d6161c1c6849b086133ae4aa83791299339e26891c099af11bc29e847098f7161c24f838f0a7e11ca369c16502c6005c00d8019126e23b42db81d4897f113428780b70da612fc39d4a7d82c605940ea82eb0006001401882c1020e074c1ab824108aa01e24d4c0e901ce22321fdc003000a16241fd83df08b601da4cac9a9133a18ac4a3498982c609fc15e91d290b7161c22e845f0b71214e0b183c50eae216c7138e29072e214a42dc16502c61d5c0d38fad073e214e4bf859f12f91d5e47f89010b3a23ca3a9c2412301147e002814b023a02a408d84f5063613fe17a82d885d7162466b851f0a3a13fc17585ec8ac725cc2fc891c89ff335c28a80050a420482175c589000a335c68d85210a3e147428a82eb0ade158c27f800305e233ac644869b009e01dc08e8a7d18f61d4c46088cb117e0f3c29582e710a51d4e53e8cd70a3e147417584ff05ca04b43ab87530fce216c3bf8989132a0f3c22083f294fb335c290851f0a2a0bac27f89a3118a0b9c53e4a6585a23d3a175ccf519ae14542908ce714ca148445b851d0a2a16241754d0984da3a2a175c2eb0bd91e4e26082b10c4e1e4a681c1630482340a682c1631a070bc40ff4d019a020994136903a9a033e641338f6898ef014c63b4cfb8e921e123fec0e702051e0e15587fd0c521e0a225c44b0c1533d628f851908e133ae00291b299cf00140904cd789d211c2663c16504720862175c00505e204748e18a651272251c17684ff0d360b54175877f1212216c6448753009e04b265bc1650c863d7263ac209034223aa532c82118e91d663ac8a64992f001417791b298eb325c63a85890bd932a60a2811a992f058c36f827e992b230c1ad88be991f0144029891098eb468436f82f718ea058c31d82bf04f132262c481630bce09140ff4c758a2a31d263dc09708711fde29584410fed31d60b1848704fd29fe0018a7e98bf38fc73682891c9530d62cb8cdb14e614fc1ab4c218a7e1454240843106ae177489c438581ea03e426a8384978f051407a4569823a0bcc16c43b38b1e467c85584a7076614fc53984e906ad07062e28568837b06f40e0828097432cac7128e3104d23832595cb2b1c9e09b47084b2b84ce099470e4b1f9cd638b41338e4a95930edc1b84ac18a8a0dc422a8a22952f)) (q (ReplayFast.packedGroup 6 0x1b4c00f887508ca24da052c2c505861b441468003000a16242c382bf0d0e24ec37e838b126e02942338461128616f41ef83711272168472b8e5b1cc20d6c8d383cf127a11ac4a040a5858a0afc16186d10d0e225c37e8937098a0ae4499843f051a0a7443a80a5046642540408c2c8eef33ec39e46fd858a0afc16186d10d0e0ae4499828d02ca0d2c19d84650432029643a893b02ca001448c80a5030a021c6fe46d582ca0d2c19d82188da3000c01c8465007d155e16282b905860a342ac816502c6155c12883c08d23225400c88728d1b401c0d68fb48aaf0b14161828d06960cec0b28219057215642ab80050b121a341c8846508ba0ebc05283df0d220fd41288bcc8d23059400c88a10d122252346c165000a16242c385bd0716119c22f80ff014a0f7c450889510d21a2604391868ab322644d1801908ca21da2abcd75030a007c00c891f08ca21ca298c95902e621da146c0b105d6000c0b2816305860afc15c82c506960cec476828d0a62155c47b83c90ace03dc3db82190e0223ac48285f91c5e15647264557835214c416180b10b0e0ae416285570aea115c22c85bd0d2114c634482c305d6000c00282c506860cec298868d007e11941ab86d10dee15042a782d902451b4634482eb0a620b1400182c30d1a00fc23283570572161c257866c8d1b0a3415f82c311da1a1e058868582c62e822acc2671ce114c6161828d057e23b4058800302c60b1401c8ba0851b0b0c162889102ae0afc47682b911de02c414e834306960cec1e4855911ee14c432286870d0a119422e846310de23d447f82370e161a3432c88fb09761a3c478824f060a0b74146468f85b21af434d87f711f91a3647f886f11ee05940028163120a17cc10c88eb014a021c6ab8eea8d0b22442ac88f702ae23bc0018587071623cc262801b10de119c23088ff11ea0dc43858ba7049e23c416c869b0fee23f408b80f28a630b0c16288910792156447b856703520ae447780b102ca161c1a5833b0d22086438088eb120a17e429885bd11e6119c457453191d623dc0b280050b12119422e83af10de02941ef8087179a3bf41448f3287930b1415c80f703520b1415c895c83530b1415c84cd01ed02c617582c305720b1434780b1035222441e485310ab3116c22b886f0883006c47943c985860b140d4889101621a3c17582b908820d5c21f845b0792115c26288f2879306a4161886f057e23b41628891016216240b1829d06860d2c22c845511fe08dc11a81ff0bce013c319921101ce23e211ac5890bd506a60588d4f0d0a1a3434782bf05720b1414e8343069608d42ab843f08b6115c22c81a901fe0f2407f874702c621dc4a68959046613142d08e2d02d209944859211009e07fa11ac2eb1266225c298845b08ae116407f8937046a250a2abc2eb0a630d5c220c54d01e508d62d088c4835302c422a845b087e0b1411a889e81631a1416182bf067602c429381a911ee14dc298852b120a23ec2ab88fc835302c42938685057e0cec0d4893b0a6e14c42958949127e155c4a041a986760a7416282b9057e0b0c310868d0d0a353c05881a90d1e0bac293835708821b4429b85588da30f244a84559816214ac29882b905861a34342868f05d6149c1ab833b053a0b1415f86211a9e06a422083c912ae257c4aa85578dfa1ad42a9c46b0c8511060b28163003e00641e083f50a6e14ac22084651346260c4bd824f17962582220c8771116220c1278bcb10f10fd64bb846510fd0f2e0d382891fbd0f066d681a1035a3fba0d4c5590aae154c293800302ca00140b18899112e224445085370a5622b445286fd17961ad434d92231156093c18282dd0e8e1b446d6885d035231ca0bcc01d113902c616182c502f2224415f8897016222844348447046a227c15c88991a9e1a14346868f07820f2648687468783007444e845d1a750d9e79e81a71e8d08d616288690586224415f8897057222646a7868d0c420bac001800502c60a741a1834b06760f9411a8633114635dc1b3889300f205a409b89a91d0d0d9e0018165000a058c2f086d7114e0b64911824f060a0b743a38535035a36b211ac869046605640b1829d06860d2c455870705ce143c11a889303fe013c36a885910ba1c8463980b7061a020484a8894846b0f942c4912a82f302c46a7868d0d1e18840b182c3057e0a741a1834b02f208d447688f710de111c1fa81ff11d20b8c117836711ea01541e4863307810f2647682eb11f204dc26080e70a1222c465c815486cf0bac2c3845d06ae0f2c1e48367071e23e43a785490a8e130447e88cf120a14043bb43f5858608d447b80b110de111c15c81791a9e1a343478587058a0fd44a988f487eb013c161886f057e23b415c88ef02ae353c346868f0c42000c002829d06860cec1f28079078218cc36b85e111f20b6447f84c10a1223c4385823718bd0f061f285890bce0fd44814235878205e40588d4f0d1a1a3c3108003000a162415f82b9058a0a741a1834b0676006443b887510fe1ecc027896b10fa01e422082350c6622242f383f585ce143c23186d5079621641ac87e707e908d643a81570c86220436b85e10982142416c888510f21c2c11a8c5f860a45ca4b5c58712a711741e4895d071d1ece43a816502c607fc43881691b5a093c43c82d91b861ecc43e8c8b21d9) (q (ReplayFast.packedGroup 6 0xb8c0b4857718e61e043cf8867030a09bc8668e6b0de11f9e1508bdf05c605a42bb879f04a209ba3d9c1590a12113402a86f50f6612d45f282e310151ece02a844d02b2200440387210fce432c05b83f316fa020404383cd04422f8237ac509097a1bd2147c28f14162f745a18bd717b62f540ac87050a12112402a84b50deb20043f38742851f0a3c5a78b4d16a627b428484490e0a0564070867e851f0a9c17181690dea1c141478b8b171227fc284844906b612f40ac87b51f961bb47e746f5943a30046028451003a01543a1925301750a3e3828315051e285c50c84bd0a1211241ad8d1c851f0c5438281590f5646148b291710dea07cc10580550f022ffa0d7c1af18122d446018b8f14362f6438282e302d2015418a8159054e1eca0d7c17b054228940d78b4917d22fc45c18a11089201541888185003a02ec39c87a1051d06be51282a1035e2dc45ba8b5f167a27d425b844902b200748e08b6905ca2a4c515803c96d30c4438285270f6a20e428185f916e614fc5b441af85c605a43c08185177e06bc50347819f5a3ecc1cb8fae835f0c4438282a102b200742bb91850f0245c40d781f3030a01545d64a2585422d5c6198c27144a2f8c1718705062201540ac880aa3831e7445d8e3f030a2cf40b48b82a36711343da51af80aa21724edc4c102ae276c4ef89e713ba039c284844906b61c1423f4a7ba35e29ec51251af803a00645374caf8cbe19746574ea39b7e1a347204dbf8342068c7344caf8dae262c07b4a8994922c2c4f2920115112c8e7518dbf1d612c561a2834b195d208e028882292a7254c28185091645254e58a850116211d6615f863504f504b63ac812c81fb254c07e51ab8a8e460a8d3c45f06ad46963ec90b7226d13be1ab84ef23d946861fb8356a32f0e5c5945195872e23ca8c1c5d1230545ce025880ea2db129c8b0c38508dd454e2428356805f18540178cb0946f07ec20691488aa71ae42a940fd8c8228dc07e44ab8b2612aa8a2c45708ca028a6d6c3971b5a42f28a0c42907bd44e68b08364a25f250439b82f3026d44ae27886d4a23703dc885ca370cd52fd610a8bf4a1ef0c64191811aa1c70f1c06890e188c217aa5e7c43d179e109a607c5c7181e2cd286bc57522d9017e0e2805e966b171c59a4b2f8b8e2cba85ac13921692a8e2c984a50f4b11cc237838f14e614fc28a8c2306ad1c9630d872485bb0b741278aa30f4a0b4a865c22d05c60cda26cc4d909aa15d42b683730825315e18d871690230bbc4084c4d8a7e11541ab469589ae1a52049c58d1899017e2c88195077a00343b3803d08c24644049805f18ad43262078766a14b106c1be509588e211bc272849506ad420e2a4842ca0bf048c08e82f30a451ef664284250f79417622d83569ae707b46b9471d84161c721e8c4210b8e0fac1e8500b85660a6c19c827a9f3338c40ba8255225d2e5612c8255172938c60d1818b97a6203484f90f91c62062a674c3eb19d13d1e101808e9cd7187c3524e438512447a71ccbf5052a0c9c0794e3184a205ba1a9c28906a538ae1df803a9baf068c1448b949ba711d48ec4db19b62160a6e6c1ed19bd372630f861920fd371620d87189b77187c30c9090972b2e540b74db784ce3e1a6d9c47508e6137486b4db18f9616bc1bf8dad891e366691c83629b1b0fac2e791e89b0f07b48ab4d83868a0d2c13d4d7788321b3c6eb4d75841e42ca6b0c0d51f01355e30f861920b9354606a8f408c6300bc3184d4f8c3e187482f4d3b81aa3dd2686c4a9094e3e2260ac397182a2de267dc583073a465265dc2430195272623989c908e12d9666881fe89cf139c8dc486385420614147452988a214a2315c451089e27c41258b64855718ac15541b183622a8233ec2c103a114b629683110c921bc4431867c825b144c176812c99170c3c29c814298f7006c15184c50f09317e19c83450439315e11e80ce985b14fc21c4a3f8bce28fc2f54bb585123432526c37518ae0dba4eac4cb06ad268e18c8716931f1144262801b0552038c908497b8b02424a2dac2490b6a2ed233fc4bd06b611fa2cec5b119750e8e2ce83a319650aae155867e92e318cc34c496b8612050a4aec4a708d9254e4a98a4d01ca2d224a9c0e901c6294a294c083045202e2248c52909211f3e03187cf021215b42ba8137068a034a3e7c34b0686486406943a1984a1f3c1d049418f2a467247dc45d06ad15ce2308572915f0bcc6a8489f89b60b1434a48898cb243aa42fc31f10bd1ff615487fc90bb039c42cc45105520b3a405c1690f6746143d7d17103e51d2e34a86d5894211ca342c4551015177653c81d70bba275225dc48106ad0c5e20c820b224d0ae622d922a82f31c1425d8157062e1eba052c2b9058a351c05240b18c9a249a052c0a505d60b0c15c82c502f2226414689a301610a3626b81a988ae0d5a058c2bf057205e449982c50162000c0b182c3007e2e820bcc0a5051a02c4175858705860afc16281a906ae116c22b84590da216f407f8685128605e42d0893682f3059471f86d5030a246207fc0ff02f221a237ec6d30346420c13390388da7402c1338ff08d0f248c4c885f5132d158e5e6824f0ac5155e2c4800507c6263c3a58bcc879325440c28922814b02941e444ab89560e3a173c2dd05ce25c2052c28d057e0b140528557112e) (ReplayFast.packedGroup 6 0xc5442190ca82f31ff43a4815d16b22d6c2998705184a177c5aa415d854e0b8c0b4827281d31c040d78be314be2f945068be70a6600643828525009e177c5ef844d0a12302a06dc62101b629ec0748d7914bd03a615380fd149e26dc51e816901d2143441140fd854e00640738a29140227bc382831505c605a48b140db8c42036c4db8a0d02f227ba06dc0db01fa2f8c52f8a9d055a0ba4028855c81fb05a470680fd154a039c51e40fd81d2057206dca4f168a2d6c59b80fd15221c1418a82e5050501ee053833d06961a5c2b287010d26188425982c5051607c4125804104d609140bd8ab1024a09bc2c28337003a0ccc06d85df0dae0dbc03d847f08f603f47098e1903e60e5c6698e1488f701540b480511c6638bc71a86e7155507ce70c87d31c19036e2ef8333024a029c0f8826b04de0b141a58ab1051609140bd824b00821a5c2b6856509661a4c3108337003a114419e8701035e0d14111847b01b6148c05d873b238a45c425a82e302d207ca25aca5514a6295c28487050a66158206dc52301b6216223dc2a7003a11441a58697096608fc122822303e211ec25a804f01762a6c294885d16be2eb425b8c4a8a530a9c53b8a5114b612de18a90ca896b0d2c34b856d068a04da23dc705192205a45b34333824a029c0f8826b04de0b141a58ab1051609140bd824b00821a5c2b6856509661a4c3108337003a11441a282230b0a11ec25b84b50bbe298415683330a47013c09b44b78bbe0dba25ac01d049609142c284b508fe177c03d44b58bbe2d1c0288a9e88f70074122824b02f601041f2836f08f601ec23f805500a62a3a23fcded1bee37cc0d183971bde334c6fa447b868a04dc00e84510446013c05d873b0e7a1f8c3a4804f0e86298c1568784866f0cf43808245049606bc11f834504460cdc00f847f02f228545088a130e0a14cc23d80e5138a149402785df141e112437a447b8e0a11ec2ef8a0e88ff27d44f589f713f6039c382853308f6177c4f8447b8892142433f4179855a0b8c0b48273140e449407189cb03ba287c42f810b1466275c0bc8a3084e7039c13987fc866f092c11f824504460cf44de89b5137626c44d982a705c61c042ef89bf13721c142998315089214243da41af82b2055c4da89b1136e05a46a58c8d073a069c6a18cd91a6d0496162828b014e09bc13581f1035e184c1a5824b15621a5c3498565024a05640ab89ae824b1884125824504460cf41888337024a0f94224847b0e0212dc23f8af5159a1c1429980550de911fe23f84b4896f26bc4ed853313cd11fe02a847e896b14242248ad714821c1429980e70cfd11fe284844910ba1d0c52587e30e0a14cc3d8447b95aa292457991af13c904961118345048a092c19b8311024a2b545248b1315e62794154885d1512013c2914125849608fc1228223067a0c442ef8aef15be291456889df0e020aa407382e308a2006c58b8831024a05e45438953021a2ae21f7c70522cd0cde1888a47066e177c588433793c6006c2288af105522b4c02a83338eee02ea188c4bd098a291a162c0a70b3a0a3e1a586128517092430941af835e177c58241af814e09bc584826b0a1206bc309426f8c663462135c2bf0c6a1a4a0f8c4db058a1a5a0d7c33d04460d2c122823f0496092455886970b3a2b745678b0b0aca12cc26d8aed13ba290c15482e302b2113409287011619049638283150a661ed2053c6450cae19742ca85930cbe184c1118245047e092c12485df195e326c58a86210d0618cc36f9243149a0d5c29380a7024a09ac0d78acf15da2c245868af71616277414f82e30a121c1425a8159236506be13581250a4e11240d78ad316422bec5928ae313c62bc425b870502b20a7c17187b51072254c2fc853f163106be1ad81f104de06ba135c26b15b109be3828d651b36368c6d48ad715d6279c108839d00aa33f464c8675199d09ae188830d15d507c60a981591b4e273c4ec89e70bf215344f041af86b612f428484490a4e1ec43f6847a824b149c5828b1113be2bbc56f8b1715f22c4c56884bd02b2114414f82e3061a1c143da883912a617e429f8b0e814f149c310817b068a088c0d7828f054207c41358705062204945aa8b4713e22d843158b39097a05640c2878104de14045b185430a7e029c1998b5d06f23bda137c8070f6a1e8c131828a824b0c4438285270a1204944f78b59166e056422684b5100e1e8c43141258a120a8425e844906b609bc33f88070dea1ed409287a3009e04dc4318a8c84df05646b1818513d109ae1508b7716822d6c5b389fb169612d4186818508920d6c28481590f02359423f826b0f6907c629381f104de30a45d8833717d909be150826f06b60fbc0b48b85142a0c340c28d650f650fbe1ad84490f0234fc69e81850dea0154504426f8a120a845148be718722eac0ac844d05c605a425a830d030a34e43da41f18542149c382831104de14a428481f114022834513818505c605a425a8fad1a6e1ed48c283ef0f5d07c628482a1097a11241ad857713fa06143c08d630dea07c43da457785c605a468e45299442283c501833782d206143c0426f86221c14150852702b21ecc3f38451003a09bc5bf81850f020cdc0f880bb0e721e84431433788a212f40ac8527066e1ed454d85010a522fac2a18abe84df056418887050542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5948db486782920d5a220c0ff10de11044484793928a225c4a3893d0f2622da432c5870b7e000c01f8163112223b4479875710de006c58f48638dae18f23fbc95b12ae253c38487f712a12106052829d120223b445889030eae47ca289c0a5053a230c4ce899b0a2618a4420485f9352232c451428b85164212134c2691646342474f485d9bde471c6f6485982c6462a387cea310023ed40d38fdc80af16242f2870e80ab015402b891090a7162488748438b12043408586c8907311742f5459f9326167c4c8428b82ca058c8048fdf1cda3b040d081ed0515180e4c1897d0beb17d448f45d78c06175c4cf482f82ca0c9c8ac482382ca058c751816310a63f72301c603134219244aa480b864634aa3a4c74910c9201e40389a50b4225fa403c59f0b4625f223bc2b108ed13860b2816301fe200427084191c76396c0d18e2889c305940b18e6109c238f2400c16502c638bc6df8e40846b115411a47d3920221bc44888f511fa131c3e947af800a1ad43d747fd9166242407188928fdb09042f5405780aa015c45947af8d6e048202ac05500a21eba02ac86b00aa22fa3f3c877049e21e23e9c1590fed1dde43f81590eed1ece110899112b225b44a1824f179915de001837510fa21ec2bb88808f630e640d08ffc8f0b162408687848f5f21f402bcc8f00ae21c23d1c8710036224a3d0c16502c6091c01881d08f3f02ec11b822912551e760b2823f04311e06001816502c61e023c2c10b0d8d1e06160803b03a91d664a7898512c61d6449c477792a226444b2893b0eb31c2c16ec30505b91d3601e81088e93475462d4745850e1d12042c08511a6021c43640858112021443945b3814a05940b185b28e7b119c052800302ca058c38a874d024916ce2d981248e47068c775468982ca00142c488d711a60614391846508ae117443688dd07be1a22391c8e102ca161c46d85bd0b42197c77d47158006119c231803c8def0014050845b01511bc62c4845508b2179a36fc23d042d1a4e1cc88f28d0f05940028219043608f4051467f800605940b190ee8ceb161c2df846310a919760b281630cba069c0d68ede8cbf082410790068cbb05940b18ee903423bea32dc65d02ca196c779465d82ca08241078ff08cb7082c78646479262191c496465792e6191c4b7464b8c9609946db464b9bba3d0a315c9490c8e2512307c40906e1180e323864b12bd175e4d5864d12b509ae0b2826a8b63059469245ab82ca10a410d457786b615722b6c1a11df915ae34380af815e17e42fb89a68ac3058c6c7455f8e161c244d2455d82c6059403d855d035a06847fc455d82ca058c27a8e568a6700142c4843b0abe0882294d1cb06ad148e30985750d2d1426194831b0d8513d645d879c88ff151c84b4367830a17dc77e42f78d8e150436142bf82a605644e7426b86320a6a07dd1830dae174436190ed01f60bdc31d82bf09fa1afc26081f708fd07ce0f9826b06cd12d60418f2c88ff15b42ba841288f7091430941bf8a2e14f41ab40fba292174436b85e908be18ec87680fb2306145c23d868b0b6216ac1ab81bf0a8614f407c447ba29203ec8c1851721da1b5c2e885e908be18ec15f847b08fe1a5c1ab865f0cba150c07c447f8dae18ec26b80fb230643b42e886c305de0afc23f8b03096a130665a8278896b452428b85d10dae17a422f84fd082511fe26682ef0ba217a415f827902fa09244088281063a03e223dc0fb21da1b5c2e886c305de18ec15f84b481f745242e886d70bd2117c31d90ed01f6145c2a083570d161334341847b0b1605948dd40fba292174436b85e908be0afc4e382ef063e0a0430780fb214e1a0c23f40fb8aca03ea25bc82f0c2512d6668827888ff0d5c32b82eb0b1511ee2e88bcb15fd06fe27a82bf0aca460c4e383250dee2044927829b0c1e06fc2de447798f2131c391444d884a3282224c4f106ad0fc62ea84f707b509a6591826904ce3a1a1dec5c521b2083c8ff878a808f011c301433784121c5485d43338b2e0652162c1cb077a15aa147c4b10b2619aa145c70321421c72141c45d09ae0f0a139c6af0bfd09be0008a9684d706840d68f58835f06b4680415d8a120572053c0a71b9e11da0aec44902b905e60bc81af0a16143455441af82f22a9c2898c4882f314242878511155d05761ad83f081f71bdc147869681b713348dd40418082058c06d80e985f61d6206dc04102c6059405281250bc2000c2c380e901b603ec26684d309b6135c44b889311220e341b9889d007e057207dc0a505d61a5c1ab86590cb6153c07c40db814a0bac07d80db0d2e0d5c32d8d4682bb05a403d40db899a02940b280db01f6133432d80f681fb038c072893c81d3010407482eb02ba136c4c58357095e03f20aec04101d2057405282eb0b0e351c5c9868306ad057607480a50cc203f467f8698824b09240e940fd8c6611ba074c0a502ca2ac434b80dba3761a4a020c5d70082184a03dc07b0f3a0e7c1cc8fd2814f13043fe407b9c4e3f240d38fac80830494162828b014e09bc13581f1067a088c1a2834b048a08fc1258ab10d2e1a4c0bd80410aca12cc31081af0e0201ec06d80e9054e03f452c8a4f14de29c44db8a75062a0b8c299870518e6177c535844d0a12158207ec15d01fa29ea0aec27302ba05e44f74273854e30cc5d28b570e0a) (ReplayFast.packedGroup 6 0x199c1c5816502c616e42b581d5104623bc4808757120a1924842409580a6025404b893924661524175800306ae11942308467018602fc060842b06e20a8c2b5828b014a0a1c154814f05010aa691985890db21b0c36082ef0aa50a2e0b281630b0e16e433381d51046241447789010eae192414542a3a466152425490f480a748cc0768052816b02d40b9873b12fa26644c287e30e8508d643a81731285040e00180050bc2177c03c40ff800600ec25880ff100e2314298405380a64762071c5b90f01014e02983cb246615244fc860f0dae014a03ac23508d1014e3c283cb000600ec49c92330a920014029804f00ee01d407182a90562190c2f180fd0206088c12082a2856348cc17585890b0e13241ab840b08be35a431e846b014a1b043a986590b7a1a5a154c0050006014c03a85e500ed0a8e2c385bd000600ec0b2816301fa07cc44888ef11fe23cc43783110546113c16740e3800a000c029807500ee1794919854901c60a3c2648410851f058c31d827e8207000c01d816502c6161c14385b902060754163428782ca058c2c380a5099a329434c419f892e48ca096c49706ad040e001803b02ca058c2c388cb0b7e07cc4324057a4660bac2c486d723b245242f484c9234d014e1e58003007624e40b2816300a602940718057113221a44468897053e0b940818051025a03fc44885b303a2075411d88a70b362254186853482070f2c02980e32466133408140578796014c0719233099a24e402b810382061c4436b80a5000600ec2c38699033e17843a985bc833f000c01d8163121e24243d18ba0820748cc2a4832b0fe5038e0b1827f0c6e476202bc54905d613341ab843f014a000c01d88b300ae24dc49988b710ea230c151805119020a3a02bc0a5000600ec02b80e3117a014443d40e38a920bac266835703ce015422a845f05c60aa421f88b309c61314071801b00a20bb41f9890d1182231c14382890cb245a446640e385c621ac442887f01c61c2c28787e7022e220c283852b22ea04aa02bc2e30552000c01d816502c6040c271812d003e006c437886b03a2038c1118056825b058c1768ded04ca37aa081c2e3055205944a688bd10f6038c11780579972143c7448287106d014e1e58003007624e40b281630b0e1a6c02b80530206232c0ea824906860aec2cd8b65056204b44bf889d129a22f443d893700a2038c28784771d1104b649c83cb0d36015c0298103000600ec46582bb02ca058c0ea859b0492161c1a18b65056204b445488871192067c4a2822f131d04b649c83cb000600ec34d805700a6040c465829d057605940b181d50b3609242c3834316ca0ac427188b30e12130c174855710d222ec44b822f05ba226c08b88a50a5a22b43d7812d0c5222aa2abc16502c6006c435887501c6143c23b8e8903da3cf2287c1631d1607b479f4477851211da271c89910ee22e449980e310610ba61f982ed09861c2445982e910d22234228828e87e705940b18e2303da37ba176c1631c4a07b46f842e9851228b2158c0030076058c48b890f0ffa242444987a31c1a384413387968207000c01d88b3120223bc479889110de22c438482b100361144147810311d10a3e0b282e9045e014405d8def0e8a37c2081c5e10bc6240c47a850f05da31dc3bf405380ae0f2c001803b0b12161c0cd80ff0b7e0fcc081819f0b4622f443d805300a225d42f1890e833f221c464805300a2261c2f1891682070f2c001803b0b0e066c2df80ff07e6015c300893902c638b40f6810310ee22e448580530bc6253a081c3cb000600ec2c3819b0b7e03fc0b28e3f127248cc24788c5030a200414781450b92396c5fb8e0280af0f2c001803b127248cc2a4816502c6161c2dc83cf096203fc403874707e638fc716819f03da155c02b89ad020620b4454889922ee0a24659405782ca38fc49c894d121e061402b84e3123d155e0b28e3f1272256448a818500ae24ac271c32b198d040e26289ad1066482406a810289630594001803b02c6161c2dc81d511de23cc448886f0eae23fc5508833241231ea1f9c16502c621721e7c165000600ec0b185870b72075491985890bce214c2f586dd16ca360c43281f301fa183c4fc43cb927248cc2a482eb00060594002858902c6161c34d869d09960d5c231845d01da25542af83cf09f60fcc09085e70bd628fc35b8d030cce15ac3db86750fa62004751868d0ab20f2c1e043f3879e0bac4518136879f48cc00282eb0a92132c1ab845d000601dc4218003000a48cc2a482eb09960d5c22e807908c616242f3804f10be10fc34e89390d361adc35a832b01da22cc2c4800507be15240b2814519561c0425885570f6608ac3ac8777079e0fca115c22b046e21ca1f9c7590eee140c29583f309c61fd43f04955814a48cc175854909960d5c22e846310a612a4875485fa466152417584cb06ae1174231816310a609fa07ec85f01fa22da3e9c7d311ed04b6455812d1119254e0b28327043124e60789232922323dc8bc87d28c1f000c3078d688857161c215838a91fb0d5c26a80f686ab192c81483551f75232e0b281630b0e46040ea82490b71230e00b801f003623b443a8247230122fe4a8891b0bf2257a45dc88d1126014443448b382b2055c43448a386021e12438c5890bc2091435f86c281fb217c07e889690db)) (q (ReplayFast.packedGroup 6 0x14c0b28163003a09040e982b516dd007611485e1018e013c0f3923305d6000c0b2858902c6091400e833b0dae179434c915500e61a7401e8807010a0c6c190821b06521b240408431046a14c458f846b078215dc127817312d90216001803d05260cec34c880700a6059400281630142053c17b83110d6e0c9410782e90782246c127891880e7014c9198165000a058c051821b012a15ac1678270803b091411485e1018e079c029923300060014663801d055200f40428073058f1d3c08e4085998e08a42f081e7048a007406380530552000c01c80950ad60014027923305d616241ef82c706ae149c07784ad0552005c1d183c90e721d74042892318562372042c005014205940b18085230e1c8c79643a3800a02840b28873074621fa1e4c79f088e114c4c842c78b1200141ef8003018e331c11485e1007a00e404a856b0722005c02980a1009e48cc0b2869b087e0ec40778689058e1ce43cf887307ea0e8e43b8185010a461a1d0c87507ea1f9c5e642c7a2ca1d743c8895f132e0214645401d80a60014050923305d6000c34e8545007a0d5c1498455058e0e8432e820f10e6007448f43a180060dc400280a102ca058c1888807014a25c41d188e1110a26144be89a7133214ec27a8705097a0ddc1d043a38b4217d44c143118e8e05940938e3f0b922c7412c8034858f0bac919854506ae10fc149869d00a6001405085890d6a1c043f989c30c8a0bdc110820f06ee24ac439891f125a007415784c307450afe3c886ef11c6192446b428782ca3bec1058f2c848b08a42f088ff10de014c46780c7009e48cc1758165000a07dc36b824511d6331c10d833b0102028c34c81730d3a1d5a122c8ff10de0bac001808302e630ec2fb88f70d3a00f414387568453031c027805305d6000c0b280050d360b7c1ab824508be365422c846300ee028c17e860d04360b1c188833b0f020bb460882a9057e240c47a890111e623dc114870709861a3a154c165000a028c10d816305260aa432e81271bf6068c6fe4229919e21bc475890311ea23c4114808305c212fa188c245018e16240fe8871063e13ec36342c785d60b7c1ab80c7000a117c0018d950c1a162491980a50a4619648ec846b0d81091616f8245018d09c642a82eb01f61a7416342458b1210442f3419f800648cc267803b099a0912063c0c70bca09c49198003033e0c442b98d2f07910c460cf80c70bca09c416f805324660bac00180050b1210ac22a831107ae1b04363831f0e02331c05083f2833f456c0cf442b82ca001402980a30436031c2f282710bc648cc2c385bd079e0294266869923b218dc0cf4271a466132c13843cf879e03ea1f9c455087612641ab43cf800600f442a800501420aa417b88eb11fe17dc47b43119446104a0cfc0c70bca0b7c0cf42f7900e049a176c5890d82044436142dfa466162416f419f833e0c4406385e504e2000c1e482f7007a0bb468283cb86960422176d2330b121b0c084833b05d90bde0b180c70bca178c91981650b12161c1608d0304820bdc36181ff03a60ce43f985b88793031c2f282eb0b12090c2308d0507910c4606385e5033e09c417580030b120c4401d803f08c2340c1e4c2f706ad0c4606385e504e2178c02992330b0e15cc12280a50ea616f434b866101e50916431824484e348cc175858908ba1d3c1388356848b05940b185870b720754432844103e603543a340c7818e17841228c891a0a0ce42c486c305ee48cc176c4a90e01031e0299233000a16242f380c70a7a047455d8cd68517021446e887f0106248a063c5890bce0bfc145923305d6031c1ab84cd099e132c09b83ce85d3236443c808312390aa6042820f1245031e2ba816310a6161c2c485e705fe2d946c182410696014c51f8005051602840f3923305d6000c0b2869b156a02540a7869d0ad60aa406387b7077e262c16382cf810a3cb43918efc858f05940b1893b0b3e1bf47ee40c785d61a741c88005014205940b18293076e19d40638ab30562021449d83c90da50ac62b68e04855315ac467886f120a23fc3a48790852705940b1870e829f0014050800302c6161c01e85bd0d3203ec20e8807024e083c48c891f10e6007458f41278cba380a07dc5870b7a000c01e816502c603ec4038ea31fb903ee2c385bd000a0284467886f11d61d5c25a40c79c5e3f647e58ea11dd602b461e409580a6001435b86b5024501f614585e680a713ec00182eb24661524029809500fa116c0638357093631c421a40c786ae133c0a7407d80a648cc2a482eb0b1201f40cf812706ad01f603e87af11460bac09b92330a9201f402980950b120bac87a849d06ae1ebc06380c500ce438a03ec589012a014c49c92330a920bac00186c9063a03ec03e835708ca118423383710526031c06286bf014a025a149c05308ce11842c4828b0bd501f602980950b121b2418e80fb246603b42a482eb000615d403e814f819e033412387b681f7059436f407d9086000c04a92330b121b2418e80ed099215242ba849b093a1334259800507c624e417581650d3603ec149807d029e1edc2f0857d0ad603f47b58fa105123d6a07dd2330992132c247816307ca177c07d856b04fe03f476b8f8f1f0a0a8e2e79092812b48cc24b80948517058c17f921c829f22640ab87f681870a2489140978b0e) (ReplayFast.packedGroup 6 0x744838223045a08c435f88eb12560f1c0e78a68848b014c491891d0516370c91982eb0b0e1094210824505be05e41c590650c322cfa122c0530516001405481630d6e15ac1e3824b14d20ed413f864b0129090e483816305c608ce13f809481a3014c469853902a648cc175869b07de24c42a3847f0d6e1af432c8179125e24a4496891f0e0e141422184c30f6902f6029806b0516370c00e923305d605940b185870d36083c1868243017a2374468822501a2233c0c282a11ae2400c7da841b083e07ac7ff83ef0716239c2a3817881a3007402988d1051648cc34d82470d7e0a7405282c10576238c44780950e12055c26382e30f56485c8b29177057e239c23f86b70c8a19ec47240bd841e014c035828b000a02a400e816502c6161c0448913017a091435f80a504c208cc06881d508ca16e2130c1650b0e23dc2dd81850b3e401a122c20f051605940b182471b0623dc04a818502d23ed205ec0530b0e119c1e3824b0c261afc05281cf017a16fa121c8d90112259211cc24f04fe246211ac85901e508ce01880f282f3132c232835682d748cc2c4853d236103fe1ab80c7899e03ca04ac9191276022446a401f99ae0d5a00ec05324660bac00280c7003a019c00f84cb08ca025205ec03301e501ae46b89510112246a00fc053017a000c00f803f00d603fc33f40bd818e0074033801f018a014c91982eb000a133c04ac3570a7a0472035c0c7003a007c062800300d60dc491982eb0b0e02542dc84cd06ae0b7c36b848d19ad02562cd80c7003a007c05e80c500d648cc17585870bc20b7c1ab84cd0b7e073c68d8095093614ca04ad233018e007400f80c505d60b7c1ab84cf09921334033828f0f2612cc00b806b009e014c04a89a301e504be5e6865b1245025614780fd0c8205e4173800306e2058c09780951e823d8c1338f7a825f227445e8c5312f1025664a812f0ea21d543ae9177012a237c492898d12ce022429c896a812b0d6c0b5401f818e007400f806700a60014663831b0235007e00180c7003a01ac1b8824303ce014c919848f02ca058c2c3801f078e034404a82290b7a116c1c580e5123e24ac475807b0b42157414987b106210396107829311ee0224467401f818e0074033806b009e014c91982eb02ca00140b185870d361bdc054854506ae132426684cf003e08cc2df80e503e603f4147827f0bc2214a072c00306e222c447c889111e623d4072835b046908ce00184cf09921334259837102ca058c0ea8753194e08a42cd80fd0bc205e43c98235046625fc3c18980846b05940938f52846705e464a82e5025e144c3aa835b22ee05ae1558986824f082c7bc401f800601ac1b881e702ca058c6ae8921123e2494496889506b603947a08f531c263d8c00f88eb06ba1d4c23b82b512350256001806b06e2019c12181e702ca058c2c383c701a2116c1fd838b012a05ac48f8923230e08a447585bd024e069c27a422982ca058c2c381d50ea602942dc416b8b0e0e2c0b280fb01ba053c1cc820b1de9053e0b2820b1ded03764be85f712ed02567028eeb1dfa3c5c79081a102da3194691401d80a648cc0018587003a15d426684cf099600ec04a80dd0b7e1d4c07fc2b501e503ee0b2820b1bf903760028201014205940b181d508f603ec059820f050d029e1048e02812b48cc00e84cb0006133c01d8575099a132425980c7009e05940b18587012a07543a98ca70b720cec2f0879d125e21cc48f8925112a246400d80a6812b05942c385bf012a08e4663821b0c260c8419480810cce03fa059c8070ead02562208873123e2494496889511d608cc22882af01ba4842042c5cf016500760298165000a058c04a8085003a080410780a100e7082c76f401d810a48cc11485e1003a161c17580730d3a16e40b185bd0dae2acc05288890ea6005c2a2835708aa10fc074819b082a166c063804f091e05942c4827118ae086c2d586c9010210c426e82350a6205ac0c48fb1029e3eaa0b5c1631fa2053c7dd4085812a48cc11485e1003a161c17580730d3a16e40b185bd0dae2acc0528889018e07f41818753002e15141ab8455087e03a4337819b0b361b2c02781e700a605940b58085048a09c462b821b010208d42988261049e098c3f3853512d909c64958873124208ac2258b310f3d09160b280050402083c050817384163bfa0b5c58902d60b5c364416b85d648cc2a28357082a014c247816509ba1ae41968201043616ac218816b0312408c2e380b282d705947f685c902da19cc1ea4095a46608a42f0801d0b0e0bac039869d0b72058c2de86d715660294444876f018e15141ab81fd01d2066c20a859b009e014c24781650b12025404086f7086210a411a85310402315c36484dd02d61b4c0b98189204d05ce133824f224e41da0b5c1631fb23f040a7c24f224d0256029923305d60594002858904360cb435c89c318fe0882042c61904ce18bc0b5407380a6059400280a304360a2c11485e100e615ac78681631dd600742cd80c7009e1b5c798826704fe08d2039c2290bc248cc175854706ae01cc2f2846880e700141758589246608a435a89c30a8e0d5c35b805302ca028c10d828b003a1784063804f077e1174042833b183a01ca042d2330ea62154429888880e70ebc1df83910b3605940528675194e1ecc0b983a0803b))) (q (q (ReplayFast.packedGroup 6 0xcb655684a91b650c268d28c2e840f173c10490ff0332081c3be830921be1dec1968cdc8557165c23782ab08e510ae02684f90d3d0b1e27682c6883f0074795441188f22ea20d7c1af1655103e78282091fd110366ff82091c6d101e1c5838f095a23ea200c1b5036e0a021fdc1ed0ee6338a1fac00b02f90fce2e3843687df186c2e5881687af068c104910687ab0a7463290b8879f06b41ce8b0121710f2630b85cd10190f0e23a8c0c876b1f346d642bf88e6163415f43a9884a30dc11243a38b9a1ba21b3c5cd05120b440cc432d8a061d02194c04d101d0c968da8c67091e13743f243138b96171c8434311840235ca186c00923e10c0e475800680cb14e409f405d91222904032805c85ef012405442ed8c36362a174d10921fd0b9e210820f224d0836338861504190b8e217835685c3120c24a846c85bf0ea468f42d5a2f6023a167c2c916f5073e16781cf1de90b3e104820f1ff50b1e2728356857f1a04049866b064a3272158c26705390abe14c80f8855714546118c34853f1a042c68a850b7e118c1e1429d835a05ba147c2e10d4509ee30a865280a3115c028412f844204ba138c5c721b909860b38ea2848b108460742438b9a39aa11ccda5172108d62e890a6812b025451c405388ea014a119c31b0fa908c62c8855a845f17246de42258b924362111c61d1b7508662698970833f0044200417380161c7a0b5c5171899054e2c88b3a81ff153c87a40d38b924302068c61b0ca9033e340863b05f6431a05bc82b081e07ec6518c450b6a457404a40af9b161c6c64240958d4e004c1ba924b0c7216d42f7407b899a0d5a03ac16502c615743d8807a807309e4320401d807248cc00e853d2355015e36b8508803b00e400e805680a7014c4ca86271289014e316899480a3116c22a8074807348cc175800302ca16240b1858700a22acc0578c1f016e0d2c15a82b701fe00e416f82ed0d821edc1ab884b0966132c07e85bf03e6184c420403981fe02dc1a581650676086402882b7056a48cc559801d00a60bac00285890b0e00e404a85eb0c2616fc34e81790152438c3b38d6d19ad02f649d85f9123102560b2821900a648cc00280950152033c55b8069058d025617580030d3a151401f8ab701a6101c67a8432807302dc17580ff0696059419d821900a20adc15a9233183e02bc559801d00a6000c01c80bd0bbe215404a869d0a8a067c1ab4095800a02840b1828b0ad60aa404a8eeb1e62099c47640bd80a602dc1a581650676086400280a100a20ad415b8003007203fc9198c1f015e2acc00e82eb0b12161c34d85eb00f2184c2df869d09960a2c1ab80950a7a24440a9869100e602f40b982b10c322ff4068415382ca058c6fd8de91c0a37f470381ed0c3200d207fc0b70696059419d821900a20adc15a80af24662acc00e80530b12058c36886750dee03fc03581530bd6118c22c844105160aa46fd88ed02e623aa0a9c5df08ba11541e74143881a01e207fc0532466014460f800505da1c4a05bd23300a2307c559801d00a60bac0b280b7067a0a6c25780ef093a0d5c19e800302ca16240b1861100d617ac22e885b007611540ea8687079d02de05b858900a20a0418c84fb0d9102de028923302ca0ce463640afa46605942c481631b060acc805881104f6198c17d86c280a30bac9198051015e151400e805301fe162405b40d182ca083c1058e7a816f11642f5407588b201d2057c053246601442a282eb08aa03fa028c01d00a648cc1758165000a1624028821b0d0e028c18d816b01fe01ae23390e080a30074029800502c602a403580af0446241c4698923123621cc0a9830f0a72111c11781430ec61d7439080b700a222d407980d112320b8c14f87ab1a2233dc1338cec844702bc035800500a602a400e807302e6088c16a80f310b224ec46a890910ea14e4112844706261d8c39081ed016d088e00280a900e605cc08d822301a203ca111c93503ba2422068c2f910b102be0358dc3000a014c054801d24660bac2c380af024605ac26e8179071604bc11180d100e5088e0b1891b04722472068c58705d605e41c58d1302ca02f40b9861901a2088c8c390e91df1088e68981850cd1073e1058f1681a3242c0ee894a815f014c03582d5015e0a7405281cf046a03420e7c2c9000a014c0548dc300d6344c0b181cf1dda3b8403986192165073e05780a500d6001402980a9003a05cc48388d31246246c0e7892d1afe0b8c29c870905822fbc44a41738cb6099c05e40d1800a014c054801d123224ec46a8933121225140398153061e14e4112870906261d740f587aa815f01ac0028053015200740b285610d7e091c1258095015e02f40398267128624ec499836711d901ce0b2816300e63baa05ec16502e63cc2057c90711a6248c48d891911d624ac0a9830f0a720a7c1718d270eba050a04ac1631dc2196c6bf891880d7370c00280530152007491982eb0b0e0a2c03580bd0cb604bc469892307160c3c0bc854702d612ac0e782430446158435f809504960a7c05780d08447001402980a90cb648cc175828b02f2151c498816b11a60c3c491834b053a02943c380d1125a013c2108649225102f6029806b02c602f41278232817b014c035828b000a02a400e80bd11a6248c48e830f048a073c12180d1053a0a7c2b08094839f) (ReplayFast.packedGroup 6 0x23fc2208443098a1434172870b019a013c0aa405580a2000c1758079014a001404283570d2e015401f81cd0502053408e853d01e9015601e82eb02c603a4028863301fa02141ab851f014a1a5c0018373003a01e4002858900aa460412385b30ea60cf48be85eb05b2104c279812080ab000c00285870b7a0f1c2f085df00ee0154088408582ca036a03cc05105d60594002830105ea046c09085430a51014600e82eb000a1b8c18082f5023604842a18452807b0bac2c380a7016a00f403c851500a20d5c266838d178e10ea028c08500a104462208dea810b02d401e800300f2029c0b1808501d21454052801d05d6161c2f082ff0bca1b8c1b8863301fa04441ab845b007608a42de84410d2e33e42824111a39a029a042c6f100f2145405382eb06ae1334272407980f20bac0888545014e13341ab845508b216240424079816a00f400182eb0222151405384cd06ae116c01d845508b202940028587026e01e411485bd0d2e1984079814703f9044605a803d01ea043423940b5814e0bac34e84ed051900f605384db003a0bac00180050b1214c42a280ed06ae116422a845b007a01dc08d86f10bd60bd429a403d85d6029c26d85310a8a0d5c22a84590b1200f4042c2fd0bd500f6175803d026d01d61cf839920d201d420e40838b0e16f44798603052500f62c482eb014e136c298854506ae116422a85eb03ce142c07680050222048c26e845b087e000c052841502ca058c02781f70212005c01e81d30b36020c43d8881110a21f425e822b02ba08040424083803a0564041854b016a08dc30580bb966202ea05ac999134e25f447089850e0a14ec37a4083816a08ac47080831255044617580a709b614c42a2835701da007400285890222270c2b486f7094e0882298c0a709b60bac299835709db14c427682f30a2914ce285846e845708ac305883315361fa405d887b11021d0c43e4515800a052429f811c8a17115422c80a7003a1624378863323cd13b600e81490a6203e418c82d888af05940e7829301c638141cf88f28683000c1b98005123e0c0c271855c80a7014c285893c85e305945418ed904123d72053c0a7092e029c22b8587071a0bc45e3842d21ad0bc692680a681c70a4c73490570d2641a2053c457082a007417580030b0e038c09c8147028a05241ab845908aa116c1b880a701da03ac1c686ff0cd6175c17882c10b0e115c17580e302920d5c22c85b9082a04e40a2845b014e000c22a837101da0e34075866b028e007437f85d705e205940b181d30b121fb2178c5870b72000c0b28163016600f47ef900920b241ac73681a10d25029e2c385b9003a000c0b2803b09da0ff405984411c7e39bc70180a70b9a0b441a040e388ae0074175800505e20d0c29685310236048c1ab868508b2116c0718515056e0af407c846b0c821b8c37842f188ae0bac00180050b0e0bc4298811b02460d5c342845908b616e4299803d02121456001803d0166161c2dc8371000a048c00e80f509da11047378e5705a225844b1846b0a2914ce22b82eb02ca058c46581d30cfe0d1453e813685e3115c00e82eb02ca058c2c385330a8a0d5c22c845508b616e417880f30a72074c2a3c33d068a0b6229cc0030e9914d6682833d05b10bc62c385b9003a000c077831900760b641fe82f305e222bc059844100aa37da299c01d05d6161c07c831904d60b6433282f50de215fa22bc2eb0b0e1a7422b8ce70afe0d5c33281490b6214c21d2c01d05de0b62147c28f074a142e02989950c52266a1d2c5870cca1904285835b074a191c493450b8b0e199432089690cae226c0738fa4874b05941d28ff304123c3a1d2c01d05a203547d3435b803a411c1689090851f24fc49a893d123218ac4a4894700a60c1c285828e82bb05741ad83a481c702942c3845908b6038a272c2eb16da13921d1c2d1074514c6002853f0a9a048a00dc91f112a006c439452d803a0cec1a182d88a57128c07c452391fe24142f988f6817b02f44a4451d89aa262228bc16521a102a600280a906421a1a28ac35b12cd0e8e30f83a28a27127414d437986f217e4263450f82ca123479345098ad60a2c702450582ca058c0f98e191c2a465470944f599d62542073c96701ce24d2276c5870b72000c0b281630076075405984411c95139667f835686f326841bc898289c72484492835b123d131e491892706f2247a261c16918b912fe0f3803489770bac001837306ea132c47d44b5873a44d435444b383da0cda258cc2d08e50e9e253838921560e9c2a1915308dd12be25383d8895b174c2f644aba12a13b42384499863e1bfa1a6c45908c60d32214c489236a1a741b741d78ba60d1c0eb84990bd50b8e21482e289330bfc656448d841e082c77c43db89ca46e2163c485058e0d5c1ed847287b30f6407c44778a3a12ea236c00d2339114e1ab84cd19fd114651c8bbd0fa1067e34e819e889f3f5c28c8c6688070cec10e43fd82c605940ea43f1874e0dbc22a914e83530ff424283f103520dc21fec3fd234106fe2e9840307f206fc4e1444ba0421b9c80d43db8a7a15141ed44478096450221bc7d5080217b417d8180877310241dc800d06e108f61c8882a80534674024843d014608f4014443589124762219c3b906e110c633b84ef08122b22217c615101a2014658847500c1)) (q (ReplayFast.packedGroup 6 0x86c09791010516030c0348005007a16241ef85870716059410d812f00060dc445f80971246138c8c382891e35025e2c3803d07160594287807901f603240e7407588d6007c2ba8005017d00e601f801f000a036c01c83f70816025c82f403982ca00e410d803f007a007c06d8461051615d42c382eb080e1174066800500ea048c0df809680eb059410d801f0ace00f400e81630b0e014c24c867d0ad616f40418e0500ea3c5a06dc03f003e15d401e80050b120f7c04b80bf824614b4084409782ca00e410d80cd01de123c01f803d003a000c2c3919f08d612a40978061220215ac04b828b018601a677e8e051e4201a47994097803e00f42c38465012e02940f887a10b7900e601f801f007a10f43508687007202fc19c8c40819b00fc00f857507b1032620c839912ed01e60a78f20807f007c2ba803f079601e2058c005007a162400f845d07be0e440b2900d1e6641bc83c82090836372a03dc41b224d01e601f858701da03ac8858147028a059410b803f02c619f401e858701da0e3c075801f003a1dac03c807b1e023bf47818ef70dce15ac4cb846306f101ee0a280eb01da00fc0b281630cfa051c10b801d0ed601e403d80c680f301e403d80c9041224c4058891a8193058c7398c751fc501ee01e8587071e007c00285890ad622fc107846308be24c44918927098e0f7c210864d20cd01e601e8587071e007c002858900f215ac45f846308be0f7c09782891e46082c263407982c638147998eeb1e1a068414488ee807f00f42c380ed071e051c0758145003e0594082803f0cda01e410b807b0bae07c439e83bf0ad616f40cd80c701923c84786828909e9032601e8587071e058c0648fd51f0a2ed481340c9807a082426340c782ca3fc405ac0d51eb501ee01e801f02ca058c03d856b01531c54306812480f3161c336801f007a0594308821b0ad601e40f885d700f73e8406a904280f3007c0648003039a35ea01fc01f0ace01e200fc2eb003e00fc03d80a901f2041c43340a9807a02a400f807b007e0bac08380eb06ae13c42a840a9803e0adc03d82eb000a041c07583570a82048c08e80530ff501ee01f801f05d601ec26a835702920f6203dc46f007f0bac00f84cf09460d5a01cc053007a0c6c4a98686803f00e405280b500a60bac002801f099a01ec1ab8549023a1fec6a3401f803e02d418e80f4803f02d401c80a5007e16cc2c4801f0e2e17a2029c01d0a8d00fe05a80530072007c17580cd018e0d5c26684d301ea000c01f801d0216045c64b80a8818f02d401c80a52256031a066c03905d6135c1ab912b05d600e426b8357016a0294063c26b1a8d02d600280b502460bac43380b50072133423940b580720bac063854306ae134c05a40a982ca058c32180fd019a02a47ae81a11e95033632180fd1c3901ee29e807a818700f40b18eeb00e63b9c77284191245014e01c862100a602d6175847109e201ec2374053814a0bac26980530e960d5a029c2eb09a6112201cc58700a600e4078801d0646052405a86ff0cc902d6175803902920d5c02980f1028a007c01e801d0006161c3b5880b10da346c1a5852d056618f414784d10b7e00fc05486130ad60a4a029c039003e00f400e82eb02ca00142c481630292051407b8357091e132424e849b0c7612ec3b5827f1a36014c061810d02160f8c09780cd016a0d6c02882d12022082c84640cd803a05947ae8fa71db20d9c7d240c382c618ec13f805301fa32dc7c38f4b1eda3dec7d280c305e1019e0b182fd00ce487201cc01d000a031c08e812305e600e2063c2eb01ea14f409640b581ce226a054c16304fe00f42c3838f11da05041aa40858a7a2752020c2d103bd00e616c831901e5007e01c801f008201e600e86fe8083153c2a08040803f007c17580790a9204b200fc46f003e01e417580b5029223f200fc0790072007c00e82eb01520d0c04286e30292120c1ab40b58a9227e2054c1650b0e0a6c0788664810b00741758343056619043714079807201e400f801d05d60594002811b06021b8c0548357010a27e432080b50566144a05ac0c7010b161c04240a98072010400f85870a7a0216332851701f101e600e84fe80830074002811d02460c0416c403985d60014020814700720d5c07a853d02460c646a34051926224b4324891a8073051c0208039099203d201cc2eb003a0ce4371833b003e058c01c4041828e0bac00e83390dc6007c002804106ae0144278812280a30c64295404189aa1474320401f80a218cc175804109ae007a020c2eb00a218cc02084db003d01de06a8ed680d30d4c78b4055883215ea020c03d05d601e402880a50006162402a8525008201dc3458357010a019c03485b3049600fc14090e3029a029e05480f2810b161c00181650076040c2de9181067a0a6c6a340778082014405281650d2e2ac48dd404180060144319807900aa14941b98587007a0e2c17580a502ca1a0c34083570cfe0ff40208069010a086c03b85e503fa0d040a686f901ca0aa42918456810b00f4002814b014501de01e83fd0b0e0e2c0b2821b049a0a040a686f905520a2c291845711d501a62c4806900ce17aa02ac16301d2000c028863306e6161c01e838b014a0bac0b280fd00aa1a0c34083570cfe0ff402081f30a4e147c28288f7112222c447c88ed11e6) (q (ReplayFast.packedGroup 6 0x200c39381ad073a00846bb9255214a169a0a6d1d908ea2f220a5c48109dd046e20c811a8293084465f4023873236ac01187c28287171c07740a78912029a0a0c20b0832447c2c183f30f96193489b412f89ce10c2096c289040d049630e828905d1046e2aa8475014d045e0f6803482230e64075410d94da17ba058c2670161042e1099192820f106489b8103982e1dea07ec5cb102e1c6c5e9881f041e08946ec842104e500c60d68771103a00c414e40fb883636aa078c5cb0fba1dea077c4190b0643a43e5920e81db0e5c2e780eb86fa2e343e384750fb6444c23840e98ed20ac2073c26f01cb003400240e3883202cc3ec877a8007000c2364029800600a206ec003225d036e0019206819f000c4a040cd800643f2064c0032405031e001863e818b000c39a40c3800631a2060c003180d02fe001919c817b000c63140b38416106405940bb88322c9a027c04f08e502ce40f85fc816311d401740a9801a1fbc1d68ac10715029e238846f09ba123c138403b807646d2052c5cb0416106405280a70d5a1ac42ff88470ef5029e20c820b0b960c5c0f286ab18f9029610585cb216643a435783f2814710542bd409787d61042004c0090009024e1f58b788107082c04140898b06437c8cf84a7082a0e343bd839109ba04ec23a895c810f130c12e4083831a106403ecb990ef101e61f591e880e7000c2c5406b83423172034c817101a04ec3b9880308ea36d40b740678b2a355202ec42504220622029c003146901468de8d9e809f000c15f8a350d76024a020c013152d00fe1e78d2907a900f60678279218d00ee252849f0926122422783f106ad00e61338dd6806733545e086a88063188c2d4401f894e1e9200ed13708322e1a00dc00306190066001914c800f106410584b4800b001c001c005007a162400f801b08be0f7c23386a10062000c231803b0b0e0e2c0b2821b003200742208033124623ac30684e08067083c07d401d803200f400f801b08ce1a84002858908be0f7c2c384630716059410d812f007200c4001803b0492460415a82bb0a5a22fc05e824f0ac6259200cc01f0036119c2318031000600ec00c860d07f9006601e801f0036119c3508165043600142c4845f07be00c400184630076161c1c584411c0a39747318019083621fa00dc031003e15d421f803d00060594002858902c6161c01c801b08ca11841c5837107be00cc01f843d0ad601040f38067003a03140ea829301c6020c04b805d116223d447f88f7120a02cc26281570a221c2c29b8315014a1a5c32287fe8083006c2c4806b003d00fe00d8031007a059410d882f014d00ce2c4801f0b0e11940b281630b7a16e412380a503a20314035801d803e11842c4807c803700e4018801f087e00f400e8165000a162445986a1043615ac00d81e70066166c020845d075e0efc1ef812f007e013c1458019028e21fc4378873111621a44428445044e14dc18a82ad105244fc8b282db0de60b641658878809f059410d812f003a3cd46c9861f05a2455a00cc03d0032248c47586911cba106c7314019807a059404388a111ee00641048e40807f00f4350801f0062059410d80390ad6006c0198041075e00142c4845d07be04bc1df839102c6161c3a9803f0afa09042db83430a5a0ad40ff80f30f66199c1d0804f027202c461d80c700a20a2404389508083000c2c3803b045216f2019c165043600f4001800502c600cc01d81d50526110443788f70606021c702403383ce059410d801f007a007400180050b12058c22e83df00660754149886f11ee0c0c043865b00e63cd46c980408067001401e8589003e11741ef8391087e05940b180170da229fc01f857d0482074c1a1852d056a07fc3d983a1009e08dc05d8606803700f40b286a1043600e42b58031003e000c2c480330036014c1fe88390075014e0b2821b003a000c0b1858700d200ec2dc8e051c82393473a80a504120b440e88053123901a600f8589107100fe00f800302ca058c19d833d230238ac0e94039803e159c00e86ff065601e200dc16302ca00cc0cd803d0d42086c00e856b00363cd47758f0d0b9a0b4401c818f1d0500e600f8003000a050a00dc03d02ca1a8410d856b0062006c10480c68037059410d801f0b1220e400d40338062007c2c4803310721102019c031003e1b440b2803d0d42086c019814700f21422019c1650436007c2b3803d003a058c37f856b1c0a39047178e4d1cea0b44104891d1afe0e9448c4031803e00c41fc801f0062118401f803d000a028c0b2821b051615d42c382eb080e117c044812e806300e400f8003086600fc01c810500d2001401e858907be007c0b28031228a00cc1d8821b025e0a2c044c0890ad601da044c03f00f3007c2b3801d0df61bfc14b84a901f100c6002803d0b120f7c00f8469018200c42c385bd007a059404b81cf00f226444bb88f70b42197c1434079812e161c2de803d071601d405488f3119e0e5c04480788153059410d8587007a0e2c05488db01ba022477e81a3018502a61cb85a100f20224470409782ca086c2c385bd007a0e2c491892b123e23ac2d08075993e01d4839841b20d101d6212842120c101a600f816502c602a201cc03f019a00e4254801f08be01d4233846301de001401e858907be028c00183710b0e0e2c247801d02ca) (ReplayFast.packedGroup 6 0xa5e30d902080770aac01d408985a2361a01dd22d154600ec7798ff71bc2172c0448335052d02262e583cd23a2467c04482b11fd100ee01d82f105a6129c855846f09ba11d417e801306d60c8e6108481074e0f6217ec80d21d2434c20a838907220d8c17e8ef480772a8c01d80a99de60354765403b87660cac1918ff71bc2172c40690f900760a5c90a8dd880773eac01d80a91fe638dc1e083ab1ea10cd6855842118a90cae1918ff71bc23fa42e5808901fa0a5a191c0d505e242ac26e8322805f099c01743239bb23d6a127c24f203d0c7603c8e7c8633187430c8f36862b159421c42ff85fe17aa186c61d0c3e4222181c3030c2e18548254303a08e186c824430188ea28ea17fc3e504f10bf66ec8ffa85eb0b4417342f18c3a187c80942c78b9a30fa11bc481058d06c611b81b085d7122422741d787fe075a102c5cd04090ba6265838285bf0ffc25642dd8ba244b216dc0250f9d0b4e2e585c7201d0b0e25382c2859f3f2c1de8fcc85630dac16f84af0a9a0ac2155c4a705550b2e253858f058729cc258919e856f0b4421083bc856b13a424342b18af213a48dc42ad88423282154c3fb102d0a5e2cb8ff0852702f46f5428f9d4e031c722428b89f608f48ec427b9d52031c7234257a3b213ec004825704d702f411e426383da0fac69a42578012093691991d9099213ec0a284a9094608f440d81d11ad108f6067852101b9062e5ca818a80530514014422b8e3a40c210ccbd3192642ca08dc5c7023603ba0f8ceab069e40ca0bac41904d61c0a0a0c4151b55036e360847f0d8d017630c907c8013002406d80d500ba01fe91984a91db5017600480db01aa017430e83291da6173c0a08ed680bb002406d832900ba09cc0ba8d5880bb002410c80da8013002406d83290d3601fc0f8805d01aa13ec9198c67091e3e347c8822b09523e4a115c2890cf244ca02ec37701aa4764240805d0442052c126407f81b60ca403f922d0456035411e92328457187406a8f810b9e0f5c7c1407f865201fc11580d5051a3e22115c0d50456173c092400981b60ca40048d5904ae098c919848f04f618742548f1a84f7173c2c187cb226e3c5a131c2570652036c0048d5904c648cc8ec848f08ea30341cc80d5018a37e2131c2630c3a09ec9098e8484f707b412d82550f59098e2e780d50b0606243e59233091e44dc74142578652036c0048d5904ae09cc0bac1750b9e03547188ed484af036c004821981aa01fc76841898b9e205c2c1872f0ee616bc86f818882eb187406a83511db500260ba832901b600242e7820901b61a6c10c80d5024a07c412b92331f0612947cd425781b6173c09280d5246601fc11ec4a91f11002669d823d0412011406a91d908ea3e340198008847b035411e805da46603142478f8f1c2e068402e423d81aa08ae03f8f808013002470b417581b603540ba421983463e620f8c41b040e173c104825904ae42ca0e7c4a920a505d606d832902ea3a442e792330952049474c417581b60ca410481cf03da05d46b9878b0f1e1e2484f872d0b5e437c87c91330312484c7be418983da0fac0c3817100b60d941b0850104ce098c09584bd0eb611f20bacf8d24660ecc2478f8f03e23e0206dc0db065205d478591d908ea48cc27d8d31091e068c7868335041607a410c84a51e0e2f340c442199e1a123c67b8cf30d363c440e88f0f0c2a09ec01782dd213505d611580db065208f40d185d10306086c2e7820902ea0d74883877d0eea1de40f390df21f242c441e816f051607941648293051e189431184fb0d8e0d445e6822115c22ecc5dc82c304310a4e4e391f522910a2e10481750ef220f4858877521f2173c0d191070ba20794164828b051e18541d58f6e851f410427d84210dc90a2e2e886d7138e452489686c308be12da11ed23309f612a481c903d03a240ec12084a7204908ae06d83291e1240bc115877d039e1f2c7559233091e129c81190bd06fe08f480b4287965605c206dc28701b63c342e3807f1e0e0a3478884fb2466123c0e89137051e3c3a06dc5d101b6014c145904309f648cc24781d10b9e2114820828f8f961ca2145c5d10b8e084427d9233091e0ea4167801c81b71744145828d01b6084421085c7205613ec91991d908ea0744814861505d200d40ea83f30c9205a4318428d8b1a0062145c07f204d048e28d812280af174402b4287865248cc2478f090d3608241d990231e12166c8188bcd07021f1c39990b1107a10942e48225190a2af404785ff061607ac55087a705a509e62108c6e81d710642e380ea829700341dc84e702960182139c0d51da109ae8888daa8483171c12087ea849f185480e424d8ba2139c27783b7081218342348cbb0bd5092e1f58d4c848f08442e391068483084420d90b7213e207c42287bf220908d62c687c88457376c817422986ca43541e84217873a07fe0d391a280df02fc03780ce83fb07b40d08b1b13a507de2e48425075242d454a41f3a31e3f4a0f8c425186e1c720d4c80f16d621442408001094606a20efcb6b10a2123c23a8d0a83ab082c2e4910683a7172410590c283a3128c11a41cf83da313a0e6c41918c106fe1b883e5185d063e1cb80ea82cb0e746bb41638b9e057685584a709ba11bc0acd0e908ea055e20a8fa902750556008842e829f173c2c187cb101a))))) (q (q (q (ReplayFast.packedGroup 6 0x5140218737019e0bcc03182d9063602821d9c0e3075b0eb41d8c4f918e10ebe16880d51e9a0e9476443ad802a03321d2c42507790cf61cc84250d9901b627c806d0f2909461a98fc680df038c037423d89f204ce11e847080df35447dc406d80de04cc216806d092e0b8a0cbcedf018e3a7204fcdc3013e0942015c299197a019c2ca833d032e00ac71c814504390da62e98072867b0a64033802b01e509460268ab509fa417a0decc5f037909061cc80ad084a083c1b4422fa1e236aa0b5c46102d61a82071c0e31f82038c8fb41f79dbe029477840e383ee0e3c7de80e300063b842e483251f8608bc9198fc7067a03f2117c20f0b92123c2549137045e00747e287cb0c2a17c2071c2510b9207dc71283a51f56001c7df82410b1a038c1cfc4dd190d09060fb8fab014e3f0c1c78fc5073e0904770439f814e3f0c05e839e874b0e947e283a78b2a0a64254911a874b029c7e184190b92185438c439f8c2a10642e4837718aa00a2128c1f7071e3ef2103d0b10fb6078a0fbc38f073e07dc1bb80a7074a088410d827f083203547648f3d041e2e04128809d040d0e960fb8377017a03540148f3d09ba13ec532831683ef07dc1d280e504de03547648f4b0c3203f40a58f4e874b030c20c80d51c1a3b24743820f015a023c39991170f8e1e2c89b8205091e48cc7a743a19c6603c630f82d10dce03c20fbc145017a10641bb80d50052137427d82711e9e123c30f82d101e20abc3738f4c8333066414281f6873f0e3c1084029847a0514024905f01ba0dbc2b78d9d00510e3e2e983ff06910e364138149884a05221c5c42515790e261ff826f07b610a453c413b872e04ec5624385a26242844e94333a48a1a8214dc04d04f313e42e989c8846f00342e983ff077208dc1ba413ba47604ea112c4470955078e59a8421041e4624112416f8e62023a082c1ed07d63142060d0e7228e09e201bc25b04b20662016c1ed03c5002601b8009094e2a8c016809a806f00dc004409d841605ba04dc145009202fc5e38427020a009414d8321014100de0a2916c805b129c66c8cdb001200dc00280c1005a0ccc04f80f4806f129c66c8cdb0012026c04e80f5006e0cca1c1c145070904d685990e904023752090c13502410de61f585a486e7004c00242d385a6400c2e2900486e3173c2e6903686d748cc27d91d90ba20d966c886db01b50c8e26e83d283ab071c1fa401f8c2a3c3a004c7c50012007c0accd591e1100ee91984fb03a10026004815907662a8c01d801f0645017602e9034824b186c30e90368077007c01d922d00120494818902f206e186c0ea80af0336069c0f383f51c9104961ad812486470c8c81a403b8012129c01d801f06c33fb41aec0d51ead00ee2cb81730b2e00ec66d435b8b9a172483d43138c3a0c4a191c0d51f250c5630c80e88627185481942c389f201344e441f183e23d9a108c0d51e8907060448e9082c703547c84009803e00240b187c51e11058e004801f02c61f1481841638f8a0024551801f206a3ef4161858f0b2e40bc9168fed034640dc10885c51665002600487c5003e055e06a8f8e801300243e2801f1ab1002600487c51546007c7ed861d0586165c7218fb080132a8c0ab80090f8a084400f83130c3e17140e091070512068c0b14313803e0b2e06a8f9482af1f140ab42ab8b8a0b2a0abc01f055648b40ab900485ff171430f82cb85a235d2154c5cd0551098634a85ba82c70b2c83a41578b8a187c801848d0d4900ee539831515cd007e551922d003e00ec020815702ba055c0b18f05048f0354767416fa14608120aec1f31bc900ee00f8159066a055c2e7803b079a057478b8f1d1e363c1478c86e7051208341658f1482b71df43c780d282af48b4551801f007605640ab910302de42ac26e815b1bbe05720b7c16f2035055e0ab801f02b200ec91f816fa42a056e1088b3515021f6409c909f218a44520abd0ab09ba035478f8dd902ae05720acc4a700260dac239832300c1007e916801e80fb10241b740398e3644c200fcaa3007201f400f8f111e26186c2e584a7215646d423784dd02b23c1200fc07d0076007c2c2858f02de056c881803b034609846ef842104221824660835d0efa18040f390df05fd01f603e801f0b1e34cc0f9803b19ca068c1ad8773223a370491e8eda83e7187430f8f3a80fb00ec03e81f31b5e0d820f9c1a3172a068c06a8e31048e055e2e58fa280fb00ec1bb801f0b1e055c8a1807d03e5055e189830d02ad00e601d801f0b26163c19a80392206205c3b983651e163b840d18ccc86cb007c01c91030b1e164c19a803b02de09840adcfc51f8e056c7e0426187ae00ea0b7d03d207e056c81c4039803e164c19a858f007600e4672835b02de3bbc7758eed1de20d9414484de82df44743b9803b034605bc133923d1e6d00e62c9826100720d821b2c5c70b963f921b0c0d5215613746ec8f488073068c1238e310b96423c01c908c84c3163c2c9831302ae450c7ef807d9fc21084108807d21cd055e0c185830316437c25390ab08de137423a8b3502ae09841b5905686b71fc440b85cb1e690d4e06a8f4e82b710840ad4351a082185c8224341a07e185c81d433d9f86185c7e343398c3e186479c433584460c0a195c20f167d0bf61078b2e82af055c8744069835a0e7c03442b1a03e) (ReplayFast.packedGroup 6 0x3441e6802906e200240218093204a01a4723827b0012000c03c901480d300247dd88170ee606b414e92551d5228bc1aa80692029024e021802901a2028400180c7079a0dc42c185af023240e47578093203502860688029008600ac08c9039029e3932021c0d1005200240218fbb079a00242c88371204e362c38d80a1002e0fec13d40a1801240ac81680490216164405091a917ea084414084dd0261028605083111d5104c609881611951010e10884dd021646a42c88bf505020514024802b005203441e6837121d2205c0e684150e3610f409a8201059235cc65481311d5d00a615780d10b9e00a409f830d01a2002430e861f20e242fc20c8223014e353c1cb806f19d2010a09fc61d0c3e002483890bf0832088c2e7859100fa353c0af806f00873b1c0638e76805303442e78029102e1c6c02180090781010e157800907660b446e680d5008604fc063831a827f00247474043801228bc747402981a2173c024802905a204fc108402981a2173c0218309055e034451788170e361dcc00180291b9a0354149814f1d2500a60018a2f079a002403e8029035e13740f681cd1d85010e021800903120ef41e0c0d51f090ef61d982d100120354121820102a60c6e7c4831b17850ece00482ec831316440048a2f00be028410080d501df090c7c5404381de03442e782af03120ecc02182d11026035412187991f3e0804133881524510ece08c80d08613010c068418981a21644517805f0142080408c8243061104660e684dd042103be068807d0b9e0abc077923f01aa04040c48e1b018e3a52021c0bf061210640e680d5023213747bf83eb00863a6a18dc4dd06350dae20c8cbe85db03547c540d181a2099601d83a081a301b41328fbd206240dc2e290350dce0d6c39282ed17a616bc3b9871b10760dac75582ef03da49542c881e1033640bc10081931a2e0a1472480d10ca2000c24785a31b32405a1b5c0092046031c5178e490202405a177ceab03da332c92a426580da0ae4177835b04ca031c00480d51eea385c0808f8084cb01b4004836b06b60ae4856913b102e1c6c09984dd04ca0b446e686b31d721b9c75e4265a0f63afc1328f9485df0024036836b06b60bbc15c8267145e203487c80d502e207b474842ef80da01f41ad907720fe17145178ebb001202241b5407d98ce46d429e848904de125c17782eb028a0d5c8a2807c85df12241378591021646a45fa82810dc2190c17782f985f232a21d7d02720563d94754861506150bf62e482fc874348cc8ec84fb028a0a2c251849704d62b2a1c1c02b1f750dae0158fd086cb0e64919806323b10d6e0929035024a187c84042979a9e0a5a1a9d1bd176d048627586bf024100c63e580308667173c2e49030862f173c2e4905482bf0fec1f5815e84970fec12541af82da06bc0b842df85be11ec1a342f78896407a138c56f04e102860a280a08573173c1ad40a180920bdc05082b903290c2e1368bfc8613411406a8fa284cb09945fe42fd8b9a4112085c5910215098613085bc85eb122c1b742f387d6186c87942cf997e211c66e42c78ba60f82157c02b053300248f54271866610f2128c39907d62062122c0c7047b12a41c18aac82d70d5c1db816b06dd075e0568f46838729e42b881d7069a10ea01ec1c3007907de01d836a832f13e4643402b805647ea09fc14509ba04d2080c3991b61038e1f58dc680db0324036823c819f12a414c806718320e9a04dc4831a1d00ae04d802b019e1064071819703ee04fc9098ee11dde3b7c91a810083ef026c90980e3019e00ac04d81970b9207dc07180cf013600ac09f819681d70e5c075413f841e1a6c20c85c92466123c1d48271061244dc00e830b07d204fa0fbc4191dc23bbc30e812d0ff23ba20cbc69b08321724771820f09f611cc24783a904e20c2489b801d0616140c09fc7c70e8236e2096c5910031026e067802b01c6026c20c82cf083204b464384dd0ef61f6440f9117155a11d45e4825103ee083c12282fd011e0e2c37686eb027e47e4550412d858e10640968c8709ba1dec3ec90b71b5637ec71a82f51c4904b620c812d1a920ebc1078196825b3bc47e38fe7025a3eda04dc0e3019e106401582cf01360b1c0dec4a9197a019c157832703790b1e6a48251018a0ebc74f8fc507a2211c16342cf9f723f3c77182d1059e09361cf82e68137106404d8d49074e083c12883af032f38947e28b9d1b55026e7dc8fcf1dc60b441d382ce80df0e640754015802a02fa015c24d018e0a2c126806f019e038c015809b1f8e02947d5409b8832026c1a982d106ca12a45568c87178e11d426a84dd1792354c18b82bf1f65026e0248145018e020420c83cd06ee191404d848f220204047db81970dce03c41f584dd01ba417c6ce8c468203082c080402b817e093406380cf083200ac09984dd0ef6437c1798fc70e4a3f12179c2f306cb03547a642f38c3a0732126c06f019e038c12682f283a31744239847103a20d92179c41905e60c6c26e877b04e21f6424790b7213e109c6d582852132388a18dc0bf00860052179c25108320e9c10884dd0ef61f6485b8dab07423892108c0bf008604ca067c0cf1f7a0844067c0cf09f2321c026880f04a235242268f4d01aa3f12067c0cf003608f20f7c1ef0ec9033e1d982111f79018e24783c28087)) (q (ReplayFast.packedGroup 6 0x3ab402a9038807f05b4058801102aa0a6c08290172042172c0de803e820b1ee42e8812d01d248cc8ec848f08ea081c9289039205e04147564207a03a405c2e78dc50c2a2fe480f41db8b9e3d9a0d8c59506d106be3998206833f180462c416d853603540aa801102da187430c819f035e06f478f87b901d2422c0828ec4835f186430e81bd1a9e03a482d419f8c3e186430e819f01d23e520b6c0b1053605b40d7812d057237120d7c1af016205b420d829b00221ee406a81b11d2604147cb41af853600440aa87b9062e06ba0b6c0b10536004406a81551eea05b40e2915f02a604b419082b9043a08fc5fd83911b6105b63dc80170306076c839816d1d6d076e0d881cf884a3e3a0d8c3970ff22e346e982b8833f01741b6907e82db07b4642819f0f7a1e2c3c48397103e43e41c5817102da0a9c0d841af81aa3de47468bfd04a635d200fc01f1e210556008800d07720184242848106f60d5a0a7ceb10c2e3ad2061cd0702e1010e2e78860806301342ee401180620f3405880c3002237fc1bb8f0d179a171c02181111e09010e01880c300223c340588043014e42a40a140438b8e48cc27d848f18ce44dc78787cb0e520e9c78840318186004478480b1018600446ff8f0d09f200c49128f0503b61eec85b91e508e500c6194838902aa3c3c8548ecd061639f2008c0b1029e106c00880c3039e00c41b29103022100c620d901b0062406c2e381ae80630ddc074812d203a050c80c8ba70062010a0e7c3a71c9a39440fb844d1ca5053e00880b101860ddc0e78211073205045e89031029e2e343e387cb08ea20f48ec8371206e160c237848f041e0ea435685fe84230a6c80b41cf853639220e1c3ab1ec506be1d3803fa03e0a5c6e2403da066185c81b40118162030c008803d236a319c074848f09ba440c3f2403d802202c406191b5091203441c4848f23b2392401f902f0b22274401e85c306b642b485882ee8023004411c80110386030c8818dc5016100460e180c3016248cc24785d106da04b42e78845235a424c3e183e521f206bc0f381ed0bd6017c1e3801122dd070e05880c306ee070c09a9037206211341d3903483870ca491990331c92123c7b3826d07aa04b481741c183da3aaa09ac04d0385030e0e781c10162030c09a85cf1a820844080861d0c3e08ea108cf1d0c3e050c78b41359a820d9412340c3839e070406180b1091203448ec85cf026a029c30f8f34826b42b406a90b11cf204d476e41cf83820a6c6ac41c1818602c40e081ad01aa173c1089233091e46b430e825b0752073a108c3a71e3e050c7d18e1b1ef2172c08041c1818602c40e0829b01aa08447ca861f05563e3a108ce1706ca3dd20e7c3a71f4107061c4848901a2476416585cd0c3e03540e040c38186073c0588d5902c60354108423b874e3cea108c61902863b5a0b1c0d51db1030e05881630186173c30c8dc4818702c410880c304730e9c19a40c38162058c10880d5018638747bd833d1f3d030e2e78fa70186022474b4211a466123c10880d504b60ea47cf4211a466123c10880d51f3d08a630f8fa682c702c40e780d502c61864114815705563e52114c6192466123c7c78211884a2b943b041cf839e0eb20a0c1db0f7642dc2e981411011076e27c920d1a4105862e68160839f02c41bb804d0352070a0d6c5cf0649067e212820f05aa32120c4c5c30201053e2128daa826b17346e640b1853202c4004814f205a3c1c0c487b9074e40ac30d8045026a0ec48114189829e002478380b1205a3aa40c483a72056186c0f680af204d06260a78009016240b40f68f07204e06f4815861b015d053e00482730312002406a814f0f7202c47c08f8b0b963a3c6e681ed0f1243e486d8f8701ce3dcc0828f84831300240a780b101aa0e9c7c08f8b1f120ab47c241619b9a07b4886415f892a0a7a0a7c3b1029d055627c842d2372067c39f414f801202c417680d51d1e04fe2e6861f011104661548e7c8163046405880091f7504660968118826b409c6c58761070e1c6c86f81e2823300240588f07023240541949023204e2f44110820f020a3aa43dc90251c8e0f1411c81ad160e2e8c11d840303b504660968009016240940d490230b9e10d4814836d06aa0ebc0aa902a81630abc00480b104e503460088a96816304b406880b100121ee407485cf01aa38547c383151f050346058832900124184068906501d317445fc803a81a3186483180e90f723962058c009026200240588329025a418c06a8f81246647641b68475007604d413180d1023104d68269051005e073a098c0d51d1d02c609684350652002406a906306da3e248ec8f8701623e0a08cc26720d9042e2ca841e81a30fac11440bb8b9e165405d40cf8ba63aaa05dc24b07f611d43ef832308e102860148093819e02fa025c04b0125018e239806308e1024e27c82b505c21b54171840507b9017e75986151d61010e5d3837c8053099401480090086017c034d02d0c3640aa02fc02900860344181805f00d2031c0738ddf00fb024c30d903d203e01f47594093a07e3ad4810807d87d602ea034c02900d1017e01480431bce03441e683710b2201f4063805f1bbe1064049861b1d66057c80f40939d6a057c810407d8052010c034c30301a2377c03e80690c363944037901e80d3394c03790208087) (q (ReplayFast.packedGroup 6 0x52601080650116004c018408b80260322032c0d504723dfa003c007024e01941b88155000e0194010808b024e05240ebc16d19863c320a4c007024e01941b88152824f019405f408b9d4e405c05f8f0503b2406a032c0210306004c80a90211d4e405c045840f1e0a02b420d808f00ca080c26e901b104a321c0a4408b828a022c80f9021202a406c105836b0106209414287cb04e1022e2549160800f0084003808b01aa02fc04ec09d01d23e3c7488ed30416056c21281d681d305b46618ed6813b3b447c08e8f03b23e12045c0d51eea3a347b98f7f017e3b3c10480e9015a106c16a400781aa00840098f751ee63dfc7bc8127013a001c10282891eee1e2c0458f7c84e3109c24791372035030600480c0848f1b2407f811e847313e40368c871d9e0d9c7be40c1808203042e886d709f648cc64380da818303040108ea7202a060c8108239017e103c78280ad03fe0b2480d901f01a60e320ffd019174e07fa11cd021202a000480d8279014a405a0d3d01b0592321c80c84f9000e405a060c021018210d4098c0d51ee613ec14583292466321c7678f75091e08e47be40c18042030402080d51eee3dfc0d382d1213a3de2060c021008203547bf8f7905923df4144809c8043091c0608021026200241948ea92046476414584751e0e2f442aa41318012030412380210262160401b80d522e63b42098c1310c3a16046b083eb01aa0cb47c442478182008413880090b023aa4816861b2056091c154c197204509c6004861f05d904f613880dc81830304010813d0012391a09ec0210182002406a8e148183008409e80c100120ca47548d8d204503060048021026204f4010832901aa3e0414583eb24663b4468680c11f0904f6010813d0552002475442a9801204c209ec02105360aa40048371204640b47b283eb027a40a415a8353204a409c10582c920560b3c5e680dd09ba0bca164c4a9057d0aa600480d51f160b4484d8f84833f17342e48fa2807f0d9c7c4402180420b24010803f033e0aa41708e4907d648cc145848f12f637fa170c581006e03541458df8855316040a08e531c92186c1f5832d1ca1067e19481411ca6186c0cb8e508283187c1544021807e00840a08365033e0b7e75a8eab054f0294757419f8c3e035474d402186ca0e6401f85810282067c03184dd21ca00f41ad8d891b0a2ab4254847509060d8c21187c100423c220cfc5810c3e035478f82471f2900fe0cf82c9033e00fc19482a71c92173c1f591991c990a9e06a8e170b9e0fac919828b091e424c6fc4239851208e20cfc03f033e0a9c1998100854f0d6427b81df990e07420cfc1010b92173c0ef8156807f0a9c16f82c9007e0b847298e111c920fac6e38e4b027a393c726820b0832206416788490722067c728413d879211e409e42e181aa388470b80a51c350b7e15382b902010b6616c8c4085970fac1e9830106bd0b266f580d51be10ab62e682ab9ca60aa606a8e20854f0ddc152c04d09f201b42e989cd10120d2482f908308750a7e20d8110853b355c810861720390a6619a814f048e00f20a4c149203d0a4e20d82928067391c0199024852f393c30b8e5285270fac57e427388361084827426587d60cb48154263a0861854820425387d60e5c60a8c1721c9092e2d790df030d09260839016848f0fac196423f82b61064367423b867e056a0c3c3eb23c6061a11cc20915b5041e0ad87cb21be041a116c5c7233108461f58f08838b40c419981c4840f12fc19741f38b9207120f7c5c9041608620ecc0ad0412056c2108f4681a71c6c88e80d2838b42b45e990b1213e034a0dec24903b100f66e4803c8117163404541b19c9207f475541a5834212ca0b7c201179d05b60ad84190f96437c66e885706f9055660d8f0882a7306c783414d830248140f3819b066d04861a1812080ab171c02a401d8b8e007209ac01308a104b6322829680bb0c4c02e411985e23782085c33921510416152801081d70284008402980520042059c1670021022e2e380b280cb05bc3bd4021815a08243958387223a1c6c010808f011643fc85d822d034a0c3c0f7806481d3082410240cf883643a205dc6151b8902c60048389026902262e685cf1f2900fe2e785cd1ccd00be1a3834d05bd006e3e083b4802302c4015801102aa00fc017801b1e0a022478480cf0f7202ec73e40cf807e006c0178f130022055478280891e12172c0ae87b9063902260de8f1302ba1ee42158118803700440de8011016200fc017801b02aa02243dc81f31b26033a044cd931e3a187c3dc8088819f03547698e7900aa3b5a00dc1b1005e00fc0f980111a5a10ac00d80d5102e0fec73c4089811239fa017c02f007e02c40aa8f05019e042c7848f0d025a03ac78540cf807e00bc058815500fa0ddc5e680190b223c2c0a68f04805f00440de80b10022055401f802f23b211d41948d130f7204b407480cf06323382017c3291a2600bc0de8f1a805f476423a812d01d23c540178f18819f3cb47928e811e5e187402a407d89ee074201fc03f016200440aa816d053604143dc837706e22f3403e8591038a457c0a98321043a08fc2de8391019e274203ec3710f72081c03e859500e6033c1cb902f01763ab2067c37d171a1f3423a846f08e2123c26e87e507f6033a03ecddf00fa0d6a103c7f9205e) (ReplayFast.packedGroup 6 0x1c0fd8ca3007601ec66885ad05b901ee018803900f6001c0fd832f1946066c05b82b90196181430f81ef05a20e1476b40cb9f163dfc7d181751c4101ee018800703f600e41978ca3033602dc7b28f631c2205d47b540398062036403d81830076001c06480b7001e0ae4065861f04f200e407181ef1f2d038e1cb87f91aee106c76b40d98c0a001a03dc031000e02dc0078f651ed23d8c03d80311ed5001e004802100623d94745800701b20b141978f6303ce0fac6b58f6a81b300c40ed8f651d163da406c82531ec5034e00780310c0a306c769408f80423d9a01ccf7f05a218147678039011d032e7bf8f8b1f3a01ec7d14031801200c2064c5d10dae311465181fb019217a413a81bc8193174436b8ca303f628dc2f481c70c2500c610f8030811f106c3e687df02062112040c6bf010100c606a80d900623aa48119015011e40b406483eb0b9e374c5d440c98b0200c406c8ea920464054047902d0076001c005809723b211d492484dd2306271c18f80758faa09dc03a408f87d6172c196902b0c3647a2018c0d5006240c406c9017000e002c069815b04161f343e08203017e36b47848bcd205e0df404781cb106900c606a80070016032c01880c907d60ccc6e380e3065e079c11d80bf179a3c3410485a481c708ec81c40c9800e002c0644031800e002c06581070062476423a80e30aa900c608380070016032c1f5812f007600c4093412f8476377a093c1272072029481f412787d6038c5934107800e002c0838eae81d30fac5938dc70836172c78940cb81b2406c75380070016032a071c0bf17990366020803a812f072490d40338066405201dc03b008e00fc003403b843e00ea03dc397047d017e7298e4700bb029472640538c3208a201dc03b004240cc03d901700be1744003800920463d9c0058097205e014c02e81c4812f11e491a925080f7036402fc03b0042001c005803d06e202fc0aa403b801201ec00380210016017c04b803b019640940718206819705b411d83eb049100ee00585cf0196038c01a815303ce00ea071d0290c2a484c81540cb82da106411d823f02b6034c1f683e707d60e6c3e590df1b1636046be901d226e1dec30a8490812f01ec02f8097004217442e780cb04c6036403c901a81b3052c00340cb80a640e204bc021204e01ec02f80070042173c0a582532035017e003800b0042174475480971d5a3abc0f9805300bd025e0058eaf02da08fc1cb8ea680f7001c010809701b2038c03d800b03e501ee0108f6b0042001c00580cb012e036407185cf183603a409383eb00f602fc78740e38b9e038a06cc00b058a0d0466180bf1e15025e06580070042173c06c809701c70a6414e40978016173c60d80971eca038c7b14097825e40a404b9014825f038c074c0bf1e09036600585cf01d205b481690290c2e0362074c35101d2002c05f81d6824f02fc78940e98016173c06cc0bf02a5032e003800b0042053c064c1f31d5d02761538eb481172b0c08484d906e900be1ff802f06ea477c04a4081828e048a03fc00b158d01ee23c8617175101d614087d503a900de1bf838100ea0e5c85c8e0104e63952018c32f039600c2010c0070016008430f861d0b0200dc06a80c1017e01fa032c0d5017e3b4201fc00b019900c602985d91509008600480070042052c010800701aa000c0188089007d00c6001800b006100fe06a8021000e002c032808100f600fa040c0d50016330c7ca8f8f05a2066203dc0d51f163e147c082d10499019676880e91da500fe01f8f8a80430024010403b8092002c5dd83f50302071c35f82f91881008601084fb03bd008601080070016035474d80bf074639e2010c0070016008406a80651ee63dfc05f8f7505a23b3c104836700f60e7c7be4021800e002c06a8021007607cc7d1403b81aa001c00582d1007602041d1800b21363e3c0648ed6810317341f581f31b8e3e5a01dc2d10b9a001c3d4832e804303547c580bf07463b42003c021000e00ec72280810012004c723808b035239240b68e4c8117004c54b82968103001c010803b1c8a004c04081a91c92330c05f8dfe8103001c01d80211c8a004c05f8dff198602c4724403b800e008404081410c3200ec0098009152e06a47328e5f02da39c2040c081000e00840458013152e06a400980d51c2e330c1d08df88117002409840818042001c01d801301aa052405f8e17198637e201dc0d51c25001e0108007013a00ec00985810306022c0048a9700c206a40938081041205345e8821b044248c45e28ac314ba032c54c8a0501b202b474541278012004c09380bf1e0d049e0098239054a3c22045c021000e027401d808b013a0084003803b00262a5c1a8814f0012049c01e81d9021500ee09784fb190e00ec127412f8012405414e812d034e407a04ec09d0026001c30c8581006e035454b80bf1db1030606a80bf1db9027600480070c3e008406a81311efd001e004800703fe06a40ff8013013a001c06082d50472075c7558f09041202b40978217205d0b5600990230b9e0e840a941d78026075a152c16d1e1907fe04e80070182008475381830742103c78280ad03fe09c62e8805303ed02760038021026206a40108007026209c406a8013013909e66618ed084e3008400381310473004c05f4007854a001a045c08b0161)))) (q (q (ReplayFast.packedGroup 6 0x6d403386a703ed01ce1408295028e4902007c03d00ae170c1a281210dba17a42f6845f000a004c0078412806b020c003803480b3003c0fa81f901021f5202bc007009a012c2e1805700b20644039405980ae06d4000802700e2170c02c80f3028e1f54200818105f62ba202cc057008a013400080710076005c2e1810909b2133c07c8147086d015e026800100e22e6c0bf817d00b21f540c982b900ae09f2038c079009a021c0db8070810f01e4026808280f70af4160817e80f301e40db807b0107173c027407b865201e40db80070b921734807407986860d2c19d8007194601e401a82910326087404f82d8806b172401a4079800e01c416992330952001400981f680eb0acc8fe407199460d2c19d829103260ae4145821c80d73fdc06a8f60809f001c7f6800706b900ee01d8047811e017a01ec5c3058500ee01e80eb007a013c01d8329055900ee02381b90076043c00580590326015c02fc2fd01aa067a023c1b9001605fc5d7804721f60176082827c809f173c02740599516014614a87d4809f0ccc2e481568097173c1b0403d8b92173c80180358b9a403c00481a909ee3ffc7fd847308e2123c23a9251200e0a340e840338346068473740238b9a008c40b828905a21c6c3cd808719bd008e2e68014803b106467740158012005400e802307623aa2011c0330046005408b9026803b00548118015003a00cc2c188170406437c38d80791d5200d4783804503c6409a01ac015004600cc13d81d3204d00ce00a802304ae40b430d902b0552005400e8023006a3c1c1048257205a186c815861720520d641968aad07d611d475480c5059200ca01ac06d002a008c12b902d0c3640ac8118035048a3aa201ac01d002a008c12b902d0c360992011c015000e3eea00ac29b003a01ec00a80230202012c0628035219e37140e04035863a3c22011c01d00f6005412b81010046095c01a81ed05bd00d685690b104ae00d40f08201087a0b7c0519030802b0a6c00a80c5007a007403d82570096013c5568475179a365a027c35b053e0572025c2571c920174729403d802a00f400e807b009e095c02584f9018e018c1cc8030809f095c011824506b601bc6ef4023818e017c724401580f6007401e829b002a0164011805103da013c3b8876d0b5e437c858818721763c22028c25705bd008e0c1802303da01440fe8211066101466ff840d1c92106c1bc40239d5637c473e841b0045005602c800700a2005202cc2571ece3dc40528f6a80a3095c16f81ed009e1dc43b685af21be42c40c3822a809f07b412b8b2d1ba205c40cd825f009e0fac03a80e12271013e1ad902f046a013c0a890c7077e12844fc401586b2005201ec07b003a014401e83b1000e01b403581ed08560162035c80d21f2433c0614059901a43e42c185af1d623a2c13483ab232e11e45948631033644847564051807a01ec12b8197066900f600e807b007a203487c85830b5e001c0c1827f00b201ac7b3903307562ca4028826d03360e44724918d179a40c4110821b04162e02035c01d007a01ec02c801d00f6203487c85830f9601ac03880c5010501c607d8d0700e101ae03d80c700d6020e03d825700bd016640690f903e201645e9909f215a42c42c190df04061f2c10490cf0836033c8529221226243fc4e98d7303d607a404885030a5e0e541c983050542332466287b480b3203487c85830e5a020c03a80588107095c04e403d80f6095c00e8299010600f40854083848a0cd203dc0070055016e0af82be80b3203487c858321be1cb40f692550af60fac02c805b07a6452c0b8819d082e02e428382e50e1a04aa03ac1ed07d6016c06f8170803b0a6c00e8007055e095c03d401d803a020c00382af00ea03440738ea9034a391a041c01d000e0abc03a808307ae4094104835502ee07b475490c92186391a041c257205a185c30d9029138240aa00ec38f000e0abc03a801d064a034407381b0803b007403a8083000e0abc04b8209030609fc10d8221179a2e0204bc209219e05a48834083803a020c00382af04ae02c2041c075000e00741578257010600f61048007055e095c0c1827f007a0d4420d80a5043608847b8904904da2e02041c489064a0494556903480eb0e3c00e8f071e12001c15782571e260294786406b83422f4c0359107216e025a00ec0750156032c80a806d000e3ee412b9021203e405c80d82f70416020c00e80d9850a31aa065cc67019646d2069c59d0219032e29e8489056a034c06583bb0d160bd431d86410dc2177c26082bb0b81034e15a826f0912060c2cc8fd700e6125c0a285db06ae45141b740cb8a7a05aa055c075000e02ac1278fb9203a205c3b980cb051e06840e140cb800e3ee41a78f628193001c1c140ab80ea000c04480bd04ae0cd440b8773015607b48a582868157001c6f8826900e1025e142816e80eb01b403a808f84ae022600382ae80eb01d403dd017202a4084052901a80eb02fc006823c8073174c01c403b8016025c03a40078536001a01cc42b109900c6728861b1ca50086857903c800f002401880071f023d9c01080b71eea00e465181cb1c2e0e640cd81fb001e3e3c105870323461df405587cb0b5e45bc69183e5091e48e41af40398062001c7b3803b030600e40648f950112187c06940398062023c003c0090072) (ReplayFast.packedGroup 6 0x378c06a80ff0342061402c8229028a012404187cb0702123c5e3802505b63994061811c80b31864133809d0171015e10482af00b2015c07f80b904ce061404ec7730f3605c40ee825c80f3005c1008079011f0ad404d843d1bc60dec82e4079802e082406a82af01fe06846fc808f055e005c10480d51dba031409f8e78802f005c053825b04b2428c04e4017802e03ac06a8f3d01aa383c06a80c51d1207b404f8789216243e40b882550149005e060801701d6035403c80bb06ca3d4a05dc32906c2476427d826b0175030606b82ae80f3090c00dc01b018202743c5909f01d601ac0c6825901bd006e06a80091f160304003806b013a1e3c86f85af0f1642dc38d80d5043e01e408a801b1c423a6c7ce839906fe16442478c1302163e5203cc00700d60e9c111807881830b44088806b01d6096c03cc0d500123e2c06a8079019603040668f948183035403c80cb020e0302065c0131efd01e610f8e211d360e640c4807901960fac7ca411580663dfa088c25b014d027e0f6809e8203002408a40e5801203947b940f5973e01da065c077216e20241a484f9082a0f941c09237019501ce07a80731f023b442108f8480e70d6407181cf00e503d607d8f8101ea3a3a079cf8d1f063a4c70c82511f2d02ae055919a8187137406140e7820e0d82011c61b004500be009802e81c3353c158401180be0042053c101001d00f60968bf91a9e407a00cc03d003209c201ec009007a029a06dd20b00e205ea069c591037608c414185ba807b00641b681f6803300f406d81a90066034c1d0808f00320d8206dc36d0051034e0048115011e48ba01ec1a9000e002401e836101a648bc028403da46613ec01980130ba20db405f80b701b61b746b78247026a0b5c0fa803d0502100410e82b30325034e00381a906c202dc1458018817700cc054809701763d7c6438f5109ba18640e68f5a8033034c05480190b1a00cc04b80bb020e18647fa40d38012029e00c92130b3101460288033012e3fdc30b80091fd6021611c811080a33fc404290df0f9600247f5801308320142042c033012e48cc25480f31fe900ce01991b50946125c410840906ad00ce2448a6700662ab40144033a36a12241b78c6714ce270401983b7010a14643af863b01a6190a019d1b518ce14f4244836f13820bac17481790d42029c00780090912299c15783890066187c06a80e11f1a3e0c0d68ed4814f122463389c1071246d41b782e90a7a002417581790d420d8405480a701aa06b47aa40a787120d8400481ad1fd500ce0198489155a01040144033886a00cc004900107120d84053900e806712248ec89c1023e045c09080e71c4200cc73b8bb51ca5048608b8489227a0aaa08fc117000e039c71a41178112003c06bc1a101fd021e04f80d7010d04560078fea815743e40554113817a3a22088c1070151043606380a880c70e640314015817e02a2007c00f0029038e00780e28217003c1654109801e0d4a05dc00f0175041e0078dc4805b003c0164105801e36c2081c00f21c90406007821881ff003c0c540fb801e1fe207cc00f24a903de007820c81eb003c2bd40f3801e1ca2074c00f22ad03860078e3081bf003c85940d1801e213a067c00f1b8d032e0078ba88187003c87440b9801e205a058c00f102502ae007880c814b003c85640a3801e17ea04fc00f03c1027600781e4812f3fcc06a8f5c8123003c117408b801e0402043c307044e485a00fc01f00ae0074008407183f21f5409b90f703260c9c1198122803f00443108087001e007c310810b012201c47018813107e382c702807d06ee004402f8e090dce19c4106864f050a123c07c80f701161dac44f83c51c0235146214071801e024400f8621021601f4038808b091e33ec678408b802202dc009802f000a01ec545803b0302022c07a811508e501ee00980f901ee051c03d808b007901c6007807d0122007c310810b00e2160c3e5837d082a025c2e98808812f003c03e809100e2007c310810b0b061f2c1be8377179a035403940918c42020600881bb0b22017c04040878372011c5d78ca300b9020e0078582810306548d48b9718be27cc130407d8012359a03cc00f237d01de0078bd280e7003c7678ed501c63b4a038c399073a3c5200ec00f0082007c00380a90012059c038805f043e057403980d51d9e3b4473c83eb00963b54013917f003a3b5a039c00f003e001c054805f02ba087c03883cd008200247828f071cfa0fac0748f0b17e62f34912878c80e30a6c0ac405f8b2a017a02cc01f0215015e0b18f0e806b004c00280b7002601842428041246613ec01a8a39026a2ef4905811f04fa03fc17d86c4806b004c2e880db1ade07d401d82470d7e044c03d80f2803f00246b3801f006901461be8391037d007e00f814300ae056200fc05700a2002402c8071003e01cc5e6800f002204440c78dff17e63c2a039c0590c3a3452038cf290c3a3c2200fc059003e01c430e8f0d014e3c12038cf1b014e3cca02cc05900a1017e0b983a680b33684008401f8632007a02bc0510baa06a45fc807c80a3023c054404b801e04ea023c1b922a100f60bf818103f2100201dc29100a100d603b8f0c801f003c01d8017007a00d4023804a806b0e9c014400f80ae01c402f800f00b20012007c03500e200ec00b800f00e6)) (q (ReplayFast.packedGroup 6 0x3240008fe91fe201bc0094001803203ac002800100be377a000c0eb00020014005808b1c99002e0b981b919463abc6c6842b20610016075800502e6043c0f3800b01721c6c642807f003d002e0758005021e079c0dc81730b2a002c8c88bf30002006401083970f7a005c00f40058032001400783a70061003e002800101d602940078e49045a0fac6f88605008a06bc00f400f8032001472980eb002a3944226806d003d00160008399020a000403780eb007200641d3835a800303ac00180192036000480c80050372391400783a701c1003e001816500350016001801901d6406c0078e4502e6043c2c281e7007a02bc002801e801f000c00c80eb0002406480d800f003700e480b400f82ca019c0704001801e000c80d80eb17e606ec2c88ca31826000480b400f8006406c0758019053a02c403b883f103e003c5cb8285003600540a190168037164407581bb2036407c17b86510cde06542dd82010c02028a007c00300320a7480c800f0006406c0758595002a05cc80b81651c89003e00190192036006414e80b1107e4074810901f05ee11343eb80f701b2007a002c0051c8900062c8800d005606ec0018ea70032408420c800900b6407c17b82b50136009c8d4837b032a0d5c5cb80010df60804306803b01b60b3c11884650971003600e800302ce03ac0038fe9001a3fc4009816701d6009402a8107021a3a92006c00d02ce03ac003801902320b2400d400d8006059c07580071fd200647f78397001a04647f8800f1d4a07b43de80a900461e3c2d7824b16f20d8c1b083e508ea174c11240238032000c7f4806b005a1ac4081801385360d82007c00302ce03ac0038019001a04647f88fe91fde0e5c556847506c61eec85b8c310152031c71b8d97082a106492e8360801b000c0b380eb000e3fbc0258fe88007008c00c801d00d600cc04b8617001e08dc1b08029001a010c00180a8801f001c009802300660064080801b001e0e3c07380a880270e3c01180190066004c003800f06c238dc04b8d5f1ab601ac00d80bd047a3fd475281ed07de03e405580e90e3606ac1668086805300d4011c01302ce028405940138052008c1d38019005203ac009802f00760254204806106f611da017c029006e03ac0038013004e0064019802f066a02dc00480bf00f62f3424780f4806f001c0148033003200247dd8013004e00bc8119027006600248148019205a185c07e80bf00f9008e014803300460aba014c38f005100d60038100805302241b0800700a23eaa011c1b91946002c8c88047175e01740058022804b38dc0458100800b002c00280238372005a00ec007001d006e007806b0c2e025a00bc17d173605fc01d8193002e026403a40178426085414040158b2a304a003c023002e001c0b380d5001200547aa8f81043e3a3c00d80010026002c1d3916b1ee63e241f5861d02123e0c8d485910376007415a809b06f60d5c038860d02f6034c2f786350b75007600480d5002a005c0038f550036002c1d38f8902ce45ac0098f7300463e0410f8e8f07d618740848f83243e080404083a101dd006e00b800701aa002400a8f55043e008c05f8065004e00447c18f890c3a3e140398f73006a0bfc7c54015802a01240008023002e035400d801d009e3e3c0ac8027002210947c68f930c3a03ea00ec019002a012400b8007003a007c054401d8036005402480450002005c00380d50836007401380111e3e038c7cb8f9b056e3e7200ecf5b1d1201ac10783eb05a206ca00dc0150092008c00b800701aa006c0278f530152010405d8053020d006e00a80490046005c06a801100363dd47c78159006a083c1218f948037005402480110032035478f8107003d0056011801701aa007426e84fb00360054002837300160e9c0658f751ef200947be4015800e013c0358f531eb60b4400982e70029006e06a80170046007427d84dd000e006c027806b1eb6187c0e6401b81aa005c011801d09f61374002800b074e3c7c00d8f931f1e3e5437382d101a1006e06a8f1f002e087c00d83eb1d363a6474a8025883203c200dc017043e008c06a8009019e320c07987df243e1c6c1008205003500760118017000e0354643801d009e3d7c30e801900d60b440148025010a3d4a014c007003201ac30280a9074a3d6a012c007009e3a241f5822d1eb5007606a80170046087c0028373001600942398133091e0074014884505461f1c0d78f7907d63a52014cf751d223e3c1208e16804b005c002800b06e6087c0118009004a04f46ce80dc804b005c005821f01aa008c6438009004a020430e80830f96473c01b40259f263a647be8e1f05263b6a011c0d5065213e46438f1f00da005c01f804d0012008c70a8ed1043e3a3c05685d3058e202482f841502720234052402381aa0ca427c8c871e3e01b400b803f071e008c0318df91c3e38842268e1a80473dfc76782d106563de200bc0d50012005c7a1802500523e247aa825700463e2a012c009002e03547a18c8709ba13e427d8f811f160b440128ed105ce3e12012c009190e13e47c084dd0092091411e8e8f0252039200bc01701d6009410080d51e7a015c054820f0169015e06a843d011e105404b83a10c32099c035816102263d4c0488e0f018e3a22012c01700f2015c1d0806d0056080421e8415017e) (q (ReplayFast.packedGroup 1 0x1a46c68ea88003001c000400581260042000c00d001203240008fab00063fa47f880051c6e0a6c027841902363a9488c80ed1fdd0016001800d0012) (ReplayFast.packedGroup 0 0x200d4075821f0012000c0008007202a006414d9023000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34104 : (runProg 6 (evenMask 217) (s34104,get4 s34104 0) p34104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h67 h74 h75 h77 h85 h89 h105 h114 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s34104 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7604,(R u65 Z20 65)⟩,⟨Z1148,Z4816,Z1148,Z1148⟩,⟨Z1957,Z5671,Z1957,Z1957⟩,⟨Z2840,Z6738,Z2840,Z2840⟩⟩,⟨⟨Z300,Z4022,Z7817,Z300⟩,⟨(R (R Z1358 u74 74) u89 89),Z5063,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u105 Z2164 105),Z5955,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3080,Z6895,Z3080,Z3080⟩⟩,⟨⟨(R Z590 u11 11),Z4302,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1561 96),Z5371,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z6134,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3262 u119 119),Z7105,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z934 u114 114),Z4582,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5513,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2499 49),(R Z6495 u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3510,(R Z7257 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3821,(R Z7696 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4859,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1993,Z5749,Z1993,Z1993⟩,⟨Z2946,(R Z6763 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z347 u67 67),Z4090,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1418 32),Z5137,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2227 105),Z5998,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3108,(R Z6955 u119 119),Z3108,Z3108⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4386,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1603 96),Z5397,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R Z6184 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3335,(R Z7141 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z992,Z4690,Z992,Z992⟩,⟨Z1840,Z5541,Z1840,Z1840⟩,⟨Z2647,Z6546,Z2647,Z2647⟩,⟨Z3572,(R (R Z7288 u74 74) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3859,(R (R Z7727 u89 89) u119 119),(R Z192 u67 67)⟩,⟨(R u96 Z1238 96),Z4937,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z5786,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6814 u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z386,Z4158,Z386,Z386⟩,⟨(R u96 Z1456 96),Z5269,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z6050,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3152 u121 121),Z7025,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z748 u13 13),Z4450,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1647 96),Z5430,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),Z6364,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,(R Z7205 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z1023,Z4751,Z1023,Z1023⟩,⟨Z1865,Z5573,Z1865,Z1865⟩,⟨(R Z2680 u114 114),Z6596,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3641,(R (R Z7518 u89 89) u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z283,Z3881,Z7770,Z283⟩,⟨Z1309,Z4982,Z1309,Z1309⟩,⟨(R u112 Z2071 112),Z5852,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,Z6857,Z3035,Z3035⟩⟩,⟨⟨(R u9 Z469 9),Z4238,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1523 32),Z5332,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2318 u13 13) u41 41),Z6094,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨(R u118 Z3202 118),(R Z7084 u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4514,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5475,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z6408 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3463,(R Z7226 u74 74),Z3463,Z3463⟩⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4791,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R Z1922 u97 97),Z5609,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u118 Z2775 118),(R Z6700 u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3671,Z7556,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3763,Z7621,(R u65 Z62 65)⟩,⟨(R u21 Z1160 21),Z4825,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u118 Z1962 118),Z5692,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2865,Z6746,Z2865,Z2865⟩⟩,⟨⟨Z320,Z4042,Z7842,Z320⟩,⟨Z1375,Z5082,Z1375,Z1375⟩,⟨(R u105 Z2170 105),(R Z5962 u74 74),(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3088,(R Z6904 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R Z617 u74 74),Z4318,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1575 32),Z5375,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),Z6146,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7120 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4614,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5522,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2517 113),(R Z6503 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3517,(R Z7263 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z180,Z3826,(R Z7702 u89 89),Z180⟩,⟨(R u32 Z1209 32),Z4867,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z5760,Z2007,Z2007⟩,⟨Z2959,Z6797,Z2959,Z2959⟩⟩,⟨⟨(R Z352 u67 67),Z4110,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1425 32),Z5163,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 (R u75 Z2231 75) 105),(R Z6014 u119 119),(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3115,(R Z6983 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z693 u13 13),Z4402,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1607 96),Z5405,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2402 48),(R Z6200 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3357,Z7150,Z3357,Z3357⟩⟩,⟨⟨Z1001,Z4722,Z1001,Z1001⟩,⟨Z1846,Z5548,Z1846,Z1846⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6555 u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3613,(R Z7292 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3863,(R Z7731 u89 89),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1245 96),Z4946,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z5800,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R Z6831 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z398,Z4178,Z398,Z398⟩,⟨Z1466,Z5277,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R Z6059 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3157 u121 121),(R Z7039 u74 74),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4466,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u96 Z1651 96),Z5436,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z6372,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,(R (R Z7211 u74 74) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z1029,Z4760,Z1029,Z1029⟩,⟨Z1869,Z5580,Z1869,Z1869⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6614 u119 119),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3647,Z7525,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z288,Z3974,(R Z7783 u119 119),Z288⟩,⟨Z1317,Z5002,Z1317,Z1317⟩,⟨Z2079,Z5864,Z2079,Z2079⟩,⟨(R Z3048 u121 121),(R Z6870 u119 119),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z478,Z4254,Z478,Z478⟩,⟨(R u32 Z1533 32),Z5337,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 (R u77 Z2328 77) 105),(R Z6104 u74 74),(R u105 (R u77 Z2328 77) 105),(R u105 (R u77 Z2328 77) 105)⟩,⟨Z3223,Z7089,Z3223,Z3223⟩⟩,⟨⟨Z894,Z4530,Z894,Z894⟩,⟨Z1751,Z5481,Z1751,Z1751⟩,⟨(R u112 Z2475 112),Z6416,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3488,(R (R Z7242 u74 74) u89 89),Z3488,Z3488⟩⟩,⟨⟨(R u21 Z1096 21),Z4799,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1929,Z5618,Z1929,Z1929⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6713,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3677,(R Z7578 u89 89),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3769,Z7631,(R u65 Z68 65)⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨(R u118 Z1970 118),Z5715,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2882 118),(R (R Z6753 u74 74) u89 89),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4058,Z7852,(R (R Z326 u3 3) u5 5)⟩,⟨(R u75 Z1394 75),Z5092,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2212 u11 11) u41 41),Z5975,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3099,(R Z6909 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u77 Z654 77),Z4334,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1579 32),Z5383,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),Z6159,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7126 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z971,Z4634,Z971,Z971⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨(R u113 Z2605 113),(R (R Z6520 u89 89) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3525,(R Z7269 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z184,Z3830,(R (R Z7708 u89 89) u119 119),Z184⟩,⟨(R u32 Z1216 32),Z4883,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z5767,Z2021,Z2021⟩,⟨(R Z2970 u50 50),Z6803,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z357,Z4126,Z357,Z357⟩,⟨(R u32 Z1432 32),Z5189,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2235 75),Z6028,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3124,(R Z6989 u89 89),Z3124,Z3124⟩⟩,⟨⟨(R u77 Z705 77),Z4418,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1628 32),Z5414,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3384,(R Z7167 u119 119),Z3384,Z3384⟩⟩,⟨⟨Z1014,Z4736,Z1014,Z1014⟩,⟨Z1851,Z5558,Z1851,Z1851⟩,⟨Z2671,Z6568,Z2671,Z2671⟩,⟨Z3617,Z7493,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z261,Z3871,Z7738,Z261⟩,⟨(R u9 Z1257 9),Z4957,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2048 48),Z5816,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3021 u51 51),(R Z6837 u89 89),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z404,Z4194,Z404,Z404⟩,⟨(R u21 Z1484 21),Z5318,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2279 112),Z6064,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,(R Z7044 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z777,Z4482,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5447,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2453,(R Z6388 u119 119),Z2453,Z2453⟩,⟨Z3451,(R (R Z7216 u74 74) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1036,Z4769,Z1036,Z1036⟩,⟨(R (R Z1894 u5 5) u33 33),Z5585,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6624,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3656,Z7531,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z292,Z3990,Z7796,Z292⟩,⟨Z1330,Z5015,Z1330,Z1330⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5870,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3054,(R Z6878 u119 119),Z3054,Z3054⟩⟩,⟨⟨(R u75 Z557 75),Z4270,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1547 96),Z5345,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 (R u77 Z2334 77) 105),Z6120,(R u105 (R u77 Z2334 77) 105),(R u105 (R u77 Z2334 77) 105)⟩,⟨Z3234,Z7094,Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4546,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5488,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2479 112),(R Z6433 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3495,(R (R Z7247 u74 74) u89 89),Z3495,Z3495⟩⟩,⟨⟨Z1112,Z4804,Z1112,Z1112⟩,⟨(R Z1945 u54 54),Z5637,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2789,(R Z6720 u89 89),Z2789,Z2789⟩,⟨Z3715,(R (R Z7584 u89 89) u119 119),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3793,(R Z7691 u89 89),Z158⟩,⟨(R (R Z1196 u85 85) u119 119),Z4840,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1989,Z5731,Z1989,Z1989⟩,⟨(R u49 Z2902 49),(R Z6758 u74 74),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z340,Z4074,Z340,Z340⟩,⟨(R u75 Z1406 75),Z5107,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2223,Z5991,Z2223,Z2223⟩,⟨Z3104,(R Z6915 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R u77 Z664 77),Z4370,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1599 96),Z5390,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z6168,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3326,Z7134,Z3326,Z3326⟩⟩,⟨⟨(R Z988 u67 67),Z4658,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1822,Z5537,Z1822,Z1822⟩,⟨(R Z2626 u119 119),Z6534,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3559,(R Z7280 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3847,(R (R Z7719 u89 89) u119 119),(R Z188 u67 67)⟩,⟨(R u96 Z1229 96),Z4903,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u119 119),Z5778,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2991,Z6808,Z2991,Z2991⟩⟩,⟨⟨Z378,Z4142,Z378,Z378⟩,⟨(R u96 Z1446 96),Z5199,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R Z6035 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3141,(R Z7012 u119 119),Z3141,Z3141⟩⟩,⟨⟨Z724,Z4434,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5422,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z6351,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3392,Z7171,Z3392,Z3392⟩⟩,⟨⟨Z1018,Z4742,Z1018,Z1018⟩,⟨Z1857,Z5563,Z1857,Z1857⟩,⟨(R Z2675 u114 114),Z6580,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3632,(R Z7512 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3877,Z7757,(R (R Z270 u2 2) u5 5)⟩,⟨(R u9 Z1270 9),Z4969,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2064 112),Z5834,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,Z6848,Z3031,Z3031⟩⟩,⟨⟨(R u9 Z460 9),Z4210,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5328,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),Z6072,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,(R Z7050 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4498,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R u48 Z2460 48),Z6400,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3456,(R Z7221 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1040,Z4785,Z1040,Z1040⟩,⟨Z1901,Z5591,Z1901,Z1901⟩,⟨(R u118 Z2764 118),Z6668,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3663,(R Z7542 u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z296,Z4006,(R Z7813 u119 119),Z296⟩,⟨(R (R Z1354 u74 74) u89 89),Z5035,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2156,(R Z5887 u74 74),Z2156,Z2156⟩,⟨Z3067,(R Z6884 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4286,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1557 96),Z5354,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 (R u77 Z2339 77) 105),(R Z6128 u89 89),(R u105 (R u77 Z2339 77) 105),(R u105 (R u77 Z2339 77) 105)⟩,⟨Z3256,Z7099,Z3256,Z3256⟩⟩,⟨⟨Z926,Z4562,Z926,Z926⟩,⟨Z1770,Z5505,Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z6444,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3501,(R (R Z7253 u74 74) u119 119),Z3501,Z3501⟩⟩,⟨⟨(R u118 Z1139 118),Z4808,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1953 118),Z5659,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2807,(R Z6731 u74 74),Z2807,Z2807⟩,⟨Z3739,Z7591,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7608 u119 119),(R u65 Z22 65)⟩,⟨(R u21 Z1149 21),Z4817,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u118 Z1958 118),Z5673,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2846,Z6742,Z2846,Z2846⟩⟩,⟨⟨Z308,Z4030,(R Z7837 u119 119),Z308⟩,⟨(R Z1359 u74 74),Z5065,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u105 Z2165 105),Z5956,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3081,(R Z6897 u119 119),Z3081,Z3081⟩⟩,⟨⟨Z591,Z4306,Z591,Z591⟩,⟨Z1572,Z5372,Z1572,Z1572⟩,⟨(R u48 Z2350 48),Z6136,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z7106,Z3264,Z3264⟩⟩,⟨⟨Z936,Z4586,Z936,Z936⟩,⟨Z1796,Z5514,Z1796,Z1796⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z6498 u89 89),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3512,(R Z7259 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3823,(R Z7697 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1201,Z4860,Z1201,Z1201⟩,⟨Z1995,Z5750,Z1995,Z1995⟩,⟨Z2950,Z6793,Z2950,Z2950⟩⟩,⟨⟨(R Z348 u67 67),Z4094,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z5147,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6000,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3109,Z6956,Z3109,Z3109⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4390,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1604 96),Z5398,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3337,Z7143,Z3337,Z3337⟩⟩,⟨⟨Z993,Z4702,Z993,Z993⟩,⟨Z1843,Z5543,Z1843,Z1843⟩,⟨Z2648,Z6547,Z2648,Z2648⟩,⟨Z3578,(R (R Z7289 u74 74) u119 119),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3860,(R (R Z7728 u89 89) u119 119),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),Z4942,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z5787,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6817,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z389,Z4162,Z389,Z389⟩,⟨(R u96 Z1457 96),Z5270,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z6052,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3153 u121 121),(R Z7033 u119 119),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z749 u11 11),Z4454,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1648 96),Z5431,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z6365,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3399,(R Z7206 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z1024,Z4754,Z1024,Z1024⟩,⟨Z1866,Z5574,Z1866,Z1866⟩,⟨Z2681,Z6600,Z2681,Z2681⟩,⟨Z3642,(R Z7519 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z284,Z3883,(R Z7772 u119 119),Z284⟩,⟨Z1312,Z4984,Z1312,Z1312⟩,⟨(R u112 Z2073 112),Z5857,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3044,(R Z6859 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z471,Z4242,Z471,Z471⟩,⟨(R u32 Z1530 32),Z5333,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2319 u13 13),Z6096,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3207,Z7085,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4518,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5476,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6409,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3464,(R (R Z7238 u74 74) u89 89),Z3464,Z3464⟩⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4792,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R Z1923 u97 97),Z5610,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u118 Z2776 118),Z6704,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3672,(R Z7562 u119 119),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3764,(R Z7627 u119 119),(R u65 Z64 65)⟩,⟨(R u21 Z1161 21),Z4826,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1963,Z5704,Z1963,Z1963⟩,⟨(R Z2866 u54 54),Z6747,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4046,(R Z7849 u119 119),(R (R Z321 u3 3) u5 5)⟩,⟨Z1382,Z5087,Z1382,Z1382⟩,⟨Z2176,(R Z5964 u74 74),Z2176,Z2176⟩,⟨Z3092,(R (R Z6906 u74 74) u89 89),Z3092,Z3092⟩⟩,⟨⟨(R u77 Z647 77),Z4322,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1576 32),Z5376,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),Z6148,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7122 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4618,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5523,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R Z6504 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩,⟨Z3519,(R Z7264 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z181,Z3827,(R Z7703 u89 89),Z181⟩,⟨(R u32 Z1210 32),Z4868,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z5764,Z2010,Z2010⟩,⟨Z2962,Z6798,Z2962,Z2962⟩⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,⟨(R u32 Z1426 32),Z5164,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R Z6016 u119 119),Z2232,Z2232⟩,⟨Z3117,(R Z6984 u89 89),Z3117,Z3117⟩⟩,⟨⟨(R Z694 u13 13),Z4406,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1608 96),Z5410,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),(R Z6202 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3359,Z7151,Z3359,Z3359⟩⟩,⟨⟨Z1003,Z4726,Z1003,Z1003⟩,⟨Z1847,Z5550,Z1847,Z1847⟩,⟨Z2659,(R Z6556 u119 119),Z2659,Z2659⟩,⟨Z3614,(R Z7490 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3866,(R Z7732 u89 89),(R u65 Z233 65)⟩,⟨(R u96 Z1247 96),Z4951,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z5801,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R Z6833 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z400,Z4182,Z400,Z400⟩,⟨Z1473,Z5309,Z1473,Z1473⟩,⟨(R u112 Z2273 112),(R Z6060 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,(R Z7040 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z765 77),Z4470,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1652 96),Z5442,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),Z6377,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,(R Z7212 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z1031,Z4761,Z1031,Z1031⟩,⟨Z1870,Z5581,Z1870,Z1870⟩,⟨(R u49 Z2698 49),(R Z6616 u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3649,(R Z7527 u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z289,Z3978,Z7785,Z289⟩,⟨Z1324,Z5012,Z1324,Z1324⟩,⟨(R u105 Z2110 105),Z5865,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3049 u121 121),Z6871,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u75 Z544 75),Z4258,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1534 32),Z5339,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2331 77),Z6114,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3225,(R Z7091 u119 119),Z3225,Z3225⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4534,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1753,Z5484,Z1753,Z1753⟩,⟨(R u112 Z2476 112),Z6418,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3489,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u21 Z1100 21),Z4800,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1931,Z5620,Z1931,Z1931⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6714 u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3680,(R Z7579 u89 89),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3771,Z7632,(R u65 Z71 65)⟩,⟨Z1180,Z4832,Z1180,Z1180⟩,⟨Z1972,Z5716,Z1972,Z1972⟩,⟨(R Z2891 u119 119),(R Z6754 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z329,Z4062,Z329,Z329⟩,⟨Z1395,Z5095,Z1395,Z1395⟩,⟨(R u105 Z2217 105),Z5980,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3100,(R Z6911 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u77 Z658 77),Z4338,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u32 Z1580 32),Z5384,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z6160,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7127 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z983 u67 67),Z4638,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1819,Z5529,Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R Z6524 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,(R Z7270 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z185,Z3831,(R Z7709 u89 89),Z185⟩,⟨(R u32 Z1218 32),Z4888,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2024 u119 119),Z5773,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2984,Z6804,Z2984,Z2984⟩⟩,⟨⟨Z359,Z4130,Z359,Z359⟩,⟨(R u96 Z1440 96),Z5191,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨Z3131,(R Z6990 u89 89),Z3131,Z3131⟩⟩,⟨⟨(R u77 Z706 77),Z4422,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1629 32),Z5416,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),(R Z6224 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3385,(R Z7168 u119 119),Z3385,Z3385⟩⟩,⟨⟨Z1015,Z4737,Z1015,Z1015⟩,⟨Z1852,Z5559,Z1852,Z1852⟩,⟨Z2672,Z6570,Z2672,Z2672⟩,⟨Z3618,Z7495,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z262,Z3873,Z7739,Z262⟩,⟨(R u9 Z1260 9),Z4959,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2050 48),Z5831,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3023 u51 51),(R Z6838 u89 89),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z405,Z4198,Z405,Z405⟩,⟨(R Z1489 u13 13),Z5320,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2280 112),Z6066,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3182 u54 54),(R Z7045 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4486,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5453,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z6392,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3452,(R Z7217 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z1037,Z4774,Z1037,Z1037⟩,⟨(R (R Z1896 u5 5) u33 33),Z5586,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6628,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3658,Z7533,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z293,Z3994,(R Z7804 u119 119),Z293⟩,⟨Z1333,Z5019,Z1333,Z1333⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5871,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3055,(R Z6879 u119 119),Z3055,Z3055⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4274,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1548 96),Z5346,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u77 Z2336 77),(R Z6125 u89 89),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3235,(R Z7096 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z920,Z4550,Z920,Z920⟩,⟨(R (R Z1762 u97 97) u114 114),Z5489,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2480 112),(R Z6434 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3496,(R Z7248 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R Z1121 u54 54),Z4805,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1948 u54 54),Z5649,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2795,Z6721,Z2795,Z2795⟩,⟨Z3719,(R Z7585 u89 89),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3794,(R (R Z7693 u89 89) u119 119),Z159⟩,⟨(R (R Z1197 u85 85) u119 119),Z4842,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1990,Z5743,Z1990,Z1990⟩,⟨(R u49 Z2904 49),(R (R Z6760 u74 74) u119 119),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z341,Z4078,Z341,Z341⟩,⟨(R Z1408 u89 89),Z5114,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2224 75),Z5992,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3105,(R Z6916 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4374,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1600 96),Z5393,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z6178 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3328,Z7135,Z3328,Z3328⟩⟩,⟨⟨Z989,Z4662,Z989,Z989⟩,⟨Z1826,Z5538,Z1826,Z1826⟩,⟨Z2628,Z6535,Z2628,Z2628⟩,⟨Z3561,(R Z7281 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3852,(R Z7720 u89 89),(R Z189 u67 67)⟩,⟨(R u96 Z1232 96),Z4906,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2028 u119 119),Z5781,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6809,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z379,Z4146,Z379,Z379⟩,⟨(R u96 Z1450 96),Z5225,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R Z6036 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3145,Z7013,Z3145,Z3145⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4438,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u96 Z1644 96),Z5423,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R Z6358 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3393,Z7172,Z3393,Z3393⟩⟩,⟨⟨Z1019,Z4744,Z1019,Z1019⟩,⟨Z1858,Z5564,Z1858,Z1858⟩,⟨(R Z2676 u114 114),(R Z6586 u119 119),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3633,(R Z7513 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3878,Z7766,(R (R Z272 u2 2) u5 5)⟩,⟨(R u9 Z1273 9),Z4970,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u112 Z2065 112),Z5836,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,Z6850,Z3032,Z3032⟩⟩,⟨⟨(R u9 Z462 9),Z4214,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨Z1519,Z5329,Z1519,Z1519⟩,⟨(R u112 Z2287 112),Z6080,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3192 118),(R Z7051 u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4502,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1723,Z5472,Z1723,Z1723⟩,⟨(R u48 Z2461 48),(R Z6405 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3458,(R (R Z7223 u74 74) u119 119),Z3458,Z3458⟩⟩,⟨⟨Z1041,Z4786,Z1041,Z1041⟩,⟨(R Z1918 u97 97),Z5592,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 Z2768 118),Z6672,(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3665,Z7544,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z297,Z4010,(R Z7814 u119 119),Z297⟩,⟨(R Z1355 u89 89),Z5053,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2157 u41 41),Z5930,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3075,Z6888,Z3075,Z3075⟩⟩,⟨⟨Z565,Z4290,Z565,Z565⟩,⟨(R u96 Z1558 96),Z5356,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u105 (R u77 Z2340 77) 105),Z6130,(R u105 (R u77 Z2340 77) 105),(R u105 (R u77 Z2340 77) 105)⟩,⟨(R Z3258 u119 119),Z7101,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z931 u114 114),Z4570,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5508,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2484 112),Z6448,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3503,(R Z7254 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R u118 Z1140 118),Z4812,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1954,Z5660,Z1954,Z1954⟩,⟨(R Z2809 u51 51),Z6734,(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3741,(R Z7593 u119 119),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3761,Z7611,(R u65 Z29 65)⟩,⟨(R u21 Z1152 21),Z4818,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1959,Z5679,Z1959,Z1959⟩,⟨Z2847,(R Z6744 u119 119),Z2847,Z2847⟩⟩,⟨⟨Z309,Z4034,(R Z7838 u119 119),Z309⟩,⟨Z1360,Z5078,Z1360,Z1360⟩,⟨(R u105 Z2167 105),Z5958,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3082,Z6899,Z3082,Z3082⟩⟩,⟨⟨(R u75 Z599 75),Z4310,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1573 32),Z5373,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),Z6138,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7118 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z941,Z4606,Z941,Z941⟩,⟨Z1797,Z5520,Z1797,Z1797⟩,⟨(R u113 Z2511 113),(R Z6501 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3514,(R (R Z7261 u74 74) u119 119),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z178,Z3824,(R Z7699 u89 89),Z178⟩,⟨(R u32 Z1203 32),Z4861,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1996,Z5751,Z1996,Z1996⟩,⟨Z2956,(R Z6795 u89 89),Z2956,Z2956⟩⟩,⟨⟨(R Z349 u67 67),Z4102,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z5150,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2229 105),Z6006,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3111,(R Z6960 u89 89),Z3111,Z3111⟩⟩,⟨⟨Z688,Z4394,Z688,Z688⟩,⟨(R u96 Z1605 96),Z5402,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),(R Z6194 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3339,Z7146,Z3339,Z3339⟩⟩,⟨⟨Z997,Z4710,Z997,Z997⟩,⟨Z1844,Z5544,Z1844,Z1844⟩,⟨(R (R Z2649 u50 50) u51 51),Z6548,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3591,(R Z7290 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3861,(R (R Z7729 u89 89) u119 119),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u96 Z1242 96),Z4943,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z5788,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,(R Z6829 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z392,Z4170,Z392,Z392⟩,⟨(R u96 Z1458 96),Z5274,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z6057 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3154 u121 121),Z7034,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z4458,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨(R u96 Z1649 96),Z5433,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z6368,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3405,(R Z7207 u74 74),Z3405,Z3405⟩⟩,⟨⟨Z1025,Z4755,Z1025,Z1025⟩,⟨Z1867,Z5576,Z1867,Z1867⟩,⟨(R u49 Z2692 49),Z6606,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3644,(R Z7520 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z285,Z3884,Z7773,Z285⟩,⟨Z1315,Z4992,Z1315,Z1315⟩,⟨(R u112 Z2074 112),Z5859,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3046 u121 121),Z6860,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z472,Z4246,Z472,Z472⟩,⟨(R u32 Z1531 32),Z5334,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2326 105),Z6100,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3211,Z7086,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4522,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5477,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6411,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3465,(R (R Z7239 u74 74) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4793,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1924,Z5611,Z1924,Z1924⟩,⟨(R u118 Z2780 118),Z6708,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3674,(R Z7563 u119 119),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3765,(R Z7628 u119 119),(R u65 Z65 65)⟩,⟨(R u21 Z1163 21),Z4828,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u118 Z1966 118),Z5706,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2878 118),(R Z6750 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4050,(R Z7850 u119 119),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1383 u11 11),Z5088,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2188 u74 74),Z5973,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3093,(R Z6907 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u77 Z648 77),Z4326,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1577 32),Z5381,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R Z6154 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7124 u89 89) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4622,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5524,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2603 113),(R Z6510 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3521,(R Z7266 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z182,Z3828,(R Z7704 u89 89),Z182⟩,⟨(R u32 Z1212 32),Z4875,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,Z5765,Z2016,Z2016⟩,⟨Z2965,Z6800,Z2965,Z2965⟩⟩,⟨⟨Z354,Z4118,Z354,Z354⟩,⟨(R u32 Z1430 32),Z5171,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2233 75),Z6020,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3118,(R Z6986 u89 89),Z3118,Z3118⟩⟩,⟨⟨(R Z695 u13 13),Z4410,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1624,Z5411,Z1624,Z1624⟩,⟨(R u48 Z2404 48),(R Z6204 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3378,(R Z7159 u119 119),Z3378,Z3378⟩⟩,⟨⟨Z1005,Z4730,Z1005,Z1005⟩,⟨Z1848,Z5552,Z1848,Z1848⟩,⟨Z2661,Z6560,Z2661,Z2661⟩,⟨Z3615,Z7491,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3868,Z7735,(R u77 (R u65 Z238 65) 77)⟩,⟨Z1250,Z4953,Z1250,Z1250⟩,⟨(R u48 Z2045 48),Z5813,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R (R Z6835 u89 89) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z401,Z4186,Z401,Z401⟩,⟨(R u21 Z1475 21),Z5314,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2274 112),Z6062,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3164,(R (R Z7042 u74 74) u89 89),Z3164,Z3164⟩⟩,⟨⟨(R u77 Z766 77),Z4474,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1653 96),Z5444,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z6380,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,(R Z7213 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z1034,Z4767,Z1034,Z1034⟩,⟨Z1871,Z5582,Z1871,Z1871⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6618,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3651,Z7529,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z290,Z3982,(R Z7791 u119 119),Z290⟩,⟨Z1327,Z5013,Z1327,Z1327⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5866,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3051 u121 121),Z6872,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u75 Z545 75),Z4262,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),Z5342,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2332 105),Z6115,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3226,Z7092,Z3226,Z3226⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4538,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1756,Z5486,Z1756,Z1756⟩,⟨(R u112 Z2477 112),Z6420,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3491,(R (R Z7245 u74 74) u89 89),Z3491,Z3491⟩⟩,⟨⟨(R u21 Z1101 21),Z4801,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1933,Z5624,Z1933,Z1933⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6717,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3708,(R Z7580 u89 89),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3773,(R Z7688 u89 89),(R Z87 u74 74)⟩,⟨Z1191,Z4837,Z1191,Z1191⟩,⟨Z1977,Z5724,Z1977,Z1977⟩,⟨(R u49 Z2895 49),(R Z6755 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,⟨(R u75 Z1403 75),Z5101,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u105 Z2218 105),(R Z5986 u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3101,(R (R Z6913 u74 74) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R u77 Z659 77),Z4354,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1581 32),Z5385,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),Z6162,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3320,Z7131,Z3320,Z3320⟩⟩,⟨⟨(R Z985 u67 67),Z4642,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1820,Z5531,Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z6528 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3531,(R Z7271 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z186,Z3832,(R Z7710 u89 89),Z186⟩,⟨(R u32 Z1219 32),Z4900,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z5775,Z2025,Z2025⟩,⟨Z2985,Z6805,Z2985,Z2985⟩⟩,⟨⟨Z375,Z4134,Z375,Z375⟩,⟨(R u96 Z1444 96),Z5192,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6032,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3134,(R Z6991 u89 89),Z3134,Z3134⟩⟩,⟨⟨(R u77 Z707 77),Z4426,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u32 Z1632 32),Z5417,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),(R Z6228 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3388,(R Z7169 u119 119),Z3388,Z3388⟩⟩,⟨⟨Z1016,Z4738,Z1016,Z1016⟩,⟨Z1854,Z5561,Z1854,Z1854⟩,⟨Z2673,Z6572,Z2673,Z2673⟩,⟨Z3619,(R Z7497 u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z263,Z3874,(R Z7744 u119 119),Z263⟩,⟨(R u9 Z1264 9),Z4960,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2058 112),Z5832,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3025 u51 51),Z6840,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4202,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u77 Z1502 77),Z5321,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2281 112),Z6068,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3184 u54 54),(R Z7047 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4490,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z5464,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z6396,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,(R Z7218 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1038,Z4775,Z1038,Z1038⟩,⟨(R (R Z1897 u5 5) u33 33),Z5588,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2724 113),(R Z6660 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3660,(R Z7535 u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z294,Z3998,Z7806,Z294⟩,⟨Z1348,Z5020,Z1348,Z1348⟩,⟨Z2136,Z5872,Z2136,Z2136⟩,⟨Z3056,(R Z6880 u119 119),Z3056,Z3056⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4278,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1549 96),Z5351,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2337 77),(R Z6126 u89 89),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3236,Z7097,Z3236,Z3236⟩⟩,⟨⟨Z921,Z4554,Z921,Z921⟩,⟨(R (R Z1763 u97 97) u114 114),Z5493,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R Z6436 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3498,(R Z7249 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u118 Z1134 118),Z4806,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1950 u54 54),Z5652,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2796,Z6722,Z2796,Z2796⟩,⟨Z3733,(R Z7586 u89 89),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3799,(R Z7694 u89 89),Z160⟩,⟨(R (R Z1198 u85 85) u119 119),Z4848,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1991,Z5744,Z1991,Z1991⟩,⟨(R u49 Z2908 49),(R Z6761 u74 74),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z342,Z4082,Z342,Z342⟩,⟨Z1413,Z5117,Z1413,Z1413⟩,⟨(R u75 Z2225 75),Z5994,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3106,Z6946,Z3106,Z3106⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4378,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1601 96),Z5394,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R Z6180 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,Z7136,Z3331,Z3331⟩⟩,⟨⟨Z990,Z4666,Z990,Z990⟩,⟨Z1828,Z5539,Z1828,Z1828⟩,⟨Z2645,Z6536,Z2645,Z2645⟩,⟨Z3564,(R Z7282 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3854,(R Z7721 u89 89),(R Z190 u67 67)⟩,⟨(R u96 Z1235 96),Z4911,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2029 u119 119),Z5782,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R Z2994 u114 114) u121 121),Z6810,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z380,Z4150,Z380,Z380⟩,⟨(R u96 Z1451 96),Z5237,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),Z6046,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3147,Z7014,Z3147,Z3147⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4442,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u96 Z1645 96),Z5424,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z6361,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,(R Z7202 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z1021,Z4745,Z1021,Z1021⟩,⟨Z1860,Z5565,Z1860,Z1860⟩,⟨(R Z2677 u114 114),(R Z6588 u119 119),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3635,(R Z7514 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z276,Z3879,Z7767,Z276⟩,⟨(R Z1276 u17 17),Z4971,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2067 112),Z5837,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3033,(R Z6852 u119 119),Z3033,Z3033⟩⟩,⟨⟨(R u9 Z463 9),Z4222,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1520 32),Z5330,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R Z6088 u119 119),Z2295,Z2295⟩,⟨(R u118 Z3193 118),(R Z7052 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4506,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5473,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6406 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3460,(R Z7224 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R u21 Z1044 21),Z4789,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1919 u97 97),Z5597,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 Z2770 118),(R Z6692 u119 119),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3668,(R Z7553 u119 119),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z298,Z4014,Z7815,Z298⟩,⟨(R (R Z1356 u74 74) u89 89),Z5056,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2159 u41 41),Z5946,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3077,(R Z6890 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z585,Z4294,Z585,Z585⟩,⟨(R u96 Z1559 96),Z5362,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2341 77),Z6131,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3260,(R Z7103 u119 119),Z3260,Z3260⟩⟩,⟨⟨(R Z932 u114 114),Z4574,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5511,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),(R Z6493 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3505,(R Z7255 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u118 Z1141 118),Z4813,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1955,Z5662,Z1955,Z1955⟩,⟨(R Z2810 u51 51),Z6735,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3756,Z7599,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3762,(R Z7619 u119 119),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨Z1155,Z4819,Z1155,Z1155⟩,⟨(R u118 Z1960 118),Z5686,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2864 u54 54),Z6745,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z310,Z4038,(R Z7839 u119 119),Z310⟩,⟨Z1371,Z5079,Z1371,Z1371⟩,⟨(R u105 Z2168 105),Z5960,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3087,(R Z6903 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u75 Z600 75),Z4314,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1574 32),Z5374,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),Z6140,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7119 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4610,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1799,Z5521,Z1799,Z1799⟩,⟨(R u113 Z2514 113),(R Z6502 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3515,(R Z7262 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z179,Z3825,(R (R Z7701 u89 89) u119 119),Z179⟩,⟨(R u32 Z1206 32),Z4862,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2001,Z5754,Z2001,Z2001⟩,⟨Z2958,Z6796,Z2958,Z2958⟩⟩,⟨⟨(R Z351 u67 67),Z4106,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1424 32),Z5158,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6008,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3112,(R Z6982 u89 89),Z3112,Z3112⟩⟩,⟨⟨(R Z692 u13 13),Z4398,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1606 96),Z5404,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2401,(R Z6198 u74 74),Z2401,Z2401⟩,⟨Z3351,(R Z7148 u119 119),Z3351,Z3351⟩⟩,⟨⟨Z999,Z4718,Z999,Z999⟩,⟨Z1845,Z5547,Z1845,Z1845⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6553 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3594,(R Z7291 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3862,(R Z7730 u89 89),(R u65 Z227 65)⟩,⟨(R u96 Z1244 96),Z4945,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z5795,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R Z6830 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z395,Z4174,Z395,Z395⟩,⟨Z1463,Z5275,Z1463,Z1463⟩,⟨(R u48 Z2261 48),(R Z6058 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3156 u121 121),Z7036,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4462,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u96 Z1650 96),Z5434,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z6370,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,(R Z7209 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z1027,Z4758,Z1027,Z1027⟩,⟨Z1868,Z5579,Z1868,Z1868⟩,⟨(R u49 Z2693 49),Z6608,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3645,(R Z7521 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z287,Z3886,Z7774,Z287⟩,⟨Z1316,Z5001,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z5862,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3047 u121 121),Z6862,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z475,Z4250,Z475,Z475⟩,⟨(R u32 Z1532 32),Z5336,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u105 Z2327 105),(R Z6102 u74 74),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3222,Z7087,Z3222,Z3222⟩⟩,⟨⟨Z883,Z4526,Z883,Z883⟩,⟨Z1749,Z5480,Z1749,Z1749⟩,⟨(R u112 Z2474 112),Z6412,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3467,(R (R Z7240 u74 74) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1095,Z4798,Z1095,Z1095⟩,⟨Z1928,Z5616,Z1928,Z1928⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6712,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3675,Z7566,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3767,(R Z7629 u119 119),(R u65 Z67 65)⟩,⟨(R u21 Z1164 21),Z4829,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u118 Z1969 118),Z5707,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2879 118),(R Z6751 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4054,(R Z7851 u119 119),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1385 u11 11),Z5089,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨Z3094,(R Z6908 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u77 Z652 77),Z4330,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1578 32),Z5382,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R Z6156 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7125 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z967,Z4630,Z967,Z967⟩,⟨(R (R Z1817 u67 67) u97 97),Z5525,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2604 113),(R Z6512 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3524,(R (R Z7268 u74 74) u119 119),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z183,Z3829,(R Z7706 u89 89),Z183⟩,⟨(R u32 Z1215 32),Z4882,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z5766,Z2018,Z2018⟩,⟨(R Z2968 u50 50),(R Z6802 u119 119),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z356,Z4122,Z356,Z356⟩,⟨(R u32 Z1431 32),Z5176,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2234 75),Z6024,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3121,(R (R Z6988 u89 89) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z697,Z4414,Z697,Z697⟩,⟨(R u32 Z1627 32),Z5412,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),(R Z6212 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3380,Z7161,Z3380,Z3380⟩⟩,⟨⟨Z1010,Z4735,Z1010,Z1010⟩,⟨Z1850,Z5555,Z1850,Z1850⟩,⟨Z2664,Z6564,Z2664,Z2664⟩,⟨Z3616,Z7492,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z247,Z3869,(R Z7737 u119 119),Z247⟩,⟨Z1255,Z4956,Z1255,Z1255⟩,⟨(R u48 Z2047 48),Z5815,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3020 u51 51),(R Z6836 u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z403,Z4190,Z403,Z403⟩,⟨(R u21 Z1481 21),Z5317,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2275 112),Z6063,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3165,(R Z7043 u74 74),Z3165,Z3165⟩⟩,⟨⟨(R u75 Z767 75),Z4478,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1654 96),Z5445,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R Z6386 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,(R Z7214 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z1035,Z4768,Z1035,Z1035⟩,⟨Z1873,Z5583,Z1873,Z1873⟩,⟨(R u49 (R u21 Z2700 21) 49),Z6620,(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,⟨Z3654,Z7530,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z291,Z3986,(R Z7792 u119 119),Z291⟩,⟨Z1329,Z5014,Z1329,Z1329⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5867,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3052,Z6873,Z3052,Z3052⟩⟩,⟨⟨(R u75 Z548 75),Z4266,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1546 96),Z5343,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u105 Z2333 105),Z6118,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3233,Z7093,Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4542,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5487,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2478 112),Z6428,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3493,(R (R Z7246 u74 74) u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u21 Z1103 21),Z4803,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1937,Z5631,Z1937,Z1937⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6718,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3710,(R Z7582 u89 89),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3774,(R Z7689 u89 89),Z141⟩,⟨(R Z1195 u85 85),Z4839,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1978,Z5728,Z1978,Z1978⟩,⟨(R u49 Z2898 49),(R Z6756 u74 74),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z335,Z4070,Z335,Z335⟩,⟨(R u75 Z1405 75),Z5105,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z5990,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3103,(R Z6914 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u77 Z660 77),Z4358,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1582 32),Z5389,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),Z6164,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3322,(R Z7133 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R Z986 u67 67),Z4646,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1821,Z5534,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z6532 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3533,(R (R Z7279 u74 74) u119 119),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z187,Z3842,(R Z7711 u89 89),Z187⟩,⟨(R u32 Z1221 32),Z4902,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2026 u119 119),Z5776,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2988,(R Z6807 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z377,Z4138,Z377,Z377⟩,⟨(R u96 Z1445 96),Z5198,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R Z6034 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3135,Z7010,Z3135,Z3135⟩⟩,⟨⟨(R Z723 u74 74),Z4430,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),Z5421,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),Z6349,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3390,Z7170,Z3390,Z3390⟩⟩,⟨⟨Z1017,Z4741,Z1017,Z1017⟩,⟨Z1856,Z5562,Z1856,Z1856⟩,⟨Z2674,Z6578,Z2674,Z2674⟩,⟨Z3620,Z7500,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z267,Z3875,(R Z7755 u119 119),Z267⟩,⟨(R u9 Z1266 9),Z4965,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2061 112),Z5833,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3030,Z6842,Z3030,Z3030⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u11 11) u13 13) u41 41),Z4206,(R (R (R (R u9 Z429 9) u11 11) u13 13) u41 41),(R (R (R (R u9 Z429 9) u11 11) u13 13) u41 41)⟩,⟨(R u77 Z1508 77),Z5326,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2285 112),Z6070,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u118 Z3189 118),(R (R Z7049 u74 74) u119 119),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4494,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z5466,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2459 48),Z6398,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3455,(R Z7219 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z1039,Z4777,Z1039,Z1039⟩,⟨Z1899,Z5589,Z1899,Z1899⟩,⟨(R u118 Z2762 118),Z6664,(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3661,Z7536,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z295,Z4002,(R Z7812 u119 119),Z295⟩,⟨Z1351,Z5028,Z1351,Z1351⟩,⟨Z2153,Z5879,Z2153,Z2153⟩,⟨Z3066,Z6883,Z3066,Z3066⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4282,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1556 96),Z5353,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2338 105),(R Z6127 u89 89),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3249,Z7098,Z3249,Z3249⟩⟩,⟨⟨Z923,Z4558,Z923,Z923⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u112 Z2482 112),Z6440,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3500,(R Z7251 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u118 Z1137 118),Z4807,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1951,Z5655,Z1951,Z1951⟩,⟨Z2797,Z6725,Z2797,Z2797⟩,⟨Z3735,(R Z7587 u89 89),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3820,(R Z7695 u89 89),Z161⟩,⟨(R Z1199 u119 119),Z4852,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1992,Z5748,Z1992,Z1992⟩,⟨(R u49 Z2911 49),(R Z6762 u74 74),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z346,Z4086,Z346,Z346⟩,⟨(R u32 Z1414 32),Z5118,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2226 105),Z5996,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3107,(R Z6948 u89 89),Z3107,Z3107⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4382,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1602 96),Z5396,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R Z6182 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,Z7139,Z3333,Z3333⟩⟩,⟨⟨Z991,Z4682,Z991,Z991⟩,⟨Z1834,Z5540,Z1834,Z1834⟩,⟨Z2646,Z6540,Z2646,Z2646⟩,⟨Z3566,(R (R Z7287 u74 74) u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3855,(R Z7722 u89 89),(R Z191 u67 67)⟩,⟨(R u96 Z1236 96),Z4927,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,Z5785,Z2030,Z2030⟩,⟨(R Z2995 u121 121),Z6812,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z383,Z4154,Z383,Z383⟩,⟨(R u96 Z1452 96),Z5238,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),Z6048,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3151,Z7015,Z3151,Z3151⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4446,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1646 96),Z5427,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),Z6363,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,(R (R Z7204 u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1022,Z4750,Z1022,Z1022⟩,⟨Z1863,Z5571,Z1863,Z1863⟩,⟨(R Z2678 u114 114),Z6592,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3639,(R Z7516 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z277,Z3880,Z7768,Z277⟩,⟨Z1307,Z4981,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z5849,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3034,Z6853,Z3034,Z3034⟩⟩,⟨⟨(R u9 Z465 9),Z4226,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1522 32),Z5331,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2309,Z6092,Z2309,Z2309⟩,⟨(R u118 Z3201 118),Z7082,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4510,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5474,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2465 48),(R Z6407 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3462,(R Z7225 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4790,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z1920 u97 97),Z5608,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u118 Z2774 118),(R Z6696 u119 119),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3670,Z7555,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z299,Z4018,Z7816,Z299⟩,⟨(R (R Z1357 u74 74) u89 89),Z5058,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2162,Z5954,Z2162,Z2162⟩,⟨Z3078,Z6891,Z3078,Z3078⟩⟩,⟨⟨(R Z588 u11 11),Z4298,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1560 96),Z5368,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,Z6132,Z2348,Z2348⟩,⟨(R Z3261 u119 119),Z7104,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z933 u114 114),Z4578,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5512,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z6494 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3506,(R Z7256 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R Z1142 u85 85),Z4814,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1956 118),Z5663,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2813 u51 51),(R Z6737 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3758,(R Z7601 u119 119),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34104 ok34104)
