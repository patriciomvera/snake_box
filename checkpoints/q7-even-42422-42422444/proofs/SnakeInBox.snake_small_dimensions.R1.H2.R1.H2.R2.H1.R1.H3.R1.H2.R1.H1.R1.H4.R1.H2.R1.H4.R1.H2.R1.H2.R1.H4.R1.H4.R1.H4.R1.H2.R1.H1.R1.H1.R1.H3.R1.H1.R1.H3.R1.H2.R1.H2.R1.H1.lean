import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s37598 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3424633) (lf 1044919782925025306) (lf 1204363)) (node (lf 16174686353) (lf 9298239969427482083368) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 1157540562485264398) (lf 122609439662223) (lf 122609439662223)) (node (lf 7516815404) (lf 1044942872669356040) (lf 7516815404) (lf 7516815404))) (node (node (lf 44533509398537) (lf 6641602564839673528336) (lf 1126015363751493682) (lf 44533509398537)) (node (lf 8254873651) (lf 8855355988668131672116) (lf 8254873651) (lf 8254873651)) (node (lf 121510330785941) (lf 1157532866709061658) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 1098955282677383180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8043492070650799079562) (lf 9297933718055750565916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548465) (lf 9298113886230101524552) (lf 1548465) (lf 1548465)) (node (lf 67626072694811) (lf 945863682545041476) (lf 67626072694811) (lf 67626072694811)) (node (lf 138004481663163) (lf 8781532962685419290638) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12215238823) (lf 9297978755151535980574) (lf 12215238823) (lf 12215238823)) (node (lf 1044953874766045380) (lf 141303619682337) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 778273) (lf 909804095508938760) (lf 778273) (lf 778273)) (node (lf 3424537) (lf 11140481062) (lf 3424537) (lf 3424537)))) (node (node (node (lf 324281165013975049) (lf 3506559) (lf 8560235090792355086362) (lf 324281165013975049)) (node (lf 16443220149) (lf 7896125292435443646508) (lf 16443220149) (lf 16443220149)) (node (lf 14027448525) (lf 891794094777704468) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485263) (lf 1071972167417741320) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 9371864802941729341456) (lf 9002956971651933814852) (lf 46731190542357)) (node (lf 4094074925) (lf 9371900852629469298742) (lf 4094074925) (lf 4094074925)) (node (lf 65427317907539) (lf 1157559254988521498) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775538391) (lf 9002956940865608237068) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 121506572230805) (lf 8855274910680699322396) (lf 121506572230805) (lf 121506572230805)) (node (lf 46184589230149) (lf 8855419052257054507084) (lf 46184589230149) (lf 46184589230149)) (node (lf 120410684874907) (lf 1157552660871446598) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 9076870019049658892302) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 376876) (lf 9298077834343338311710) (lf 376876) (lf 376876)) (node (lf 8043708269824413548682) (lf 111061479538696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1777825) (lf 1125977980355592200) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 16375513138) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112709673787531) (lf 927851487487967304) (lf 8560172046994641551398) (lf 112709673787531)) (node (lf 1107989974287311014) (lf 7896026214343152943150) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410953392339) (lf 17248337958) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074417) (lf 7231790286609372577804) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954848893111279762) (lf 8043492068447412797464) (lf 9003056051943247773766) (lf 954848893111279762)) (node (lf 4228341815) (lf 9150503897146556252218) (lf 4228341815) (lf 4228341815)) (node (lf 1108007568553951430) (lf 945847192018108454) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295513) (lf 9529868302) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10551960982613844549646) (lf 9371927859933582409756) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 5839069255) (lf 9372062995410194464846) (lf 5839069255) (lf 5839069255)) (node (lf 14832853205) (lf 1157562556744679498) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889967) (lf 7305658332095684329492) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 7449468967) (lf 9372080983420424912926) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 10805673996) (lf 112713566560397) (lf 112713566560397)) (node (lf 1876165) (lf 13288128520) (lf 1876165) (lf 1876165)) (node (lf 3424585) (lf 135253218738246) (lf 3424585) (lf 3424585)))) (node (node (node (lf 43433863553039) (lf 7895909104260166680592) (lf 1126007667169984562) (lf 43433863553039)) (node (lf 12416622761) (lf 8855364992568851546158) (lf 12416622761) (lf 12416622761)) (node (lf 64327403610195) (lf 15570313320) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329169461) (lf 134149814779916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437673631771) (lf 6862900449926877265948) (lf 9076897078030818508882) (lf 32437673631771)) (node (lf 17114325175) (lf 9371927876426256826426) (lf 17114325175) (lf 17114325175)) (node (lf 14564368537) (lf 115459526115378) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 9076491716680959082510) (lf 2056315) (lf 2056315))) (node (node (lf 12148121769) (lf 8043564129339985739806) (lf 12148121769) (lf 12148121769)) (node (lf 57729259970569) (lf 9298239996915272777818) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376054815) (lf 1099009159620100206) (lf 6376054815) (lf 6376054815)) (node (lf 2105585) (lf 9002902902068126203924) (lf 2105585) (lf 2105585))) (node (node (lf 7583703087) (lf 8043681228427855724584) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556239) (lf 1157506477624295438) (lf 61028197556239) (lf 61028197556239)) (node (lf 136904835670185) (lf 1107970178647539720) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539291) (lf 137454523727976) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 122889) (lf 3539321) (lf 7453367395972985421850) (lf 122889)) (node (lf 3892740147) (lf 8855220876281263800364) (lf 3892740147) (lf 3892740147)) (node (lf 8781650092566125297806) (lf 1157555955648282638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574767) (lf 1126007667169984520) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849055752) (lf 8043555114444149587984) (lf 7748524331441874059332) (lf 82209907429036952849055752)) (node (lf 138001394393243) (lf 8855419039062914973748) (lf 138001394393243) (lf 138001394393243)) (node (lf 134704738771141) (lf 1157536165243994138) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298262528114529304756) (lf 8781532961585907662860) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8043618172539877081226) (lf 8043564128240474112028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515681) (lf 9298140907827865796680) (lf 1515681) (lf 1515681)) (node (lf 104576584825608357357895706) (lf 1071964470836232225) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034554964132026) (lf 7748524301755060109326) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 57728185999369) (lf 7600896314765679738910) (lf 57728185999369) (lf 57728185999369)) (node (lf 5235114059) (lf 88520215609352) (lf 5235114059) (lf 5235114059)) (node (lf 106390194915959185433296928) (lf 1125976880843948040) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 115459861659686) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10403045515) (lf 878288799225069596) (lf 9224416956638909235226) (lf 10403045515)) (node (lf 31339772796967) (lf 9371864818334892130348) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 1157540562887917588) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788374734) (lf 1108013059601661960) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46182978256917) (lf 8043744265628499492880) (lf 9003056050843736145988) (lf 46182978256917)) (node (lf 8389107757) (lf 9372026953419035902006) (lf 8389107757) (lf 8389107757)) (node (lf 119311441748167) (lf 1157562553523453978) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421719) (lf 9003083041655174840332) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 103914386137229) (lf 8043681221830785957916) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747322053) (lf 9372026965513663807564) (lf 117111747322053) (lf 117111747322053)) (node (lf 8191345281055680184474) (lf 1098987168514752545) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609204125884) (lf 107762072190996) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 401453) (lf 9150512888952648220702) (lf 401453) (lf 401453)) (node (lf 1679437) (lf 127554154201096) (lf 1679437) (lf 1679437)) (node (lf 1925349) (lf 882786895388639240) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 111063828348996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 95118293082253) (lf 1144046259834699888) (lf 9002902911963730853926) (lf 95118293082253)) (node (lf 135252682399910) (lf 7600896323561772761134) (lf 135252682399910) (lf 135252682399910)) (node (lf 133604958691475) (lf 2105394) (lf 133604958691475) (lf 133604958691475)) (node (lf 9445818464106941382832) (lf 8559955859918876213260) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1253401) (lf 7527046284777389129752) (lf 9224444002425929318470) (lf 1253401)) (node (lf 4228309039) (lf 8855364999165921312826) (lf 4228309039) (lf 4228309039)) (node (lf 5973385289) (lf 1157555957258895398) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 115458251046926) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 999903581619609754) (lf 6862945487022662680606) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 963883583378350274) (lf 9372026969911710318676) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14832804045) (lf 1071972170840522834) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 1044916484390141972) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 97318524477583) (lf 8855256902879259574312) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989769924) (lf 1157509776025010188) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129453998121) (lf 15972810760) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359055) (lf 130855440597066) (lf 3359055) (lf 3359055)))) (node (node (node (lf 113810124972175) (lf 9371648630159615164432) (lf 1071965570347876402) (lf 113810124972175)) (node (lf 16711622825) (lf 9371909855430677545006) (lf 16711622825) (lf 16711622825)) (node (lf 64327135158341) (lf 17248927854) (lf 64327135158341) (lf 64327135158341)) (node (lf 68177573347380) (lf 7748326142271943819276) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 31887850700827) (lf 7822131141761518780444) (lf 31887850700827) (lf 31887850700827)) (node (lf 516157) (lf 9298276008120105762874) (lf 516157) (lf 516157)) (node (lf 1794139) (lf 141302814277682) (lf 1794139) (lf 1794139)) (node (lf 69827243499579) (lf 8560036925811680657422) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12081004712) (lf 9371729702649489375262) (lf 12081004712) (lf 12081004712)) (node (lf 114912455614661) (lf 9372081016405773746266) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070935) (lf 1157562559160598638) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 9003056024455457079316) (lf 3514795) (lf 3514795))) (node (node (lf 3288670225) (lf 9150503887250951602216) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 725164211931660302) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117020815994978472) (lf 945847186716147720) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3473761) (lf 135256305746036) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 581647) (lf 3473789) (lf 9002893898167406329882) (lf 581647)) (node (lf 64325255864371) (lf 9371765739143089799212) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965263) (lf 1157560353694859278) (lf 7583965263) (lf 7583965263)) (node (lf 69276749652014) (lf 1098987168514752520) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 936845490254913678) (lf 9371765723749927010320) (lf 9076689904751377694788) (lf 936845490254913678)) (node (lf 1126004373065261210) (lf 9372080995515052818484) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134705007206549) (lf 1044919782924886042) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827109511223) (lf 8560181039900245147660) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 51129237069845) (lf 8043600157037493141532) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105505) (lf 9298276015816687157320) (lf 2105505) (lf 2105505)) (node (lf 138003542139083) (lf 1157560357318737988) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615733) (lf 7748542316153569624078) (lf 8389615733) (lf 8389615733))) (node (node (lf 12416524455) (lf 8855274911780210950174) (lf 12416524455) (lf 12416524455)) (node (lf 129206509478091) (lf 91270269943816) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105567) (lf 78068681129992) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 135251071254566) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 878304192522305566) (lf 9224470999834437779482) (lf 1155085)) (node (lf 65425170161715) (lf 9150548925446248644652) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027399313) (lf 1157559254585868308) (lf 14027399313) (lf 14027399313)) (node (lf 1144045712696787118) (lf 5460875833932270125068) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 99516339626131) (lf 9372026932528314974224) (lf 9224480030123436720196) (lf 99516339626131)) (node (lf 12685107357) (lf 7527172404258653405242) (lf 12685107357) (lf 12685107357)) (node (lf 135804653068499) (lf 882796795087323174) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371822262) (lf 666610813532012558) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 8117414157133615939724) (lf 9371864809538799108124) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670172896167502018) (lf 8855392031758801862734) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241869901) (lf 1157562556476244038) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663455) (lf 127553281785876) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12684992653) (lf 8855419026968287068190) (lf 12684992653) (lf 12684992653)) (node (lf 6241755211) (lf 141303216979976) (lf 6241755211) (lf 6241755211)) (node (lf 1925315) (lf 1044916484389896200) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 134153572876356) (lf 3506491) (lf 3506491)))) (node (node (node (lf 918820095555379338) (lf 6346364587667236257808) (lf 8781695105466144456742) (lf 918820095555379338)) (node (lf 8120639541) (lf 9371783754641110941742) (lf 8120639541) (lf 8120639541)) (node (lf 133605361344659) (lf 17248600134) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 91268860657676) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028833030774792) (lf 9298086838244058185752) (lf 9003056054142271029322) (lf 10330573028833030774792)) (node (lf 8523341871) (lf 8855392020763685584954) (lf 8523341871) (lf 8523341871)) (node (lf 5973286937) (lf 1125991177113255974) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554745) (lf 135249460641806) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270367) (lf 8043555122140730982430) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 9298140915524447191126) (lf 1646665) (lf 1646665)) (node (lf 14832738461) (lf 1157560358258262098) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 7453367392674450538516) (lf 2105473) (lf 2105473))) (node (node (lf 131403384938639) (lf 8855274917277769089064) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 1157536164304470028) (lf 1695823) (lf 1695823)) (node (lf 61579698176040) (lf 747682203089190920) (lf 61579698176040) (lf 61579698176040)) (node (lf 3391829) (lf 127557442535506) (lf 3391829) (lf 3391829)))) (node (node (node (lf 927828394321764490) (lf 7379409277394614468624) (lf 945866977925742642) (lf 927828394321764490)) (node (lf 4094124059) (lf 9372026949020989390894) (lf 4094124059) (lf 4094124059)) (node (lf 51132995510293) (lf 16778535034) (lf 51132995510293) (lf 51132995510293)) (node (lf 134706483601589) (lf 7305658327697637818380) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 120407194837147) (lf 9150296715071022415900) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 8855355999663247949896) (lf 466993) (lf 466993)) (node (lf 67626206978075) (lf 141303753916466) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140467) (lf 909805195020877838) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1368103) (lf 7822230222052832739358) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 9372081032898448162936) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967038159) (lf 1126035157578367094) (lf 14967038159) (lf 14967038159)) (node (lf 3375377) (lf 108861986488346) (lf 3375377) (lf 3375377))) (node (node (lf 11879702697) (lf 9150512894450206359592) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967695) (lf 1157516373229092878) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250187) (lf 111055640870920) (lf 16846250187) (lf 16846250187)) (node (lf 3375473) (lf 7305658335394219212826) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 22541666230281) (lf 3383707) (lf 8781541976481743814682) (lf 22541666230281)) (node (lf 11363716799950966136852) (lf 9297996777246626889772) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436448785) (lf 17248190484) (lf 5436448785) (lf 5436448785)) (node (lf 132507192090799) (lf 1071967769371164680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161240211) (lf 9297996761853464100880) (lf 9076707919149887209540) (lf 14161240211)) (node (lf 4094124085) (lf 9371846809433940754486) (lf 4094124085) (lf 4094124085)) (node (lf 9003002018649834406036) (lf 1071945232335880218) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69277286588470) (lf 9224263826554996965388) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 85837127663781805736280076) (lf 7600896313666168111132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 8855392030659290234956) (lf 1663171) (lf 1663171)) (node (lf 122610245066907) (lf 945864784204152902) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389566557) (lf 9002956941965119864846) (lf 8389566557) (lf 8389566557))) (node (node (lf 15637881001) (lf 7600959365160463040542) (lf 15637881001) (lf 15637881001)) (node (lf 129206375243915) (lf 107762944606216) (lf 129206375243915) (lf 129206375243915)) (node (lf 2105565) (lf 945833992576417800) (lf 2105565) (lf 2105565)) (node (lf 3522847) (lf 13556596786) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217805837) (lf 1135014319085289502) (lf 1044926379994791974) (lf 42334217805837)) (node (lf 11437512784544570728486) (lf 9371927868729675431980) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 49483795300435) (lf 17248239642) (lf 49483795300435) (lf 49483795300435)) (node (lf 7584210993) (lf 7305550241306580729868) (lf 7584210993) (lf 7584210993))) (node (node (lf 117108525703317) (lf 8043483061248158040088) (lf 8560235114981610897478) (lf 117108525703317)) (node (lf 16980091061) (lf 9298059835337991585850) (lf 16980091061) (lf 16980091061)) (node (lf 999917878962176198) (lf 891803994342080550) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2039929) (lf 8559955861018387841038) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 8855401011470265925660) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276964839618) (lf 9371927887421373104206) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8389369941) (lf 1157552661139882058) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 137448886583316) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3288719375) (lf 9150666011339979096094) (lf 3288719375) (lf 3288719375)) (node (lf 100344237589254090412032012) (lf 141304022384648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241477) (lf 10334978056) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 115462009143366) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171471) (lf 6862891436130552741904) (lf 945863679390810162) (lf 1171471)) (node (lf 12416639157) (lf 9371846805035894243374) (lf 12416639157) (lf 12416639157)) (node (lf 8929206032956583854226) (lf 14094180434) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 111060070252556) (lf 2007157) (lf 2007157))) (node (node (lf 972878685320454292) (lf 6346391615862070296604) (lf 8781695129655400267858) (lf 972878685320454292)) (node (lf 12819325087) (lf 9371909862027747311674) (lf 12819325087) (lf 12819325087)) (node (lf 16711885015) (lf 108856349179937) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 7305604285601620901902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319071) (lf 6641611579735509680158) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 9372026971011221946454) (lf 57729259986953) (lf 57729259986953)) (node (lf 6376087631) (lf 1157560359734657128) (lf 6376087631) (lf 6376087631)) (node (lf 1056881) (lf 9076680871163843870740) (lf 1056881) (lf 1056881))) (node (node (lf 1071961176731410574) (lf 7527172394363048755240) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61028197556295) (lf 1157552656979132428) (lf 61028197556295) (lf 61028197556295)) (node (lf 128108474212521) (lf 945840589646282760) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359067) (lf 137453047332946) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187857) (lf 8855148803294062952464) (lf 1126010965704917042) (lf 1187857)) (node (lf 4228341787) (lf 8043618184630142189620) (lf 4228341787) (lf 4228341787)) (node (lf 119311307530437) (lf 141297579343898) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641074869) (lf 891789696731332620) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073885339) (lf 8043537106642709839900) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564849) (lf 9150512912042392404040) (lf 1564849) (lf 1564849)) (node (lf 52232909840411) (lf 891820487016497220) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578857179) (lf 7305793436785970806798) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 100617059377319) (lf 9297969747952281223198) (lf 100617059377319) (lf 100617059377319)) (node (lf 972891882211819716) (lf 141300398063649) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 14966972575) (lf 9395339272) (lf 14966972575) (lf 14966972575)) (node (lf 3490065) (lf 130852219371546) (lf 3490065) (lf 3490065))) (node (node (lf 11879686289) (lf 8855419032465845207080) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491851) (lf 1157533965415399438) (lf 131406606491851) (lf 131406606491851)) (node (lf 7583932461) (lf 134148203626504) (lf 7583932461) (lf 7583932461)) (node (lf 3506545) (lf 9224119719063502241818) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 1597579) (lf 3449251) (lf 1098962979258777626) (lf 1597579)) (node (lf 32439284441139) (lf 9372026945722454507560) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 1044923633766301710) (lf 131405532684431) (lf 131405532684431)) (node (lf 8322121772) (lf 1071964470836232200) (lf 8322121772) (lf 8322121772))) (node (node (lf 82209907356971112272592904) (lf 6862963493724590800912) (lf 1071984262045827122) (lf 82209907356971112272592904)) (node (lf 67623924949019) (lf 9150503893848021368884) (lf 67623924949019) (lf 67623924949019)) (node (lf 134704470319301) (lf 891801247240732698) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513076) (lf 1107962482066341900) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8043618172539944263826) (lf 9371720694350722990108) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1548449) (lf 8855401035659521736776) (lf 1548449) (lf 1548449)) (node (lf 67626072629275) (lf 1157540566109143108) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034555501134042) (lf 9002893891570336563214) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1384489) (lf 9371765731446508404766) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 141304022384673) (lf 1663051) (lf 1663051)) (node (lf 761945) (lf 945832893064773640) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 107763280150566) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597722763) (lf 3539327) (lf 9224317877447106904090) (lf 9597722763)) (node (lf 16443154581) (lf 8043699245025388494892) (lf 16443154581) (lf 16443154581)) (node (lf 14027448521) (lf 1157533965818052628) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485231) (lf 1098993765584617480) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 8043708236831480463376) (lf 9076743947946906239044) (lf 46732801155093)) (node (lf 4094074909) (lf 8855401025763917086774) (lf 4094074909) (lf 4094074909)) (node (lf 65426781003847) (lf 1107974029354909722) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 9076743917160580661260) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 103914386186381) (lf 9150422815860589019164) (lf 103914386186381) (lf 103914386186381)) (node (lf 5100863557) (lf 9371927886321861476428) (lf 5100863557) (lf 5100863557)) (node (lf 138003407855771) (lf 1071965570347876385) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067049149) (lf 84672327663636) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 475180) (lf 9371864810638310735902) (lf 475180) (lf 475180)) (node (lf 8634004080183119200394) (lf 141300800765960) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105553) (lf 9932275720) (lf 2105553) (lf 2105553)) (node (lf 3359023) (lf 16509747250) (lf 3359023) (lf 3359023)))) (node (node (node (lf 95118293049483) (lf 1080973874818842696) (lf 8781532975879558823974) (lf 95118293049483)) (node (lf 135252682408119) (lf 9150404811357684154414) (lf 135252682408119) (lf 135252682408119)) (node (lf 118211795902611) (lf 409633) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507191877809) (lf 7305577262904345001996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087250813074) (lf 8855148807692109463576) (lf 9224416980828165046342) (lf 954862087250813074)) (node (lf 4228341807) (lf 9298077849736501100602) (lf 4228341807) (lf 4228341807)) (node (lf 5973401685) (lf 1157540564095877158) (lf 5973401685) (lf 5973401685)) (node (lf 66528440295481) (lf 107761669537806) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 105014032031887) (lf 9372026939125384740892) (lf 105014032031887) (lf 105014032031887)) (node (lf 5839118407) (lf 9372081009808703979598) (lf 5839118407) (lf 5839118407)) (node (lf 14832853197) (lf 1044950573076250706) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889919) (lf 882786895388885012) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7449600047) (lf 7379481348182792060968) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 17248124940) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 13556596744) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 137452242026566) (lf 3457353) (lf 3457353)))) (node (node (node (lf 5301985295) (lf 8043483056850111528976) (lf 909835981346619442) (lf 5301985295)) (node (lf 12416622745) (lf 9150512897748741242926) (lf 12416622745) (lf 12416622745)) (node (lf 51132995625029) (lf 17248878696) (lf 51132995625029) (lf 51132995625029)) (node (lf 68177774944340) (lf 135249326424076) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 50029859676187) (lf 7379409283991684235292) (lf 9224471030620763357266) (lf 50029859676187)) (node (lf 12819226783) (lf 9150666026733141884986) (lf 12819226783) (lf 12819226783)) (node (lf 16711885001) (lf 115457378631730) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 9224065669270903930894) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15369347241) (lf 8855220868584682405918) (lf 15369347241) (lf 15369347241)) (node (lf 57730333745161) (lf 9372026973210245202010) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523604047) (lf 1157559260625666158) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 9224263830953043476500) (lf 3416479) (lf 3416479))) (node (node (lf 3288703017) (lf 9298059825442386935848) (lf 3288703017) (lf 3288703017)) (node (lf 61028197523471) (lf 10805690382) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117024664621449416) (lf 1125984577425457160) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375457) (lf 134156391448686) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 319497) (lf 3375485) (lf 7748515301152875118618) (lf 319497)) (node (lf 3892756531) (lf 9297942734051098345516) (lf 3892756531) (lf 3892756531)) (node (lf 8781650092566125265038) (lf 1098966829294845966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 909835981346619400) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 97316511015053) (lf 9297933711458680799248) (lf 8560181070686570725444) (lf 97316511015053)) (node (lf 138001528610971) (lf 9298140896832749518900) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311307415701) (lf 945840589646340122) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040562678857908) (lf 9002893890470824935436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 9371927884122838220872) (lf 2105529) (lf 2105529)) (node (lf 121510733439179) (lf 1157555959272161348) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 8560181040999756775438) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 89464347826477860678582280) (lf 7822257243650597011486) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6040420427) (lf 141297176444936) (lf 6040420427) (lf 6040420427)) (node (lf 1827037) (lf 666610811518697480) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 127554489745446) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624270987) (lf 878304192388087836) (lf 9003083049351756234778) (lf 13624270987)) (node (lf 65424767508531) (lf 8855364991469339918380) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948557) (lf 1157552657516003348) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374702) (lf 1099009158747635720) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 86321931657363) (lf 8855419019271705673744) (lf 9003083072441500418116) (lf 86321931657363)) (node (lf 8389107741) (lf 9298276005921082507318) (lf 8389107741) (lf 8389107741)) (node (lf 135804250415315) (lf 91270270042150) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 9224470992137856385036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6936696433977169445004) (lf 8043699236229295472668) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907840344261) (lf 9298276018015710412876) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224371956933029675162) (lf 1157559257941311558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 108861583835156) (lf 2089087) (lf 2089087))) (node (node (lf 499757) (lf 9298086841542593069086) (lf 499757) (lf 499757)) (node (lf 5436448843) (lf 141302814277640) (lf 5436448843) (lf 5436448843)) (node (lf 1990885) (lf 891794094777597960) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 115461874925636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552868493) (lf 1144052856904466556) (lf 8560235097389424853030) (lf 112711552868493)) (node (lf 3825655833) (lf 8043618181331607306286) (lf 3825655833) (lf 3825655833)) (node (lf 133605361377491) (lf 13154656324) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011328954544) (lf 8781316788803793485836) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 48929945329673) (lf 9371765728147973521432) (lf 8560235117180634153034) (lf 48929945329673)) (node (lf 4228309023) (lf 9298086856935755857978) (lf 4228309023) (lf 4228309023)) (node (lf 8120901717) (lf 1098969576328445985) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 127552879132686) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8191210140627843104910) (lf 8043537107742221467678) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113263121064130) (lf 9298276022413756923988) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980353237) (lf 1071972168693039186) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 1071938082557018132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 131403519221927) (lf 9371765736944066543656) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 1157516373094875148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500509225) (lf 16375513096) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457359) (lf 134153975529546) (lf 3457359) (lf 3457359)))) (node (node (node (lf 113811198713999) (lf 6420178585559972954128) (lf 1098987168514752562) (lf 113811198713999)) (node (lf 16711622809) (lf 8855419035764380090414) (lf 16711622809) (lf 16711622809)) (node (lf 46734814781461) (lf 16375881844) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320629) (lf 8559982881516640485388) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 49481915793435) (lf 7895918118056491204636) (lf 49481915793435) (lf 49481915793435)) (node (lf 516153) (lf 9372062984415078187066) (lf 516153) (lf 516153)) (node (lf 51133398278219) (lf 130849266090017) (lf 51133398278219) (lf 51133398278219)) (node (lf 69277555056698) (lf 9002758783581515202574) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 15302230184) (lf 6862999530218191224862) (lf 15302230184) (lf 15302230184)) (node (lf 119310502125765) (lf 9298276037806919712880) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967070927) (lf 1157560360539963508) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 91269800181786) (lf 3547567) (lf 3547567))) (node (node (lf 7583703081) (lf 9298077839840896450600) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 693632416597884942) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117024664621220008) (lf 1098969576328445960) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3490145) (lf 137455329034356) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 581671) (lf 3506557) (lf 9224254827052323602458) (lf 581671)) (node (lf 64325524299827) (lf 7527109346167288709164) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436465169) (lf 1125988427059118094) (lf 5436465169) (lf 5436465169)) (node (lf 61580100878382) (lf 1126008766681628680) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 936845490254913676) (lf 7527109330774125920272) (lf 9224263857341322543172) (lf 936845490254913676)) (node (lf 1126004373065261210) (lf 8043618185729653817398) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 134704470204565) (lf 1044923634571608090) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440148023) (lf 8781541968785162420236) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 33537051025421) (lf 9371765730346996776988) (lf 33537051025421) (lf 33537051025421)) (node (lf 9445588753034933305504) (lf 9372062992111659581512) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003542139035) (lf 1157562556342026308) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084797) (lf 9002920913168100835342) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15637749927) (lf 9150422816960100646942) (lf 15637749927) (lf 15637749927)) (node (lf 113813212455051) (lf 10804936712) (lf 113813212455051) (lf 113813212455051)) (node (lf 1826977) (lf 882783596853706760) (lf 1826977) (lf 1826977)) (node (lf 3522845) (lf 137450094542886) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24740957921293) (lf 927848736225869854) (lf 882796790993535014) (lf 24740957921293)) (node (lf 65424633258023) (lf 9371909854331165917228) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948497) (lf 1157560354097512468) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 6124958620587021942796) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 9372080975723843518480) (lf 7748542346939895201862) (lf 117108525670547)) (node (lf 16980091067) (lf 7600959380553625829434) (lf 16980091067) (lf 16980091067)) (node (lf 135804116164807) (lf 1157532867514368038) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516011702) (lf 7231790287708884205582) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8117414157133615890572) (lf 8043708243428550230044) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 954875284611965122) (lf 9150548944137946316878) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8389369947) (lf 945866983227408458) (lf 8389369947) (lf 8389369947)) (node (lf 69827243663423) (lf 130851816718356) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 103365905588364) (lf 9150566932148176764958) (lf 103365905588364) (lf 103365905588364)) (node (lf 5167996941) (lf 141303619682312) (lf 5167996941) (lf 5167996941)) (node (lf 1990851) (lf 1071938082556772360) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 135253084520516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918828891648401546) (lf 5829873768000938803216) (lf 9003056034351061729318) (lf 918828891648401546)) (node (lf 3825541145) (lf 7600959373956556062766) (lf 3825541145) (lf 3825541145)) (node (lf 8929206034056162730178) (lf 13557309514) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846348531) (lf 9395650572) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252200188107194376) (lf 9372026936926361485336) (lf 9076843030437243453514) (lf 84628054252200188107194376)) (node (lf 8523341855) (lf 8043744288718243676218) (lf 8523341855) (lf 8523341855)) (node (lf 8120901657) (lf 1157562554328760358) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456473) (lf 137448483930126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270365) (lf 8855211861385427648542) (lf 270365) (lf 270365)) (node (lf 57729259987013) (lf 9371927891819419615318) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980353181) (lf 1157562557281550418) (lf 16980353181) (lf 16980353181)) (node (lf 1056895) (lf 7748515297854340235284) (lf 1056895) (lf 1056895))) (node (node (lf 131404458745999) (lf 9150422822457658785832) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523139655) (lf 945844441829752844) (lf 44535523139655) (lf 44535523139655)) (node (lf 65977744687144) (lf 84665750994952) (lf 65977744687144) (lf 65977744687144)) (node (lf 3359063) (lf 130855977467986) (lf 3359063) (lf 3359063)))) (node (node (node (lf 927837190414786698) (lf 7526983229984559317008) (lf 1044946171204288562) (lf 927837190414786698)) (node (lf 67624059232283) (lf 9372062977818008420398) (lf 67624059232283) (lf 67624059232283)) (node (lf 64327135043605) (lf 17249026170) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 7748380185467472363532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 102814874558611) (lf 9297870667660967264284) (lf 102814874558611) (lf 102814874558611)) (node (lf 96718788214909369626001440) (lf 9150503904843137646664) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 52232909905995) (lf 141304022384690) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204713140459) (lf 945833992576712718) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 30239724216359) (lf 8043591150937750011934) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 88520216551438) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114587351) (lf 1157562559697469558) (lf 17114587351) (lf 17114587351)) (node (lf 3408145) (lf 111061009776666) (lf 3408145) (lf 3408145))) (node (node (lf 11879702673) (lf 9298113868637915480104) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 141296774037518) (lf 122609439695047) (lf 122609439695047)) (node (lf 137454927306954) (lf 115454224252936) (lf 137454927306954) (lf 137454927306954)) (node (lf 3441009) (lf 8560036932408750424090) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 40133852274697) (lf 3408255) (lf 9002902905366661087258) (lf 40133852274697)) (node (lf 12416622741) (lf 9371783753541599313964) (lf 12416622741) (lf 12416622741)) (node (lf 7583965257) (lf 725164212334313492) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 1098989367538040840) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 115459056894099) (lf 9371783738148436525072) (lf 9224281871739832057924) (lf 115459056894099)) (node (lf 4094124077) (lf 9371864823832450269238) (lf 4094124077) (lf 4094124077)) (node (lf 9003002018649834291348) (lf 1157555956453589018) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 567519531733008438) (lf 7748542315054057996300) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 85837127663781805736230924) (lf 7822257242551085383708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 9150539935839179931724) (lf 1728707) (lf 1728707)) (node (lf 138003676356811) (lf 945864782056669254) (lf 138003676356811) (lf 138003676356811)) (node (lf 8389566525) (lf 9224317870850037137422) (lf 8389566525) (lf 8389566525))) (node (node (lf 1044936280432255142) (lf 8043681222930297585694) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 129207314800843) (lf 141300398063624) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810593) (lf 1044913185854963720) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 14093533234) (lf 3424553) (lf 3424553)))) (node (node (node (lf 41784394776589) (lf 900827139535339566) (lf 1098969576328544294) (lf 41784394776589)) (node (lf 135802102669479) (lf 9372026947921477763116) (lf 135802102669479) (lf 135802102669479)) (node (lf 5772050515) (lf 11140382753) (lf 5772050515) (lf 5772050515)) (node (lf 7584161873) (lf 7748272099076415275020) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136316053) (lf 6420178589958019465240) (lf 8781596043866528170054) (lf 117110136316053)) (node (lf 12684992669) (lf 9371846811632964010042) (lf 12684992669) (lf 12684992669)) (node (lf 1108007568621101266) (lf 1157533967026012198) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528440393833) (lf 9002677718788222386190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52231030431771) (lf 8855419025868775440412) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630279) (lf 9150666037728258162766) (lf 1630279) (lf 1630279)) (node (lf 6241820701) (lf 1157555959674814538) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 7305604288900155785236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7449485359) (lf 9298239963929923944478) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 639588115115261964) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908965) (lf 11140382728) (lf 1908965) (lf 1908965)) (node (lf 3506497) (lf 127556637229126) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2080514063) (lf 7526974222785304559632) (lf 1044942872669356082) (lf 2080514063)) (node (lf 12416639145) (lf 7600977388355065577518) (lf 12416639145) (lf 12416639145)) (node (lf 8929206034056095482002) (lf 17248698450) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 115458116829196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 118759605141657) (lf 6420178592157042720796) (lf 9003056058540317540434) (lf 118759605141657)) (node (lf 17114325179) (lf 8855419042361449857082) (lf 17114325179) (lf 17114325179)) (node (lf 14564384921) (lf 141300532297778) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 7748326143371455447054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319069) (lf 6862972508620426952734) (lf 1319069) (lf 1319069)) (node (lf 44535120437257) (lf 9298276023513268551766) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523604059) (lf 1126027460996972648) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 7453376399873705295892) (lf 2105599) (lf 2105599))) (node (node (lf 8781505959783715618958) (lf 7600959370658021179432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 1157555955514064908) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803273) (lf 1044919782924828680) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391835) (lf 130857453863016) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9346855575561) (lf 9150296708473952649232) (lf 1044950569250865202) (lf 9346855575561)) (node (lf 8254906427) (lf 8855274923874838855732) (lf 8254906427) (lf 8254906427)) (node (lf 134704738771155) (lf 882790193923629082) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 945832893065084940) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 102815008776339) (lf 6862963500321660567580) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564833) (lf 9371873840927309676616) (lf 1564833) (lf 1564833)) (node (lf 67626341195803) (lf 1157533969039278148) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578857147) (lf 7453367389375915655182) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 100067236446375) (lf 6863008537417445982238) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044949476249747652) (lf 141300800765985) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 17114587295) (lf 693631310173929480) (lf 17114587295) (lf 17114587295)) (node (lf 3522833) (lf 134150754304026) (lf 3522833) (lf 3522833))) (node (node (lf 16174686381) (lf 9150566937645734903848) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 909815644944941070) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389238829) (lf 137447141163016) (lf 8389238829) (lf 8389238829)) (node (lf 3539313) (lf 882790193923768346) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 1597587) (lf 3473785) (lf 1125984577425653786) (lf 1597587)) (node (lf 31889461510195) (lf 9372062974519473537064) (lf 31889461510195) (lf 31889461510195)) (node (lf 8781650092566125297862) (lf 1157552657113350158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 1098986069003108360) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 7527046280379342618640) (lf 1108016358136594482) (lf 82209907429036952849072140)) (node (lf 8254873627) (lf 9371864822732938641460) (lf 8254873627) (lf 8254873627)) (node (lf 117112149942421) (lf 1157533966220705818) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618382004) (lf 7305793435686459179020) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8043618172539944263818) (lf 6715398554930970476572) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105533) (lf 9150548940839411433544) (lf 2105533) (lf 2105533)) (node (lf 104576584825608357357961290) (lf 1044942876494856260) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372081034555501134010) (lf 9224254820455253835790) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 57727112241161) (lf 7379535385880762466334) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 137449759055994) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056857) (lf 1044912086343319560) (lf 1056857) (lf 1056857)) (node (lf 3490073) (lf 108862791794726) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10403029131) (lf 878288798419763216) (lf 8781695098869074690074) (lf 10403029131)) (node (lf 1098981675520925844) (lf 9150503889449974857772) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16174948559) (lf 909815645347594260) (lf 16174948559) (lf 16174948559)) (node (lf 131407411798191) (lf 1108000964973576200) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46732801187861) (lf 8855364976076177129488) (lf 9224317900536851087428) (lf 46732801187861)) (node (lf 8389107765) (lf 8855419040162426601526) (lf 8389107765) (lf 8389107765)) (node (lf 12618104422856315822162) (lf 1157560354500165658) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204444672183) (lf 8781695091172493295628) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121506572230797) (lf 9297996768450533867548) (lf 121506572230797) (lf 121506572230797)) (node (lf 5637734469) (lf 9150666036628746534988) (lf 5637734469) (lf 5637734469)) (node (lf 138003407790235) (lf 1071965573770756166) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975708) (lf 91269397528596) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 475182) (lf 8043708244528061857822) (lf 475182) (lf 475182)) (node (lf 8634058123378647646346) (lf 115459526115336) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1712289) (lf 693635708220506120) (lf 1712289) (lf 1712289)) (node (lf 3440943) (lf 16778215474) (lf 3440943) (lf 3440943)))) (node (node (node (lf 112710479093899) (lf 1144026468625399884) (lf 7748524314949199642662) (lf 112710479093899)) (node (lf 135252279746726) (lf 9297978763947629002798) (lf 135252279746726) (lf 135252279746726)) (node (lf 133605361361107) (lf 1318962) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731804336) (lf 7453151215494289850380) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 954862087519248530) (lf 9150296712871999160344) (lf 9003083073541012045894) (lf 954862087519248530)) (node (lf 4228341791) (lf 9371864826031473524794) (lf 4228341791) (lf 4228341791)) (node (lf 5973401673) (lf 1157552658723962918) (lf 5973401673) (lf 5973401673)) (node (lf 66528306077785) (lf 108861181181966) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 122606218076303) (lf 9372062967922403770396) (lf 122606218076303) (lf 122606218076303)) (node (lf 47284235075655) (lf 9150666041026793046100) (lf 47284235075655) (lf 47284235075655)) (node (lf 16980353243) (lf 1157552661676752978) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824415) (lf 891794094777843732) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7449468943) (lf 8855220874082240544808) (lf 7449468943) (lf 7449468943)) (node (lf 114912724033677) (lf 693631310643806220) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 14093533192) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539273) (lf 115462277578826) (lf 3539273) (lf 3539273)))) (node (node (node (lf 43433863667727) (lf 8855139796094808195088) (lf 945864778902454322) (lf 43433863667727)) (node (lf 16711622837) (lf 9298086850338686091310) (lf 16711622837) (lf 16711622837)) (node (lf 64327672045651) (lf 15972810785) (lf 64327672045651) (lf 64327672045651)) (node (lf 68177774944308) (lf 137448349712396) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 50031738724379) (lf 7526983236581629083676) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 9298239979323086733370) (lf 17114325167) (lf 17114325167)) (node (lf 14564270233) (lf 141301337702450) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 7231871352502177021966) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15369412777) (lf 9150368773764572102686) (lf 15369412777) (lf 15369412777)) (node (lf 99135164195684672269221896) (lf 9298276025712291807322) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6375989279) (lf 1157560360137310318) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 8560199058696801173524) (lf 3449251) (lf 3449251))) (node (node (lf 3288702993) (lf 9371846801737359360040) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465358) (lf 17248141326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621449384) (lf 882796790993436680) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408225) (lf 135255903092846) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 581641) (lf 3391869) (lf 8560172040397571784730) (lf 581641)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 1157559254183215118) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 945864778902454280) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114908697059469) (lf 9371720687753653223440) (lf 8781541999571487998020) (lf 114908697059469)) (node (lf 104466222637210) (lf 9298239976024551850036) (lf 104466222637210) (lf 104466222637210)) (node (lf 134705007206597) (lf 945844442769276954) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 7453376395475658784780) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 8043591149838238384156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 9298239987019668127816) (lf 1450145) (lf 1450145)) (node (lf 138003542139091) (lf 1098986069003108385) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372076526007534436538) (lf 8781541969884674048014) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10920940896786848227336) (lf 7896044219945569435678) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 6040436811) (lf 1318920) (lf 6040436811) (lf 6040436811)) (node (lf 1827033) (lf 9529573384) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 130853024677926) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624369291) (lf 981891931620196380) (lf 9076870025646728658970) (lf 13624369291)) (node (lf 65424767508519) (lf 9371873825534146887724) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 1071938082556878868) (lf 14027432081) (lf 14027432081)) (node (lf 1080995317913600174) (lf 1108016358136594440) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 99516071190675) (lf 9371927853336512643088) (lf 9224444001326417690692) (lf 99516071190675)) (node (lf 12685107381) (lf 9372062982216054931510) (lf 12685107381) (lf 12685107381)) (node (lf 135804250415303) (lf 141298384650278) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 81373390077966) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117288054694580748428) (lf 8855355975473992138780) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125908377215173) (lf 9372062994310682837068) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224371956933029609626) (lf 1157560357452955718) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243729007) (lf 111060607123476) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 368653) (lf 8043735266125826129950) (lf 368653) (lf 368653)) (node (lf 5167996997) (lf 130849265950728) (lf 5167996997) (lf 5167996997)) (node (lf 1876163) (lf 909808493555515400) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 127556503011396) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112711552966797) (lf 5756068777307456864272) (lf 8781596026274342125606) (lf 112711552966797)) (node (lf 8120639543) (lf 8855274920576303972398) (lf 8120639543) (lf 8120639543)) (node (lf 120410953375891) (lf 17248583748) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 9002677717688710758412) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846101) (lf 8043618169236979400728) (lf 9002956974950468698186) (lf 48932092846101)) (node (lf 8523341879) (lf 9371873833230728282170) (lf 8523341879) (lf 8523341879)) (node (lf 5973385241) (lf 1157559255793827878) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 130851414065166) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 999903581619609742) (lf 6862963501421172195358) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 117661167575234) (lf 9372081013107238862932) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832803997) (lf 1157555960211685458) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099197104318) (lf 1098959680723894292) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105015105872015) (lf 7379535391378320605224) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769868) (lf 882794047046451212) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 65978214719560) (lf 16509747208) (lf 65978214719560) (lf 65978214719560)) (node (lf 3490127) (lf 135253487173706) (lf 3490127) (lf 3490127)))) (node (node (node (lf 113811198697611) (lf 6641539514444890226704) (lf 1107994367903711282) (lf 113811198697611)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 64327135158293) (lf 17248977012) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 9002704739286475030540) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421711769747) (lf 8043492070646436053020) (lf 87421711769747) (lf 87421711769747)) (node (lf 516145) (lf 9372080998813587701818) (lf 516145) (lf 516145)) (node (lf 51133398278171) (lf 141303216980018) (lf 51133398278171) (lf 51133398278171)) (node (lf 68177976049722) (lf 882783596854001678) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 15302295720) (lf 7527082316872943042590) (lf 15302295720) (lf 15302295720)) (node (lf 128106595147973) (lf 9372063014101892137072) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587355) (lf 1126034058066739316) (lf 17114587355) (lf 17114587355)) (node (lf 3358983) (lf 10335174682) (lf 3358983) (lf 3358983))) (node (node (lf 7583703057) (lf 9371864816135868874792) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967751) (lf 1157509776159227918) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 107756703334408) (lf 16846282987) (lf 16846282987)) (node (lf 3514795) (lf 137455463252086) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1179981587828293640) (lf 3539325) (lf 7748524308352129875994) (lf 1179981587828293640)) (node (lf 64324987412501) (lf 8043618180232095678508) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 1157562552718147598) (lf 5436448841) (lf 5436448841)) (node (lf 69276682272814) (lf 945866977925742600) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 10403094675) (lf 7600896307069098344464) (lf 7748542345840383574084) (lf 10403094675)) (node (lf 137451571470490) (lf 9297996782744185028662) (lf 137451571470490) (lf 137451571470490)) (node (lf 9003002018649834406084) (lf 1044919784603189274) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 9002902897670079692812) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85835946946058649289785356) (lf 7379535384781250838556) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 9372081006510169096264) (lf 1614019) (lf 1614019)) (node (lf 122610245066955) (lf 1157536168196784198) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389615709) (lf 8560235084195285319694) (lf 8389615709) (lf 8389615709))) (node (node (lf 128105521160359) (lf 9297996769550045495326) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314784459) (lf 17247387656) (lf 129207314784459) (lf 129207314784459)) (node (lf 1810649) (lf 891790796242665480) (lf 1810649) (lf 1810649)) (node (lf 3359007) (lf 13153894450) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 981891931754414110) (lf 891803990382493734) (lf 42333143965709)) (node (lf 65425170161703) (lf 8855419034664868462636) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 1157562553120800788) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 639588116256112652) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283283) (lf 5829873772398985314328) (lf 9002920943954426413126) (lf 117110136283283)) (node (lf 12685058221) (lf 8043681238323460374586) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068487) (lf 891803990382395425) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371592886) (lf 7305577264003856629774) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1302559) (lf 8043735265026314502172) (lf 1302559) (lf 1302559)) (node (lf 1026932878649893058) (lf 9371909873022863589454) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6241869853) (lf 1157540566511796298) (lf 6241869853) (lf 6241869853)) (node (lf 69826975227999) (lf 134150351650836) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1433647) (lf 9298140884738121613342) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 141303753916424) (lf 5436448837) (lf 5436448837)) (node (lf 133056612303042) (lf 1107966880112607240) (lf 133056612303042) (lf 133056612303042)) (node (lf 3408193) (lf 137452107808836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 918828892453707914) (lf 6346382602065745772560) (lf 891820483057057842) (lf 918828892453707914)) (node (lf 8120639529) (lf 8855337970971087274030) (lf 8120639529) (lf 8120639529)) (node (lf 8043744303020015894674) (lf 17248632906) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 107761535320076) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165808427156) (lf 9372080980121890029592) (lf 9224416983027188301898) (lf 101165808427156)) (node (lf 12819325111) (lf 8855401027962940342330) (lf 12819325111) (lf 12819325111)) (node (lf 14564384981) (lf 107756703334433) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456441) (lf 693632411296284686) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270361) (lf 9297933719155262193694) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 9150666042126304673878) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826911) (lf 1157555961688080488) (lf 1826911) (lf 1826911)) (node (lf 1056893) (lf 8560172037099036901396) (lf 1056893) (lf 1056893))) (node (node (lf 855780697969049742) (lf 9297996775047603634216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028331806795) (lf 1157540562351046668) (lf 61028331806795) (lf 61028331806795)) (node (lf 136904835899593) (lf 882790193923571720) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424599) (lf 134154512400466) (lf 3424599) (lf 3424599)))) (node (node (node (lf 927837191354318991) (lf 7600770206279531741200) (lf 1071967769371164722) (lf 927837191354318991)) (node (lf 4228341811) (lf 9372080992216517935150) (lf 4228341811) (lf 4228341811)) (node (lf 102762974726248130400632852) (lf 747686059164614682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028053) (lf 8560036924712169029644) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407060603027) (lf 9371657643955939688476) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564861) (lf 9298077857433082495048) (lf 1564861) (lf 1564861)) (node (lf 67626341195859) (lf 891820483057057825) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067163867) (lf 1044913185855258638) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 3691372583) (lf 8855247890182446678046) (lf 3691372583) (lf 3691372583)) (node (lf 128107668906181) (lf 88520619204628) (lf 128107668906181) (lf 128107668906181)) (node (lf 14967038111) (lf 639588113840177160) (lf 14967038111) (lf 14967038111)) (node (lf 3440913) (lf 115459056353306) (lf 3440913) (lf 3440913))) (node (node (lf 16174686383) (lf 8855401018067335692328) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717255) (lf 882794047180668942) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389533773) (lf 127550328553480) (lf 8389533773) (lf 8389533773)) (node (lf 3457393) (lf 8781397861293667696666) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 40134926016521) (lf 3441023) (lf 9076689881661633511450) (lf 40134926016521)) (node (lf 16443187381) (lf 7527172396562072010796) (lf 16443187381) (lf 16443187381)) (node (lf 5436416017) (lf 1157516373631746068) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735727) (lf 1126010965704917000) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 7600959357463881646096) (lf 8560235113882099269700) (lf 1220629)) (node (lf 4094124061) (lf 7896134305132256542774) (lf 4094124061) (lf 4094124061)) (node (lf 1761367) (lf 1098962979258638362) (lf 1761367) (lf 1761367)) (node (lf 65978684325942) (lf 8560235083095773691916) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 86322065875085) (lf 7896044218846057807900) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 9371900864724097204300) (lf 1613893) (lf 1613893)) (node (lf 138003676356763) (lf 1157540566243360838) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658288700) (lf 8781695092272004923406) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959808045) (lf 8043699237328807100446) (lf 3959808045) (lf 3959808045)) (node (lf 120410416439435) (lf 108862456250376) (lf 120410416439435) (lf 120410416439435)) (node (lf 1777873) (lf 1071934784021839880) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 15570108466) (lf 3457321) (lf 3457321)))) (node (node (node (lf 41784394874893) (lf 1144021519950659638) (lf 7305793449980110340134) (lf 41784394874893)) (node (lf 135802505322663) (lf 9372062976718496792620) (lf 135802505322663) (lf 135802505322663)) (node (lf 6040485971) (lf 11141390374) (lf 6040485971) (lf 6040485971)) (node (lf 7584161841) (lf 8559928838321111941132) (lf 7584161841) (lf 7584161841))) (node (node (lf 117110136348821) (lf 6862900447727854010392) (lf 9002956972751445442630) (lf 117110136348821)) (node (lf 16980091053) (lf 8043699252721969889338) (lf 16980091053) (lf 16980091053)) (node (lf 1108004270019068102) (lf 909818394999078950) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528440393817) (lf 84671925010446) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10551960982613844549658) (lf 9150566931048665137180) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 47834058006599) (lf 9298239990318203011150) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369933) (lf 1157559258209747018) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 8559982885914686996500) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 4228243495) (lf 9372026940224896368670) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 1157503178955145228) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547845) (lf 409608) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 130855172161606) (lf 3522881) (lf 3522881)))) (node (node (node (lf 25840603766799) (lf 7600761199080276983824) (lf 1071964470836232242) (lf 25840603766799)) (node (lf 12416639129) (lf 9298077843139431333934) (lf 12416639129) (lf 12416639129)) (node (lf 1744981) (lf 15570108449) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 127552744914956) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 972878685320454292) (lf 6641539521041959993372) (lf 9224416987425234813010) (lf 972878685320454292)) (node (lf 12819292335) (lf 9150566947541339553850) (lf 12819292335) (lf 12819292335)) (node (lf 14564368585) (lf 141300800766002) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 8559982882616152113166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319065) (lf 7379481342685233922078) (lf 1319065) (lf 1319065)) (node (lf 57730333745221) (lf 9372081014206750490710) (lf 57730333745221) (lf 57730333745221)) (node (lf 6376087583) (lf 1157562558757945448) (lf 6376087583) (lf 6376087583)) (node (lf 2105597) (lf 8560181044298291658772) (lf 2105597) (lf 2105597))) (node (node (lf 3288719405) (lf 7822320299542938452008) (lf 3288719405) (lf 3288719405)) (node (lf 61029271330891) (lf 1157559254048997388) (lf 61029271330891) (lf 61029271330891)) (node (lf 136905372803241) (lf 1071941381091704840) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473755) (lf 134155988795496) (lf 3473755) (lf 3473755)))) (node (node (node (lf 26939175854093) (lf 9297870661063897497616) (lf 1071972167417741362) (lf 26939175854093)) (node (lf 67624193450011) (lf 9297996781644673400884) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510330785989) (lf 882794047985975322) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461493) (lf 1044912086343630860) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 120407194820755) (lf 7527046286976412385308) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105535) (lf 8855392028460266979400) (lf 2105535) (lf 2105535)) (node (lf 67626072694859) (lf 1157536168062566468) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578791643) (lf 7748515294555805351950) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 11678318759) (lf 8043600158137004769310) (lf 11678318759) (lf 11678318759)) (node (lf 1044953874296258756) (lf 141302814277665) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 778329) (lf 76969169485832) (lf 778329) (lf 778329)) (node (lf 3375385) (lf 135250265948186) (lf 3375385) (lf 3375385))) (node (node (lf 11879653521) (lf 9298140890235679752232) (lf 11879653521) (lf 11879653521)) (node (lf 131405532717199) (lf 1157536164438687758) (lf 131405532717199) (lf 131405532717199)) (node (lf 8322416716) (lf 891820483057057800) (lf 8322416716) (lf 8322416716)) (node (lf 3375481) (lf 891797393312727066) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 13020315786) (lf 3506553) (lf 7305793443383040573466) (lf 13020315786)) (node (lf 3624304691) (lf 9372080988917983051816) (lf 3624304691) (lf 3624304691)) (node (lf 8191291231262545068174) (lf 1071945231530573838) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 1107993268392067080) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072136) (lf 7822194185559232315408) (lf 7453376426261984362564) (lf 82209907429036952849072136)) (node (lf 94905178124558541550665754) (lf 8855364995867386429492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470319253) (lf 909815645750247450) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150688575524852891828) (lf 8560172032700990390284) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8043618171440365453450) (lf 6862972507520915324956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515697) (lf 8855419050058031251528) (lf 1515697) (lf 1515697)) (node (lf 104576584825608357357961242) (lf 1157552660737228868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034555501002938) (lf 7453376396575170412558) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 57727649128457) (lf 7527109338470707314718) (lf 57727649128457) (lf 57727649128457)) (node (lf 49483258363979) (lf 141296639508488) (lf 49483258363979) (lf 49483258363979)) (node (lf 729121) (lf 1098955282677071880) (lf 729121) (lf 729121)) (node (lf 3522841) (lf 111061815083046) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624254603) (lf 981891930814890000) (lf 9003056027753991962650) (lf 13624254603)) (node (lf 1499191) (lf 9298077842039919706156) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 1157536164841340948) (lf 14027448465) (lf 14027448465)) (node (lf 140203773255855) (lf 1126015363751493640) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46182978224149) (lf 9298086833846011674640) (lf 8781695121958818873412) (lf 46182978224149)) (node (lf 4094009373) (lf 9150666024534118629430) (lf 4094009373) (lf 4094009373)) (node (lf 12618104422856315822150) (lf 1125988427864424474) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775308983) (lf 9003056020057410568204) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121508719730843) (lf 9371783744745506291740) (lf 121508719730843) (lf 121508719730843)) (node (lf 5637767237) (lf 9298239989218691383372) (lf 5637767237) (lf 5637767237)) (node (lf 9224371956933029675210) (lf 1157555959406379078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 9932521492) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1417261) (lf 8855364983772758523934) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 141301337702408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9445732885817342951584) (lf 81367216062472) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391797) (lf 108864805060676) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112711552835723) (lf 1135039060579942512) (lf 8560181054193896308774) (lf 112711552835723)) (node (lf 1107989974287311014) (lf 9371765740242601426990) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410819158163) (lf 1056818) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731607728) (lf 7748299120674179547148) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 954862087519273109) (lf 9297870665461944008728) (lf 9076870049835984470086) (lf 954862087519273109)) (node (lf 8523341883) (lf 8043708259921224646714) (lf 8523341883) (lf 8523341883)) (node (lf 5973401625) (lf 1071947978161569825) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950812216) (lf 111060204470286) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999887088878043278) (lf 9372080982320913285148) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 118211393167559) (lf 9298239993616737894484) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853149) (lf 1071972167417741345) (lf 14832853149) (lf 14832853149)) (node (lf 140204578824383) (lf 945837291111596052) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 91277957943850287122137102) (lf 9150368779262130241576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 725164211797442572) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642281) (lf 15570108424) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391821) (lf 127556905664586) (lf 3391821) (lf 3391821)))) (node (node (node (lf 96217938927759) (lf 9297861653864642740240) (lf 1044943972181000242) (lf 96217938927759)) (node (lf 12416524441) (lf 9150548926545760272430) (lf 12416524441) (lf 12416524441)) (node (lf 51132995624981) (lf 15973228654) (lf 51132995624981) (lf 51132995624981)) (node (lf 65978550091828) (lf 7305604284502109274124) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 50031738740763) (lf 7600770212876601507868) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 9372026955618059157562) (lf 17114325151) (lf 17114325151)) (node (lf 16711884953) (lf 127550328553505) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 7305658328797149446158) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15369412781) (lf 9297942726354516951070) (lf 15369412781) (lf 15369412781)) (node (lf 99135754527527676485861384) (lf 9372063002007264231514) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523603999) (lf 1126030759531855982) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 9076743921558627172372) (lf 3482023) (lf 3482023))) (node (node (lf 7583703085) (lf 8855355982071061905448) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929432590) (lf 693632410155433998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080992018976014504) (lf 891803990382395400) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3440993) (lf 137454926381166) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 319503) (lf 3416479) (lf 8781532969282489057306) (lf 319503)) (node (lf 31339638579221) (lf 9150404810258172526636) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465225) (lf 1107974028549603342) (lf 5436465225) (lf 5436465225)) (node (lf 69276749652046) (lf 1071965570347876360) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 7674638256168252850316) (lf 7379481334988652527632) (lf 9002902928456405270596) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 9372026952319524274228) (lf 137451705696443) (lf 137451705696443)) (node (lf 121510330671253) (lf 1157540563290570778) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511255) (lf 7748524300655548481548) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537051025429) (lf 6863008536317934354460) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105521) (lf 9372026963314640552008) (lf 2105521) (lf 2105521)) (node (lf 121510733439131) (lf 1157559257807093828) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 9224263827654508593166) (lf 2072701) (lf 2072701))) (node (node (lf 11879653543) (lf 8043618172535514284062) (lf 11879653543) (lf 11879653543)) (node (lf 120410416455883) (lf 2105352) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827025) (lf 693632409685573640) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 134151559610406) (lf 3473693) (lf 3473693)))) (node (node (node (lf 909811796654784651) (lf 878297595452440606) (lf 9224443978236673507354) (lf 909811796654784651)) (node (lf 34638307680295) (lf 8855401020266358947884) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948553) (lf 1071945231933227028) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788145326) (lf 1126034055449444360) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117108257235091) (lf 9298239956233342550032) (lf 9076897070334237114436) (lf 117108257235091)) (node (lf 12685107373) (lf 9372080996614564446262) (lf 12685107373) (lf 12685107373)) (node (lf 122609976631495) (lf 882796790993436705) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822294) (lf 5682263785514463297550) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 8117414157133615939732) (lf 9298077833243826683932) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377247941) (lf 9372081008709192351820) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869909) (lf 1126008769299300422) (lf 6241869909) (lf 6241869909)) (node (lf 69827243728991) (lf 115458653700116) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 11879686285) (lf 8043744273325080887326) (lf 11879686285) (lf 11879686285)) (node (lf 42336231399437) (lf 130852689133576) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990891) (lf 945837291111350280) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 130855037943876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 774704907479523466) (lf 5829855753602429288464) (lf 9002956955159259398182) (lf 774704907479523466)) (node (lf 3825639449) (lf 9297996778346138517550) (lf 3825639449) (lf 3825639449)) (node (lf 133605092909203) (lf 13288874054) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 84671790792716) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028833030774804) (lf 9371864807339775852568) (lf 9076743951245441122378) (lf 10330573028833030774804)) (node (lf 4228243487) (lf 8043735281518988918842) (lf 4228243487) (lf 4228243487)) (node (lf 8120901705) (lf 1157560355305472038) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 134149948997646) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1318945) (lf 7527046288075924013086) (lf 1318945) (lf 1318945)) (node (lf 117661570228418) (lf 8855419057754612645974) (lf 117661570228418) (lf 117661570228418)) (node (lf 16980353229) (lf 1157559258746617938) (lf 16980353229) (lf 16980353229)) (node (lf 9445881518900173848766) (lf 7305793440084505690132) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 131404458746023) (lf 8043618178033072422952) (lf 131404458746023) (lf 131404458746023)) (node (lf 990906280989720716) (lf 1157532865769537548) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 65978214719528) (lf 16778215432) (lf 65978214719528) (lf 65978214719528)) (node (lf 3539279) (lf 137452510462026) (lf 3539279) (lf 3539279)))) (node (node (node (lf 783713206245908618) (lf 6862900443329807499280) (lf 1126008766681628722) (lf 783713206245908618)) (node (lf 4094124083) (lf 9298239972726016966702) (lf 4094124083) (lf 4094124083)) (node (lf 48933972254741) (lf 17248993398) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 7231871351402665394188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102815008792731) (lf 8855148809891132719132) (lf 102815008792731) (lf 102815008792731)) (node (lf 1056831) (lf 7896125307828606435400) (lf 1056831) (lf 1056831)) (node (lf 51133398212635) (lf 141303619682354) (lf 51133398212635) (lf 51133398212635)) (node (lf 69277487677498) (lf 891790796242960398) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 15302295724) (lf 7600869293167915466782) (lf 15302295724) (lf 15302295724)) (node (lf 128107132035271) (lf 9372081028500401651824) (lf 128107132035271) (lf 128107132035271)) (node (lf 14967070879) (lf 1157562559563251828) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 107762474844186) (lf 3383707) (lf 3383707))) (node (node (lf 11879702701) (lf 8855364989270316662824) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 747686058359308302) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 108856349179912) (lf 16040943819) (lf 16040943819)) (node (lf 3539297) (lf 7231871359099246788634) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1677860873) (lf 3359103) (lf 8560181047596826542106) (lf 1677860873)) (node (lf 11363716799950966136882) (lf 8855274919476792344620) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965261) (lf 10805739540) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735787) (lf 1044946171204288520) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161191059) (lf 8043618164838932889616) (lf 9002920942854914785348) (lf 14161191059)) (node (lf 137451705688218) (lf 9371783759039157452854) (lf 137451705688218) (lf 137451705688218)) (node (lf 8117540287063797563540) (lf 1157552657918656538) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69277286588502) (lf 9076689873965052117004) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 85837127663781805736280084) (lf 7527109337371195686940) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 8855365009061525962828) (lf 1630403) (lf 1630403)) (node (lf 138003676356819) (lf 945864778902454305) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389615677) (lf 8781596013080202592270) (lf 8389615677) (lf 8389615677))) (node (node (lf 15637815465) (lf 9371783745845017919518) (lf 15637815465) (lf 15637815465)) (node (lf 120410282221707) (lf 107756703195144) (lf 120410282221707) (lf 120410282221707)) (node (lf 1810641) (lf 909805195020582920) (lf 1810641) (lf 1810641)) (node (lf 3490079) (lf 13288128562) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42334217707533) (lf 1080971123556745246) (lf 945847186716246054) (lf 42334217707533)) (node (lf 11437512784544570728498) (lf 9298140892434703007788) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 50033618231379) (lf 10805788698) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211025) (lf 7231763265011608305676) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516339658901) (lf 6862891440528599253016) (lf 9224281872839343685702) (lf 99516339658901)) (node (lf 12685058205) (lf 8855337977568157040698) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 891803996489564198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280234678) (lf 7748299121773691174926) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 34636696870927) (lf 8043744272225569259548) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026937276696404162) (lf 9298140911126400680014) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6241820749) (lf 1044946175029739594) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227967) (lf 135249863294996) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288719399) (lf 9371927861033094037534) (lf 3288719399) (lf 3288719399)) (node (lf 5167947789) (lf 137449758998536) (lf 5167947789) (lf 5167947789)) (node (lf 16443580645) (lf 1125981278890524680) (lf 16443580645) (lf 16443580645)) (node (lf 3440961) (lf 111063962566726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 918828892453732493) (lf 6715317483540607893520) (lf 909834881834975282) (lf 918828892453732493)) (node (lf 8120639513) (lf 9150485876150976970798) (lf 8120639513) (lf 8120639513)) (node (lf 8929188018558074372242) (lf 14093533217) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 108861046964236) (lf 16846315731) (lf 16846315731))) (node (node (lf 118757994471572) (lf 6198817663272125448220) (lf 9076870052035007725642) (lf 118757994471572)) (node (lf 12819325103) (lf 9298122885732774887482) (lf 12819325103) (lf 12819325103)) (node (lf 14564384969) (lf 141300398063666) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 7231817309306648477710) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270353) (lf 9371720695450234617886) (lf 270353) (lf 270353)) (node (lf 57729796874311) (lf 9298239994716249522262) (lf 57729796874311) (lf 57729796874311)) (node (lf 6376087639) (lf 1157559260223012968) (lf 6376087639) (lf 6376087639)) (node (lf 1056889) (lf 9002893894868871446548) (lf 1056889) (lf 1056889))) (node (node (lf 1071961176731410598) (lf 9371783751342576058408) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 44535523139599) (lf 1044923633632083980) (lf 44535523139599) (lf 44535523139599)) (node (lf 136904835899561) (lf 891797393312530440) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539287) (lf 135254024044626) (lf 3539287) (lf 3539287)))) (node (node (node (lf 927837191354310794) (lf 8043492064049366286352) (lf 1098989367538040882) (lf 927837191354310794)) (node (lf 67624193450035) (lf 9371765743541136310324) (lf 67624193450035) (lf 67624193450035)) (node (lf 102762974726248130400518164) (lf 88521021210650) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028021) (lf 8781397853597086302220) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102814874558603) (lf 6862945485923151052828) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564857) (lf 8855365006862502707272) (lf 1564857) (lf 1564857)) (node (lf 52232909905947) (lf 891820489163980868) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067163835) (lf 1071934784022134798) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 29689901285415) (lf 9150395795362336374814) (lf 29689901285415) (lf 29689901285415)) (node (lf 8560262142083443769540) (lf 88521021857818) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114587343) (lf 666609712007053320) (lf 17114587343) (lf 17114587343)) (node (lf 3457297) (lf 127553684439066) (lf 3457297) (lf 3457297))) (node (node (lf 11879686313) (lf 9150548923247225389096) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 891801246435426318) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533741) (lf 130849266089992) (lf 8389533741) (lf 8389533741)) (node (lf 3482023) (lf 9002758790178584969242) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 40134926082057) (lf 3473791) (lf 9224263834251578359834) (lf 40134926082057)) (node (lf 12685058197) (lf 7896107278036934131756) (lf 12685058197) (lf 12685058197)) (node (lf 7583965201) (lf 88520618557460) (lf 7583965201) (lf 7583965201)) (node (lf 132507191861423) (lf 1044950569250865160) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 29139004497941) (lf 8043699229632225706000) (lf 8781596042767016542276) (lf 29139004497941)) (node (lf 8389107771) (lf 9150512902146787754038) (lf 8389107771) (lf 8389107771)) (node (lf 65426915254355) (lf 1098966830100152346) (lf 65426915254355) (lf 65426915254355)) (node (lf 69277219209270) (lf 8781596011980690964492) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 103914386186389) (lf 8043618171436002656284) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734412161093) (lf 8855401037858544992332) (lf 46734412161093) (lf 46734412161093)) (node (lf 138003407855819) (lf 1044943976006484038) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 9003056021156922195982) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3892690988) (lf 8855355976573503766558) (lf 3892690988) (lf 3892690988)) (node (lf 8634058124478226456770) (lf 141300532297736) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105561) (lf 1107963581577674760) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 15972810802) (lf 3506473) (lf 3506473)))) (node (node (node (lf 95117487743115) (lf 981891933633462330) (lf 7748515307749944885286) (lf 95117487743115)) (node (lf 104465954168998) (lf 9372080991117006307372) (lf 104465954168998) (lf 104465954168998)) (node (lf 6040502355) (lf 11141128230) (lf 6040502355) (lf 6040502355)) (node (lf 111225898279995991730552880) (lf 9002650696090946486284) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 810733705035423890) (lf 7600770210677578252312) (lf 9224317901636362715206) (lf 810733705035423890)) (node (lf 16980091037) (lf 8855355991966666555450) (lf 16980091037) (lf 16980091037)) (node (lf 1108007568621101254) (lf 1157536166049300518) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440393785) (lf 91268994875406) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86441664369572614550798350) (lf 9298140883638609985564) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5302198343) (lf 9372026966613175435342) (lf 5302198343) (lf 5302198343)) (node (lf 8389369885) (lf 1157560357721391178) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711701987074490430) (lf 747678905359712276) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3154436111) (lf 9298275992726942973982) (lf 3154436111) (lf 3154436111)) (node (lf 121509793849541) (lf 1157506477490077708) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007269) (lf 13153894408) (lf 2007269) (lf 2007269)) (node (lf 3547567) (lf 134153707094086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43432789811215) (lf 7822122127965194256400) (lf 1098986069003108402) (lf 43432789811215)) (node (lf 16711622839) (lf 9371864819434403758126) (lf 16711622839) (lf 16711622839)) (node (lf 48933972369477) (lf 15570575464) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528305913909) (lf 130851279847436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 6715326497336932417564) (lf 9003083080138081812562) (lf 1269787)) (node (lf 12819292319) (lf 9298140900131284402234) (lf 12819292319) (lf 12819292319)) (node (lf 16711885013) (lf 115454224252961) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 9002704740385986658318) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319057) (lf 7600842271570151194654) (lf 1319057) (lf 1319057)) (node (lf 48933166948361) (lf 9150666044325327929434) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523604055) (lf 1099009158747635745) (lf 8523604055) (lf 8523604055)) (node (lf 2105593) (lf 8781541973183208931348) (lf 2105593) (lf 2105593))) (node (node (lf 3288719377) (lf 7896107275837910876200) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 1157562552583929868) (lf 52232104534031) (lf 52232104534031)) (node (lf 132506789159081) (lf 1098962979258581000) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490139) (lf 135255500439656) (lf 3490139) (lf 3490139)))) (node (node (node (lf 44531361898509) (lf 9371657637358869921808) (lf 1098993765584617522) (lf 44531361898509)) (node (lf 3959840795) (lf 7527172400960118521908) (lf 3959840795) (lf 3959840795)) (node (lf 134705007206611) (lf 882790198017556506) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664330421) (lf 1071933684510507020) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6862900449933387776138) (lf 8043555121041219354652) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548473) (lf 9150539933640156676168) (lf 1548473) (lf 1548473)) (node (lf 50033349713947) (lf 945863679390810145) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578791611) (lf 8560172033800502018062) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 12215189671) (lf 8855256897381701435422) (lf 12215189671) (lf 12215189671)) (node (lf 1044953874766045382) (lf 141303216980001) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 778321) (lf 891789696731021320) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 137449289236506) (lf 3408153) (lf 3408153))) (node (node (lf 16174686377) (lf 9371927866530652176424) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491847) (lf 945844441963970574) (lf 131406606491847) (lf 131406606491847)) (node (lf 8322416684) (lf 945863679390810120) (lf 8322416684) (lf 8322416684)) (node (lf 3408249) (lf 945840589646479386) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p37598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c55687510622196c26589838d961ffc40087630eca1e2c3ba87e7023202142c480df0272016407b8982a3571d6c3b08aa90eba2abc2fb8a1123d61d7c55687510b3e1664188830b060a0c741948aa10cb6132c29c91ab0b861b2c3ff87630fa211dc04e80dd119602848eb51ab8eba1d6c5578329154214e43af8aad0996196c1958761155217dc50891d31122107c0ab883d0ea20c44187830b060a066c0b0818114ee1a2c1528d570c6a358c0e881b3181a46fc023804d000e244c8e180a5194203dc8d58139130547763ad875f155a1d84554875d155e168c2cf91dd0b86171c4e583810bee17d42e08a11153605841948a770d1619745d951e3826247860168006a3bb1d6c3af8aad0ec22aa43ae8aaf0b4616642fb85f514222a6c8f591e723c20f3c018804b009a2244489815703da14fc15591db0ee61d8c3c581190236477426991e3119547ae3ad875f155a167c185825723d3454446551e78eb61d7c5568aa10eba2abc32d8761155217dc5088bab176616dc34591e582c217928edc031009622440ab91daa3c71d6c3b08aa90eba2abc41e85a30b3e1664188830b01ba02bc2fb85f5000e284454d8047079d47863ad876115521d74557832923bf17d454d51dd81be1d6c3af8aad0ec22aa43ae8aaf0ea2168c2cf859906220c1404e849b025e196448986cb021a20042fb85f50eca284454d8775079e012c44881ed23b7107c04451d98c9a12ea8ebc913009a04ca8eac80f1019474e2d18311061e012c04951d188ea1fac3ff51cf8ebe1d842f247878ed61e1a619cc330d7630aa8e6cce9050235728e5c53f023547266b7828119dd471e8a187fea38b166418883050266025409851c38eb6167c188830b060a025411280d9186229dc04f88caa383026400351bf981a1d6c2d18311061e2ecc048807b112146f669883d91ad146ee0148108a3231d843af875b232218a28dcc3af071546de04c91b58052001a8d9c1a7034146c63ad85770b4d46be8d7829f053624028d7c8fb055224928d6c317069d46ae8bf811aa31b16443ad918c81ef0bf42c8814a81e703dc0798006a353162439d88170fc5469e3d38218a34b16ec0b651a383de06ca8d0c025000d041626e8498820704140008102979f0c54211856b233a26642d3838f09ba0ce2325c761085e192a5e6cbcd179e0c4a8cfc7610c9546762a085430671466e1c78406a3331ed417951978c6a184a8c8c5af0d5d266621191910b4d25764cc806100be25724ccc99900ba294a8cac315066d45ee8bd82f2a3271934358519186d6101a8c7c317000d4636203840b0bde18aa8c5c5f30b694626012804ea30f194c35751858ed61fba8c1c179047d46063b28800a2ff16243c5880f0fc945f60ad8551009a04c23f5c80f0fa11da63b487eb0b1145ee3d988179032205a8bcc4e30db945de2dc8336a2eb178436f5173865212528b8c15d22a2167c189516f823608643c6916d90061ea28b5c6530b6945a62e083c881ab057406a516789ba10a48b2c3290701458e2f681cf0e8e18c28b0c7470c55457e13f9032a2bb0b54146515b843606440b6513d862a44f28acc26722af13848a851558a92126a8a9c15d09ca036a8a8c15d01b5453e1559144a29b17042da47ad90321eb28a5c5ed0b6945261c283b8a28f0c5c1a4473f8ea61cfa8a2c7550a7e0bcc08d87b52287203c3c551418eb218fc17987f50fee1ee289fc7550eb217fa89ec48508b144ee2c487d910321f8a89cc5bf0b6944ce40c87d2a2631fc43e4c8190f912976111816e94131d843ae875b1686182459e49d38eba282452e49d1861e0bf42f781d6939b1d843af89d3139a17144e8511f837e0692887c7610ebe44ca505ca0b0bda1d843ad862905fa282c2f6875d0eb60c1488f8a0b22620ff41fa910ea26f0d645da51358c9e1a02898c2fd141617b43ae875b0b32164418291310a5144ce2e485cb16a944c632b9124a24317b4523c7610eb618a2505c75d0eb60c1417e8a0b148e447e1468708a22f17dc50850ff87520c9a523d117224213a45058171061e0bf467281d7223e33b40b8875f0eb60c2c17e865319e209040e08a4721fe10fa897c31907820ce2896c469087944ae05a8006a24f127421f5117a242449c327865318b6445c6508d6b223b09fc8855117a23a05c417e830b0482445a894c469064d445e274875f0eba081c88b843c948f1d7c3ad81c1148e290c347843ea24f282c88fc75d0eb6447a892c28d0e09448e6b584691a214486505875d0eb6195c88fd0f50e0944761198c6ea237004c68a5119847e1ac288bc65f0cc22aaa88ac0a31861444e1d9838aa2230434054510f801e004c5fc510d812e001a885c2330415442610a8208a20f008c039510587520e2a87fc69321fb1a5453950f78d262d02878c3d9071928263b0875d21ee2822505c75d0eb616bc2f890f50e0e282c274817105fa0c3c0eb85af071644140e090fd21fe43c2882d0f70341440e1d6838aa2031d7c3ad84b30d5d43fe676827f041543f63af875b044e1ac487dcd65046633b287cc329079143de3b0875d0bf217ec5374a0b991234ec0e081a504fe3372504ca0b0bea282287ac30505fa0a32879c023000d43c60e08c9aa1df12e435750ed80263142875c1c118d143a60e081a4a1cf35340e08cc2a1cb168c2cf834706ed) (ReplayFast.packedGroup 6 0x228254dc8cb1532167c2d1837901de2e6c67d8d0706b2268a54cc59f0b460de48e149a38ec21d743ad8b150bea2c3a465c9a30b6e1d843af85e306a22a6462648918ec21d743ad889111962dba54cc2230ebe1d74342845d06492a1627e843e94bf16bc3404a29861e0bf4182830b22e127b62e58a0293cb16fc0b649a38b46167c1c083170ebe1d742c882230b7e1a14341834d090e47624c1cd11075a34fa05cc5c713c902de3af875d017202dc342401d803a2eaa498c75d0eb61d7c5b8876116de168c2cf8381162a171400d8baa92271a4c5ac48cf8ebe1d743ad8b710d262d72465c5f9147d22463b0875b112122861aa8d20803f1d843af85eb0eb62db44698a03161e172c00f8baa912317d4422c5fb147502c63af875d016602c4342483d8ec21d7c2d1859f06f2178a3dac49323551e9e18582fd04851e3632e911484ef1dac3bd41eb80322eaa077c75b0eba2cbc3b08b29145209dc077875f0ec2059c2f2875f0eb62cb43b08b2901de27b42e381eb19d21d6c18282fd1aba0a3c1408ac483d71d7c3ad8b2d0ec22ca407789ed0b8e07ac13b88cb02ce21142da85ed1aaa46cc0da87b483d709dc0b389cb041a1d7c3ad8b2d0ec22ca407789ed0b8e21143ae8b2f0f1a196c58e87a70e221c6c6ae81eb14be20f42f685b50ca6195c6748d591306351241ec30f06160c1417e81d90046001c05a822483d71d7c3ad8b2d0ec22ca407789ed0b8e06d40f585ed1aaa1ed60e0817d198907ae0da875f0eb62cb43b08b2901de27b42e38b7d04ee07ac12a89cb00621d74597830b060a18ac6aa82250386027405e914512611ea613681a28f4f1d7c13b81670ec203bc2f2478d84ee059c3af875b165a1d8459480ef112109de3af875b165a1d8459480ef13da171c3ae8b2f150a05b432e85bf0b76355a10bc75f0eba167c2cc86830d0a194424b40ef93961d6c3af8b2d0eba2cbc185830501de196432e865b150a2c740b080f1017a0892078c5a306220c3c02b805500460242077c9cb00621d7c3ad8b2d0eba2cbc2d1859f06220c3c18580ef1142024401180f11262015429f82ab02c22a141288217013a244a10bc15322dd03c64e5875b0eba2cbc3b08b29009228a2077c75b0eba2cbc3b08b2915321d843ad8b29083e07b40ab89cb00621d7c596875d165e1d442cf831106162a14152825101de233c06e809d04321e9c3d487630eca1dcc3da878d010a0bcc07891cb126103c602c875f0eba1d6c188811d017203dc34289a3026e3282077c75f0eb62cb4128875d165e0a943b08b2903da055c4e588450ea21664188830b060a0bf42698a9b013a027c498812f004a2a843b187a7101a085c07782f30f6e1d9440086c70d1a03cc5628203048602b2077c75b0eba2cbc3a8883d134603bc0788ac5164609dc299871c907b1d6c42282c510792a863af875b165a09443ae8b2f054a1d8459481ed02ae21143a887b505e603cc0038ac501da0b144d14a9b8ebe1d6c59684d304a21d7459782a502ae08643d387630efe033a54cc161145317dc5144a778b761d843af81930bc928462f281931766002c66649cb860a0c3c3ad876116521d7459785f7036628a24c1c2070d2610ea489c09f01ba233a465c6511a8a1d6c4228223185619c48d58b1d08d6341a448c9ed0b8e17946ab483d81e62b123fac78b101e1dfa3e1c7670fe91e865cf8b9b06a62eaa345c7f70f851a1634585ab0d0902b63b0875d0eb62abc55491170eb61d84554875d155e02b48ef40af813a126a056c75b0ebe2ab405688cb04ae05540578a99099e1d84554883d0f42012c44881ed23b61dd43b2878101a11e8641e875b0ebe2ab43ae8aaf1226197453b80ad1196095c3b08aa9015e2a642e284cf0836168c2cc83cf063a05841b389cb0f8a07ac0c6876b0f41244e3ad875f155a02b446582570ec22aa40578a990b8a133c20d875d155e1d442d185990d9617d44028a9b0ece1f0c41e836712260c741e7483d8eb602b446580af1532006c8e98890815b02b43ad876115521d7c55680af15321714267875d155e1d444c1883d013a02ec53b82a504a21b2c3ff8763234d260e056875b0ebe2ab43ae8aaf0cba29dc05d883c922700c43ad876115521d7c55680af15321714267841b0ea2095c36588010eca260c0aa87751226012444881ed0111260e018875b0ec22aa43af8aad015e2a642e284cf0eba2abc4c185f51122012c54d483d8b3e0c4418580d8815b1d6c3b08aa90ebe2ab40578a990b8a1d74557883d1542196c056833722ee16f46ab40ad8eb62a842cc85a30eb61d745578761155202bc54c85f515360f3c01883c9004e1d7c55685c5107a167c188830b0bee2844025804d1122244c8df825704a2232c53b8007015a03628e1c7610ebe16dc2f140af8eb61d84554875d155e02bc8ef51ab8b7a0ce2057c75b0ec22aa405789cb23ba1d74557859f061617dc50891d3112200648f4512b804e001a057c75b0ebe2ab43b08aa90eba2abc41e85a30b3e16642fb91eb1422474c44891ab07920f3c1c08027006201342e18913237e2a8405789830cb2197424d912b14ed02be3ad875f155a20f42cf83110616134c46580dd015e001a4c1c75d0eb62abc155853f0ec22aa420f81ed02ae1d7c55687510622260a8dfc75d0eb62abc155853f0ec22aa420f81ed02ae)) (q (ReplayFast.packedGroup 6 0x374469809f151e168c187806b012622c4587801f023605840198a3a8ecb1b843ad87610b460c3c188806b012622c43ae8b6f055614fc0a985990b2227b408b803501be272c1e78329161e11dc24984850a56353c2808b6288ef1d6c3b085a3061e0c4403580931162167c18580dd1716006c46944198eb61d842d1830f062201ac04988b10fa21e2c3ae8b6f0a7e054c3af8b6d0b32196c265841913da11dc01a831d0ec910663b0875b0b3e0c44185809d0142106208dc75b0ec2168c187831100d6024c458875d16de0aac29f81530b3e0c2c08d8b87013a006c20cc0dd11a50ee653b875b0ec2168c187831100d6024c45880b10ec61f1c3c5875d16de0aac29f81530b3216443b7831d065203bc01a841902322f2c1dc80df14160e0c5ef852d23951dbe3ad87610b460c3c188806b012622c42cc8bc3006a1d961e789ca81631d743ad876116de054c035875f16da1d442d1859f0b320c44187877f0ffe02c45478a2911a6134c12b80d1019e02740508093169222c400c801b14062c3c0b08a3b0eca0e043b7849a8ecb0ca43b2476f8cb2170c36540ed892603b2058c75b0ebe1d845b6877f016228a446940ed97da001a058c25102a6134c04f80ce80d71d743ad876116de1d7c5b680311452234c0aa84d304ae01ac54791eb0eb61d8407689bd1452234c0aa88490b320c4418280b1025e037c01280f3108a001c573880b01ea0b143b78b630f2a157409e40b18eba1d6c3b08b6f0ebe2db40358a8f0cba21243b98007016231b2422c75d0eb61d845b7875f16da01ac547865d054a21243a8802501e6001c57380f516c614cc373871c8f6f055429f809f13d91dce3ae875b0ec221145b747658bf603ba206cc33186101ae5c78a7706160c140358773044901ae5c787610eb601ac2d187b70b3e0dfc0bf891301da26f43af8b6d1452234c12b84d302aa1d745b7875106160bf432c85bd04861a3432686af0d8e1a041a3880106522cfc3b280ef0aca10343f391dc8f3b1fdc3ce491380d61edc2d1859f07011ede514801e8ee71d743ad876116de31b438c91c280d71d6c3b0891302c22e3c53b87b70eba2dbc0358773169214e48e147738eba1d6c3b08b6f14760aa404e8a2911a605540188849016a02f4003894301e2010429f811b065222c43c58b0f03ca203c3b9406b8eb61d8451d875d16de21243af8b6d0b46167c2cc830b05fa0e045388b0f0cb61e845a4834d0696125403584b30485244e11187b78eb61d845c7830b060a089453b85bf02c2196451d8a710f6e02b48e3891323271d7c3ad919292271d6c3af876116da167c2c88c6f0976244a8e3c75f0eba120c5acc6510d011ede3ae875b0ec22dbc15480ed137a2e3c3af8b6d1452234c12b84d302aa1d4418582fd0f6d29c63ae875b0ec22dbc51d82a901da26f45c7875f16da28a4469825709a6055442487510b46167c18582fd07022c3c3d0834b00d61ede0bc8a71059e077417987b70eca2004363868d048501ae3ae875b0ec22dbc15480ed137a2e3c3af8b6d1452234c12b84d302aa1d440568181059601ac45881e500361e3617980d10f6e1e06401878080d7168c188830f00d60242076c30b05fa2d6412189a30eb61d8442480070eb61d8442489a305fa1644188814923ce037c346875f16da28a4469825709a60554018875d16de1d44076809912861e3429f82ab0cb204648e386c6a3cf02540034b5993461d6c3b08a2911a621243af8b590d62193432a878d000e02548f3478d8eba1d6c3b08b6f0ebe2db42cf859906160c1411284990f192d6605689a30eb61d844248b59000d47ae4a1853f013e27b43fa80cea3d31edc1794b598eb61d7c3b08b6d0b3e164418882fd18de1a4c5ac84bb013205224d1c3110046268a8f3c59106220bf40a440ed8b320c4418280ed025d1e365a4878d151d478e2dc85e2971f478c62087610eb6479c5f28b8f14e243ac201862e971f31048f38be50eb61d84424830f06160bf40eb8403069618a44e891e906da318c0cd8b8f030a280a8f4cc550b46166462683c9075a03ba8f3c7610eb60c3c17e8059037e075453851e3a1da31028efc7610eb6168c8c6862ea3bb14f42c451db82aa034c04491d98f02200c3ba51d7969202f454751cb8a062d8a8e1c09d0eb61d7c3b08b6d1452234c12b84d302aa00c43ae8b6f18da033c32d865d0efe2d245478763017a1e2c4f68942a37f16ec2f151ab838a33223d5c8190f5521160228043108a03ba3b9c7610eb610740a987730b3e0c2c044801b22a2234a8bfd17f02312fb63b0875b0b461664188830f060a0f2c1cb802b005a0e4c5b1808f026203dc59f88b1128626f402f80e317d91e163f68784a34f0d4c68884a31a0545c665d81c11a4d45be68581c11965445e0158006803b172400e51158ec21d6c0e8862a973f348469c83d91aa92df604a91b493db0aac08d48a1812e115a3d0c8a10f4233ec1ac8d0681731d843ad80b90b8a27b205cc7610eb602e458741eb8b8e07aa596cb1d0fc52ca62cc8311060a478c0604b238f02200c3f347678ece1dda58ec8190f292b162cf8591012e12e2556c2270d3d2aa63af875b0c9a1abc550c49d08752a6e3af875d04462a662df86829347009407b48cb91961ed618a87b4919703bc4658a99153622842cf85a306f2268a450c7a106c2) (q (ReplayFast.packedGroup 6 0xc3c1888091116600c400f81ed083e1d7c5b884d30b3e0de4501825723b600645038591141a0dfc2dc80b3158a025c3f9912f108a1ad40bc84070ef1283660c8a0383ce1d743ad884b0622167c2cc830b060a027406e812f11aa00940038099020a0894469cb4d01462a42448c75d0eb6251c050809f169a2a44194816100ad2006018875d0eb61d7c5b881e7109601ac4a38a29006a28fc597816106522a444008b4d0cbe30c2035c3110b320c148e2806b0261200606191c5018d1f1e0f3875d0eb6167c2cc831d08e61f1a0edc5a30b220c3c17e81da8fe71d7c3ad830b05fa025c562823f0d6a21123e3c49b1699076e20581db0ef31d743ad8b43003e29d4305875d0eb62d0c3b08a750c5e018460447718fda1de223bc1ed083e021210bc75f0f8d079e469875d0eb61d7c5b8865906220c2c3b8859f01ba235412b84770b861d4426986cb1002200c3f985bf141a0db48e78a03068e2d0c00f84110b7e1dc410b84770b861d743ad884b0ea2168c2cf85990b220c2c17e819302c208fc51f919303ce12ec31f86511122182c2da8b2f14ea27441e44a0d91a6167c2d1837913ae2832516c75f0eb61aba506c59f0b2212e4501c75f0eb61ddc4a1c64d0d5d1dde3ae875b06160bf43bb48d38ebe11dc2df87c78ec2178a23bc75d0eb61d7c5b8801f11a61d743ad875f16e20c4418587710b3e037446a84d304ae0c142cc8477026600c409780250b7e1964425801f0ea2168c1c0837f063a275c00380f516d22114346864d0d8e1a0435787ff06520d1c4078b2f16861f1c20b8531229107ae0f58a0688ef1d6c3ae875f16e2007c2d1859f08ee0e04469c8d3162911de3ad875d08ee2c5400f875d0eb61d7c5b888d38b8a318a23bc75b0eba234c54889470ee21d7c5b8801f0622168c2cf830b01ba0dfc46a8477128603c40b08a070b8e318a4a1c9d70b7e1dc43af875d0eb616642c8832907822d3434080a10c9e30a461a8c270a4e13f45b448d38eba1d6c4a387710622167c18588d301ba2352469c5bf0ebe1d7410686830c9a1dc410b89d70d0a1d6c5b8801f013e30ac2e28b150652234c597477784861dda465c025238122c62fc8b2e8f2b30ac683846b1a891dc63b889ca8eef22c455747718ee2232c2d185990eee124c1e747778ebe1d7411186848ee3232c3ae875b1096011c003809712850ba6326813f8b6e16d208ac15700be159404287710eee20643fb87950f1e04fc1748114803b007458a49cb8b7e29724a1c8450c9a2a6a422c75d0eb61d7c5b8859f0b220c2c17e84bb04862d744a180ac8ecb00948f344778b32168c23b8a0d01620c5c4e580ad06160bf450182430c9a21143af875b0d5e16f43ae868106521d941c883cc9453007c3ae875b0bee00cc4a34a0d88ee28324e5c477139628364eb80b11407168c4f6c599079d275e2de91c69397089c8c9859f08ee007c2c884bb116217dc3af875b147a28cc4a1c69318dd25063268aa908ba1a02489c8130f231fb43c849038c9a16d2469c01f0b3e164418582fd0976090c2fa80ad1163233c63748458b46166442285b4911b16f42da47d18fa2250449380e711e91f463e8899701c62b82424cc9b0c6a325a422c5bd079d1e6618b85b48ed71d743ad864f0e0d106619483ce8237046c142827f19e503de0d980f68733039c65443978ed61e6208dcca9050231e207bc0f70056046a07bc419061e0bf423b811b01620e5c1c98399148e07642cc8305062204c400f875d0eb603dc4a385f7120503de18880f70b460c3c047801f0eba1d6c42285f7116629d45a1803300c22ef2422c01f0eb628b450689571472182c0718c9a8237168c2cc811a901b007c3af875b15d6171c4eb47d181ca03844db478b8c6a007a23bc30f060a06ca076c285034500e6076886900722232076c035006e240a05bccc51ab208cc674406b8832001a00fc78b00d6007c23b8bdc803f1f44035875b0ec2007c4a191c5060a166418881330eba21243af80b701da1a1205bc75b0ec2007c4a1830500d616641888133016e1f448e288490b4602f459483cc88ef1d6c3b085a3061e0c44035809311621e2c23b8bb28fa31d6c3b085a3061e0c44035809311621e2c2cc8305003e250c09891c5026621244658bb317ba01ec8da8c0c8f170c14035859906221d6c3b0801f128604cc3ae8b6f0ebe2db432d865d23ad11de03d8c0d0b3201ac18283110eb61d8400f8943026200a48e284768ee732241d98bc88edf06cc05847658b3e16441a584b88ec70c1417e828e88ef212400343378b820cda20cc5a30b320c3c182802d077306cc08dc3cd01632244077401f81621d8c3c5875d0eb61d845b7853f02a601ac3af8b6d0b460c441878093116210645a487650cb21974547811b13da00cc51d816107722c3c00f80bb08ed0ee6035875b0ec2168c1878311012622c43ae8b6f0a7e054c05887630f161d9432c875f16da1974547811b13da00d44e584191692167c1dc916482371d843ad84191692168c187831100d6024c458878b0b3e1664185809d0236037424d876f11a51d963b0875b01621d8c20c8b490b460c3c188806b012622c4406878b0eba2dbc155853f0ea2167c185871d0eca027406e88d3013e2a3c08d83b907021dbe19480ef006a22445c381610032280a08dc75b0ec20c44185859f013a) (ReplayFast.packedGroup 6 0x2b8c2e58ab694031d843af875d140127d64fa910f160502e63af875b003e02e450285c9162528fe2e385c914ad271653689c50b96295251dc609034928e63bd87610eb62b243048acc946f089c1054a3398de08cc6244a2d949a1b9453749f18dc60e324edc9ef13e217144ed4a058ebe1d6c05c8a048c2b1cb430a463f8ebe1d6c31f8a2d0d221a3c5204a2d8eb61d7c31f80ad0d2629a2514cd650382333a4fbc5c513ed28366b58d5113ae3442503cb510dca2d4a501c6950ddd28065b58a010b962c324f6c6e90dce00724d1c93116721b9459b4947850a0692498c75d0eb62b1c56686e31595235638886bb15d1234e1d68c80919f004c66948b181c62852452ca1311f600d4441489d8dc62862448cabf109717dc561484587520e22400d11b197d1fce1a983228fa706b45ed47c7942a1b9451b477b8c1a182c00f477980be01844b040418a060e2a01fc9a30ec21d7453089a7167a01744528041007e2c5c2fd8a2a8eef294c57d860915ed1dbe4ae889c8e03054c050825301a519b6336867b0b6918fe52190fd14cd129e30885c70d310df618d810908b615d40a6437b86f616741be4487857e1c9a224c4212335103621485430b4d0ee63ac863e85231d7413286770db504ce0ad8132848f162c2c783cc842f135c2b884230b4d07ae2c48b2d0281079e0a9829d01ca045a07bc6510636025c24384588193095c26985891646033a055c0270741007606480ab003a008c3ae875b109616642c8830505fa479c0038097051a2bb408d88450ca61c1438385f10a5102ae0f3830b060a1d6c3ae859f0156166424d8b4d0ebe2dc420681e718d90376329870481b735540e08cc481930c3c182876f0b4627b4055c01d0156008c01585a30b320c3c18283b881571d743ad884b000e02ac03c875d0eb60c1417e80c9012e02545628845145a194c148811b15d9032606481e70eba1d6c3af8b7106160c1461880db0e0103263ae875b0622167c2cc830b060a027406480dd11aa036c5a680a1128e280c09940db83ce167c2cc84990892110c51687768193085c055cc6301561d743ad875f16e2007c2d1859f0b8a0dfc58a40ab803a1d743ad884b061e0c1405590f301ee001a055c1e70eba1d6c42583110b3e16641858305000202ac8f3809901b207ac112849911a62352055c75d0eb60c1417e8c3918920a3413f8aec80f31d843af836d23c501ae6068c050d76304200ec06b0eb61d742d1830f062202444598157003a0274055833b0b3e164418582fd01b6053446a89c100362c5403c83471686017c5f240798eba1d6c3af8b7109a6095c0f3830b05fa2d742b08c6d019e1df440c87d3094e1a3435d88cf18c62abc53b824680d71d743ad875f16e20c442cf830b01b623542698257003e1d6c3ae85a3061e0c4404888b3083e07b400e809d0ebe2dc406491db00d6170c2e285c712622c544008a0680d71d6c3ae85a3061e0c4404888b301562eac03c836d00621d743ad884b0b46166403583cf128e00d4597411584aa063203cc7610ebe46fa00ec75d0eb60c442d1830f003a0244459401d8156079c3ae875b0ebe2dc42cf859906160c1400e8031022a2c5403c8c3103d60db424d8701969a103632f8225152107ae0f38c310eba1d6c3af8b710b3e16641858305081a0894548865f169a12640edc655220101e63ae875b0062045458a83110616167c06e88d500f202ac0f3875f16e2007c2cc8a03128e02845a6849b06da22440f541158eb61d74188830b0b3e037446a81e70ebe2dc400f801b0ef62ecc3e38b8a803b1d6c3ae83110616167c06e88d503ce007c2cc8305026604544a380a1013e2d34548849b0b82076c0198035147e2cbc0b08329140e473c00e41db863a1d743ad875f16e2007c5c3877b00322c54503832902c202c2055c75b0eba168c1878311012222cc2cf82fd01560dfc53b81db03aa477a055c0ab0eb61d742d1830f06220244459875f16e2007c58a85c50e0230145d5807b17b11c0638082178b82085a380c75b0eba168c3b0875f0b3e0de458a91bf0f4104565df8b8b00f62f82055c75d0eb60c442c882fd015605344e040ab8156168c187831101221d743ad884b0b3e1de408a80270f8a001c1bc87f3162a29dc3d041158ef202743ae875b0156251c018801f0b460c3c18880911166107c0f687610b3216442038b4300be04545fe80df01c603845b48aed0a5a2fe41ec87010c5230223e2c3c1004e01423bcc75d0eb602ac4a380310b460c3c188809111661d7c5b8801f0b3e0c2c06e88d50ef20c743bd8b1506fe1f1400c8a071122308c0098a7718391f163ad875d0b460c3c1888091116602ac4a387790b3e007c3af8b7100620c2c06e88d5063a1dec58a837f0b721d845c588910bc91dee269841f03da055c2e2801b01120d9c3bd87bf0f891de63ad875d06220c2c2cf80dd11aa079c2d1859906f2126c58a8b4d003602845c540ab8eba1d6c42580ab1162001a055c75d0eb602ac58a85a3061e0c4404888b30ef2079c3ae875b0622167c2cc859106160c1406e812f11aa026407a801b093212e45b48ba7169a10dc5ae4779803e1d743ad875f16e22c542e28761158a025c6318845145a16ac2f140ab8eba1d6c4258a0d1162001c055877911a922c63ad875d003e010c02288b1147d1de63ad875d0b46)))) (q (q (ReplayFast.packedGroup 6 0x89c8bcc18122ef06d40d05175844e06948b2c1b50301453e1a8914987a20d2a8a2c64f0e3e1c2a5a1c1a10c0206d45a1513988d610ea88dc0091b8d443e1d68388a203009487ec315000d43ee18a864f111943de13f8c9a99e717b4669c31717550f4e1e98f8a99870abc0d94c8188d210ea5f0d03d09fe17045f04c358c7a06a430043d387a63e325aec76910410f4e5ae83d31f01203e1a8834a87a71b8421d843f08ba13cc2758c81186a0e2440786bb08c21a7434b82310ea61cf47c28c3b10420f4c3b4480f887e10ec22e8c81186a0e2427584f30bda3e141e98f8f0c9e16fc4078c9b8412068c618c20d034e05ba407c43f09d209b41378275101e1c2c386822b0e1e1cac61f8c3b1861320622e85ed062e2eac61a838907a23e3c35d8469184e3e0c63cc351066d30d61d483ad18463e0a619c2270d3930c62fe86970c7a1b043de4c278d2e173439586330c51308e2e0833896bb2d747c64c1d87a246b25aecb5d1f012ff621b838a979711b43334b5d8bda128c24e8bfd0416069434981b51f0a0c5c5ae8bab07a23e3c5e5838897fb17b4251826d1f0a0c5c5d58f8f0d762ff45e5c3a9075a3e0c2e08339066a11741a88bca97fb0e2c27484370cc6199c38782030e121cac34c4bf9875a0c9a5f6c1ad0766180a5f0c38b087a0ea41d6845d067240f25edc6bb1797198c2fa85cc97930f441c44bbf868a0e241a88bbd87520cd25d5c64f22712e9e0128095023a041a5c7c3b307112e2e1d68322959b1cac34b4a5389fe0e3240cc4ff087d203e34f843f0e5613a4386480389d22d6a1bec09906f903260aa80c88fef054c8a247ef82a6453a3f6c02d15991c0626687008fd3294c00f47e784b6460a3dfc75f22e91b2e3ab86ca8d931d5c364411982a6046208bc153022d1cee3a9873a8e7b1d4c39e47398ea61ce2041c15701051b1e3ab86c68113055c044408582ae0212069c15501a5033e0aa80ce81a30554068471d8eaa1c723c9c7bf0f251f7e3f687de8f9b1fb43e647978fda1e5a3e5c7f70f951f5640187d48f83200c3e047db901e1f6a3d7c80f0f5d005640c80148fb320643ec45898fde16223f2c7e90b111f8e3f385888f771f942c447b98fc61622179c7bb05e51db63dc82f2802b1db400a4a758eaa156c371853314e92e1e18a90f2827b054409e408782ae021a0a0c15102812c1e2f88b06889315ac2244b718ebe45e2243c75d090d02ae18c80aa88ef055c23b41e78a6a079a450c31b11412dbe18a919c96d30c548bb4a098ef62822049c15f012502460af8090825f056c0974335862a0cd2047c15f011d04b60ad812c8257056c095413182b604c21d1c319074505360ac814c829305640a446498ec21922323c7610c8d19163b0864486670c541994339862a0ce222bc31b08ad115618d845488a70c6c2294331862a0cc21a6c31706990d2e18b834a88b30c6c22c445b8636116a1cfc319073d0e9e18c83a681af057406b40d982ba03621d0c31907410e9618c83a48e531d7439446df8ebe1b7a3a7c75b0e9d1b763af86dc8db71d7c36d46d98ebe1b6236bc75f0dad051e0ac8146829705640a5474d8eb61d323a5c75b0e951d263ad87488e4f1d7439347258eba1c925b1c2bb22f92d762f68349862e18b41a4863306a217323cdc8030f352d6e387870a96ab18cc1e8862c8f7b0bcc2c491850f792d4634f843f0e5613a45a847b38f660bca5a9c2f30f7e1ef25a8c5ed0e121c3c2ff8b4d8c6618aa1a7c317069d2d262e88b438c6618b21a7c403069d280e1058a03087d2d0627e838c967f18d48234a3f947e1dec31f4b39a1f633223d1c8190f452cde0068bb0966b0eb467d4b3380222f92597c28304152cb60088bf293471d7c3ad86b1044e268a594c703164713a41c64a3f815a1d7c3ad8a3e8f171cb43c549a3841627b421f40dd8eba1d6c06e4931926227b44d14ac9803e1d843ae8ac8962b1c446ab49a38eba1d6c4d14ac995921b9459e4b139a4e34b46908d3115da1cb400f4b078eba1d6c29286530e052c1625c86b495f719845ad432d8b46167c1968376953f168c2cf832b06ed02b63af875b153e43dc0564a9f8d1e1a5454f4af98622168c187809095db18d46934ad98d761a7256bc7110cc5276e3b089db15ae172c2e38af695af1d843af8b3b0b922be2566c521074d2b163ae875b0a3e1c0a551c5251415295e34a820a947f295c59a49fb93ee35924e1c75f1385276e3b0875f13b527e6292870293eb34c45518d7293c327d466749c79a4235642518d44938b1d7c4f049c3938a28fc4e385c5138527864fc89fb0b8a2782557c1bf235527d665d84a31985277e3af89f513bd2a8e2518d5293ef349c2518d4c93eb1d7c4fa910f13ed277e4fa8b050b8e277a4ffc75f0eb6007c5b385c713fd2a762cc85910a5a02642934a918ec21d7400f8b610dca2b6a547c4e9087d29d6282873b0fbe1fb44104a718e221bb2534c7610eb61dda503c75d0eb6281c4f68ad90dc62b5a533c72d0ddd281e3ae875b140e2b4a531c501087d27e63b0875f160e2d7c2e589f8938b1d843af89c4948331445208c6e94c328dc35a4a5d9682298c3048b3a94af2a743488b3294a71d843af8b550d222a8a520c4a318b527d63b089f4946706d40d24a0587a206d431749cd9466310205cc0b90ec21d7c50086e5139a) (ReplayFast.packedGroup 6 0x16068fb858099d706d40ce8181044e1a7c10282d119d61ef2686cc350342068c0da8181044e1a7435c91f70c060a7c2c04c9d87523bfc6114693893e12748d683d1071231941a683510d2531962e081a7186226660c1816a8d2744fc0d081a3036a0b0c0be81830ba61744361863d0d251dae63385a68d270f447cf8c6504de42a21ebc3df0bda4814349881923e206d40e781d1034206940d6826d193a486c3ab86bb0d821b0c4cc83d70ed6406c0088ede8ed7069c2df8bab1396000c3ca816f02d608840c18f1f071613a43b59145062604bc0af804f178d0f5e87d83d71dbd26662f6921b0d76069c8f881d1039e4814686899920060eb489c838b09d2487c00185ad0b660014083870b0aa605bc15b8728a43f3d84008921d9d761d9471f521b8d3a47d48ebc227030605fa801d08f00223c0a4ccc1a70bda16fc5d58003000a1e540b7816b0442060c78f838b09d21dac083815b13313c7e0d383a9075a17e45e685d100a61e840af83129a1b069c2f691f103a2073c90283831e3d32762f691f1036a06940d0868d23da1d5c35d86c10d8634321ebcc9d035606a40d385c102d6060c8018c3104ea0e2c1c482f309e613ac1eb87689a1b06ac0d49205086a475c68683ad0db134366799205086a343482f918504ea0f4485451d7834e10d42e0816b03061b64618c3a90bf20cd41a885d08d274814251869323ae486c5a19219071613fc21b8327200d2d0e25185ed0b82487435d8bdb07160e2421b83d10cce30c45a14bdb8b820ea4611833508ba0d445ed521da03643dc835521b8bda43ec7d383ad071613fc21b832124230d846eb51d7a40a1a4c250849f094617b48eb91dd24320e2c1c4843707a22d0c0d381ad24223a1419083611afd48467df86bb0cce08340b785ad242148661d68fa6a3bb128c2f683150b8247741c58389086e0f449088b43034e06b40b78e95041a485e35d8666a4231d947df8f2b1f2e483635d82150ccd47762e083a918460cd422e835117b63efa8ebd2050bda1e548eb838b071213a41e88a47189e26665b68998a3af17b43ca90fb240a0ec41d683ab19f633dc67c8cf516da1ee44cc8dfd0f9213a41c6800907cd1a4e24e85ed19e60d348d6835107a20fb4201838d071213fc21b83a907660eb45ed86931dbe404400491dc8d273ec418b84350d262f5e71f800923ad0f7e1ef8fda8d271d9490343df8bda0f7c34991cb23e220640e88bd7202d47161d691289e3f471477fc45d08752f5e0088edc96a3170487b469387be472c34983df240a17b41c18b51034e47c421d81cf03a211748e28bd707120eb484580111dfd2f5e78f846917ae422a78fd0c107b63c7a8e2c3150b820ce419b816b08520644048837f0b3e16542d083cd06260094091804e8d270f7c2f690fb0d2645f42518819201a2d440d3843b139611ac79e517da116405c64ac3ad0d3713fc1c546938bda2eac00290fb07be1a4c34d4bd787b63bfa5b6c2892419266632785ed0e1a1c2c3a3872106251e5610e819113c91a6e2f68bab000a000c87d85bf240a10d45a881a723e210ec21f89cb02d605bc0da81cf09d21e540c88221034a0c4c136815902111a4e251908b0d3647121efcf9d19e617b43498819133232448138c9516a206a40d583df23e210ec21f823104560744230846509e61ef476e83d7215126663498bd68db30e241e891848d2733cc902849d069a46b432583d107fe100c908838922fa1a342fc8999044e1a4c34a818102fe189c0c886d916d945f61e8838922fa26661e88a53204e266479e9215842a081a909c5c102dd484624e91ad07a22e3c24e91ad08060f441a6842319e60c5c90284351cba1d941c483a9075a481c7d6520f885a0242906c28b06251a6e1d983ad1d22440484543df903206ac0d48cf3062e48142f68bd71922409c64a91831e7a483c1a5864b0c5a18a40e8872b04163b7413a921107ae0f7c34d86bd0d7e4832908c389075a17e42fd900d167a170437885b4a41f0f441ff840313320e225ebd205086a1a345eb9184a41b1ef427583b1071542a61c4838d07620eac27987bc97af33cc90283d107da0ffc201838921522f5a905c18102fa06441215209903240028c2c5ed235a0d2c26b864b09761d1431450a9862e1d9421a83a9075a481c85491832309481e01285c106720cd426e8499012204940284c9789fe40024cccc93192e0e0c1d483ad201a17044cc83388fff1ffc8ea871ca40b072c901c18f02f92f5e1c183a907660eb45ec8bd71d4e3a1c8c185c1067239244ccc335091e2662900c5c123ff0f1c19c51fd841a05a28fdc3ad08d20c828fcc20d041147de21d820708ba083434351f58d2e173c39586330bf247ce5e48628a3e306040be82270d3e1cac318862b23df10948f151ed8d3a089c0bf81830ba6173c1a885f923d72f241a545818d3e1a743a982c70d860a1c3d687af0f66206c2c0873ca3c707fc8cf51df875a11ac1934aad8e562ab25a6c6990b9e1cac5a651dda1f6377a7b0cf610eca3a528ebd0fb1b0d2d460d181a104da06d45a891cf844e06028e5c4a31f75471e1d691c597fa0c9a8e1c81923830e3460ec49d183946fe274870aa35707440be519d86960d44191519b88060d2a5aac1a1071218040da8b54a3270af4394518587660eb474387651ea9460e236843aa2fb)) (q (ReplayFast.packedGroup 6 0x443c1e8834b235a18b43188351093a18cc39583210d2e47c42fe865b209d4b9667985ed0d1a170496783a9066a4b5c315874724164b8e8278bdb20954b6e81f909d169a42823b5d2db0d261daa970c36117151ea60d387a8a5bf069c0b592dd82de09840cd46938d260f7a96dc3d70ed71dac1e94ddd871210ec1e8849d228d1dae0df81b50ed64b646ee9229201e451440c4ddda456002c6ee52d98d1a33cc96c923b25b60eb488783d106960e2c1a884ff064211a476f52db9dae470e27f91c2a5b333cc2f692cf0b820ea419a92d70c5a100c91592d0a5af170432581ff03f605aa968cedd17b63b7a3b5c1bf0ed648a4968521d862e33cc91d921ca5a306d434692d51e0200a478f838907a20d2c8d6807709ae4b4296ac68d1d8648ee2f6840321d70d2c91d91ac8ed706fc0da8bd70ed61a341c483d1069646b41b590eb25a700a403b92d18aea12ea875c00b1b391dae0df876b1fc62f6c7ed476b8b820ea419a836906d6308c64e848d093a46b4766840121d61daa71fc3a91846124c71f4bd78bda2f5c967c5c107122d541e881a7069618b40b592cd83fe192a903c5ed037e4a345aa8e35033a442a5ebc3b30b820ea419a8c2308ba4aa467983171c7e04142a6843b093a46b42018bd7004a481c0d7805497af100c67985ed259a2f5a71fd1e70eca00a471f92cd97b638f2965c5bb174e2db40cc821b02d94b260cc821d13c94b1e274843ca58b00246f34ee587660eb4737ce6f21e63b92961c47317f100ee0d6803aa58310ec95fc351093a0d3295ec3890bf2184a95dc3ad067618d493085cf06a2133c1a5924507a21cd430752b987a2183495bd1ad256b127434f52b38d82203c2e652b186a2498281cd0391fe54abe1d6928aa55b11745fc52ab8cae116422b84a90a2d4aa61f6924e85671c3438182b30e514a9e15c8728a54b097c36d52a387da4a861b7834aa53f0f441f68347071a0e0427484dd08a54a761aa8b8aa5370d4c5c552998e8e090a93ec5b906da49f41a55297a35a0d341e88351071217e42e64b4d8d7609260be81810306089c5a6424584920bdc12252958cae4a22949c4e922094a4613f9108a51f09b4885528d8bda06b41d98b54a5170e2c274928988b211741935287895e169a240c0970902116293ac5bd24e9309e35d8c26a50b02648af5283a08a4a060068de8a4ff08cc7ca45178a1a145c2d3527d87a2211419a515fa2be3fba93dc70b24f31ca417a874ea07309fc81c5277a07e06fc77e527589060ce2939c65708b549c6045804ea4df17b409f51ed86760eb4931924723da1b04922526d841a081a935c3d9071149a62128646a4cf1aec8f652638342068c0da826d0302089c34f872b0c1a1824931838c955b0e2c0d081a30c0613a40da826d0e1e06045568706a4cb17b487d526389d21c1c38785fea4c318d42e8525f84da2e9a92ec0091d85496e080815b024a169a09fc64f027d49663a28406a4af117421e525586a20c82929c6010bfa06ac38e52518c6a18441c581a50bfa1cac274826d0e1e1c1a927c369069549361b6834a8e1317f4308870f0e561c1e38485af0e0d492e0e081a10bf248cc30946958d2a1842924c1c50341491e27983dd0719491631a853d0d1606a40d5836587620d92345c1c30e6e184229ec635034606842ff8601058606ec29e829f06cb0eac3de87e50d861a2c2e685cf03120d92921c4a31f0949060068dbaa47f0f641a2523d8712182c30047978f2e0bca91dc63109ae1d1425d5239846a08b43de4d938016364a3e5c3e70f961f9291bc36d069948d68878f82a4670e1421f5231875248be22e8338a45b16e45b4833509aa15242d347af8f5e46626f2c0091bc9431618a85b90b69400e27f8fee9a1b06b41d98c79185b13a41c5458181be1b842c08d0d0d7630d46198c2c9a1b43143f990aa986706ac34e8697044e1d4c166873d030205fc40d8823036a060c3d781a50b9e0a1c2fb822b04062d4c3328d5e985b06843009003036a171461981808b03037c370864f0b7e30d468681a7139605bc0b5820d030610ec22e8c2d0b02103c2648d090d721714340870f0bf9342634e86970ea60b345ae873c8b0317442e987590d721b043618580985b30b42358d08a38f0eb4846843f070a0d141ac8e029a47128c8e3908c99d70ea41c28c2308ba10e25d6c3df24560f5c349922d193a0e2c27984eb175a170467581a702d6060c91786bb218a00347154ceb8c02400c2e285c9245d2eb6370864f175931e60d1860304da2d6a5d6cc350b820c5468681a702de05ac1068183245e1ae43ab86c308761b0422e8c790b0306ac2e8863b19d606942c082c10f7a348c0068baca45f0c542e983511dff3bfc19b522d89463ef2915c4ff071610f41d4845d184548a61d69227871248961e89223869648861a88b8a8d271a4c78f838907a20d2c8d684350d1a487e26b91f78702163c25d5145893a46b41e883891e3f0eb47d746939e3e1a4c64e838b071213cc27583d106960d4480191ed0d763f8a801cc35227e06840d186010c0606d4161863b053e05f40c185d30d761b043618d5f0f793c7e34986e10c9e32743ca88190b821a341c58389186a13cc27583d11a1a0d2c0d381ab23da0d445b8816f02d61d5c36086c3041a060c2e8863b19d606942c082c10f7a055c0aa80211759) (q (ReplayFast.packedGroup 6 0xf4c5d68693034206940d6826d07be1b622c0c6bb06b2174a1efc3df25362eb43498d23103216048074bcb8d76174a36cd08d245a4b4c74983ad185a2e9a1ebc6d900260f5a3b5c64f0cfe1c2a1ebc6d906920f5c2dd81a1034e05ac0c992408db30d243b586d9243a4b5c5e5800b1bfa47147084bcb8342069c2dd8bcaa5af16ec67981a1034e05ac0c18177001608cc6fc91c51bd9487693e91fd8b7606840d391fd02d52f5e0058dee9797272c5e591df21d6060c8d98f44979743ac0c181770466415236ccbd70ed617b41a492d70db206840d2928d034e09b46a3838b09d213fc5e591fd83063d860bb82331f2d2f2e5e591df02d605a42d585ad041a1c2c38791851ec2406a8c2c4690cd12f2e8458e85211e401c35d8ba702d23d3c1068bca9a8f069c1d685fb0bf2422c84786bb0b9e19943e6c18323f91b661a4876b17ae4b5c34681a1034a003c90e87cd03e21b6434683ad1a8e46123e6c1ab034e17b496c838907160f4427484f309fe46b424e87b10b5605aa3d8c26d0dc21c34385872b0e1e1a7c2fe82350466104414383e70f9a1ec296cc1a7075a17ec8fe92f925ab08cc103521da51a1a3496c92d5221e477c1e8921d235a11a455052f9a0be416c97bc6bb0cc94b5e2df8cf323bb43ac0c181a102ee069c11989cb1e8a477c82a51b3846605da5ebc76b06922f5c96b838b09fe17b487d91b3030606840bb823320ce41ac7fe91dd25bb1aec8fa52d783420ea4611845d087631948e552d18b824b5c0ff8335259f10ac8cf4bd7a36605c45eb81f1238f17040d081a725b92f5e2f692cf0bda17041d4833525ae18b420190fb2456003c5eb92d0a3671704875d1b302d51dae34683d70b761dac87591c725d54bd62cd85a502b6057c1e48050a5db06b40d052eb9f0a481e9148f82a1d71dac2dd868d21d6471e0c98b43839e2d0c0bf476b8aaa43ac3b591c6a1d749f47c24b4382da096412147cb9f0611a47c743d787ae0f4a250c4e101b10d2625083490f962d0a675c1fb0c8d1f2e0da8ceb0f953bfe106816c99d7004c2aa92808f9706d42aa928f208912860da8b43069212847de80130aaa3e32320d26d02d912860da8b430aaa0d2467584a1002619023d2c4691fed190625180110bda170c0da923507a218c4395869f0d2e0b241268f83075a2d540d4843b038e117c23487a523021b2a250c349168633ac0da8eff238e190490390eb09fe20641c5849f09421f2a903d10f071a13fc8034641a51a17b4903802925d60f44523862d00ee19040ac8fa71cae0eb48ef838b1e5613a496552eba21e3e9a8e3c5551f093bfe0da8555037e4b12675c5ed0b7606d418a91c709462efc1e88ceb0c5a2d540d3816b0bbe3bfa8e3c1b50aaa427e86f8f8496870d240da8b43238e427c2f692eb00264bc49768b49a3e205f40c18b4925e7443c7d552eba1724bac844509fa1b242ec94d909ea27744ec2834b4987a20cf45a452f1a13a4a7470f52ef9e2a4a6c77e52eda07e4a6c82552eba5c23832974c00b1be54b9e38d92e58a661ef2947c00b1c19471e1a48b431fa63ee40da8fd1238e49de0098f88a38f17b418a824917561aec7ea4b43968649dc8e3922d09462064812929b201d48b680c8c952119471e93b8b43251e48b42c0c3df238e0e241c584f309d61602969d08d23be3d7a947d2771686348a93bcb43175a48b61e98bfd80263ef25a1cb4307ae0f4c0df922d17fa20640099258a4bf0d546ed5259a2fa401c9708dd697fb128c24f84a122fa2ff427f838b071a1f2e1d883ad075633d467c87ca97fb401c9088bfca45b004c94692591f4e48b45c55259a1163a441d691df20ce0e2c7ae910b09d2497a91dcbfd245b0d846e04bfd875a2ff419052079c723be41d691df07163ad42748ba7251e3bba5a1c3d716860f4a8f1c2331f3943ae0058dd6a1bf004c78bc00b1b81352e1d48c2308ba10ec2518ec49687170418a85ed036a0e0c6a58b4307a218b496b8337066a152421583cd233e08048834b43a4560e241d48c2308ba3c5c21d85ed062a2eac2518b43202d3c5e2f68315175610ec8ee91ca9a9717042f681b50706352c19a83a90712481c5aa83d1078a069c31691e302d5352e2f692d70c5a18ac2119258869306d41a485551a96437c6a48d4d209a06fc78b90eb2452427a875d24d246e0db41f784012459437e93e85ed036a437c0df92290d1a48ec77e50df8aaa16ec81f83ad221e2d541e881a70c5a0d2c2ef816a9a9706d41a485551a9649f486f81bf21d545ee212834aa1d749f4346914510323c7c1c483d1069646b41a8837117163c04969900ea1bf48a48214d4b836a155493e876b037e49f491492d49a8f100c761476b8bda1a347c1910f07a243aa2aac19302f90d263b583490aaa41340058e208aab1dac1a48d4b21b2351c0da817d0306437c1d68555213d437e0da8181044e05f40c186e107160e2461a855907a20d2c8d68351093a174c556869f0d8606ac1688acda2f61cf22aac5c11a9a352c6a38d4907520ec41d58bdb18ca308c19a90df03461374246835106d20b0c2d385d30ba2155436186c103c21ef4137907c869306d434685ed19e64b6c0b881bf25ca48ec93b8f151e32443c35d83d1069218c424e8acca5cb170496783a9066a4b5c31684031e2a2f6c78c52db99e617b497292db075a) (ReplayFast.packedGroup 6 0x120404c919d002621ca219c1a70d7610cc274838b0bf217ec2e787cd25ed0fc613685ed0cae0c6c5d583f1075a443c1c583d109d21c34385872b0e1e17f48ce8481013210cc3f98873a0d609fc80d47f19fee09fc81d44338d7610ca240c65724e6116424e845d0d2e171419043f1863617b45d5826d251a348c1ed86bb07e210cc2748523071a0e2c8af85f91a8e486c19e85cc8867195c386870b0e561c3c34b8663093a117422943f1991e3e0a1edce8b20be232c13f9010823f047c0a5807b1a4617b432b81a1034a4a340d4826d1d0e0eb4887838b09d21564385870f0bfa10441dc87f10f92004c00783e6823f052c03d8d2307e20eb488781a507164a3427483d10bda0eb432b826d0e161c3c2fe86330c5a047c1ed8f1f191a074477a827f1db9047e1d685ed0cae09b4385870f0c06069c136831b0bda2eac32b84331d2239d473e81d1039e09fc735852301321c34385927308b21d14254854b029a1ca424d811f020510ce4659039090210ca286cf3d04fe3d22240c1d1240a09b41d6831b0bda2eac32b838309021c34382850d0e1e1ca42fe82bf0c6618a41f680910792015a240c627244510ce833827f202d0fc603d8d23029606949468ea0829701ec0a58e228493069c4cc41bd802641520a5c14b036e06f40da85ed06362eac12483ad221e2d541c583d1034e06ac27485590c5a18cc2fe87550a6610cc1f88f4a88670f4431686330306357c2e785d10d861b0435d8353081e34a43de43f181324a52124c14b037e06d412442b180263be2124cd23251a21cc18d85ed1756195c12482b10d760fc4395927f0d310fc62f686310c560f441f8838d233e13a417c8301051a1c32158d011223a417a124ceed223a3b5a0a5cd231a864a340da85ed0cae12040a58249075a443c9708b5507160f440d384e90c6218b43a386330bfa1c3c3858d61051a0c0415682b1233e05a421584330306015c2e88353169935865ea88cb1ae90926439904f04923e0a439cbd5119638da0a5c1b51a46350c240928d0bda195c02c8d61075a443c1c583d107b6019403084e90c6218b43a287470c6617f4387870b169a232c0a5828d0602467c215843310e52d3674a8b4d1ce1358694685ed1ac2413c82e82498302092411386bb0416417a82ec0112079413e8af82490d76404413f905e9ac3232c0088e848903348c2f686571ac23e0c1d6910f16aa0e2c1e881a709d2291c318862d235a0d2c6af87450952192c217816906020c1c18684809c8f2f544658e329c4701ec71185ed1a4606d40df928d0cae391c0d38e87075a443c1c583d109d218c431687470c6617f4387870b1e3e3d2c0ff919f085610cc14682b100ae39f488e8e6a9e9717b432b870f0e1606d4318874702d20ab41464f1f97aa232c71e4e879d0e232c806911d20b5391e69185ed251a3c7a711c07b0cae17b469181b51a86388c946868d1c8e05f40c081911e3e067411385ed1e96443c1e892990c613d2e105905a9e3f068c5aa83ad1d433a1c82d88cb04fe4032723d041208e39d488783db07a23ba431691070866022c8cf4e239ac2410482983ad221e0f44318862d235a0d2c3958633093a0d442fe86970cb60c826b0c17d23e2357c24e929f069912062d384810449357e31692cd0695232e18d88ca9a8717b418d8baa9a4717b432b831b22993236774903917ab0c6c8db4b49a20e022c0cd4b43829201da1e9c2b503de0c4a03dc07b07a63f4a03dc3d300f61ec60058dc486930d2c26b84ba80f70f4c34687b1069216ec03d819316861552401ce4708e63a8203dd03f221e0f446f48b8b06a20d541a59044807701ec01d43498f6217b41e983491006060c0d08bd5191a348c6a1910f25c238345a483db03a24bba6a1cd2321122d2497983db03a23bf2691d2f1217132366798c31191e42849708e22986348a484e4bd5a09640fc1d6910f07a22f543f9904497ab17b467991ad209e127496e48038f620f4c1a481a1034a069c13685ed02d605a42d585bf041a200c902817d02fe07440e7822704b22f54646872b18621a6435d90a11e3242f41ed910e991b1c343828545254d30c63958627256d2f5684e8d431a8a0eb4189838b057246fa401d04b209e40fc35d83ad0cca200c1c547b18b820f4c1a487b124fa06840d38fb902d6064c94047b187a60d243d88bd51f72170400881a702d64b440c185ed21f632347e88c3107120f4431681d11e3216046cc4c8d8b82069c0b581832096413c97186bb071247d419e85d297ab069413685c1034e05ac0b7826125a206b418a8cf325b64aa40f891c707ae07440488bd5044a0c1418182b9056e323474e8ea1191f499c35d849d252d3236954805707520f1c1c5838909d20f4438391ad06961d1426b85a697ab087c5e98765175a09fc6728ce106252f4e5ea8bd306252eb66478c8d06251ec61a481a08db344c41dc43d78bda073c8b043d386920f5c5d683d30db206840d581a9034e05ac0b7818302ee08cc3d88faf075a443c1938323071611a422f8463081e13cc6af8d6124711ec6111905d23be3d2a36ccbad07a606840d68013034a09b436c81ab0b5216ac8a288191e3e0e2c1c484e909e6003c3d84bad8b820f4c0d081a702d6060c8d98f9e87bf191c2f243d387be0f4a349c5bb21d50f7e2dd81a1034e05ac0c98f8c87a7))))) (q (q (q (ReplayFast.packedGroup 6 0xf6481e8e7123be1d947a040cb80f600845e2818301960c5c19d807b248e1f745f58bfd18ae069c0d6816f041a08240ce8a37012a3e0c8ef8f24946f037c0038ee5004a494451b4c57a48e068489f923d075a0e146579041186710fc24f924497fb443c1c48caf1962410431a92610b9e133c9224beb8b7e48d41e891ad069612741a8843b24c241042349052978b01ec5e281c125aa068410681a702d12f1603d8021178a2f9e0b581a7034248f41d68f82978b008434685a90b5616fc91a83d1235a0d2c24e84d7087e13a41c28c79034e12ec0b4858b0ae64a9c3814bbb832615540bf816d04b22d5616e8242969b15dc2024aad86a20d32405cc6318be0c4a107c143039a01da010c07b041e0082233cff1001a3742107c20f0b82069c0b5819302de083493e84671f02070400991fc88cf4b54104819d257a0f647c2420f8b8206840da81c1247a15541d48c23066a11741b69283248610ea065c1c12365008603d8021019617040d3816b030606ac0d4820f19c641ec66f863518ca173c34585fd07120e2c36186c10a660f741ea87bc841f17040d3816b030606ac0d48315248e3e7431a926118ca173c34585fd06a20e241c587570d861b04299833707b20f5422e87bd1bba3362065c02100f61b840d181a1038606ec91e85c107520cd41a88c2308ba0ec489f80cb20f6337c31a8bdb0b9a17fc361829f0a19032e21d843d070a26647ce40b5804a00a471a402180f61f742e090f7101602d40d381a9035a06ac439816f02d60834104820704ea067411592bd07a20f641ee83d51eee060c18a91e71fa2318462e8f311f760bcc5a987711b8e46b41a58085093a0d44010843b0196119c2c440b5862a202c003807b0fba1b840d0923d076602d471f8aad169a396a05ac5c1034248f41d4833506a2308c22e83b1037607040da81a304ea09bc89f90f7016a083c8108c8b0c6a2f6c2e685ff0d86143638e91d52331083e13a826f087610f424f8385133240e42868c91041d02d62e0833506a2308c05a816d030649847bb4aad8b8201ec0d0923d07520cd41a883b10376068c13a826f227e0c543708765169a2ab47e84b4d8b8201ec0d0923d07520cd41a88c2308ba06ec0e081b5034609d4137913f087610f424f838513323cc47c58c5d041f06048548227041e081a556c63517b617342ff86c30e3a205462b8b52933318d42e6868f0c1d202e03d89990342070440549999332170487b87dd035a21cc51bce3d005239aa405c07b1332170487b831d227e068491e83a90766308c22e880b1cd239ac5e292470876128c29ec49f0a79202e03d81a1247a0ecc89f87dd063a00a451b8e3b1c7a38cc5dd833b101528de1d980291a9638ea4ccc5c121ee1f74370802500463b6c5f38beb1dba491c31a8873034618042ff826f07520ec41d58bdb18461c7422e88130876127c3b448738b82069c632816f24a208340ce8208901701ec923853d093e498a3eec3e1038a1f6695e81a087bf064c0bf41bf835a00f208fc00b1c0501ee55681bf0b76047c03d83df0346069487b81a7035a06d40b78555041a202c11982048a0f064c240ca3702fd0fc60d681a287bf06fc2dd85c3023e01ec21a86e104fe0f7c1c4838b07e2069c0d6819d02d6060c0c9887287e315640d086030c0214cc0f084110a0e0ee43e187dc87bf0ea41d983ad07e216ec93e8c23066a120c2428373090205ac0b682b5044a0c1c13283de8903064c5fe880a886716ec18d924d246e0db42b88337066a110c23e8421079a2e1c20443f19d12232c80741bf87e206fc970811f086606940da8df709021f3651b81808903442c7c64433a5c2047c6fb910f075a0e2c2ac83d1023e01ec13f8433090206b4191835106a60d2c74988cb203110ce13a826f04fe09b41c58c35023e01ec21a868d13321f642d485bf0f9a10cc81541bf823e01ec0df8aad034606b40d281b5169a3a24465900f223a082c8e79042969b068c0d385c123f205ba0dfc3f1037e2ab608f8f9e89032d340d041bf823e01ec13f8481201e148c04c8bd5119649cc7808e89093a06b41d981a1155a06fc821448184fe047c03d85c1090230d41c4838b09d215644cc8b4d03423de40d686570dc20264465845924e6120c24e8ea90d7630ca5a6c38b09d209b434681b5033a05f40c0860303221c3c38382e10485266661a827504de09fc13684350fb2069c0d6819d02d6060c439d1b310173fd44658e768fb313a4370913f0c061c3c29987070a0e1cac3ec87df10161c7435d8699046608ac66382f289030ea41d98bdb1846120c75488cb20550fc608f807b0cae0fc485383ad071613a44399025090206940da9083223a082c8e7905090e7026494447cd8cae148c04c870d0e16116493985730a9649e21f8c3f1023e01ec0d081a5035a3a944659025090309fc84143f18b82047c03d83f1034606b475288cb09010fc62e0811f033a0fc4240d02521ee420a1f8c11f00f6148c04c8bd5119649cc78e8ea5093a06fc1d98aad20a10f6e2e081a702de08341d485fb18461174334414b8b82195c18d8483066e0dac1b48b710a2e1a04229871f250d047e03d8657063617b408f85bb0b69047e0a5807b1a46047c0d081a507e217b40d081a504da10cc946865706362eac1ed83ad221e0e2c1e884e90e1a1c2c395870f0bfa) (ReplayFast.packedGroup 6 0x8405a8e4724a240e20a5c6570a46026422c40d9829601ec0e281c10b82008406c83d91dce2f541d5cff121ee40d206cc07b0042052c1ee81bb038a070c0e085c10c0a0e0c1c6838909d20ea41d983b10756308c19a92751c8e117423c847d090a0dcc24f83db034644fc136869302da05bc0cc80d923261c1c395860f0bea19a4331829904a21af45a688d102aa1ef42ab84f9177e3fc2349c20d254e19a438385f50a7b1cac307449fa09200346f543dd838a07040da85c1016a0e2491e83d107b2069c0d68ee702d605bc73882611691052e1c1802100f6181421981c5038206d42e086e10d1a02d41c4923d07160f441ee83d50c1618343bd81a7035a13a42fe816b02de391c299818304c2127c0a5853d0c8a2d2473a46458d76173a29ec5fd0eaa414c9298ccb24c2173c40984cf0ed1052e0a5822105f6056c0ac859318ea0a343a787d0893f1a345f78ee90296173c35d8eea816b0ea41d992751c8e02d40d183db18ca414a05ac3a924ea40e45ed87f0804302d40108365832615540da869286c701dc038823583e6024a010c07b046a008488783d107b20d8c911928e86c7488c8224021846a008481f824d801637fa11ac07b016a16ec11a83ad221e477c1c583d909d213fc12681a1034a069c13687090bee48a40b7820d230a0d8c79d89cb20350d8e0d081ad034a09b478b8e71174e3d02126c235075a01ec1c584ff09d2443c1ec83d123be1f7405a81b5038248f43bd81ad244a32dc7738e711e823fc4883808b259508d603d8021046a068495e83d91f4e01ec11a81a1257a0f4401091ad093a0932145c00b1ba9093603d81a1257a0f540d2826d035606a49239233071613a427587090eb2181c34f86970582093421d84cb0f7a32bc1198cd4846b01ec010822d83823e0a05ac02100f602d411a828b075a443c1ec822d24a20d8a116d10f07b20d8c970822d1c190d8e61890b8851708d403d8021016a42746808cff0c6a0a2c309925107a20f641ee924525664222145ccff1a020a1c84483d925e50a1e0da818102fa089c0c192b925760e2211ac07b004202d4143909d1a0233fc81f86350382184430992510e6a0f6492286c104690a1e1d6828724a23f42143c1c120964b846f442358b9e06146ff422da572032e0da91ce816b008405a80cb00f608b411a838907160f6427f9258846b0eb414383ad248e0f641c2917d19ea33e4619422d845a08d403d828b257a0f448d6849d10320d8c928900086c70eb48068c7b18fe47b2145c1b502fa06040c1822725720e242fc83ad071a183c27f8753201a31ec95d423580f6491c0d0913f247a0eb411a828707b20e148be8cf50a7a10fa143c38d09fe3dba11ac07b034248f41d69263093a46b41a683d106a20e344cc84ff201908b603d8235050e08b40d292bd04fe0f648be9007075a4942143c695046b01ec9238235035206ac11681a5257a09b413a827f07a20f548d6849d087610fc29784e9070a1c2492887590c0e4034648869f08be08ac3de423580f606840d19263036a48f413f849d02fa0eb41a6818325624032065c021016a0d9403d80cb0d2a0a1c95e83d9046a0eb482a428781961a540d581a900f606d40e1828707120f643069055239e1a7c91d91ca850f0eb414383d920a90a1e2fc92470c1e1d4c1d583ad076205f40c08183044e0d8c251923f0d3a133c7d6800d0d862e5c3de40cb81be01ec37080cb035206ac14581a5257a09b41e891ad093a48cc1c5925109d21c243ac86070d3e1a5c160824d050e339c3d7428b819601ec302868d036a06740be81810322063c322824305160b8424f83890c1a182c573449f875a3e521b2c0b500f6491c010849f0f4a1a540d381a9035605ac0b78183041a081c1048231033a4af41ec836324a23eea1b1c3ad0bf233e48458cf51bfa49841b183648f4b01ec2df8695045a4af41ec8d4724a2472c8458c8121811a5603d81a124c648f42519218893f02d403d80210d1a032c11692bd07a246b490f834a845b06d40ce87cc819701ec0d09263247a12741d691ad069a0f441a889991f5902d603d8021016a08b4065869500f607040d092bd07b216fc24f8d4724a245f234ac1c10342069c0b5818302ee1a541c59251192d1a560e081a10bf21a54925449f8382068495e83d1235a1274904843f070a4942065c0cb07b2127c7f98fef25c2374224fd24709fe20641c5849f075a32bc6589245208108b659f80cb07a20f6462b87a50b7e08b46a3869b1fe11e960d3816b02de43dc0c1820d1fe6081c10486350b9e06743488610845b16fc8d6849d103210ec3d28fee8197443c801838c816b032c03d8021016a07040d092bd07b208b45e291dd0f592f1603d81a1257a0f642df87ad9a8e08d69289066845b01ec0e081a1257a0f440d2826d035606a40d380df0dc22f140b5818302ee08d411682870f5a310c62387b2978b16a42d591ad0696127426b8bc5151e1c325e2c68d0d1715cc25d40b580f602d491a83d9206902d603d87dd06760c5c3458c57035a02d48f3903323be3cfa345d10f2065032e03d802101961a2c59fc1c125aa06848d9820d034e28de0c181688d1701ec9238a3717ce060c91a83d907aa411c81e8cb519722cfc62b92610b9e0eb42fe868b035206ac1ae86c325ca0e2a51bc07b0b5216ac2d68d0d246a)) (q (ReplayFast.packedGroup 6 0x1aec32e8d3f0ca61abc24e844b087234d2225c76106160c142208485044a2a22222c06b1a8217141a885c30ec21d7c3ae8b21066a1eb467e834d093a03e469a865703b61104340841b93aa34fa07cc75f0eba10e45e2845d226a34f2035c3510ec21d7c3ae85a30b321644370841b003e01ac371871101f2112c39783c91642149c222838b16b234f2222c7610b4616641e485911642149c00f875f0eb611742228c430d5e2c7c34783271a211cbe8ca88d30e5e117418e89d71272127421c838b1a6924e600f87610ebe1d6c5a7868f128610f450648d38dc216642c8852713ae1cbe1c58d3c88971d843af85a30b3216445af8b25153a14b41e69101079103e6035841b003e1b9437087610ebe03e43b18ae281f301ac20d801f0dc61b842cc8591060a0bf407c80df0a5a0a4c54844158e5a358a07cc35108360ea40358335003e03e42b18415003e27c467e44158b860d4420d83a900d60cd400f80f90e5e260c42387110ebe1d742cf8599075a0edc3d68d3d17a20c5c0ed864d004a1a048f3849681f30d441d4806b066a211c46984cf082a1c543a887bb01f2450c22548d396f20eb45bd484791a63222225c5990dc216441a8841b003e01ac37187150e2e112c29387110b861d7c3ae8847075a1eb469e86510d02310c1a648478b321644293801f0ec21d7c3ae875b19fa343c1d986510d02046462186af12721a3c4c1444b87521d8449d833502320edc1d98cfc81f301ac38a84cf0ea210543b485cb0bf60ea4388841b003e1b8c37083510ec2167c2cc8591108e03e4293833513061a3c25d8b4e81f301ac1d4841b003e1b8c1a88761089603e419a89830d221e9c552444b875201ac388841b003e1b8c37286e106a21d843af875d15220cd44c1868f15aa112c621868115a20c7c6874847900e208400f86e10b32164434686c705d6094439f8605108e149c18d86552315211e3b089c5146a0584544406b88361b843b0875d0b32164418282fd00d6149c5b089ed115d01ae3ae875f0ec2106c5b5884706a2170c560806b0b6a19442fe83a9066a260c35d8d3d075a343a035c5af0eba1d8420d86e1060a0bf403588af851e2b92035c75d0ec2106c42385b50dc217cc2e183510ebe2dac560859105fa27b45b085fd0bfe0ea40d38ae7069a0d2c62184030c4a1a040a68af913a601ac4dd805d115d2b9e2e18c650f412b063ae87610dc20d443af875b03b61954357876315ca27b45b08c4318f21e8220dc41b15ce171431a85f70e2217d461886e50dc62d94370830505fa0a3c370875f0b4616642c88ac118660f244eb852698631b842d185990b220c1417e80ef07922d944eb828f0a4e30c25b2ca3d1ac52b9e20d85c50dc20d443af875d0b4616642c88ae70c6a17e459583c918f231842938b6509fa2d9c6a64c6188ba168c2cc875d0ebe2cac1e489d70cc6358c5b3c7610eb60e241c583d113da28cc3174ae78c6a180c1d483ad066a342c51ecae7140b1d843ad81a1140a0e3220dc41b128b33f4262c3611745106e5bd85c508361b841a8875f0eb61d442d185990b2231ec2fb87150e2e1c442fa8c611a7a28f407789d718f20f3469a852708ba00c40268b67128a140427a81190876450c26287ba98f7171437083510ebe1d742cc859118f211743318d3d13ae149c5b289ed066a0ea430181a702de08341048cdc98f30c5419b4c618dc61c4469e89d71a6a495c8ca4c5f8502069262ec6530975315e6668a0b1add2ca63ae875b16512bfe1b08c4c93bb1d843af8aff13ba171c57e4c4782f21ac2621c5990b22110429349ff9552354a4fec1831dfd275635d8d3c901b275440689ed13fd27563b0875f0eba27f44f686e315ca2ba42e389d493fb1d745488c330b8e27f437289ce98671d7c3ae8b650dca2b72618c75f0eb62d9c4f68aea96170c3c17e817f03ad2c263ae875b156a2c2c3728b0898030ff40088c00985335541a98d2697fb1d843ad830f05fa075c0ea83fd0c51037618282fd01b92c1e6ae8ac51a8a29cc21d875f0eb612748c389c681bb0374583828c8d2f1aec34b4ac58cae2b125f8c43f1a892fbe3b0875b07ea18a25f5c3a906452f9e0be8cce97b7167c2cc844109292f162348438977f27b40d24a2d8ec21d745164b978ef618245644b49a3aa1eea59fc7c30f1d297664e83888f5f1ebc3b0875f0eb62972537c60714dd2b9e4f681a294e735142348d5694d311a42398c28949300b41d349999332292252cccef04fe32824ccc7610eb6266452849c38d561e9a4d0cd510e5a354a4ccc607149924be6ae872d1ab123460e281c117e11fc60e081a08f9b13a413687068f5f1dec3b0875f0eb629b43038a728f5b34e468a835319f91e966988d1306a63572384c7610eb629a43bd8a550c0e296234ac28104151a4e0e089c2893f1abc12142f18c4e1d3a0abc1570fca1f8c3b38781010e0bc4069412d825a04c415b80c288670aec0d94195832a05fa1eec1f50c8d0f6e4d080e1125d08b626e84d5228d036631a8600816b02d4010807b0fba08b40d081a5035a03641d5c00b1b7d036618d92851cdd02d6010807b01b21f641ec83e1016a17040d081a7035a05ac0c18f610b82391c1d540b580f600843028383086601ec06c85c10342069c0b58183016a05dc8f18c6524a102d606c807b034206b40d287d907c2) (q (ReplayFast.packedGroup 6 0x1a4a400c8d3070a0d1207dc7610ebe1d745788af515e6106c32e85c7143a03ec53f47ad8b3e168c2e18377061e0c1417e8d0f075a106c50e81b3119629641468ab082e7167c2d185c306ee16440b98d0f075a12e457741738b3e168c2e1837702e634748fd8cfa82e70d140b98b8b1a0505ce3af875d087e10ec1c28af50cb62bca07cc06b0b861d843ae85a30b3e166407c817313ae0f241bb841b0d2717e42fd8b0c88371d843ae8af10bee2bd20b9c75f00d6315407c841b0eb6167c2c890ef00d6315407c841b0ebe1d740b98680888f128c21d4173883611742e187610eba168c2cf85910d2610140b987090c6a111c59e8af70bf60ddc1948b168e1335344fd843a888f167c2cc83d919b621cc54d849682e716642c8830505fa149c147844716260f640b946938ec21d6c2cc8591060a0bf434983d10c5e291c0da85ed0a4e0a3c0d2870913da2d9c397c5f915211c266a989f508751a4e22385ed1651111e2c8859f096e1d843ae830505fa0a3c1c485f90bf60e345ab8ae513da27d220dc7610eba1d6c2cf8591060a0bf42d7864d0c9e194425b828f083618a431583d1036a0e241c681a50bf217ec4f689f516ad106e2cc85910a4e170c2d18405162605cc31a83d9247e2b244fa41738b22167c25b841a81f301ac3b0875b0b46167c2cc8591060a0bf407c85af0c9a193c32884b70a4e0a3c0d081b50c5610140b9841b93f6281c6b440f998aa01ac3af875d0d0203e418d89d70b6a1d743ad85a30b2206840d181b504da106c20285f302e61c1c6858447255d106e3b0875b0bda28f4317844b179103e63af875d0d02117462a806b0ec21d6c07c8a3d0342068c50281b504da13a4317870707a234c41c4834508961eb44fa40f98ebe1d74340845d18aa01ac2d18591080a05cc6a681a304da03e468583ad064103e63af875d0d0211743ad83150b6a17cc07c843c82e7170c2d1859f034206d41bf870881f705844ec40f1836a070439740b58d1e0d12035c7610eb6168c2c8806b016a03c42f6862b0c5206d41e88407222a106c40040f180d603c42d18591080a05cc05a80fb0f5e06d43b0875f0eba18d45b592510bf606820b9c06b1a4e0d645d840fb9a2a0d645d140b5927201ae1a8806b016a03ec8f58d4081f70ea419a844a816b0d4405a87610eb617b4315834d093a291c1e881b502e6106c1ab8d34816b05cc05a8d4d12860d441a583d1069a12748878a5d1a1502d607883510c6a452405a91970b9e06d40c1817d01f6060c0da869281f71d7c3ad830b05fa03ec667494386a203c469d91490c6a465c2e781b50382060c397c17d197d05ce32b87cd01e20d4439780b500f634ea05ac63522920d348cb85cf093a06d40c1869d02fa05cc65f910f01691cbe32b87cd03b61cbc31a8d648f9b0c5c8a5472f862e195c0ed80f106a2173c2da81830bda35948a49197036a07045f34625955e3022222c1b508371d743ad81a50f9a0e321abc75d0eb60694143c7cd087d03e6274870681e303c42e285cb00d631cc3af875b06160bf407c80fb8ca6446207cc5c30ec20c3c18582fd048227340cd89c881e30d5c1a8834b07a20c5c07c84e900d6168c2c880f1036a0a1c20486250b6a03ec6a08cf30ca6106a07dc75d0eb603ec383826d034903ee1a880fa850f03c40da835706a20d2c1e8806b08060a1c6a087d91ad10a1e3ae80f909d21d6c383826d146603c61ab83510696168c2c8828701e21022143c35706a20d2c1e8806b0ec21d6c31585ed1a8203ee5dc836107122ef468940f186ae06041a8834b07a20d3418b80f909d201ac3af875d0eb6168c187830b060a100c143870704da270c3d381db088a00a48f380f3000e03ec03780930e5e05bc078822507521a0422e8389155234d2397c181044e0d448e9833504162bfc5ca4443804606ca143c3170ea235045c185f31ad216d43ec86ab050e35ca1abc5c30ebe1d6c2cf859106ae24e432986af088612e44eb87a0888724e43ad83570ca61d7c357859f0b2212e43af875b06ae24e432986b10eba03e42748707060a31b4221814b22b9110e1ab875b0ebe24e432986af088631442d1859112721d6c3ae80f909d20d5c32987030bda10142e585c506a20d4c1ac8ba30ec21d744a1872f070a2cf44f7865d0bf62a1c0b08a2a8e5f1d8458b83350e5d250e2d1859907520f341e4801124d62e1c604493980d634c41ac8bb88f5b275c4ff43578b8a007c03583510b860d5c3d28d73232a1aec347845d1ade275c21d8d5286af03e427485c5003e1d743ad870704da0d5c32787ad0d761a44267c20b19dd0d5e3ae80f909d21d6c383826d0b8a007c3af87030f5a1aec34883571a561a0c106820519b50d5e2f687ad06b20d5c2e286c301f2133c1a885c312720cd43d04939803e156c3a883a912722dec69d85fd186a180439b853305521ef249cc38907b22ec23d6d1371a5911163ae875b0b321644182852922ba1c1a07cc5c500d60d442e184450bfa0ea419a844b01f20e341e8834b0f4103e62e1835107520cd43b0875d16c21eb467e831f168e0d3424e844101f234d2222c351088a0ea42fd8335128a234e1d681a1071a28143bd8d0a8e5f0f64685444b9a820eb46894445871601ac6a085c506a2168c2cc84450792465422e844b1a7a275c21e8d34889711743af875b0cb2) (ReplayFast.packedGroup 6 0x1cc4047875d0ebe1d845b5859f0b32170424a8b47035206ac66b853709961d4423483b5063e2e043de82550ba1227640080b9073a18d400f872d011e1d843ae859f0b3216fc2e0849522462d1a400c0b9073a18d400f872d0e2220042df8d6a900318d400f86e310010e762dd839c8d2700743b0875d14de29921cec0b90b561d7c3ad839d0cb20e643968d590d5e12744d18ce8873b16fc6ab437d81721a4c1ce80b9011e1a4c00f8635003a1c4444e85ab0eb61d7c1be86af093a16dc4d18cee913b35142db8d4e8d27023c05c86930b76351431a85ff10971c442df8d4e9093047404a80c48d270df434980b910021b8c30148018b561d6c3af91270d5d1a4e05c85ab0eb61d7c1be86af093a16a41d48a8f0dc21d74187830505fa0e940168027052606cc3e389ed11390df605c837d093e1cb42df8d6b0e2216ec6ac86350bfd127e00f85f500390df61be872d0b760e762df8399803e007431a8b1486fb03646ac86030b6e1c446b540b9811e16ac2d4875d0eb602e4381839906fa35ca1ccc5ab0eb61d7c357849d0172023c3ad875d0b5616a43818d530b8216fc6898c811add0df66a987610ebe167c2cc85c10b7e16ec68984951ade357423486350d762d1205cc08f0b5616a43ae875b0b32164418282fd0172449429540b9817231ca197c5a901b904d60158076817316ac2d4875d0eb627e2047c49f011e02e41be8a3b0b522b1405c837d18e60bf41828293065e04d4400875b061e00742fa85f70e2203bc50d838f036601342df87d1194103ce0e281a481730cbc09a808f100216a4562830505fa1a4c14980f3071e02e41bec37d050a30e21bec5a9158a31ca05cc01f0ec21d7c3ae85a30b3e2b945718abf0bf6285c0b185c10b7e16ec0b38a7b0cba35bc6ab872d017235ac0ed837681e716a456282fd060a04d43498293003e0b4c3b0875d0b3203cc1be8097023604bc5728adb12421b8c0718ca881e716a456282fd060a04d43498293003e023c30288010ec20c3c0ed83f703b203cc0e28a2d149a0e64535437d8b56116c2d48ac505fa0c1414984350706167c2c884bf0d1a046c00f87610eba2b9453a8ada865f164417e832f06fa21241ce85a9158a1d843ae89bb109614844d886e318e5212e3b0875d13760c1417e829319521b944c84849865e023c302849f0b76212224fc49f0d2716a4562830505fa00b42908099051e042224fc59105fa0e721bec32f011e1814400859105fa007c00e85f501de0e3c1c9837d073b05345ea814886fb007c00e85f501de17dc3ad830f060a255c0d9804d0b76212404c8100865f16a4562875b0b220c1417e80df02920a4c197811b132d0cbe2d48ac505fa0c1406f82930b22052404787610eba0cbc4dd89910dca31ca197c609128e31ca079cc1518221cb400f801d0c6a1c4460285b71819023e4008939011e2004197839d0b5203cc1888ac5086a0df43498bfd1096058c2d685ab0ebe1d6c18582fd000e05fc226849e909716b42cc830500aa4434097469385fa0c1414980590b521d843ad85a30c5646343498d6886fb16a407983111095023e2d480f306222b1418282fd11aa0a4c08d830f060a168c02c808f0b3204c4187830503662f0c0d688a4865f16a4079831110022b142d5875f0eb6167c2c883a50002116c63483f5128612fa188c02d0a420e92079c801065e03cc02c893881e716ac400838f01320e4c2d683110b220bf40a6837d01e60402197c5a9158a16ac3af875b065e250e35882270236082c62448d592722002197c8d50b2220041c785ab0b3e166425f845b08a6025c19785bf093524e663483fd17c923562d48bef18d121ce3718996900316a456285ad060a0bf43f682930b8220042d485ad0fda212e562811a90030bf42d485ad148e1d843ad85a30b3e0c3c439884b03b200ac1d38007089a46b41bc88010b761e82400c801156d233e2dd838090e716a45238c688d271a4c3af875d0b7e16ec6b188d51aa9212e51c899890032acc3038aba8f5b009c1e083a2865b17e442540f98c0a168c2cc85910706101407c832d07b245a42e08b350f590cb6302838301f2168c2c884050c6a170c3b0875f0eba2cf459d865b0cba2cc4543832d02ca276a349cd6503b635320b9c71b0f7903ee2e185a30b3e315407d80f90d262004439875b0ec218a42f6862f036a233c00881731829233e3ad87610c5217b431781b503a205cc467480181f631542e183d1108a168c2cf88008d2703ec2e185a30b3e1a4c439c3a910030dfc19a469381f231543b0875b0d2618a42f68b671a611a4e5e48c54888b1d843ad83b30d262f7c2f684450c551a4e6328a3c82e72efc1c540f98b46164420280f901f6315403585c30ec2167c1bf8335075205cc3498b3682e71d843ae8aed1a4e2c340b98af68f5b1d843ae8aed1a4e2c9c58b81738e221dec92891bc81f3170c2d1859f06fe03e407d8c55177a05cc69546938c6a0f6457b41738ec21d6c1c483d107b2358c5b386290bda35ba07dcc5501f201ac2e187610ebe168c2cf859907920ddc0b9849d01f6343c1d68af101de2bcc31a868f1ac635ac5e4919081f7168c2cc83c90b3e170c1bb80fb0d261d743ad88d309d2068c13689ed0e0e112a0b9c06b0b4616641e4859f0b860ddc07c8c5502e61eb407d83ad19f62004349c7610eba)))) (q (q (ReplayFast.packedGroup 6 0x2a44465811b0bea2b7a20dc38b18a90f5604783a9245e0f541da828119c90f5662a80fb238210e21dac1a30bf61bb207dd0ed011e03ec6318a7718810df64688624863f49840c180f982fe089c32040b395be038449f408f811e03e4059875b0b521d843ae85ab063e1c146a0862b036a317c66e431f8eb616a4136876101660aa6519862a82cb025c89e40f98b8203e404785a90eb61d84059862907a216ac594844b02ca0aa43ae849f13e20c7c5b085f914790c7e1d68165011e140c27e88471196340a154c08f0b5a16642c88a9d234214b212ac5f90f8d059607c80b50b721d6c2d48761016618a41e883b3088a2f6207cc75b0b521d848f980b2816b0c3c185830505fa0ecc1d68bcc8167168c2cf80b5016617642e083808167023c0598d3b016a060c2e085bb19fa34e431a84c50ba102ce2dd80b28173181c1c440b38b7e02d404785a30b3217048b48165016635546ab8d07075a0c7c07783d504aa0df2059c0b502ca168c047859922d2058c2e083b50166342c1d683d501f2171405c40f98ebe1d7459585f7144902ce1da80b502ca168c047859922d2058c2e085ad0ec21d7c3ae859f0b220c3c185830505fa18d407c834b08120f541d683b305522f345468b6b0046197c0038055168e02cc24d43d58ec21d7c3ae8b27164a197454043b58b46023c2cc91690b82358c3b08d0f176618d41d6836115e10e7627f843c86fb0ed449741e3a3021f8a078c469064902d604785bb0b7e170405a81e31a7218d40788d391a7a33f43b0875f0eba168c2cf859916d6280435d83771a7e076c69a849508d22d1a078c08f0b8233f42d1859922d216fc69e85bb1a7218d41be85ab0b521d743ad85fb0e223504382826d01e2067a1bec7610ebe0df459289e70cb6172c19041e38b46023c2cc91690b7616fc2e080b50b5616a43b0875f0eba1d6c0f18d571a0e0eb4077831f04aa35643968d5d0e060ed45938b25073a1a3c5ed8b1e876b1d6c3ae85ab0b521c0c2748607070d0c7e04785bb173e0e2212ac5ab0eb61d7c357849d0b8216ec68385bf03b63514539843a83c716fc2e0808f0ec21d7c3ae85990b2218d40f183ad1a1e03e41548b6b0d76260c0ed82551a06344c29384fd16c10aa61d685c10b7e343c04785ab0b521d743ad85fb0e22112c38184e911a509563ad875d0b5216ac38184e90ebe1abc0ed849d087e340a0f1c635003e168c047859922d216ec2df85c10b561d843af875b0ea2167c1be8b2513ce09542e58af106ee0c7c5c083b51632132c29c81e31ad61b1c357880721ca2c5c2b183d50ed1078e12a872d0e6e036415481e30a190ed6687845d06410c7e3b0875f164a167c2cc86bb073a196c24a81db0642344205ac08f0b5616a43af875d0eb6168c2cc8d3b016a355418f8d650d5e17042df91691a16358c1d6837d0e2235a4381870517b609b41ce85f703450e763b0875f164a196c58c437d8ec21d7c3ae8b2713d6171c595432f804a047402a431f8b8202d46aa808f1a761d843af875d0b46166468583c9075a16fc6b186bb165627a459285f70b92289419081670cc22a0a05cc41b143902d62dc8d0b0ec21d7c2f58351011e2e2c69d408f816a0c7c05c808f0b5616a43ae875b0b3e16642e085bf0b76058c24a837d076a1c0c19784e9073a342c8968d62873b168c2cf859117de0ddc25b839d1482277a1cecb071a0d0df62d480b9063e02d42e085bf0b76058c2cc859f011e12542d587610eb6168c2c8839d17de18a41fe837706fa12dc52089df166634821dac5a30b3e35a46898d6f1aba2fbc23483770f4a27721cec7610ebe1d746858d631aaa11a43888b471696171c4f940b58b8216a405a8bef01720c7c1ce85bf1a1632046b1439d816a168c2cf849d069a170446740b5811e16ac1be8a41063e02d42d585a90ec21d6c05c8d270c5606d43ae81a504da1c142e085bf1a6233ec69589ed178902d618f80b90b5616a43b0875f0eb60e7431580b50d5e037424e8ced134635a205ac0b90b521d843ad839d0c56023c05a831f0b3e164425b89fb076a28bc2fa8a210a6e16e42db8d0b2252358a29bc75f14621d845178d55153e171450f43b58ec2168c2cf85f70b8216ec1bb8d0b18522c0a1cec0b5063e023c2d587610b46167c2cc837d22ee0e7425185f70b8216fc2dd8377092a448c4e391a715f90e7605a91770bee1d842c8859f011e16ac2d4837d096e17ec58f801f0eba1d6c1ce862907fa0e3c3818b4f00221b8c60a439d817231a205ac08f0eba168c2cf8599016a17042df85bb1a0e0ddc24a8a730f422c021bec75f0eb6167c2c890ee816b16a43b0875b0b860df41ce86290c560f442d48bfd0b860c7c04785a30b3e16642e085bf092a0ddc05a85c30f4102d600e85ab0ebe1d743ad8b11160202d42e39123188e278a1cec31f0172023c3ae85a30b3e16642e085bf1a1612541bb8d63185211a4580437d8b861d843ae85a30b3e17041bb87a116190c7e04785a9017235345f78d1d0eb61d8460086288173023c05c831f10960c7c047837d0c6a16ec6a2437d81720c7c04785bf1a9e1b841be81a70b521d843ae859f0b321644187830b060a0bf42fe83a9035a2f4c01385c1074a015424a8d030a5604745348b46863f16fc05c837d10020e7431a85fd0b5622743ad875f0d5e12744d1801f0e66) (q (ReplayFast.packedGroup 6 0xa3c32a81db0ec21d74187830b15ca29dc0eb8241149e2a543048b3887cb076c63980b10ec21d74187830505fa35341f2864d1a9e0a3c672871105022b94304841b149e351453b81d683b7007400f8c73093e076c2fb8ce5050229dc873819e83b70074639871103b5127e0588c73093e35546a286510731127e00f80b118e6106c328801d003e18d421cc7111ac5105e3968cf087cb26846a6432d816626d212acd65140633b2124c0e31249076e058865118d905de5278a510dc6292a058c03f0632023c2da80b1007e17bc63981770e22358c676875f011e1d74341820d089a31ca0bbc0b1007e17bc6398ced05020c1417e828f02ee1bb43ae8c73050228643af8ae90ec22b9400e803f0bde2dfc047875109d2156c0ed8ac30a62105c124880d0c7a05843418a7d033e358c108821305a21b143de42498eba1d84572801d007e17bc5bf808f0ebe35542f28a7702c22744664868314fa293c0db8d630422084c168914083b70ea43014177807e023c3b0875d0b46167c0d381770bde33b414087d3035205ac0ed8ae5065a0e441ca83c112622b7c6858559049229dc5d88d5507020d8455c42498eba1d845728411007e17bc1c1830f061627445278aaf03360f942e186d883b700fc3b085f70bf6007c55f86e3072a2a420bbc03f0632023c2da40b1807e0c6404785b518e602c44f6803f060a0bf40bb86e3003e03bc2fb8391051e28e40cf417798e602c44f68605007e0c3c17e81db0492075c0bb839113a6069c0cf424983b631cc05889ed0ec21d7421c8255049110e663980b113da023c3b0875f0eba1d6c18282fd0d62089c1478a4f15ca05e431a85e5041633a212ac01d0c6a29dc49742498ec62b920edcc73003a02c44f687610eba0c1417e8609115d05de5048692816331cc0ed8711003a1cb418282fd051e1d7c3ad8a710502046c67886af0d62127405886350c1233a404787610ebe17940c18c730502089c0bb8a77195902c6639803f0632023c54885210b6a33941ca8bc5087202c466b41db860a0bf41478c73011e1d7c3ae875b03b61abc1248683041a0954678844d8502082212ac75b0ebe1abc302803f0632023c187830b05fa1e2c39680ef04aa09040eb8a3f07b70e442da4255807e0c64047875b0b6a0e54570828114ee33a20edc08f0ebe1d740ed82490d021a0c22e820d18e611341ed828104a90f6e2cf859119e2335c3c589d707b633a2226cc73011e1d843af8255050233c43c5872d19d2127c92a85e287b701e425b425598e6299c1048cf0849331cc6b591c914cd076e3af875b0d62089c0ed91c9099d076e3af875b0d620bf4185823f0ebe023c3ae868108ba1d6c358849d060a0bf41478c73007e0c642da824903b609541cd839501de2e5c53b8bf10c6a28b40bc816b034e067c63982810876339212aca910c6a2a6c53b82551a89092604785a30b3e164425c89d7088220f41bb87a1161103ee2e882490c0102d61d391ad00d713a4893403f80d631cc05a8c55099611343978c69007e0f6c26287a517c900fe226872f18d203ec62a830f05fa0ecc1d68bc3189a008c03c877317ca076463183e10c6a00fa1edc0b5099611343978c6918aa168c2c8830f05fa0f6c0118be5081207641f081c514b50f6e2c882fd016a132c22681490b320c1409883da889b31542d185990b220c3c18282fd004a00a41e68bc30366053457c8be50766176205acc55011e168c2cf859910020f345e1844d0766026404a8c5b0bd60ce424c80b5108917ae60c8c5b01de1d7c2cf8599092e313489c846b093a2c6c2f5868f18dd212e048804e908f11b421e48019002113662a80fb06160bf4505844d188246b42f583d118de090c0c081b50fb201ea422c02118dd200662a80fb062e232c3b28c5b1832008463785eb016a12748c18c6c8f9b159c16991a88c4b0b4c39e45eb8ebe1d6c8c3444d8eba1d6c2cc8591060a0bf4312844d0bd51e961f088448f1f181c887477381f60c5c2d18591170e468439784088e6f1d843af875d154e2aac2fb8a0e8e6724ac4ce80e1157917ae3ae875b060a0bf42f545238132148c08043db861e0c140d985a30b320f343ae875b21ea1c1c27487370e661d843ae877311221d843ae83db0bee267c070892c8ee7284c47e80e1129d1cde62a877307151cce62a83b317851cc646c895101ca2532397c0fb011e1d743ad85990b220c1417e87cd0cae189629485eb851a1c1a2ecc1ad0b97253c44285c980be0e22262c5a30b3213141e64537836605ba265d18f01f513165c383c88897046423b87670f1d106e31a8d4c87ab2ed40058cce81df127c077406b80d629dc1ea806b18aa023c3b0875f2442178a1eac06b01f601e45cd800b19650956615875d06160c1467480b51aae08943888215151508161ea8386816b023c3af875d128102c6047922e80d7318c62a80b109d227b4047806b0dc20c3c18581a5034606d40d38763101a060c2e8819b02de06041068227040a17e49308b6719d902c662a86e10b321644058852d0a4e106c12a88cb0169095605886e101f6315420d838d07a246b462183a9011e0ce2058cc55071602c412a8c54888b0e341eac3d1224e46b212ac3b511a609b439740b1883602c413683b481630c3c20d83a907aa0c140d9875d1522095405843d588360f54370875d0ec6) (ReplayFast.packedGroup 6 0x96400e46c18b8205b2349c381069915162a2872684bb09740bf46918b7e240a347c4e30d5d191627184df066d18fe383870d0c9e1ca230cc62903eb18c40fa919e8bff15a404784d709aa0cda2fec0b10ae20cdc26a808e8bd7170461183a5066a13742b585410846023a2ecc34b235a11862b484608b9f0ebc19145a78e2219a22d1cb490e39167e27e843c8267154409945998a9a04ca2c8c16f04c205aa2c3c3610645145e0e881808a1b419c1aa905a89eb152404744e782d60ad40b644d9856e05ba267c6b10d6e136436f44cb8aee1d32262c35506450bc62bb82f0896f0d4c192449f857a01e2232c51f24e5118626b80b488730efc1b5808e88370b640a644178af215ec318440d83ee0abc03c43e5832617a21eac4951396125a1e9c28f01fd051e2ba8146873313541bec571011d0d5e315863123de05f21a2c51f07490cf615d812e862700ac2f883a4861f136436e430b8b0616142c386e5058e1432182c2690f7d0946128865d0d8d0bf62b982e10d5a1d2a154c2bd0e4d0a5e30c8646852b467c32382878e4e17b409fc13f0e51095627386de846319bc15c85b50bda1c9a10bc5430a9211620edc05500a207e4048411b818a03041319150803b00741e940ef803a496a06ec01d2555036e00e8516816f00745b640b5803a1032058c01d042d02b600e8bce811f00742d34079803a0c4a01fc29505ea0a5a00fc4a30689007600e80b10c9e01e404787610ebe02b400f8a111aad007e00e80b10c9e076c03c8d63007e17c43ae875b060a0bf406c83a9003e1c1c1d2802d0519007e08d803f003a17c406e80b10c9e076c03c8d630c6a007c6778d6b09d2149421f8a5914ad02b600e80b10c9e01e4677803f0be203746b581db1ac6023c0d3816f041a02b405a8d570c6a007c3488206816b0c2c182801d0162193c0d3808f00f206b45ee816f044a00fc01386e1063229dc8f38c56815b023c0d3801d0162193c03c816b030600fc2f880dd1ad633bc18582fd015a355c53b8ccd048208cc39b40ad803a02c432781db00f2358c31a85ce80f301e401f801d0be203743d3407983b61d843af8079016e036c35d80ad0c6a19145368183161502b605b80db0d7602b408d803f003a17c456280dd03b61b842cf859116fe02d425b870913ee118423287e90d2e10fc31d855b1a1102b60ed803f003a17c406e87610ebe2ff453680ad1485036e01f801d0be203740ed8d65232e0f4406d8ccf1546292450540db87a2046c01f801d0be203740ed8d65016a34b41f18c1100560e9c0bf84e9030610fc19e9260816f06d405b8181046102de0da81810d7606d40ed803f003a17c41be802b016e0fdc3d783a71546332205bc11b007e00742f88ac501ba076c2cf8591096e45c425187e915b202b631a8b3880f300fc00e85f1158a03740ed808f0ec21d7c07780b706fa036c2f1835104aa33243bd8079197627841a2407983b6046c01f801d0be20df4118825519921dec015807907ee45bc1d380ad09d22f1212ac03f0056076c00e85f11546070400983a707ee349a118c1db007e00742f880dd145102de077803f003a17c406e80b707a903be08d803f003a17c456280dd0eba1d6c2cf859114ee33a405a84b7138e0a1c07740b583b6046c01f801d0be20c3c17e818103b200ac1fb80b4816f00fc00e85f1158a037408d875d0b3e16445fe863f093a12dc1188ce9198a02dc21d92d50cc22912118c11b011e1d843af85e500f2060c6408cd7236632ca0edc01d224200fc1fe823103b62fca118c03f003a17c45f781db0022336a0edc03f003a1d743ad85f10ec218ac0da811b01ba069413687070a4a2fbc13f8357194a128c642411b807e00742f88ac518b503be3af875d041210ec32f8afa816300fc00e85f10eba1d6c18282fd0e061c14292828c803b03bc6398281007e02c42d7801d148e0ff45f78b2d19b503be05885af0ec21d6c154801d816231cc3af875b0ea20c3c18282fd03b6046c00f801d0732193414783e516fe359467680ef0bee1c5c38a828122162bac50d8cc90366012c53b889b1aaa07b420f820b04aa1b04361823109ea1ef21f2c11b003e18d41f28417239a31cc53b81c1050232b220bcc7303b6046c00e801f07ca1c5438b85f701de0c1417e828f0eb60c3c50d86ef0366012c0268501038a00c444d844b124d0f9608d801d003e17dc0d0439998e6046c00e8439003e0f942fb83990342070453b8ccc87cb046c00e871118e5046e0ed80b107ca1934639811b0e2233bc37186e50ebe1d6c21f849d14c110561d483d10745046e08d849d082e31cc4f6843f03b5046e01f80b1082e046c01684150b5e106c8e686350bfa17fc1d483a307a206748cb441b87ca1d6c3af86b505fa0c2c53b823e882f105418282fd07ca0a3c0ed8435007e023c3b0875f0eba0c3c57286090c0e18d45278acb03ae07641fb841702f2179463144178ebe1d6c2cf85911609105618282fd01620f94147864d03b631cc3af875d1ac633b4388828115d21d7c3ad820b044e1ad4104849d0cbe10ea1f2cc6918e61cb4637419f8502067a0edc0b118e6076c1f286510caa105c20a8d6a882f076c05883e50caa31cc20b8281060a0bf414787610ebe1d743888ae915ca106c24f8d650d76355224fc635125d105e20b8cec88370c1417e80b107ca))) (q (ReplayFast.packedGroup 6 0x218c5db801b003224a42f088f882af00645db40838e1e16842c9830905f6020c3a7874b0db617b4327870a81070a7c3aa815902b623b4162815f10c60cb4040814f0b4a0c3434686a51222092c63887410c8e24ec0f6827f0f661eac11b40818b260bec37080830e96055c35286a301020a140ac815d0b360c0c370872702be053c0ad85a5061a263c44b8adf123e23345698a930eaa14fc15584c70ac2092c165871118d61b348cf8adb03da107c3de40818dc2164c17d874b0d1a1d342cd83030e4e05640a784f10a0213ec13982ef04921d5404080e30bba263426387e30faa1292040c75502b2057c0a7815b11c22164487891d04960b2c26384a50fae44cc38b87870f661ee404080d084e705640ad871282af020c2cd83030dc21c9c0ac815b02ae09cc389c0e701ca1b9c47942738dc2164c17d874b0d1a1d340af815b0eda09cc38985dd01c6216420f84131242186c48c471385de134c12b859b06061b8439382490eaa13ec278815f029e056c2d2830d02ee1da42e18807233e1b1c38987bd0e7e038c42c81ed12411cfe0af815910de07b44c842738b360c0c370872704920bbc2c982fb0e9a1d2c346873f04e51db60ac815b1326038c491424982b2056c124473f82be056c2ee80e3059e2164483841f0c3a24822eec15f02b221bc20f84131322186c4c442ef82b2056c0ae88b701c622f2139c2eb05de13ec278814f09a61da440385dc82af1b842c982fb01061d2c346859b06061c9c0af8159029e1694186815d02ae467c3e38273131e225c56f88cd15ba2b6c3aa82ab04ae134c0f6873f04ee1e1c5a9813704fb11dc08680ce84e7057c0ac814f04e609f419680e1136626d443b876d13611f1e0af814f02b6057448f893f127a218c45c893b04e609f43b6c75504ae134c0f68b530e7f20242eec7110d8d055e370859305f6020c3a5868d0e9a166c181872702b2056c2e18157050609cc13e85dd0e7e24f407089b28e7f0cb4346815f029e056c3ab825709a61b243fe880510121eac3e18b530e7e05dc3b680e10aca15844318933126e08dc0ef86270d5a24123b6c60502be056443b878b03be26c430e89608e7f18140af81590e2a038443b878b082626c430d89a48e2b18140af815b10c61e2c209893b0c3624ca2eec59b06061b84393815902b6130c38a893e8987038429f89b4865b05640ad815d1182038445c41778eae095c26981e30d91055e302815f02b2053c0ad815d131e225c56f891f119a2b743aa853f04ae134c3648805100e1f0c3c58adb0c362b1c2b284130ed1020e2cd83030dc21c9c0af8159029e056c2d2830d02ba1f443a9832d13be263c44b8adf123e23342b3853f0eda130c0f281ed03d2077c3e38adb139e05dc675919f0bba177c30f8add156a2b1c269801b083a017c3f281570ece043404144c382b6247c2cd83030dc21c9c56f853f055605644c7856705a60574466815f112e1d4c0a785a5061a130c5a9882310121cfc34689e315b6467c2e189e715ba176c55a841d09a21ef24f3c59b06061b843938adf02ba233426987110d95278e0a78b530ff60574466815f112e1684184841f0f161ef42e184d30dba2b72261c159131e159c169815d119a057c44b87530b420c240a782530496095c12789cf15262b7453c89e115b6107c4f186dd138e1a343538acf0e7e2b4c2618b5c93c7170c2f083b9156a1fe4268876893c3169418685dd233d1db62cd83030dc21c9c0ac815b0fa20cb44ef891f15be0aac4c7856705a6057c44b87530b4a0c34302864715b618240f6841f02ee0574466815f112e05644c7814f061a0bec0eb81d900b205045498179139e00641298087810e1d9c3b647978f661eac11c414184961e5c0a0432d82b2056c37486e50659277e0ac815b0dc60926124899493bb321c1d98bc693b70f043d683a50bfa02b419a49d98946460a4ebd19506a248fa4eac0010be2147c1a284530a92274e3ad808e8d272a848d6433d8a8e0cf2250c9a10d2502ee13180bb094127460e28612939b151c09849c98e9649bc3a7404d809a04ca4e3c2650cf21b7a4e2c1f90125270e270849493471224246808e93430d3421191ac81af035c26d84e108a526761d28421074d26662a183cc93071704242833892a315ec3a549458a8631e421485fe928716bc22d494187820e8249cc5f1056524c61b591948733108432b82170cae49cc1cc8458925f11e45b4492d88d610f2495c4b32359249e2f783a691ab0db42dc85e691a7064c2f348d183ae01ba457c15f02b60142452c7410c5122760af815900e122460af8159108b0fdc038438f82be05640ad8051071e01c241ec7110c0520363c091e890030aac38e47e986060bec14747d38b6e1b342f447bf87a201c23d7c36106a62e72130c26104b205fa3d3c36106491e960e6828c8f430c1c17f8259036605a23c5c1ed083e0ee2260c25709a603448ec8086897b13042c684bc8ef7017416781408ee70c5418c854f07911d8e12d81f102f2066a3b0c2570d8d1d7e00792c48ebb140421e475b89ba13541a64751895e46b239bc6b70d6212b436f472f8b16165c2044709835e06c403c470585c215cc356874e8bfb00ac1fb83a2866f0c5c1a385fd066a152419b46efa35a18b431785ed05f91b66325917b233d1b161a591ad09ae0e02361c17f05ba) (q (ReplayFast.packedGroup 6 0x467a043c083065a0bac043815d119a056c48f815f112e05644c780810b420c240a782f3233247a43c291d50f360a444e780190e022b3c0f286df0b860632148c083065a0bac043808105210cb641f8159131e056c16982cb0fa209e454942eb82b6020c48f8159131e0c0c2cd82a3055629e427d80b285230574466815b123e057c44b8159131e16840a782f323321e148ea8273156a0c140f28acf099a028406742738f0a1dc426884a483cb196433a80b30a7e1c72043c15f112e07a40f689cf13c22b6a041c08102be05640a7815b065a020c070829d106a21dc043857d0b0a160c26684c709a2134c4d689af133626cc0f282370fa209cc1488b5303d207b44a584f113610a462d0815904a6093c4a589730cf20c12139c5a10612056441188150e761a3436d86590cea158211bc5a10b260c2417d86a304331b744e486da83cb056441a815b05820b1c4be82790fa1021e0ac808301c2057c43b8835053a0cb4040814f02b607944a5801903d2094c10c87d1010e26c43ac841f046e0b044be82791366171c13980890eea1e6c08a427384a607a400c810d01a61e0c3ce8114846f094c0f4801905e608dc3b88272810f057c0ac8877029e169418686470c360a5c4d2807512c2104c3bc82c316e6021a10cc32d04a6057c0ac80e110ee07a400c829d029e16941868753058e08dc5a982f3021a208c3b880890afe107c39e89b10c0a191a0f2c159010603840af8877106a0cb4040814f02b60c0c2cd821903ca0bac1258257049e25f44d9897313c226c420f82790fa20a4434686a7135e157c39d88210ed2130c27dc6770e510a460ac815b01c220d413c87d102be21dc20f829d0b420c240a782910dba4a9426189b50e0e170c32c8d710e3a204440987c30ed21cd43c542798b42164c18482fb0d4a1b744e492a483cb09e40f2424186120bec12042978b4a0c3430e864683cb020c070821902be056443b8081029e056c18185a50b360c340f281df03da25844d882970c8e13c4302861f0c3a266c4d287d10c7e10742b187270e7a130c5ae41e58106038410c815f02b221dc14e832d010216840a78b5323d20bcc40a87810ee212944cd81e512e613ec4d983050cb219dc26185618e3a26d227dc08301c205640f28973065a057c43b814f04320a748f4878105e61dc4252899b09e226c45a988150606166c27d87290cfe14e44d641e5829e020c0708219053a47a43c0832d013e079406945398142005c06944fb81060a74070808102b2056c26189b50e3a19742fb897302c21cc2278c5a5061a177c8cf44a580361074178c0d304e70434044421982b21d643ab89b113c226ca0f2c08302b20384196815f002e21da041c32d02be05640a7815b0606166c0ae88ed10c60b14041893f0e5219640f286770cea243406389350532093c05184cd16ea08dc47c89e1127607b48f4916d043108de00c81e9101a034a0f2c59b0606056c041893f0e4e1ca4327815911da0b14416832d0b4a0c3449e825709a607948cf893b046e1bcc1398299121a19f42da427382b6057c43181ed09a6095c3ab8659029e2d4c3d982f310122c743b886cb0ec21714494827302b6056447685a10b4a15942b08933126e0d1c1bf427385f61a340ad815f10c60564476877b1212068417881ad1266017c23b423782b6057c431830d0b4a020c49f832d127a095c26981e5233e24ec0f687570b360c0c394865902b223b41628081029e1f442b3827116a6208c404873d0c6a1b2a0f2c15b127a1d5c2cd83030e4e1ca432c815911da0b140af8863105a053c2d2830d0b8649bc2db86cb0c8e202449d81ed16a60a6c14c88ff23ca24320e3c59305f61bcc17489c8810705640ad88ed058a057c431832d0b4a1c3c14f8083127a095c26982370e0e09cc2e181c703ca077c0f688ff121224ec30e8cea838f1c3c38384d304ae1d540ad815f10c605644768593029e0bec5a987b310121f3c3fd87a30d921a343a786050e2a450449d861b0c3a24cc484856500be0f9c00981c684e71c3c12b84d3046e1c1c3aa815b02be218c2c9814f0b4a0c3417d919f127607b420f8b5305e620243b8878504e61b248a0868d0c0a1d3a139c70f0e0e056c18685a5233e24ec2e28929102a20240af8863083e134c12b875502b223b4040814f0bea1ccc139871d0b12196c32e813908ee4444067427389a616842c9815b0b4a166c17d87190a721d8449a868d06521d3c1e483cf06ee009c1fa8926846f1d540ad815f10c6056447680810b26053c2d2830d05f608dc3a587d10ace09cc2e1919f127607b431a8acc84e705640ad88ed0ace1d540af8863029e09cc49d81ed083e2d4c3de88090e321b2a139c15902b623b42b3875502be218c0a785a5061a191c302873d103a2084411918116a61b2c0ef871912121da430f8413126508de3aa815b02be218c0408159029e169434682370b861b243fe8809102e2d4c0f281df03da23fc484893b19d6187430287390fa108de34680810eaa056c0af8863029e1694186919f1ab624ec0f685c70bee2d4c47c88ff101209440b0890c81070a7c3aa870f02b2056c47682c502be218c19680810b420c240a785a5061a020c38387d1046e467c36e86df1ab624ec34686590c6a07b439c881b104647545a9871d049e14e44868679126908de040815b02be) (ReplayFast.packedGroup 6 0x56c089813b010e155c2ad898d046e1f4209fc15900be20c4040815b060616942cd830d0eb21d4c3aa8b8513221f444ca919f038e1ca209dc15900be056c470883101060bbc2d08309099a131c268898b131a261411b87d101661cfc09c813b0dba1b7c4e386a70cea25ac4bd8249054a027c12782cd0fed04ee059873f02b22644089815f10de0c3417d85c30bc2252400c825301121dd43b8879b0ff2062c1dc81710c0a18240eb895a827305640af886f02b623842d2859b006200d420c89868167169418680b2822705640af886f0b4a0c3420f841d13222614059c5db233d021e041815902b6017c470853502be21bc177814f0b4a0c343b487bb0b12204c3cf914304ee1e1c0438991233e27842ed8949130a07a412984a4810f020c0ac815b00be238429a815f10de0bbc04085a106120c0c2d2859b0c6607b404386590e521b7c12485c30bea17dc4c387310166262c064896b049e1edc252803108322612064c15902be21bc0648031011200640b08948819316942cd83cf0b76058419485e6816705640af886f0cc225ac0b089490032094c0c6408782b2057c437815b11c20c0c2cd8801132a1ca433a8677131625ac127853880bf020c177815f02b2053c0ad83030b360574071855d10b2017c3e887530166248420f80870e4e1ca431f86590be203243b686750cee246c48580c70a5e133405187bb184a1fac27f84748193166c18180870e4e017c31f85f10b521ca432c815f02b6020c07188590166248420f81590fa21d4c2ae82ef0b4a095c26981390276171448a80c902b6020c07180b3124215740ac805f0fa21d4c0af8859083e0bbc2698081029e1da44108a3b022504ee0a78d370d9613bc0f141398d72057c0ad88591242107c0a785a50b36170c2f186cb100e1da4064c5310a5e245c87c891a810f03240af815b0106038c42c80b31242107c0f6815900be1f443a980870aba0bbc040814f04921c1c2998d670c6a356c09c876d04ae134c3de87690e36201c365413982be056c42c8bb70036006448a85e111ed03260af815b0106038c42c80b31242107c0f6815900be1f443a980870aba0bbc04085a10612053c181859b0c0a1cf440f88210f860ee42e181370e4e0924299876909a61db406486de826f0c0c2cd85ed0c7d032632c881b23aa20840a7815b0a661c743b482a5099a242c33c891a816705640ad805f0fa21d4c043815f0106038c42c882b0aba0bbc04085a5061a191c8cf86050b86043c39e82490e0e207441088230a664604059876d13c2055c47b40b382be056c42c814f04ae134c36587690e36104c5a9891903be187c483405f810e057c0ad808301c62164415855d010216841848159029e1694186805f1242191c8cf82970c36185c0878907123201d4064824903be01742098c130eaa1d049378c0f0db6302c3b686bd0d7e05ca02fc15b0106038c41580810b42164c18482fb00be02cc09b876d18e21d0410c413782be056c0718859120e107c3ac855d05de053c26981370f722c743bd413782b60c0c2cd8533124a04e439340b38106038c0ad80870b260bec059405f810e020c071859302b60bec02f80b38e9e1d3434680b30eda04dc299892502731bcc064413781060bbc269825702be056c0718859083e07b43ac80870aba053c181859b02ee1ef43b485c7100e23dc36386590e5209248d782a502c2242a059c59305f61d3c0af815b01c6216420f81ed0eb220ac2ae82ef0612053c181859b061a09e411b890f123a092c2638c670c6a202c366872918d64b9c124405f82be056c0718859083e1d64415855d05de053c30286230c4e246402f80c901661db411b891d098e07aa059c4d3016503260ad882b0606166c299852f124a246c33687288167057c0ad8859083e07b43ac85a1029e16943b487b90ff21f241dc83e70b86171419d837f1229021e0af815b0106038c42c882b05de056417682d3026e0b3c16587d1120e243c14b827912421db420f80170981020e0ac815b0106263c0648adb010e0b4c16787d1052e292a043c15b0106247c0ac898f107e169418680c915b6191c8cf810f01660aac29f860502ba23340438add09a6095c09f815f112e02040a781390fa2159c39e882110461da45a9841303be2b1c30f8a4a82731694186864702be225c0ac898f029e0a5c30d8a4b158e077c2b284130f79044e2b3862482231ffc365410f8606166c14340c982ba020c466808715ba134c12b813f02b6247c0af889702b2263c0a783030b3607b420f80c901661c9c394813902220a8c153810f022629e450a91db003205844e74139907e0574466815f112e05644c7815b05a604dc16782cb0fa213045258a93038e00643b189ce822304e420f81ed0f7a0bcc0888785019d04e60f68138819307b426982570556032409cc13b02720bcc3b8878504f90326155853f083e07b426982570f7a162409b827708ee04340644087827e020c41f815d119a056c48f815f112e05644c780810b420c240a783030b360bac04382530496093c4e78a9314f2278413c8adb0fa2107c2b381e50e521b6c18280b30d1a2ad429f84d10f9907960ae88cd02b6247c0ac898f029e196433c8677159e02cc29d84cd0b4504fe041883f02b2263c040815b060616942cd830d0eb21d4c3aa8b8515b61f4405986f3027e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c01b815b02be0564429815d002e22d201bc15b02be0564429815d116a053c2d2859b01a21e0c3c087670fc60224298852f0062239420c88e8803302140ad808300be039c0af815901ca214c00d88ef083e07b43ac882902ba22d404085a106120c0c2d2859b006e1ca44798533053e00643e88707058e359c2fa86070c6a23944738d5b015e133426384d109a623a447588e311e20ca436d85d50d420f6c1e440af82b205740ad88b50b42053c3dc87bd102e092c12b873b11be23c434692a48033056c041805f01ce056407280af11ba166c181872911e614cc042815f10a6006c477841f03da1d640ae88b50b26053c2d282fb0e9e1d3405986530e161f942f887670bea17dc4728731079a00c40b080890032235a057c05f02b2020c07380e502b6166c181872911e60a7c299808502be214c00d88ef083e07b43ac882902ba22d42c9814f05f6093c057874f0d1a02cc3f187bd23020b0412888df04f223c2059c15b02b220a40ae88b5098e134c475823711e102be041805f01ce05640ae815b01ca22d4127859b06061ca4479829f0a6602140af8853003623bc20f81ed0eb202040a787d10e0e0b1c6b38d6d05e61ef42fa86070cc21f7c263843b0712141201bc08502b6020c02f80e702be05640728853003623bc20f81ed0eb220a40ae88b50102053c32c803711e614cc14f871d10261da426684c709a623a447588f10cf208dc46e87d1049e0c2a01bc08502b6020c02f80e702be05640728853003623bc20f81ed0eb220a40ae88b5029e0c0c2cd87270c9e00dc33b867f0cfa23c447485b504ae134c29786f30ed21f44163827105e500de2cd83030e4e02140ad808300be039c0af815901ca214c00d88ef03da1d640ae88b50102053c2d2830d05f6237414c824f015e1f4431f82c70be20bcc5a9877110461cf430488db03b2016423b8031079a06cc47280370e6102be0ad815911ba166c18187270c9e057c429841f1052057445a8593029e0bec3a786f30d1a16d4336867311d2031c478852f014605dc31a8c2e810b020c02f80e702b60564072882902ba22d42c983030b360bec2ab855b09f213dc2ac88eb0fa2239c042874f0e9a1ab4354813b11be17c42da870b0e5219ec33e88e911ba031c0518203183d02160ad808300be0394073815910520c0c2cd8085053e0a6447988dd0e52021e33e8230810b017c04180e701ca05640ad855b0fa21564473862711b60b0c302815d116a20a42ab88eb046e23c412b815f10a6006c477841f03da02040a791410b8a238c1a3817305fa34bc0c0801319a1006e041805f01ca039c0ac815b0b4a0c34323801b0ab615643e8861b11cd006e041805f01ce0394043808502b2056c41485a5061a191c8cf810f11e60a7c29987550b86057c429815d116a02042d08309029e1da42c487e310261e7c3c387c10e3a196405988e300360d9c18e80af11e21b6c5db87410e0d02be32c815902ba056c45a85a10b36095c32d80d3015e23a2059c15902b61694186919f0b86057c429815d116a02cc27888f111ae00640f48114810f05640ae815b116a134426988e3016623c2042c05f02b2020c07380e502b620a42d2830d0c8e467c08788f3053e1d54302815f10a6057445a8081029e15fc209841d11ce238c089861f01661f4446d88f1058e077c12b8acc80bf020c040815f02b2053c0ad83030b4a166c18682ef00be20c4470886f027e021c3b68257010a15fc20f84131322262432381130c3e0a5430287d112b6092416881df05562b32042c08305de021c3b684d304ae04fc0ac815b00be238429a815f10de02040a785a5061a02143e8855b0ed2162441082770f0e032432386050e7a0bb42528157130a006427889488193020c17780870eda134c0a7815902b6017c4708535027e02143e8855b03c5021604182ef010e1db42698257027e05640ad805f11c214d40af886f029e169418680c90b120214323818a810b04fc04182ef010e1db4269815902b6017c4708535029e03242c4878704ee1da4403825702be21bc41885a5061a06344c481e5233e0a5c2e1810f12b61b2c12481df00c2196c2528085131604e44c241e582b2017c09f808305de021c3b684d302b6238429a814f0192078e2c4825702be062c437418d827e020c17780870eda134c0ac815b00be238429a814f0192162412b815f10de044c0c5c73f002e055e3c3827705e1032604180870eda05640ad805f11c214d441882ef0102164c181859b05f6155c27c84f70ab226344c48113132203240ab8621031605cc393874b1ab609242fb86a90b8e1cc42da8163129105ce3a08172831705641a383f5130a171469b41738b42164c25f415789a605640ad88e11062164c181859b05f61d3c3a6868d0d5204ec2f8870b0b6a1ca433e86590cf625ac3b0898b013e474209dc5930b4a10142598d328193017c0ac80830ab22624089873f0aae263417780870eda134c12b815f10de056c47088310b260c0c2d2859b05f6170c064874f0e9a1a3435486c9100e09cc4c28347169a17c4088c2e90e521c2a064c5c300be1cfc0ac899101060bbc043876d09a6095c0ad88e10a6a057c437883101021814087878b04921fe415587710222196c32e85f50bee262c4b5898701921cc2089c5a5061a186c3234087827e056402f88310106) (ReplayFast.packedGroup 6 0x6c0ac898f0a6a057c43788310066018401b815b0206005c2c985a50b360bec64c874f0c6a324c04085f10de6321c4ca82ab0bea261c1c483cd07c200c422540818ca60c0c2cd81108067018401b801702b2056c08183030b3604dc31f8c990be200cc4cb8609010e256a019c15902b6040c00b803700c204dc64c863519260c0c2cd863f0be2006c0af830d05f60a740428535010221fc04481d900b2112c01880330366255a044c15912d207042aa8c748103321c0408c98810f3264643830d05f60764043889d0046277405c4087861a0bec0eb8c990c6a324c31985930b4a1014043819311a9021e643878f18f9021664c8c8702b226dc040c6090c0e1f62030c01702b2056c081859305f6329c03080810e9a021437386e5136d0216439898e810305640ad8103002e329c0308711193e164c17d8081010e263c418895b0dc602144cb40878b26056417d86e70dca20d44b089b7010b1d2c3118690810305640ad8103002e329c0308711193e164c0af82fb010a1b9c372883510ee26dc02f874b01022692042c15902b6040c00b8ca700c21c4464f859302be0bec4c7883110de1b8c02f899713121d2c040c6210d2101860ac815b0206005c653859b06061c9c01b801b16ee26d44ca85350dd20a744e0806104f605640af887d03da053c1798791023200cc01a860280c305740ac88c71072092c12b898104f226fa02fc1b502be05641e8805e806f005c0ac815b0206057c18185a50b360c3401b8727194e01843238081136a265443e86e913820a5c30d80af00be259a040c30d0b4a05642cd8303006e1c9c00b815b0206329c030919f0c8e164c17d8711193e02144c788310dc602044cb40858b26056417d86e70dca20d44db80818e96185c1744061932226c437389ba806f05640ad8103002e00dc0308085052e269c3138080810b018401b8159010a257c0898962810b018401b801b002e05640ad81030606166c0ae80890bda021405788c3106e26ec0438728815f05642d2830d233e186c419810f135502162f6874102b2056c0818b770b420c240af814f06060574387853f05561c2c32786db193e02bc30d8989117e21d44d482c303be095c32e82f3010a25ba057c2ab0a7e0c240af8159029e0c0c0ae88c3132221e44dc82c303be095c32e82f312ea02163c880848113018401b801702b2056c08180818a7a3262030c037002e05640ad81030b26057c18185a50b360c3409b863f0c8e17c44c889a7081201844b1806f033a008c0d9895280c3321c0af815b00da0e241d4805113b900de00d801702b2056c08183030b4a166c18682fb07a200dc03081370c7e191c64c85f1136226f43068c8712c60e140ec8081133d01861e8815f02b2169418680890c8e467c14b807517d202bc43e806112cd02be0af81590606166c39480af00c2209408740af905e49ba044c3d102be056443c89bb0de602244b1805f80ea017a044c59b060605644dd8729106e0574461872b02b606d43088c99010f021c3368975018e027c60d403787a2005c0ac815b0206164c2d2859b061a0bec3878707006e191c64c874f1362194c38585f1190e0e141f0899f17d202061e68023113900de387870707a2005c0ac815b02061684184815f0e8217b4651870b0c9e31dc36d803717d201d414b81d118ea0904119897e806f05640ad8103002e327c00d8b7702be020401b886f1322018414b895a8103057c0ac887713620a5c3bc4037855614fc1848159029e0c0c0ae8559006e020420980af052e22ec4b284d30cba1eec0448958815f0aac29f830902b2053c181815d118626e4269865d0f7625d4044d143010b089404e81168103057c0ac886b052e21e201bc2ab0612057c0ac814f06060574161806110f6213c12b865d10da089404e81e70f2206e4179401b802e05640ad810302be169418688e111da20a4429801b11de191c8cf810f11e61b9c6538707052e186c040401b82b2056c47688e10206005c2c985a50b360bec00d8c99006e23cc37385f50bee329c47288d90e0e1d3c329870b0be2321c1e6804707120f441f0889d17d1020e0da806e806f05640ad8103002e006c64c8635192620a4181859b0e4e1ca40e388f50c7e182430385f10fb2321a00dc15b02b2005c081801b006e23ca040c8db00ea239c02fc06117d100de2cd83030e4e17b4394815b02b220a40ae88b5010e19b446e88e9018e028c60d401b8c6605640ad88ed11c2040c00b85a106121c3c37385f7194e236438387410bda1c2c65185ab0c9e1b6c64f88f10cba1aec46e8019a3ca324a00bc5a10612057c0ac814f02b60c0c2cd815d0102020c02f80e701ca22d4429801b11de1d640f6841f010a006430280170fa204dc16387270e7a23cc40d881f102e14cc14f91d50f861ee438e83b909a619642e186df11e1005e00c8605010a056c041805f01ce057c0ac80e510a6006c477841f0eb220a40a783030b3602cc00b878b0ff21da4299852f11e623a439387290de619b200bc08300be039c07280b3003202140ad815f02b2214c00d88ef083e1d6404085a10612053c181859b0b86005c34687410e4e23cc299829f0bee1eec3f1873123aa460438e86590dbe23c42e3825111ae058446e40178b8602cc0ad815f02b2214c20f81ed0eb2057445a85a106121b7447882570b8a)) (q (ReplayFast.packedGroup 6 0xc3400b815902b6040c01c88af004e321c1d68c7d1846170400180350b260c240af859b05f60e1402f86e109fa1c9c5d680a109061d343a58c9f00fa1c442da8621114d017e00b815902b6040c01c8061075222bc0138c87070a0ec401880350032057c653808710ba017c44a4087802e05640ad810300c200e41d488af004e321c01185930b4a01fe043840880bf0b142ae805e80c300d40ad815f00c2224c44f807f10b501861818035002e05640ad810302be166c03080838e4e329c04080830143028437386e31135028644c86e91165020e04f8081002e05640ad8103194e166c1818727006a164c17d874d0e9601f4041409f8b4a166c18c8315079101f60af864d00f9020e01a801702b2056c081815f010601f664f871100fa2262041c309060616942cd830d05f616fc2da85ef190e0f2427e8bad09061a0411b84528103005c0ac815b0206329c01a815f112e01f61408c7680c301f401c804700c2020c04f803502be209c0ac815b0206005c2c982fb0be20e9c08988ab014232643a786350102324a050c5f1006a057c413801702b2056c08183090606166c18682fb0e820fd46518c8302e62eac454872909461c2c32b8bac813f01840ac815b0206005c1c58c86810700d400b815902b6040c0af83030b4a166c18681370c7e22b43238c990be2020c455406180c2068a041c0b9190d018600c855d007200c401a801702b6057c0ae82c50106018442640838032005c04182c50aba1b8404f85090fc20e5c09e409f8a66180a041c303061a00d400b815902b6040c184815f0b4a166c17d8383079201fc04f80830a6614bc275886710be2eb42418728813f09bc63b408380fe00642ae8019058a00d400b815902b6040c5bb859302be053c2d2830d05f6020c58e809f0c8e326443280b3017218dc31c814110d21ee442b874f098e1ab4430409f82b2056c0818017010f1814042c085026d020e00b813d003101fe00c82c50aba00e4018801700c101f601c8031006a005c0ad801902be220c4448855058a1574030c53500bf0a7402ec1190f12016e58e813c807300d400b815902b6040c0af83030b4a166c1868bc7036606b401c83cd13ba221201cc15902b6040c00b8035061a0c0c0d98bc7035a057c441888900721b8442a829d0a6a00642ae815d10a20c241c185f10a121f843c98117013a027c0508881110e1dac112403982be0c0c2cd8727194e1b9c4454035802e05640ad81030032017c02e8c87006a00ac02d403587520c0c2cd82fb074a0e842f885ef0e4e329c26588af02be056c181830d178e06cc01a81ad007223fc371890080bb0ea40af815b0706277402b81a700a2008c02e8be880bf05640ad8103002e00640af805f034e06b45e38061009d017e00b815902b6040c00c85a50b36017c03e8c87079a17240698be880b7016c5f4407d82b2056c081801700fa2fa40d0802b02be0564041407d8032017602e81a080bf005c0ac815b020600645bb814f06060c340ae8087178e06cc47e88c91446284c29a855d058a0a7402f8c87015e1b84189850917d21f843ed807d00fe1e4c5a987bb019a045a057c3030b361c9c65386e7144d017e1c4805f0341021e45780618046009c5f485c9190d00de2db86cd0bc500ce2db86cd0bc9006e27e838a80330184019801900361bcc2cd83030e520c645d5401b82b2056c0818017006e01840198019190e006c30280858e8201ec651401b8de21bcc2cd83030e5218cc2c9815f02b6169417d8c990e9e18d464985b70d9a178c042801b034e06b45e38bab0ee6015a042cc87075a431463e401b9932321c2d280b301922fa4011889d25ea0db45a640198036006414e803300c200dc0ac815b0206005c2c982fb010a32643a786530e1617c46438087015e17d40598be90192034e0118bc9113903260ac83030b4a166c18683cd0366253a059c3e1071102be2c9815f02b20c0c2d2830d136a21f44aa8535036600c4225805907c210244d54087853a057c0ac830d05f617dc0ce81ad136a21f44b38535089601640ec40858036006414e80330e56018401b815902b6040c00b8b770b420c240a7815d0c0a1d042f68ca30e1616ac32b864f0db6327c0428c930d7618f431d89b3118a14d434c86970582092c2ab84c70f79021664f829d0c66057c0ac815d0b8617942f18087010a26cc462897710f614d404f878b167e045a043cc77041a064c96a8c74810b057c0ac815d010a26d443e88c712f21e2c04f87f90f22079a042c5a102b2166c2fa865d0cb625b48b98970803300cc03080370c6605640ad8103002e168418480850e8217b46518087132a1c2c2fb85ab0c9e253436d8c9f1326197435d801912d5021e0438061010a17b4019874102b2057c4378831006e006c00b815b0206168418483030b361ca40878c930dba264c2e2898501662f1c01a80af130d02ce2d0815f02b6169401387c5074e0fd41bb40af8b4a166c01890fb079d021e030808502b2056c08180170606166c64380870e5202cc0578986816717b41d690fb18f902be2f680898b4a166c87d83c8810f005c0ac815b0206321c03080850bda00cc3a0803702be21bc20f801b131e14d40ae88bd16ee1684184814f060616942cd830d05f6265438582ab0bea195c3278987175a1b6c1e684f3132600c4269917e810b) (q (ReplayFast.packedGroup 6 0xb84265461d829a040a13dc4ad069909562fe83f704f507a612a85c103d1185e79380951ed9097e12f86de83d33e5430b81e90c3a171c12a92c30b09187612a91c50c373e6c04c8f6c8c2f07a41d682551f4216dc3f98f9c8b0b3e6c04b8f2683d309540f48f9884ab170412a85850bd7181c3048f6f252215f212ac5c104a914160a784770c86192a12ac6170bb216142d585eb0afa11b410a88470a0a276421d8667040e13f412a90b08c2f170430b4505842a11b42d585a9108e1414884461783d216147d4460981323eaa303cfab012e3ca22ffcf89012e3c922fccfd1012e3cc22facf25012a3daa2f5cf6f012a3ca22c2c5eb04fe16141a985f509de08240d3820d02d2060c2e885d30bf2197c19045f58b0a07a494d85c58b7e3f2a2c2c5eb04fe161488485bb0b7e3f722c2c5eb0b0a07a42ff85c70b763f4400685c48b0b17ac0f485f7192a16122f5c1e90bd617d42398bf90b9217fc1a984c08bff16ec7e345f58bd617d41a984c10b1316242df8f7a8b1302642c445f58bd607a42fb85f50132477c2c445eb83d2160c2ea929b0bd517d62dd85f48bef16ec2df90d08bd747142dd85eb012a17d62df90268bd716ec2df8f688bbb3f4404c8f768b933f1404c8f728b07172404b8582867f0cfc19145db9e6202547bb45d989fe0e341a188188bab3cb404a8f728b933c8c06f80990b0516162df85bb1ed2025c2c245c788d20e722e2c0971b4516262df8fd48b0b16fc2dd90da8b073cbc04a8f748aff15e40a4457d8b8216fc7d845678e821c322b2c5c12021158e1db83228ac306d4976455f88d23e822aec46b06830c941a0843a8ab70edc1934557836a465a148c501052114f623584691c9914e61db87f289f70edc71841e98b8207a429c8f9483d314e40f48099012e13ec7b792911e5107a629c81e91f5514e6298853909f614f41a98097064a00342398da28a7b025c04c85bb1e624a447bb453b84ca089229cc1e9090d14d629283a68a6700346e34531801a36f2284c6b90e161acc858450584da13a45ad866889e3404c13f906083d3170421c84f103d213ee2df844a89e30044278835301e20f442df8ecf07fa3f8c8cb9261036a060c0be84f980263e3a278c0010b7e16ec2d48fdd08d210f427483a5075213146e344ef84fe068a275c5a90c31137e1a98df483d311a40f444d3801a13460098dba87330e6476244c3842a029a260c46b064912960068dc28937162c2cb8404890f00346e244778b5207d63a081f5029d112e0068dca887300346df42518b52094220fc2e3029107a600085a903d11076236839c840700041014419809e014c2a8812e8827047406043e5804e092404783e907450f6e1d383a30ad2150c29543c387e609221dcc04f241e01521d8c2650dbd0e660068d8c872f098c26d9150871f056c0af804e870b042c07542a986a60aa21bbc1cb02f50c2e15b82b506160dda1bec5ad000d0dde18082b7056a212a152c5ab05490d9e2ca84be868b0f240ed433785ca1ac2196c3c900a90c2e02a842d009d0c1616a807884930ef412442fd87e61d4211bc1e7046d0b4616a82d085e316ac17842f38b2e1cbc36242f189521d6c22b42ef84fe0bb68ba820a85d70eb493542e9875a0102169c3a7133a0df2168c2d703010b3e2c5858d09350b363a0870285970a0476942c79d8209fc75e42c580a20aec02942c389520dc41a642a986aa366a153c27f04110a963a086b0854716ac35986b109b615cc25c405d87524b1c02e41558b520554423429f8016363214cc0131d890a5e254834c852b15042a483a485231c4414186ec850f0fd48d6427d812e3ab2139caa104e509ee2ec83a684f3147c09d8399074d09de2a0808e84e72ab4192427189fa440a135c66704ab127411382538d721aca128d0ff074909261e1808e84830fd411cc34b235a0e8c23083a6846f3adc2398f18846345448a9821989b6451a101c5a903c907b605f9157018907a696383a683cf11a42358eba83cb10f40aac32709d20ea41d2406182aa0182077c02501dd078e01389da83c30c544a241df8b820cda0e3c3150bfd06e61b48438835717ac1d140878842021a040c1e10101067612d87a0831b00041c7418b8bda45aa0bbc53f100105ce2de84932329055e008875e829f17b4452414186ea24ba09fc02b108904f60138940827717c41a241398b760f9209bc31b0fd9045616e87e6809b0aec026411389be271a088c02b1121043e173895081cb138c18240d384d60952066c3150c8903262a782a88173170419a40af8aa6121a050c2bd0a961c9a043c5970b3a108c19a83330b7a1262042c4832329020e0f781d48103182c1dc407f81a208e43d5877c80fb1fac3bf406189a6095c3c6405f8cae16d202ec0270749016e32a84b308b500e61fe8926806b1cb434f40198502068a00bc15902b6040c0af83030b36005c01a803900b6069c02b80830b4a056c01c815f00b6069c0ac8103002e013c0138c870046164c02f807f02b6016c01c815f002e06ac01880350032228c44a885d0aba0b1429a805c80bf05640ad8103002e00e402d81a702be013c0118be9004e321c1f080851931016e01c8031006a00640ac815b0206005c0af8061075222bc0138c870762017c431889701020a7416280870232228c3c4856500b5017e03083a90606) (ReplayFast.packedGroup 6 0x243978ef08c8b37c43229072863f029c1b0831e81f718d407d420581f210d40538171040a1d8c3b88693000a00043b087668d271d8c3b887730d260fd4386477380020fdc08882410ece1a4e23586928ec7029c00287710ec61dcc2da85f10c72185c0e087748ee7029c31c861703821dcc3298775801e0b2c0d24773801e06840d3816f041a4b5476847718ec6029c87b876d801e3b023b1c001087f0fdc1a591ad06a2127421f84e917d60e823b0c3f50bde09048d685b505f60c342c985a10222075425d86a90c610f6e2f8916a84af0fd42f78241235a16d41ed85930b423172102c73901f218e42ea83ad0ec211a412b876304091dae6d180951b71081610284fd1efe025479c476399e6002c3b187679e6602547bc47638fe2069c4e58da28ec31ce407c863917f2175239cc0f90bff325405390f71f3117e636686ae81f31d9c3b0873901f2029c2fc85ff18b21b0a3b0c73901f2029c00087610ece1dac3b18c5904811d8e05380f90e721d9c18e8763000217742a28f888ed743646a486c320991da60078f108ec71ce422747618ece181404e873901f2029c3b087630bb91d860538fd121ee1d823b3c7390f611d8e3a98f888ec3338436190368ebf1b340b780a18d0e0284341475986de191a3a9c1930d8605fc0b6816b09ce0bec2d28309044a33ac01982428ea337240058f8c8e7f1a547bf473d82da139c11247398e72026407c80a70bba30dc36185c88e770a047fc473981f2029c3128c451f3a1b0c399cf810e33002c6de46c38aaa064c0b686c302d5169e10a85a68c4315540c981b521d517267b58585801636e200ec261003915160c9871c85b7002c6e641558d661abc31091ac81f303e42c186250b09046616d874e81f317242e1831d0c7615142e4811902aa02a405380f9030618d439992611d920d441a583d113a103e60b6816b02fe05f407c826105ba1c62399c0a700020fdc31e834b0b5e17c41a88323064a49841d4845d08e6060c1d080f90e651c068eb86948a8b17240aa80010a8a181412085ef0e02044439ac00f17fd15162e4811902aa3e2432d80a700020fdc1a5835106460c941d4845d08e617f41d085af0be202a42a28fd48e6741fc83e85458c6a49842e681830d72139c2a286808e5f100c0e886ef0a2d1c760b6816b09ce05fc0be826103de06cc16e92f50e111c66670801c8e2b1a243408265061d18ee2f7863a823305542e480df0b861c5408c8ec88e2b000418e83f7069646b41a884d706460ea42fe83a10be215a4295859707010f0e2f883c28cb7003c76445c982aa48a47e2444f81be027404d42418bde09020aac5c902aa196c22785ef1f3d113e05380050b6a113c8d683f51f3d196e37185c982aa17243128005014e196c2da85ef0151196e22791ad07ea02a22e4c62524521722307c2832211080e387820282ab196c38a861b000a029c02f863502aa3e8c7d2872d050a183c0d186eb07a217ec8ce47158cb61b8e9148f988cb718d404c80a7000a196c02f86e30c4a3dfc34a872d044e08cc30891651ed51b8e31a8155013243dc7be405f8be2017a32dc625013217249708db88c4b029c87b4203841a1a220aac65509661892053c1e9014e055432d8f2b012a3dc42df8fbf0b8e080c7db467b8012370232dcfb9012e3caa2c4c00f1db105560f480a70b12189c23580010b7e3efc8ef81551f6d189e7b880991f71162605381e90e323e5a14ec00f1ddd09462dd90b8814f0a7412880a70c2d0a7605382510b0a16fc7d085c7014e09442c285bf0abe16a4000867b1f31094612880a70c72186a128c0a704a216ec7ce42518c72094213ec0091b850946053827d08e60a74053831d0cfa196c7cf82511d920714371919684a30944760835d838a251a14ecbf91f31094600082511f4909f62df8fa084af3dec04a8f34814f09f405385830b7e095c04a871b1e69095e13e80a70b0616fc38d8f7a80c31d5c030411980123712068c2e50c4e132a053c63904fa16ec2ee80a70b1102a67bc80991fa5029e10a8473221202a4053835d064e1e9c3338669053a14fc12b83b701a21fd408c464389660d3213ed229063a1c5433e827d0b7e196c321871b88d209ca321c27f1fc60bbc321427d8e321c5433e831d04fa09fc32d80f30e251c6638b85bf04fe44241778f8e8e2f09fc105817503491c5613f81a5041606d4113817503023e1a389cfd3012e3cca386c00f1d9909f613e8ec88e030004660824120991bce76686f180123722374c00f1e251b9615682248dc7453c19246cb869a039435942518a3e0942065c0cb24291a2e27584770d151b268a792608d8f023c06d847f08a51afe20083ef011d1af625a8401235911be8d689a10b561af21aec35d08de0c9235ec3f313a91a8e76f80091bbd1a862ba80708d3f12d41ff91ac8d3314941d24697835a0362312c34d0c4a46b233ec5a9000218f233dc43b087a1274274834d074a0d441d483208aaf10d401043e58306155c0be43c38786146c28883e48cf30f448cb4675a38a406a32ec27f21d10f0e1d383c30749196e2dd85a90c75080e23482028c8b0d849304643834a43a40e28eea8c7f089c936463d8222095231dc00107ea09042d286c48c7311ac96084c083cb00040f246378af60522312c35107a2173430786b90e561aba311c6b30c43)))) (q (q (ReplayFast.packedGroup 6 0x4bd428f852106f213bc00c8ca686f32e4c0058caa831b0634003801f0e6a33020c6c31d25ea057c0ac818d07fa01c20c6c15f02b20c3417d88d08273011c18e92f5075204e420a8111031a007c00b83791a3213145d2437986060bec5ea828c8273011c2248451063a4bd418682fb03b216842d2809f0ede04e41c086c3000e007c40841398b4216942dd81930b6a04e41bc828702fe1aac5dd4139832616ec0b685b50b42164c184815b0606166c0ae81390bce19ac30f86db092a0e9c8b582250a5602540604451808e0c7497a876f013e001c05384510b691126023809f0892183607c80068893011c18e92f50ede027c22480a7000d102e20587af061a16948cf831d0b420de4306877718060f8c68f47af8f5e2ea41aa8d1e8edf0c0c17d83950be21bee1478016889316940d3830d089215548cf4449813e0ea422486fb081518362d2831d0b420de43d786350eee29543068b0e8df7169418e85a106f2234c37d80d91a3d1bee26292491711102e2d2859308160c742d0837902be05646928baf180e0d54032c95d0df6223c03288708df7057c0ac876e88930c0c17d862d0c5616d422480170df60a3a40ac59302be05642d2806f00e20744202481398ce02cc5f148119a3200345d240ef8b42164c0ac83030b4a0bec00b80ef0519114618182fb08a1203e591801688a30264228828d002d2036245848f011d202e0fb819a87630334072836d07621b0224fc6c102de063c24f48098b7217a2403c5710975201606686dc900307c40c082e300f11ffe360840d02dd07c60bf81f103011ff60c991a483fb07f404947fb82c2058c34447f9804a009c29647f78fee42fc28190148fef13fc27e901e8feb0c648f047ed8aba1d3a0f9c1f30c5d1fae2e0816a8fcf05f411f443383ee10ca3f2c54d09310c1623f87de84b3096418247e38392480a3f0c00b1c3912f625e87e109fe140484d47e1a14a140c84a44bda026402c27e9008884b274c20542d3852a0b4a1eec4250c3e0f721a4c349097915fe037857f00e51f7e32884588fb7138c36b42658c9e1a2434084e304ca1b723ebc6510906115a169c4d505a50b362f682cc8fab150426a8569011d1f263e491948fa30b6414747cf933a46c41d347cd851e0b6408047c98672118422c44f5a32a0cd426a84f48f8f0dbc8bd85e28f870f0419a47c1844627923ddc3f70a691b1e32b86c68c2f108c30b446f88de119202fc31900bd18263048f6e8acb16fc2b242798be209e20f0c1e118451e4e2db87928103104404040858b7a021234cc02d0d3114d601685348433139410c47b9823a03fa3dbc31721e51eae01382408f471cbc8d581ff83fe1b623d0c00b1c151e7e25d879b8b1e1a2a361c3f50695189608586248c7b10bc6754625841a03122aec5f1063245aa20ac319222d0d0e1fb834a83cb00ac31e401f882a0794312801f08d6477c2238fcc803f029c00283430316007c0f286250aba175417587668c4b03e400f837b03ca477c7db4621836a05ea2ffc0111d7d07960f28415803e03e4361837a803f17fc3cd80a7082a189400f86211f39105620a879a803f001405383430be245ac312801f1f451056312878e803f0d4c00087f3082a007a34cc5f10d3114d62f8853483cb0d0c2f881e486870d0c07c8fc30f3b00346e7434381f21e747cb834308d6029c00091df1f3207942d785ef087610f424e84a309d20c9c1928fa307520d441a983a11f3a188c18f86b915ae3e823cec281014e326a3c8c16d02de0644384478d847a07340c045d9885613e21a1c5d906861b0e006876a8bb303e41a1837a8abf17a427cc1ff0c8d0dee7b880951e550d0e1a18fa505de0dec07c83431f850dee3c6834381be1e6c27c803f0f1e0a1428080f9014e001418e8c45087a298c2af84a31f46240c3618f9d06f617641a98ab51f320d0c1cd8ab289f30bbc27c879d050614040538a030f223e4227cc501225a13e23cec0130f3513e627c879b81f21e6c7cb47918c9a1e4421e479b81f20bbc38b8f848f27193436686808f231174101c20904061bb23c7c0131f011e360098f928f1700346dc478983fa02423c3c5730e911e1621883808f070024713478185ce1d3a3bfc0091da51df61fb83a709d224b23bdc5f117551de687b85d48eeb14a400b477389fa4704542477180123b223b1c28105d9079623581e48ec300246fb4739801e3bc238ec3230806203a386c28514cd19161fb91ac8c77031c60b425588ba09521c3c3d1070d188e31186ae863f1b3401b85e903fe49a212ac6b90d0d08162a681da81f303e41028645063e09543128f8084af00247664255814e037c21a8255000a0004361855505f60c34088825703b1095612a80a721ee3e7212ac0df063a170c31d82550e1a0f4437980a7232e06d40be818324c20d8487b8dbc8e1b00041a586c50b2e163c2d2842904720e842f8852a84ab044412a431f8c720c7a2fac0091b750c7e2fa8639063d095600083f704aa0d2c36285f10c2f165c2c784290a560e8218fc0a7063e064c0bf82270c82185a18fc76b0c2e0c7431d85db063e1d9a322c20501f219143868739014e000418e91df0ed61c740c992e10bb51c3607c82050c8a1ce48ef85f48c8b3e1c32286390ba91a4e0048ec68c8b0c7400080a70e3a063c0c986d9030618946f8864520ea) (ReplayFast.packedGroup 6 0xc040ec41efa34607bc17a81d88d7f15ac20444f589ea3c92355c2e50e95192623e8649067119ce17c874a8c9311f43248333068e165c2ca866b8b720dfa330c5ab08b1192622985ab067118ee1cf862b8b520ce2228c3f5249e11f423c808f095e0a1a100c451048107ce10081f28baf0a0484940ef8bae03ba30fc5a914bd179e2a48429011d0446216811085af0ab416b80788b97082421e86610dd9169637781808b4305f40bf86c10fd6007616e801c8b3706b45f685938dce068a2b3d12f06f204f22a2c5ef0a6f0f040ae45238846023a286c4b52359137e2868ded09be37ba286c50d06b20d8482a44f584663cda262cf851f22128c7c4449f87da023a08bc913022d075e0f781d688ef0c04183822481ab098c06a4017812e121400b446f8ad646b2230d1ad134215ac04744518006452a068c13901a21ad2224c6350c21110e2a982bf025d109632985ed0acd0dce2108373066910363288483002d102e81182811ffd0f4e2f881e4802f005c22b414f884610bc0a743cb8a22023a00bc0170f91007600b801c8787005c27a438f802e20321c6c017093d0b4e00b82d28703005c3e74379802e1f5212cc01704b10c3600b87fe8613005c2124303802e200217dc0170f2108e600b8238854f005c36342a5802e1afa149c01707850a3600b846e84f3005c13c4249802e092213bc0170f55090600b824083eb005c4d141e3802e078a0f0c0170e11077e00b8460838f005c0f041b9802e077a0d5c0170819063600b81c682bf005c0dc415d802e06aa06ec01701b9036e00b80da816f005c05b40b5802e02d2058c017016102b600b80ac82b7005c8d8408f802e023a03cc01700f1056600b91ad0ad6268422b82f104ed00e601580388223012c4e24089805205141b140658cae114a023c5a90e820a940bc862a802f06345f1811118a6005c1d4815f02b6011c02b83b31781005e1bc80170222314a00bc06518d6057c0ad8383008e057400b8057011217b41c780230edd005e00b81f502ba0e0c023806518d6057c0ac85a50b362f8c3b785ed21f60f2c2e54017851a30b400b428d82be056418182fb051a0e2401487be83eb06b45e0415d86060bec61686fa80cb01941068c4502ba0a9c61b415d82ba01940c68be3188a02540fa826d23f10446088877482bb1964184806506060892032c3790526312c0ae83270526312c1db806482bb0a4c625815b02ba1174239863a80cb0a4c625815f02b62f04011806485270c341498bc083eb05640ad81f4861b00c4181830d0b8214da149c15b02be1f142e0804702dd07d601480fe8273194c35940ef8ce61b7a04fc3a90171020e1f08a5280cb0e3c04f8050808f020c39a838d008e01948d5881502c61ebc1e9406581de01941c685930b4a101c02387350606166c18685a90b5616b433581b308ee0e02077c065071a164c2d28407008e1cd407781f5000204e20fac29303ea011c39a86ab0caa0f4c00341f58b2605640ad859b0006001418d8527020103be2d285ed03e9019602380830e6a16ec3d783d30272062c18a8544808f0c3417d85930b4a0e34202844303b2020c2d0855506fe192420580ef02721d3402380b9089201945fd8c070bce1dda205c5a5061a19242d0837f062a1124420883b108601943058c0681df020c39a838d0b2616942028443061a0bec0ec855502fa058c3d780ef0606001c0d9861f07521dba077c5a10b4a0dfc18682fb03b20c0c00080030b6a011c0d980b901de112437e806508162fd2221c15f02b20c0c186844300e10e360af815906060c3417d8c53071a0a340d9852311964404262861f075211445e4807088a311441c6830305f60a3c18b87350f5e020c146830d0366232c262866b0dee148c2e0818b2202187c2c985a5081207641a5817d06521fea228c0830e6a0c0c17d838d051a0c5c18687af051e06cc3b285230b8244040c587531196131433586ff0c3e0ea4184815f02b2089439b816d02f201bc3b7438d802e1cd422884b3235a0f44274838d18a511462288303061a06cc01284e918a6057c0ad910500a11ebe32a86530d551dd65c6800d189d1dbe4098c52889311243d78cf687a7000c1e9473586120bec12180830d87069c8bc43d387a616d2224c7af1a0a0d645cc404786060c3402381b287a7164c181859b061a17b40d983818ff20e0209cc29307a61aaa041cc3d0106004c627408386060c340d9813905260c5c2d282fb08a2195c22485ed0cd616d401185bb0106467c31683d10d862e840058cbc8d870c0c17d828d101d11262248c668527164c181859b05f60a4a291c303061a06cc01292f4827304e429146ab8b260c0c2cd82fb051e149c00b45238a4611243558be302be056420180708d57057c0ac830d05f6075c603802900dd11462c983030b360bec228452380522f8a1e9c15902b60c0c17d80990a460f4a224c303061a1aac221844885270a4c29680168d5704e418682fb0c0a075c0af815900de2f8a262c0010b26166c01284c48cd70c0c18685b50366170497a461f82be056c00080508bcf0f641f08bf6898b14a40774451851a1dd2224c13917c50b3632982cc86f32f8c0c6c009171904e6004800f172101960af815900c9027e09c8047013e05640ad830305f606341bc80170702148c14643818fd2005a1bcc1a7063a)) (q (ReplayFast.packedGroup 6 0x11e02380ef086a094a023c781014e109402380a31bca0f92031c49d2305011e0778063019e1e241ab80a70c12170c0418faf1ede0fd47d484811f66113c2d58741008e12b4347834c8903155c227cb411f690d5e3c480cf089e020c053860723863ebc1fa8fa8819f1e2406781b50302020c05391ad1f5e16a431888590d5a0d22031c3d1019e028c03183e483d30d2c8d684d70f360d240a7868a819f033c05386790f11033e06781e90f120d2c8d684d7014e3e542e180831f5e3dbc62f8fb5008e1e7a067c0a70c1205dc7ca4083814e3e5405380a307ca1424289848101061e043c48435014e3dbc04a85e3019e0d5a2f1c7810f12028c1f280a70c6a19f430983d107c217a42f1408381061e0233cc5e91f51020e3c480a307ca029c33e80831f5219e42f4467d814607141f245eb8016381a284c4251bc9120605183e5001e1202212c0a3001e0f92051c0a30132029c7d580a3012a202405387810b5216ac21280ef0afa085490a846d108e082490b82270876167c334866709d209b424e870f0a11144e05382ef0c11028e07780a3014e0bbc7b740a3814612060538f828147028c05385eb01dd094e053860904fe1a82051c481014e16ac7ca8f6f0afa025440480a3242a08543ba843b044e199c7d9849d04a5120621281e9814e07a48e18fa6884b1e2433e80a71f510fb68479291200d0f960538ec286af10ec24e834d235a0d441e883e524c1072e0d6884081df029c7ca40478d3e011c289808f07da053c1a540478e8216a421282cd06ae09b40e584810db203bc0234809814e3ca23c4c0a703d23e9a3c0c5bb0f010b6616c806e8f03029c7d646a19f2a442430345e9869616a400091ad074e077c1d145e38b7e425a06ac001235a1a8420f40c78186031c04a8b628177170405d80d50436454c8ca45d98bd217642f1455f8abe178a3acc50b011d0b5e16f814884970be416b407f849601fa266c659109d0c060138300871b026441b407d899a01f2044c58f01110aae2e0838c822f0aac08b430d8b820c323a9c5bb177517e604a8820880f15e420344118c9a17e2134c657082103be13480ee8d67150c3ac42d381320b4a2f3c4dd0bcd15ee2bd87808d6316ec3a944f98d6615cc358442b88621e2201bc335085600dc366858f09f22022426c00100ee01c4409884d0469204e000881306c521662b885730c61215e0a7834890ab15c42b9862890a7135c218808e90a312b4047484f905611b423990588a7f06b43f8417784fe069208bc1770a7e045a426c42d0669212e7d082331fd11e3e7b582331ef91ca628e808e823315cc08c45538f1e3e5a28cc81d0a32023a221c23d047601e207bc4430aa603dc39448458be2147c1cf46238c460d32315c0010c560e92421c02b048121061d980d8907f071462f445b8caa116a3e5c31b1f120c547c183171f0a0d0418d8f89062a3e0c18c8f870f9632547b547cb862a3e0c18b8f8506323e1c3e58e5110770ebc19fc33f07111f2e18d8f89062a3e0c2358f250f961174111884890734a4c19748318b1e17bc418460d862e18321bec37d02dd20de290802d06220e842d783f307d2116422d841b09aa153404748358e3e0f32395c3f307d20e3c395883382be0ce21b9c36d06e5027e1a8809e883f01c420f807288eb0004206c5bd0819093e0678f351f6211ac7ea40cf81463cbc2398faa814711b42348f2880fb028c127847500fa033a203c317063201a4203483187f21862417ce01003e387a3e5c7cb1f1120b67018db308e638aa415cf471e9a11a47a146f58b1e167425c461f8dea187a414c3bb011d1f6e3ed86d708f24652180c5f10f5a1f0c89784230601209e1cf83792359209624187de90470fa49274817855a0b440f888169043047405f481f805609e240ec45b08b212bc40dc47d011d20661df83bb07e6057c13d808e867b014419e8052902f098403c4393800216ac22b84af08b20bc41c9850b102b0da40474813884610c4038442ba32a00dc21581f490230fac1d143738b720d341a583730b72188a403c34d100e0d2a407c657002d20368ca85ab114115160138544893f0ffc24f48018a92023a3ffc54d09291fe62d587e982fe05b40be801d02d50a8e3c681f100f1034e06982a28f9f456c3e742d785ae0b8c07f47d5839e0d5c17081808f9f0bec10f80788f93008c93847c58cae0c6c8a547bf9fae00847e24567a35a493c2b3439386660e4c1a547af89661eae22d84570f2346b44d0856b0a821d6c0474647a33e49bc3234293804e0a4a12cc2ad04b11d662b58421011d190e2f487590bc9188e2b883c2863f0db432142d58d9a16dc3268623068e0c7a12dc02704f106ae16a816f02da096c0d547778be243ea043c087249d1dd610a92d4860317c40fa83290a360e920eac2f5060207523b7c0f90f6d1cde133819a8e6b10a41bf472b866a4654210838e8e130d2c1a6842103711bfe2a880c08df3144437c808f085e18a237dc5f10c9e1e6237bc6f706a6497a37bd211202d106e080841b020d1bbe1a983611c190ed614083b485a716ac29082d308b51b9e04680508c6f3f342598fb6825b04b406042d38b5616a4290802d05a611620acc5ab02b2116a305d1ad1342056a208c51f08b10f9e31891ad0e564ad2173c2e70c6d0206208860b010244c41f346c785ea) (q (ReplayFast.packedGroup 6 0x113482b425f8d5e097c35b43478b7a1224897433d804e0cf2188c09912860c420adc42302b50cce1f58508843302e4611836509ba0dfa060c4570432121404b84af06660ce41b483470b56207404785470181115e2428097067216ac22b42e185c21fb4265432b805a148419583a08933162c2c684988977085422643318a16192431d42f1808e0cd210cc47906d60864178833088a31c4483c4441890a2032194c6550842016c22980470652188a15cc0db00c909de23c82768193032439382b924250ad623b82b5036510be2d783a687eb121404b84548797120c3288452873f484c2c886e4872f135440d41c78ad2071c26a8379037e0da405c439383ee330a1c6c0b10f850e1605581e286e300ac13b808f0742092410b809903a90cae1fb838c864300ac20f885306950b362de86510e2a153c93a40a3811e0b3433580a2860311f433082cc814711f405142cd88fa47fa159c5970b3a1264143c3690662108492742418566046493d4235896a2142118c3850189077e19c81df232908660239194840306fc23e88450a460cd20a7c36d0109038e071814e83f716f418041d5883e024c11a82f9168506fe1df8828829f12cc08c41478056204209bc655002d030e4d08371069901ae07180c307ea04dc0358927005a0a1c24e81471f6a298c7b7414787ea0a1c1a585ef029e0e7a035c28700d6038a09bc0e307ea04dc14385ef00d60e7a09bc3f5028d038e1fa813706960d442f7839f07520c8c07141378186090401680e3026e0a1c2b4852b0b2e0fd41a580270bde06fc0ea81ff03f616ec27586730db107fe2ef81fe83f705ac27381fa83ab06fc0618241005a038c09b82870ad214ac2cb83f50696009c2f78843063208042da86a90c6218642ef836503aa05aa100c34b09ae0c7446741bf8186090401680e3026e0a1c2b4852b0b2e0fd41a584d7063a17bc18c8629037e1aa446785b483d315b441841bf81860fd42f7862d0c521ab435541478752467209bc3f50bde46b41a584a906a204dc13b8beb073d038e10081e9037e0fd4071834b026f163c06183f50bde10bc3168629235a12cc35540e384320fd42f781371ede030c7da8231108611541cf87df095e12a40a3803f02623ec404787110aa2153c4ca892501c62b7a13bc5150eb108661fa85150a16023c25491ac84030fd42f7820101860e8c01680271fb2396c7ba81ad01d9080614383f51f56053c1a541e987ea17bc1a58287095e11042f3839e837f11441fa834b04820a1c1c9814f067104360868618826313c414282811ff5030606081310189053e350815f0ae620c2086c6ab0e9618b417c92ce8187030c18c85ef0c9e16d408683f524de07a2086c27704620fd413482191089030e2f783f5046209dc14380c30d421b24134834b09ae4a8c0868511073e153c2c582cd0975043604783cf0ad20e7a061c3f506960a1c26b85ef0402030c411832b0c320e7c3a283ca81870fd41a5828709ae08c4061810d04d24554422410d87ea0d2c1008505050e127413b8231018614d42f7814f06960d4428d8397064206fc1918565021a1bfc37c4565a01a309c2b2432186423a2c8c18e40864314f419046ff984e3d5237cc3231ead146e28d83231eb2460c857451b9d46428c7b3829321c10e5e19190a1184e4272149c4730ab5053e1fa834b050e135c2f783a9073e146c288814f011d08061fa834b0bde08041cb839f08520a4c30c874502bd0e5e1fa834b050e135c2f7851b0df1038639880e111610a4e13b83f5069610a41e7805f0632062c14384d70b1612ea118c0010481030e1fa80c30bde0d2c1cf85110a360a1c26b808f108a053e0a784ba8187078c061413184c608c2061c0c307ea14d41438219072e1bfc09640c382620bfc14980c307ea08c2149c3f50bde0c64116829306960864422839f104e15041b48bab092908661a58329043104c609883f50bde0d2c3a088230652209a3a0c13107ea08b41498287069617bc10c8845073e209c28d885684330d2c21482188d930fd42f786a12546209c10cc549079d04c61fa85350bde030c0628219052604c44e68551073d0dc61b8808e8d5b17bc42a828683f7468c0d981fb0c591a861fa924c8d3f002c713430b808e000403c830b05f51a3e0c7819100f11a2e0c781910b7e0bec341c22100f119f61b6919a8cf32f2c95f8ad88cc730fc3cb46138c9e1c843414295852a1374047460b8a0629c2224c72d0891181e72a83ad1cb117d630586ae8bd3030c05f875b0ffd0566023815884f300b404c827883ab07548d14159896605622f1c469068115f63aa87570cc5159e1d79226897300a403b439b89ae12e2128c5c1211209443778047171642cc20a8e0d00123c22102c0250f71078e18c912a8157011c00083c1225e1f0c0f180ab0eb60da41fb83f3040a023a0f1c04703c60e6c2b34513808e000489787c30f5a0a5426e850987f6023a255c47b0956114a227c27b008e00041a5850d02be023c5b783a0808f1704023429786d60a5a135c21508da48541359182884b0854077406380c61b2a1f2c0091d810d5e1ab829f1d7d0d5e00785f484f70dac13d425d84ce0972129c2532102140c838425389fe140483c40ef840e033e11380a7830205fc0da81830d92465a051c3c70665020e7bd80991fa9011e02380a70af9) (ReplayFast.packedGroup 6 0x3f947ed8fe3065609fc5ea8f7880b71d4c01a80dd0f46016c01583f703ca191408c85af095e0c8428583a1042e03e47d7405b81ba1e8c02d80351f3d016e01a805b01ba1e8c7e48faf0ace232c72f405b81ba1e8c01a82ef1ef100d6302803501e60a3406e805b17aa3db202dc05b006a0a1c06e828d17aa3ddc7be8f7f1ef60a04195403580b600d40ca8fa31f4a064c29540c18586030406e419580b600d4161828d01ba0c5c1528029052e06542dd819307be15548f385e5044e06d4319831f0d2a3fb218fc2fd0e5a184217ecfeb242a3ce2152cf7f0502141a01ac05b051a0a9401a8f6d02321b8a01ac05b051a037417e8645023212747bb80cf00690bf602d828d054a186446582fd06131d8c7e742fd8ec6159c73242a59f2a1d8c7da429781320a9406e4119813203740f285af023103061fb81e507d20bf42d7837080b70a3406e86570ea6016c14b80c107de0a1c2878f7b1eda3ddc2128f2280b7181414687530612052c22e860500b6232c18f8fc717f23eb218fc31f064e156c303431f9f52072c72a430980b63dcc9148f6e859f060c958428d851a0dcc14382ef1f463e747d0831f014e05e42d0428d851a0bbc39d8f98851b037c06e83f703ca19142d784a9095e0c842cb837081e70a5c0a781950b720db428d40359efe00d47be40dd81ba0a3475e80dd1d8203cc0ac90f681e703cc06e828d1d7903ce06e8ec101ba03cc768911d1d7d03ce06e828d1d7a0bbc38440dd81e60374146800f1ed503ce06e8309059e01ac007845481bb0c2406e82cf00d60a347bf8f6d107e3de206ec309059e01ac06e8f9f06ba3e9206ec309059e01ac13f80f301b918c617b874c851b0b3c0358099005a0a32184c2cf0612017c167806b086a18c2184c2cf0be2334a167c309059d132e1a691ad07e6057a232c0b108c911567c9835d1f190fa61f492a0859f0b3c763432b94660c7a146c521065604642d78239133a0fcc1464309859e09f2146c41b0aa20c2404784a908a90466169832b0a421eac3cc8459095e0e4426540dd8ec63f9a02dc51f0be2195c21a83170f320564023828d04d20464336805a81830a5c32b8097090a030406e46bf850243a2359c5c1101d16de0b6880b02dd0316062843382da10cc0b74383843646920b2d2a90a1d030606081650d66493a18fc18102fa089c0c18678859f1b5c1c183170e1a195c2db84b3063e05640c585b5059e056c25045b786ae1c3436b85b70d7e1b6c9148ec30b4215940c1835124c201ec79046db8b6e181403d8ed08d7f3b2c2dbd11b0d7e16dc2d0856503060d4493086f08d7f181403d86da859f195c8d689a10f56102435f8097059e0192386c3570e1a1c243b18ed28e1b1c34384473ba4523e52386c35700121b963b18dce8daf0dcc2dbd2290e4d016e035805a873f17041cf420188f20802237c64d0b6d042e18e86e4810f011c04340e182160382170c57705c1104e023884c84970bdc1254195832a1b5a0adc47b02b5031e06389ca857f025420940c98a9e032207bc2bf01ed109e2b4846e862314841884331877e0cc2102c0950409101e2dd88d283d7109c203415182a207aa2dbc5bb0ebd00de2db80368a1f026428742a58ca20c143d584a905491466281870c8a1f1464287881c8e5f049c08146db9b9a002476841958db64a940ca4727a4ba36fa182c0990a1e0c12384c3e51b790d162c7834487df0fbc9274703802642ca37fc0470dfb13fc30ac61508791be67e6818b1f9118f60058d7c80671f4c31e80328dcb20ac266846b20fd0a9625782a48d93004c3d046ad9b9a062c6e446ab8016368a354c0290a3a051408041198e0604643854637869e18dc7e246a180163812339c00b1c3519ae2a183c88cc3004c7d3464980262f5a31dc00b1be10e9e00990628703002c6e1413b88d63d92058c6570a3e17c4000804702760e9c1c083bf08a602c48ca4631808e016a311c013251d15ce00990648a97011c02f4437815a1f0a1cbc0470c4508c622e843704610e0632b83bb0a92147c1cb800107010e5e28f882508ca0e5c289c5731271012e025841e8483003c6c941478782051c28940e382e20d5a02dc26908ca195c28f85f100b612bc120854b0e16038c381461588ba1852314c46b0bbd18860c186208c3f002476c46198ec63dfa18fc31f01b5053e0a78286895701ec816436f9efa3ddc56c8f7a83ff466c39781ff23550a96047836f05490ca61ec87d882b7195425586cf0c3d036e14384b30caa0a5c1a689a1235a097c06d83290c92056a30ad1050671179e0098f70859b006c918859e850f0a1c16645938b26180a251c4a31509177e1d78326854b0a941a6457181f24aba2b6c00b1ba5159638480b88abf09748a94547888601e419b81808a5705f40bf81b5044e185460e8034894f060c0be817f036a089c2534523907a1c441d4922f0cd1021e1a68087096a0f0a063c493018e308a208c2ff03d902d61e5808524ea10442b680b4859b0f2c93a82970d6646b2143c4b3095e12a42de8483059a0a1c04742a5854a0d2a28dc7c70abd145637e86ae8a2319543d743cf89462b621c0c657079e0f3424184790be20e0449c450988422002282c281223d0a9625482a489e315dc3a444eb8ae2023a26ac27f0e75132e2f3834a891313f42818ffe813f036404f926087d7))))) (q (q (q (ReplayFast.packedGroup 6 0xfd622b899907e9094e0fb801504a51046006906284f71af413d83ef011d0e8e2ba91ac85331edc0714253801e0a620fbc171001e07dc12983a3053d100e7f080d91fcd0ff687b85e687470a3486f41f7874607da156c2670bf1094e129869f055a0ff41f442ad84a61a7c04a8f9b1d923f147ea828100521c4453884e917da068c72d81a7023a2e9c9098101055a1f42129c25308060e94364440384a6004c7e143fb85020fc2129c31504a61a7c1fd8ec916fa0ff62e090f71ee90fee7798b7d07d1094e18a83fb07fa2df412985c1074a0a1687b8f7284a71dcc83b8f730e22094c14286ec87fb17041668ec687f70c547698b7d1efe48ac7e743e9a0fe41c47ff8285091229c2146c3f7082a0e1414684130aea1912146c31516fa0a320fbc9cb0f82031c0fb873687cf033436f43e3802642d21ddc16d02d608340d38522874b170416643a3892605cc3e087b5044617840648684851b208c14641f38b7207ca159c01505650e0e00a8806854b16fc1524087802a021a14ac823089d051e0a38294841f00a410740c78446031a0ccc19907050cc623e8330874330ec33143978eaa168a1c6c45d06c50dc627e85ca868b162c1a241e986361944446410d8bde249c1d181e9077604321b7c56f0a4d0d8e13f80eb0c4a0822100c47d0a3e1194289820086bb0c543b24311863217bc2da43018b7a120c89742d387821484169809906220c041c6813c869f0a540f14349834e4922118c75d0462298a195c84909c217e2190cdf3003e37b214ac04700021eb41e08437074908e602380010be2208c11c83f3072e0a54419431f80123c1a178c047002a0ce4178847908620dfa0a0c0151f2d028e00a8141014504d609a84148627433c866867921950c16045841881fb03f41d0413583a2145c01c83fd0bde04d407e841705ad0bf621c8fa685d3430c2c38e1285b714c47cb42c3851e0ab420842a7801a3722152c2210d110a860068dcc852f00ac2c783fb06c50a361fb802b070a0752143c54b103d091640f85f1028e02c211fc3a9062508ce23684c28457463c0239195126247fc35e8814842f11a42ad41f386ea1b4c2ec41c3835a49220c2c6350309005e2de8651002d06ee23685a6832b0c643b2418587c627420bac6a70d9e12820b2c00b04661a54704415988d2177a0a7c00f1b31051606d8e26822f11b490640f388d6156a01ec1170079031611180c481cb0ecc00d40dd89fa46e2038c029002a46b403881450691036e62f81750d29030e27180e4802b037400a84b30caa0d3c06186450309030e00a8655062e03740ac85b50a22025c00084b313420d3c49586bd01e6036c16180c30d620ae40a7854d0a12059206dc0db002903ce0ad82a681cb03cc07286d50e79061618b8159231505960b68165056a05aa0b2c16d00a2015404581b10a76190a0a7c34d0d9606642f0823f0e861aba06dc655062e05642da84b3069a036c250875b09c6145422940f384be18c436f40c18016373a02dc76f1f2900d604b90fc802b03cc01a82db002a037402d867d23360d4401a834f0466030424e822b052e085c34e410f850209fc7bf40c18b761f1201ac0dd00b6466c1a880150cfa030401a8f8717163e0a02dc015029e016c7f280dd062e0dcc7d980f921e614fc731405b829e005406e823302ca016c0148297062e1a548f382fc80b700540a78165021e00d4122803f00b608cc88e8f7f05021cb454b416581ba2f540608165223a3dca0b2c37302ca037403d83170382447407c90f325da393a0b2d11d1edd053e01a8f91002a00d406e83171f1a053c7c98165050200a414b8f8f041208548f38f2482cb03047c3814f1f2614647b5414f81823e1c32b83730ae23e0a087c78709e246b200ac03501ba00548cd8351021e3e047d18f9d029e3e845e581851b79053e0358f99050e1cea087c01501ba466c2018195029e06ec0e1802902ca3fb414081a5036a12e4039810f03e6192c3174165846603741a784a9093a466c201869d054205942d7828d07cd0a861a882178d2a081c7da8feb0cbe0c920e1c0dd069e127403584350676085c31b8fed1efa3fa4141860a8377053c06e8015069e12a424e919b06a201ac2018035038606ec7c385af02ca481a0e1c195029e0054035803509aa3dac7c38f8f0c163e4a0a7c19501ba00541a784af2336100c01a81c3029e00a4182885300e60a360da800b18be373a0a7c035002a065403581c3029e037421a833b045618dc7d98fed05d23df2115c233223a1cfa0e1c14f00d63e0c9148f86832b037400a8035032a2f540e180dd069e127416d82178466442c13f836e838703742f6834f093a466c1a8840303773e447c58c271f1d06566798015802a03ce01a8732802b03745ea801501e6065402d8b512059065600a80f3023219747be41198b8207041198641030646ca079c0dd17aa005401a8b511ed5005601a8733006a00543a8405ba23a3de200ac0dd17aa00d400a8f7d0e2e3e4200ac035002a44742c2401581ba016419d8f6b1f0630ec61f8f8b04fe069410584ef038606ec11581a70412083415087b3002a0d8402d8f8f146e2f2a02dc65100b615c47c3405b8ca2037401583f703ca19142d484af0642142c23f83a10a9e1c5201ac05b023203cc01a411983fe037201ac0351f3e016c143803501ba) (ReplayFast.packedGroup 6 0x1c446e7406180c2199a0a2c18b2039036e00f86268103002c6de800b0102036c2e08dbe81b7036c00580811b7e35e40a2815902e210946e141598032368c18a83731b8e072c0a7c6ad1b921dd46798dca81b7002c06d8dce828b004c6e0413f8cae02c4100826881db429485084bb1ea503ae1fb8295082901ce03583f7027e01cc17181d6806f0db401b40e38c9e120c2069275232a02c4123842913320f3441a83cb0b2a1a0425f86cd06fd034e2c684d70a5a0f2a040c00b010216ec2df801901a600540718d771b0e360c239827281c7006404085bf0b76002c06985bf0032005418e800f0ab614fc1db82370e3a20b2069c0d31afe35dc6c38d8508e612da069c0131b560a4c70840818026006400580d30102002c0098dc1003203ac2ae80e31b6a44740078da50f76362a071c5f101da038c015877c81db0054712814f223a1eec6ec40eb803203ac07681379aee477c6c040ed803203b4098c5671b5903b631c80eb802a360c2b38e148103002c00980190102034e6be8da71bde00540798df28103004c005808101a635e400c80eb01b636da075c01500d603cc71386bf1c41034e009800b0102034c06d8d8881a7005400c814501b636dc3148e1c812f00543244019803200543248019012e005400580130103036c7094019810209340698019010203e420a865a81bb43dc2c140d38c46020614c80190102007c20a876c8103007c00c8415012e006e00780db1da5006600c809701a6272c0d38137003641c482c9081075a164c881401b8032025c06989cb01ba16fc0d781a7044643dc0d1826d01da102a00cc09701a6272c06e85bf035e069c11181370102003c00c80eb034609b40768131075a325400d900481db025442482ad040a12441b740eb826e415c1d38ef08033272c0d385bf003243dc11187c10b7e025c0b885b704ce17e47bf4081812e034c4e580dd034e04dc2e1800f010203ac1d5827101da37ea075d0571be23bc43b784108103034c4e585c3034e03ac00c825b00260202076d29d010103ae06e80d30332025c11181371f52007c3f080eb023a07b206ec0dd01da04dc0ac800f02ce39ec82c8ef3075e01047ff84530ae5059e06989cb034e00640acc0970d3e037607680d31396069c0ac801902ce037431e416781a604dc4e581a702b200647ca4159812e0302076c0d31396069c1f580191f3103ae14082311ee5034e04b815901da16ec0698fc5006204dc04e816705160fa4140869518be002c6ec822f045206dc28180eb0fde1bb2145d0a521ba4b8471340d381da0564069828b012e04dc0b3827100160a4464a90308523171c6f1428b81a6025c076804702b204dc0b384bd0262068c1c585fb0dda0a2c8304167808e0dc410f816708ad0a2e25e9013071a10f2069c0ed0b8a025c076815901a616ec023813708d20a443ae8f7306e2083410f8669055a1144274828a86e321242fc84e1092a15042a482ad03620cba148c46921aa1e9c70e40d38b76011c04b813720ae425c84d82810a0a0a4434a910b1df63dcc11390990f6e0dc406985f881db11fc07683e3076a11540ac81af012e440c1f484e9012a0ab223fc45508cb0a0464d445790720ab21f1c3b520e21da487b8f7308a61c0a1dac0ed08aa09c40768159076a1ba43b783e2876b03b422a801f02b211a41da8739074f1dbc1d343b5835e025c1da445588aa025c84090f7001e3c6c009845688ab03b41f58097238a11521f5c0970fc10ed6148843d1ee613a4156c11d004a1f345d341af843e06c40b740ed81da056412d824d026e025c00784fd00360ea41da81af043629c40b682ad0261093609b824c876b0ed482f41af85163bb4538826d02620814197814303c103b60ac8137012e426c0b8837102da05bc0d380ed1ee617e41f581af0e6d0fae08e8095033207b21b8c20d07d50ac62cd838a85170a042e5415985623e84158828b25d218ec0ac863c85630a2c04b83710562036c87142b1812e19cc15883af0036025c22ac00b1c5d0dc61458371012e115222bd0bf08a6408a22ac0db0d3d0dc604b8469070205642cf800b1b110ac606d8eaa85170eac09b86a1026e093412d828106e204dc7d4425b826e3ed404bc28b012e1154134845d103e096c00a82b10026003c2ad8e3885630a2c22a8097103e005409b82b088ab004c22a828b012e04dc22b83ad0cae4a2a22bc0151f4d11561458013002a3eda229c31716f9110603c80b7086f050c10242b1801e0ac21d5c1371f290a2e14587b0853304dc1d5428ba1be0a2c21b80f9053110de86f844105160c5c0718b7d0ace002c8e18d7a851704dc22090df062e10dc5be91c30515110686f8381088203e4227c41501c511061c085f121be079421bc137048110961e98356882f07840b54081875a003c88791030ab206840408600826f04dc3598425082e10dc146876c886f004c20b8bd6884b109421b84170b820c545be856d0dfa4ba221bc4170c75109620b876c853b004c14e4419891624c220bc0e3062a2df42e090f70b090afe01382be87eb43dc7b842bf8be214da129c095023a1aa40fb80bb871e02ea0fbc023078a1b9a05dc2bf0176212209bc1f7012e0c5409b90f304a50d9e87b8588826f07dc12985c1090a31e44c18429026e025c20a801506ce110422b842907e90d9e12383670799)) (q (ReplayFast.packedGroup 6 0x9404a821b03c2050c12580748123232c08e8025012a076c048918900a206c415681a90a86163c1de85268353009408e809100a202540ed918903620ab42a1835d03c60f22048c1950122076c04a81a90a8610b41ae83c88123076c4658095065e07040d882ad0122165c2c781e30a4d076e1ae811d004a0254115822d0b2a16740ed841b0a4a0f22116c22b06ba232c08e8025012a046c20d8541092a088c3e085f904ce07b2115c35d023a009404a851d020215e429a83448177009408e80bb03f70f140288431017107e62ca85490235077e42489c30bf1070608e802500a207e419741a9804a06a415641bd875a0cfa0ddc011015d06a617f82f5035e078410f804706f901be5b787288007000c16e82df00dd067e23592ed1c61062638291ad134215dc1708408818311a407882a90181061e25091f7070505b61878b71069905962e083ba82af0bcc36284090b1a13ac250411f88c20de40ef411989ce067403c40c19b2a3be43d38f0a815f00541cc40a180123c3a043c00d063d0206131826702d901ce2ce858f037e0572030c1cf0aaa1f5202ec5bf0f2a1a2c20b405b802a055a029c5c100a501668c992a72425014e0509212806f49047c240339f02006e9208019803600647c98f8506e63e2c0198f871b76170400a8f890f9648ac7b5835708a600a4010918f1f22021c0c583511f1a49840c181870312326c360827504de08341d0820680673e1400d806b1f1a00647c982bf07a639440e18ebe80373e149758f871b7600547c48f83003e1f2c00491171d7d00662e0846480270054011918f04f608ac247809a801f14f4401400ba1be046404080610232020486f800b070a0902005c7190232020400590df06e61dbc1e9816521be002c08c80810ede0dcc00c805d0bd601ac00a80ed05f2009c2df864d0d9a00cc05a855d006e0b542378161001e0ee405787930a9a08b41ea400f802a1edc03b81430135002e08c831900ba1dec005801b0025002e08c8081001e014c00a87b7070a002c417400f8232020400c8053002a1edc00787bb0135003e08c808100a601ac007876f070a047c0e0800b1c0e1124704405382320c6402e877b00a60464040831921e6067c33080530232020402e8059004e16fc89787c3068e12341bf833303ee185c09e80f509d201742df8081023244bc22e843d001608ba029c01317aa014a009c76d0c92020402d8119010201cc009838520cd01ce0408119070a046402e85bf010244bc22e8301001e07ec2a280730382004c836844920dd01ce842907d088e41a2029c05d0b7e0ff2007c05d0b7e046404090df02e2014c2ae80c1041a1db4007800b089a3682029c02707ee1af40758645069612b43c2824900e6014a0cfc01f0c45065e32686cf08f61a020a7cef501b23bda08cc11900321aaa08cc38101021c6486f800b032e005418b805d0b7e37146e691df08ca36fc6e78119029d065e00a805d1b8a477c0078dbf1b1a008c14840b585ba0cda051c0a30169030632685bf02de03042db40338b7e00cc0b540a38962028a076d2c90b7e078420b816f032e1a0a06ec1f52401030636880a0812f0444178406181f2078a02ec05d008e113c060405d8182017404b808100c203740f140618026025c040805d0182018400c80271e520f0415f819e81bb007c06e4061803243dc00780611d660b4c7574061837a3ca202ec0c1012e020403080130032003c0d485f1037643dc0768237064e01741d486991db506ee00a827907e906a600781a91d9e08541658208835343dc076c76f01b61052030c27700260304076809701020afc00c800f046206ec06080ed012e020415f8faf0382002c3f890e9053609d47d8821508da130c0d48060837701ac14e8ef881db030404b8081002609dc12680ed046206ec0e081a505023ed2126c02700320f040cfd12f02ba041412685970a9a04f402a81a703b615141fb8fbd0382067c7e142778026025c04080c1002a09dc13c82bf07d909de06080970102004c00a8277211e175c8844277802a006416981bd06cd08c60078277046106ee85581bb215903b600c800f01da0a7478281bb1e050a7601c84e9056109de87b8608837b09dc8974097812e02040de831d0182002c19081e2837b030400c829d05c6417c82c84cd0876003c24e8eed0c8a06f2171c0c10102009c14e8019078244bc2a281050a9a01540d38013070a0b8a14ec015010206f40608015003244bc14e827788f20b4c19883c1066604f413b808d067904e624e86b9027106a60d481a0853f069c90941e78b5a011c87940c1870203040cc8019053e004c182865b0016003c0f382731b810c162e08240853f030402385ad21e60202060c0810182003c009829f001600641828da90ede36aa182c36d0f6e03e46df40c183321c6464d82810026030400c831502e2002c6e08373060a37142ab86ad25be1fc21b6cdfd25863842182c30708ee16da171c7f120d10ac6127843c853317c40b890df03ca0d5a149c1e102dd0a46115848d04f50a2e3a184ce84b71bd41cd83c280bb0174193424d872a2dbc082c335020a0ce2118c4151df908be5c38d988453484c1c986c08267170421982b7026508065b7852683af12641238338826716640998338836f0ecc15841998026005478b416780460784182807882b3) (q (ReplayFast.packedGroup 6 0x1f4005801a80fb00dc032803f1f4a3e7c7d187330e5a0d947ce85311f2e159425392b080cb00fc032823905b5019603e803f000217c40ae83a9028e08e40328fbd1f761a5c72b406580fa0a9c01f80010be205741d48147008e01940448e5b0d2e3f42044c03f000217c40ae83a9028e00dc02390f701123f7c2ed844708da1ddc7ee4089808e036407d81ad06b235e203ec29906ca00ca01bc037002a00fc04c8085008e019421a82db021e43dc02fc5832212020a01bc047000a0f6c02f800b007e01f401b80c301123e0404f8e528187002c01f8f931cca027e04f80a48113002c01f8089013e029472f8e5d1af218d472b83590e021742052c04700020f043e1821903f6185c21180f50279022601f80471f1a39447c587c306a2029201bc00b006e00fa03ec00b007e01f401bc37306ca00da03ec03f0016017c03e808907f63e4a044c03f0016017c03e8031008e027c061878d019e03541d480890b1a033412d874d0d6a089c0d68695080502261df8001037e0ccc044829705ce15bc2ba842f04bd035604f80470002057419a8339043216bc26e858f0dea1d3412f40cf8fc61e3402380010c9a1e5403c84e7044205bc02982ab0ff60334249848d01360ccc0448413037e03f2061c03f00be027c05dc0e70731027e0238001104615940758295015a1cac40c81b907e618ac0ae81f50b5e030c0aa407d9f023e7c1b281ad1f3a027c0c185a080bf002c02380050316017c7c081350e11017e01f80010bde05741d4814700be04d403e87631cc901f63b18ed30076373a02fcf9307f6394201fc03f01be00fc7ca836500be3ed403e8fad00d63ebc0678694814b11344fe926080fb00fc7d3803f0871017e01f80d50c120d947d68f6f012a3e5402380050be245ac7d980bb1f621bec17e403f81aa011c01f807d0132017c7bf407d803e03e43138583013a026c7ec869905320ea40a583650fe6177201fc0d5003e03e431385830016052c1b285dd06a60c942388473090e020c22e861b0dc2160c04e80470132194414082090406083403e80a509d21a2406b80f7007e22da0a5cf6b01323e2206ac14b01aa056c00f8141001600620adc0d501bf002c7c140d581aa00040048dbf0c1a039a06ac14b01be056c7618fa707ee46b41a580d509ae0d943c2415b8296007c177814182823e6a0a5c5310287011c87b413f979600341a885651ee10476915827c822314cc7dd40ed9b8600347db40e7802219ea071cc9517c1034e24385e3089502ee08b8f288167423c8458f4f2112045c84840b18ca608f414540a38b0e35fa04bce83179639f2048c2f505be0c0a045c00b1e49019600b82450be20d3c09f404b8a620502020c3650d660194020804a80cb01942e087c5054d01965ea85c1002a0f64878838909d20ea419a821906a2163c2188423247e107c24e800108b5012e2e087c517aa005c00a804b21e249ac27483a906720cd410c847d0b1e10c421180590e0e15ec3a781cd00e9012e2e090f7095501065ea801704da0e7c15787a500820004105822702f61a3c04b82d880830e7c5c382b50451005e93a83a9010a019400b8483002a002c2068c790132135c0258f870082119a042c483184607a418080650ca2120c00a83950722116404284d7037e15d4025881306ad01962de848307960ce405d84830b7a194419c83cb0a8613a400b86e10fae0264042801501a60194045804b1f0d022e7b980910c75019624185bd06724a4c1e5405b9f8e0d646e14017802e1e7400a8fc2809710a41b2837e802f066400b80af0096005402d80111f6d016e93a83a9002e02bc02d80b300c9016e00b805b015d0196057801524ca0194008807b218d01962de8483002a0c548b58365184631e40ad87348097120c13483010161005e12280e324ea0ea424185bd232a0d44051804b24ca0d9400a80170ca2052c21480ed06fe135c03284e908ea07342c6840500ee0b5c0bd81830116039c930807b1f91039e1c58fc68117022c930838b21a5022e1c590d680970c5424185bd232a49d42148245002a3e1c025926f06ea0ae424e808b1f090386070873111f6039c47f404b848a3e1c18a84830b7a038c8ca92750852005400b86510296028c07682f90c8e0ea423a837f0096135c0e9874700ca18bc274838681db16f48ca80ed06fe044413240a3890616f48ca9275085209140a584750ca2005c00a831503160404051837f0096065c088c0cd0e421a1c10e81668147120c2de919524ea10a40f980a280970be417b842906fe066c2c687eb080a012a080c78d00b9038e2de801501c502ee1ca81e881230a0c101408b93ae3e32040c5ed0c59014608e8025012a024402881010286022c0f0821b0bf2079c040408b80a22e9c04a811d01220094080814305860a2412988cb065e1f244e581f900f2086c0ef4051832a024400584e9035201442c5851d0ade15ac102808b065e0ea48b481af051e083c1c58f86811701442b787a90409014604a811d00a216542a0811a80a302ec197809100a2022c0d481951196149c047832b043602dc21b81e081770244028808b03520654465854322d2044429381af0b221102028c1a9032a047401280510a8602ec1e441a9812a0244465811d004a165c2ce81f7011a0144210811b035212542fc91590f8106a608e91890122) (ReplayFast.packedGroup 6 0x3de26980f4808303d426980f5087201042e080f701e9010607a8041037503de232879c81eb005407a85c11f4e0eb42dd8fbb0b0e370207ac0150636119487b8fc31ee21f140008fbd0fba3b12079c259035503be6e4809f1b8d03b6065818081931a040648c2281d703ac6c080f31c2903ae8ef8d831c3e173c2b386ee818b3d947a88e45018a36b206dc1570b3a00540c340d7832209840b440d5802a02c2067ce19014e385a066d019202e210473340cb844e081c38440c5876e161a061c315000d000600091b4817f00048d040b780020312058c0010bd102be000811a815700041b140a9800204b2052c00103d9026e00087f481330004879409780021eda04ac001082902460009100811300048dd4085800203fa041c001017d001e000800680fb000408440738002041a034c32306a20d0c1ab40658002078a00fc01f22a1018e17b80b080bf0bdc048405b80163e1a023c015062500e60008b86806f00048c74029800200a48c74035a1ee4052019c2350be9007e8a984db069900760b0817f003a05f200dc0971d01005e0ec81ef031e1faa009cffd0d36418a002d02f013e40a2000c001002610e40024013800a006c009801706ca06f47e34017800a002c00d81bd1f0d004e002801b25361292002c00500023e9c06d814300250016005801900020d9400d8015000a061c2ce86c507a203e47d98fa909023eaa002c00106ca004c07c8fad00363ea400a8fab008e001400b84fd1f6a062c7d780a701de072c11e823b041a0a4c72a40178036000407c8fa9002a11147d5401380023e5400f853102810006000804b0036000404c8013002e005421a81431ee63dac04185830c4e4424008810f008202ba009c1990003002c00d800100261efc01980130002006c02380351f0e3f341b28fc721ee175408b8fcb24ca3f2404f80ec806b004c00080211f2200d476887dd1fca17b4902928d0b4201847318191061500d61b28fdf006a3f9404f82a11f8100d62f681d100c2482a019c0130002006c7cc8f9b0aae3e8a009c01b0025000600d80010027004c7c38f89074a3e4a009c01306760d9401a803300be37140ff8770806b0d9400d8fc71b86027c7e481ff0d2500ce00985a1030615941a88365006e49841d28dcf1fce07fc3bf4013802600cc00d83088067004c0198034806f3f441d28fe0806b3ee41d28fc28067011c03284651fb1004e00d80471f323e6c1668fa48003011c002818b00021ccc7cf83651f3a027c16d400180660014023868d00360d9401a80010df2027c7e340018ca600d40028047031616840c781910aca018c1d8836501620cec02f836900b600dc0c086cb09f2076424e81b9000202541b2809f1fba460c79840018002004c0ea40378ca616840c781910aca018c1d8854706ca02c41b48039000a011c0c58001022a00dc04d87cf043e07f411482ab0afe062438340378ca616840c781910aca018c1d8854706ca02c4002804703160cec01c801b000202dc039827b024e1c8c08187070e0a46b41e88069013e2e3c01b83c7058901ce04a8047061604cc0eb861c80c716840c781910aca0da401c8005008e062c038807d00e6026c05b806308861a94390870680c7194c0c081d905ca1c1c35b871f0469016e00280470316194c6e4805b00fa095a02dd22b0ece16847f19215044e018a01ac005008e062c052868d000a011c0c58089006a0d9432980850dfe016c7df826b06f5016e006876b1b96032c194403586ca006c02380051f6e1be47e3805b1f9600d493091d72429022600280470316006c0768089014b0a9c7de408986ca04443ee81cb0112003476281011cad02266c681011af10216243805e80fb1684329878d04f61a3c38f848d054901ce32985470442184a038c0c70abe05ca032c047059a1e7202fc0c31fa500fe2bc83a2807315941b4836b008e2dbc08f40379cae0dcc72e40358036011c3bc8f98803300647c0401b807e006c2f7814700d600dc0238001006a00e41b28061062204d40ae87f907520644347805f100a112c2f7815d00e6499411080c9021a1a141fc81f4807300d401f801b00d600dc0058f8100323e3c00b8f89098a17fc5478038806b00d40058032806b00fc00d85ef028e01ac01b804700020d940308311026a057490587f9075206d40c1805f006a4bb4731405f9b82395c01d8ec4806b4bb472e85811af1006e00d801500be154c0328037007e006c000803500e2017c04c808500fa002c7c940859e461e3c90a407d85062cbc88484f480e3017c01f8065003610d404280371f1e3e847f5884b165e020a02fc03f003610d4042804700be3e8487b808280bf019400d843500be3e7c7f387130c1e02a202fc0370036019401f808506ca011c3ed83310e4a017c7d28fa31f3a059438886bb0c6a4b445b5405f806e006c00a8065007e0d94000803500be3fb47f08fc31e721aec31a82150b9a19941ac815880bf00dc00d803f010a10d400080350e2201c4140805e80e30a0c88486eb0e5a3cda00dc01b00fa019401f808900e202947de8fe701560fec72f407186ca00dc01f8fbb104602ac2d081fd1b8e0024765828d07ee01c404d40a5807e027c7e180a507f6395a061cfb91fa2027e2b282cf0b41022601f806500360cec0528089001a35e2044c07d00ca00341fd8dce8037)))) (q (q (ReplayFast.packedGroup 6 0x54051801f0162083403c80a90886018c0c081b5034a1c2414087831e3502a605481cf01d9028e18380d68143020c003803706ca1dbc04580a104c2097406a40a1802a048402880650142061c06d859d240a1c248cf807905da0bbc1eb840a8143005400f8037011602c410680510242028434780cb02fd028600a823d00c606040da81a50e120bbc205408b9396088c3ca81068107005424340439396088c04180430219021e7ca806905de10e4393800700523dba040c7950d0501a606f8069014101362f1804c80d3021c034808123be022a040c08700d2002c0408051075a44a41938f8f08ba047a040c08700d2002c7c991c51f1e272c0d3800b034206d464a83ad221e180491e83d10c6602047fa406980d2028c00a800b1f0e159c0828e72814700540514069802a002c7c98069014749dc00340698be20d5c2fe83a900d1021e04380a180b6027604a835681230d54003408784e200540058f8880fb394c10b8fa0809b09cc003403f8aca0da40dc80d1030100f62d08191031e0b440798817061900d601f805f029900ae2b2836906d61cac2868108804b00ac21f4013801a001e00a8013004a001c01a90651cf2415401e91df042e156c7a2807d20d500f601a80131cf2001c2d485ab009900d60038025002600f401a85a90b5616ec0268e851d220eb4051404d835a0ecc0db83f125da2e3c5f68601071609b40da923d07a21c3c31984e90c5a1c2c864403d802a004c68d8d171d1e42240d683b30ab6440c88781a3064606dc297855904fe103c264913a806b001c0128013006a3a148ef83ad1c8644a474a92ad016d00d60038025006a00f47d383b30016085c2c38f8f06ca430201ecdfd042e384201ac007076606b40128659006a37f48ef8c95036e00f43014035800e009401a804d01ca072c849928d211900d632c801317f200d403ec45d016d0136005903d06ca422a01ac3b3035a477c5fc91030646308422f8463036e068c30184f306b609bc1cb4007802a009400980072166382c7469087076e085c2ad8587216a17dc22e846b016e3d6a012c007062a17047cb80251c16021c00380010509009600a80251f2e170418a807d009a3c240008034809b005402687dd251a42ea03ed09f002a48ac012804d035a170418a801300fa00041b28021028a033203ec025009a01f46ca87dd251a383a03ec025009a00249468f0d03960d94785404d802a170418a80131d1e48ac73380011c721f74749818b00423a5a012c0150026001c08a8f97000e00941fd90b6804b3e5c18a807d00020134012407d802a1fdc889404d802a01341fd90be809b0e940504025802a38341d28e12802700547dc80071f6e004c01c8091004a00249158ed8804b48ac6eb40138026009407191df002a027482a908f016612ec2369215042a460c84982270272199a009c0e3004a001c026801300fa3d3c7ae92e11b5501f6018805100fa03a427f839d08ba02aa03ecc9500f9004e7a2905500a20eb4009407d8cea03a2026c5c1009a3d1437e80fa809b1704012922b1936185413684e9009a01447b8404d809a3cea012c0e30236009401c807d1d6a0e943ee8f6324ca3d7a03ec0c70f6a05cc27283c506fd009608d80e3024e009483390691e8a1f040c184df24c10096071811b01e201742df803121ee326c074826d075a440c27483230dee017c012807c824f038c08d80f100ba16fc0188f9708ca43dc07483ad221e0ba41e891628237046c8ef8fa6823700e405d40f1802a002c82280071f0e049c7a091df207a03c400a800b208a001c08d8f86824f00540059045000e3e1c0288ff102372f8400580071f0e038c82392e11bcd038e00a80070016046c1b28f87208a40f48ef80e31e81046e00a800b02360d94822411b800e046c7058039010d046e0058365245603c60488ff0800f001c04d8dd7012a187a074d00702363d3a003cdc1000e16fc004809521ee3bba003c007024e005407490651bde44b400484e90a0244a4777823f20dd03a600a80e904a243da074c27f04120844109817704160b2427781dd001603a41778de681d311a42be912d09da13dc00480f106be0d6c0a887bd02a603a2003c3191c220024767802b000d049e7d380fd017504966f780951be2373409284a3002a00846e74125802a3712091c19302fa0d2c1ee8406820b025c1ab410186321dea026c0150b82009403981250246041402681012425048617f821f02520292001c0990032000c0c040d3802a034a07fc1cf01fd02a600a8365030e036c2ca875b013602a206bc2ff0366035a08fc5bf016d046e0288e8481c700540288ff1208a038c7c341159d1a3a3c1d28e98822315941b485c1083202be047838f024202ba086c433014904261c781bf1845011601c85a10aca10ac2e08419006e456c084801d008a02bc8b38056808b02f40228c228213484c083c043014904062c8822481ff1a3c1bb807881fb00ac06140fb80a23ff207cc56b0809012e03a8077004607f200ac015009503de0d7915b0d1e105a07ac35506a63612020c12f0576136200cc1c9039a01e200ac0190082129400a80bb00320a1c3ce876309a6006600a80411f6e03d40cc8019002a1d8c7e140f5850e02ea020c0f5001a010407c80f71b921f14372404180820bac07a40f9808203d42dd929b0a65) (q (ReplayFast.packedGroup 6 0xce1b285a1031e1b640bc856506d20dac11380310b4a0ffc06e849e80630c5405f85c1040e43dc1069213034e49247bc40258e1216840bc818f044e012405d85a103220d9401883e702f200d40128709031e15941b4836b006e170401e82270886010c2ae8653005e00cc037872e80871d8c1b285c121ee081c002820d0866010a018c0bb0b4205e401a8709031e00dc1138071026600c4021802f009e013411e864d0d4e0204029404d8b42063c02440278e120c5401380bf0b8243dc75e40278176009c0388035006e04cc0188043005e0134027c56506d2132c8d68c2307e607d2026c0270b4205e43848191031e089c024823d0c9a1a9c04082ab1531012690582f5008f06cc93692128087005401b85c1007a00b40818427040100c62b2836906d600dc2e0803d0df600bc0378102804f02ec1b287090b4206440c1856506a217041138ecf004e4854103820d006204349308eb880630d9418a80bf008a010a013c0bb06ca3b3c2d0870902f2089c18a8027017e011490a8042804f00d4379802586ca16840c786d90aca0da41b580370b8200f403585a5005e02b41ff8103015e04ca00fc035020500762d081830aca0d441b2803700d6009c00f801d035a39fc0d692611cf9007e03583651dea027c77b401da4921d82007c011001a36746cd8d750396365a001c069010e000c00e8007003e00440038025001a00540078d98804b0d94154401d80d2021c0018015003a007c0238351024601240128031035a0edc0048daf1c3e0364710806b01d5012600a8d9906c23c52012c01d008e0d44091804900ca0d2c1e8910f0049012600a8d8306c23a72023c015003a158c5c5802500ca396a012c0151f8a007600f8025003a019402386391b16012475c404780ca011c2aa401d86ca0072023c1b5033e09ca00ec01f004a007431c8eb8803b009418b801f008e02fc00e8639009313ec2c340478c72010e75882ef1d5d009618b801f004a02fc31c800900850096012801f008e18e40358009038636ca023c639008d0096012801f0c7215540da92ed008f00246bb4025803e002409b801501d604c200ec01501d6362a007c4c11b15000e0348087003a003c0c081b525da0124023802506c2003c0bf81830a2e000c00f84c124c2392a024c015008e003c28b80030092029c74f40498ac20602012c015008e003c28b8025014e3882012c003003e09cc012846b1b5a159c6bb4047802a003c1ef80471c3e007c31c8db0808f003c1ef8003003e011c026800f07be011c00f8567004a04ec024404d8c723922023c015001e0f7c7e8401d803a020c003401d810e01a400f8003001e0f7c00e8007008e0d4c260800d0a7235da023c007008e11ac7984047864a111c1aa8e28803b003c0c081b502fe060c02382a3000e0f7c00180d30b7e0884326800d003a0d4c2e98255064900769768d84801f089c007820d009a088400e804f0fc6110a027c007001a081c092401d802a011c007804d04420064027820d044e000c00f817d0fc6007434782590886025401482df030e04ac2ca858d0a520cec0288e4f1cb2081c02ad1c3028101462b38f73035a0382026c015003e0144085804d002a042c00a80491f35014631f800e809f003c02385550032088400f8003044e08340da804e809b37e40268df2809f013c9768050809f013c103801502160c92007c7fd001d01466c38d7d242a35da027c35106aa048c0034049864a09cc04840439b4e0bbc6d240238082001a007c02302de16a42df801f044e000c00a800f01a6001c2b381e500f20314866921520e1003e00a800f0086013c003871b03ca2fe474d402380460af417a80470092001c02882430c9a05d454c4051803e000c04a8051002a093c2ad4051802a003c3038326809f00540078d870f4e3a9a024c1a722ee008c15e82f5008e1f9c0b180d304861934344845d0682020a020c00d0249008e00187e30365000e00a8047003e019404c8023012e079c1b285b10b66001c020816f05f606c40e6805f00c21e340018077011a126c202858d0dba125c34380d28083025c00380990b620d940f3802300ca011c00f801d02d60124027822702f20144347800300be01840468077093601041964051841a0adc02a83a9001a1fcc1038df4809f025c0038181039a01740694049803a012401188170302006415b804f00ce0212024c1e7003a05ac3f1802300ca05e40798049220e083c046868f056e015433580728093079c04c801d02d6008c02482b7009e07ac0424049813216c404b80650d1e000c02f8061011a03e404440478322028c0f387e88087005400780f50649007e023801f0b7e272c111879500ba06bc052808b009200dc00180ba803f011c028801f008601f43b782ef0e361a8a03ec01f06ca001c008807d012a028203ec5e31f964a6c7ee4047803e010c1b2804700fa001c05485e31cc220ec7e540a9800e025400880a181823b3a03ec04705de01e404a806b01361c6c767902b038639b203cc71b1cc2159c7e54043803e010c03e80478b7e088c3ca810c80871c243b782da803f005404180070142028c01b8365003e010c05880a9041a087c04a80190fc605f40c080790306089c11e80470ace081c73d40438b7e010a054c0150106001c05080a3003e0d94058820d043e02a406581f08153) (ReplayFast.packedGroup 5 0x1704000915b06ca0f9c011817f030215940228017030606d41a892ed0035001606183650b8200048ad8023001e001c0bf81810aca00f41b58369008a06d462f82ef001a06840d39213043e1a3c00c82e5003e00bc3958109235a162c02c81c70e0e001200fc001001e001c2b2836906d602bc04d80010b82456c1b2800f000e008c0c081b50342069c909821f06061594022836b007a162c0108461003d008604d80010b82456c1b2800f000e008c0c081b50342069c909821f0606011401e8569003f040c05e82471845005e1b280450b82030c011802b007e00bc2868110801f00541b280010b820c54177800f007203dc03280bf1ee600442328ee30042018c770400f800200341778365062a1e2c5be809b001d00362e0915b004606040da80ff0013068410f829e8003008c0048315000203f40618017001a001c0c0806d235a127400f8b51004e3e6200fc0151e463dd48c18f7a802f00540118009062a000407e80c30b82005c0c0806d235a127400f90f71bbe37648c18da4803f005400f4017802a0c54004800101fa17040b88017003f37c46f9922b1ba5005e00a800721ee377c6ec8da5242a2764119918319360b04263807e80130d9400b911b002e0044003801f00d6181400480150b820c543848dcb1b8a368c6e18117074a1ab46e7401f8046005c0bf81910302002436382251b920d249094017802a00941b280230b820c54767801f1b32362c6cd8d910976045c6d08d9f0316018c00b8180803f030c0118181036a007c0168032803f005400680070aca1704012836b056600f409980c3005e075c0478b6f003d009601183150072019405f8025030206d4019c2c7034900c600a8d991b2e48ac6c74025802a00246dc811d1b89008e018802500461e342e0831501321f8c08c8179000203f401986bd07de0524049807507a243dc7b98b8f1c9d00ce003800d05de36e2018c315004a02641b280230f1a17043f18119030614c400381ff0aca0d447cf92611f39009e00a8fa11e4e3db420e8f9a8047009418a8099033a089c12182f505f2009c0238022804f0c540128099033a090c16f8b55004e03f42d083ef00960f4420081f518460ea401883891f3100c60128315013206745aa82270099009e0128365062a000407e85c1004e16840c1803121ee36e47bd8f7d027e3dda018c0071f3201547b64027804a0cec020822704160c54012800106ca089c13f800d002a377c6ec8de1079e376a012c2270e12009c0128031002a02ec3848027004a00cc1b285a1031e1b640228315017e05e40c8856508560dac11385a5093e48041e387e500ae07841eb810f0415))) (q (ReplayFast.packedGroup 4 0x2fc1d4800902da19bc0648011019e00c400783e100f638b2008c3150aca0da42e0803d006e00043ca8023000a484c11083030302006400d867f001a005c07f8c23079a02fc0da8011034a09fc7b98f790fba3af200dc0170002001490982210f2a008c0c080ff0fd61a3c172856506d2170401e801b091a19c43cc85f30e0e06343c840178002008c0028037242608843ca8181003206d408080168037008c00283df00021e5400485c1006e15949098221030200640da8303007a308c132800d0036005e01680170039006e0008023000a0f7c90982210f2a060407f856506d20c541e680bf01de008c0c081b50022005e08781a480230004002921304421e54011818100320f92007c001004600141ef921304421e540c080ff0712033a006cc230b822dbc8ff83bf0aa2040c01740098002001490982210f2a008c0c083df01fe1fac34782e50aca0da42e0803d062a193434886b7016a12d411a81130cee2dbc611870702be17ca002c0230d85000600285c10002456c0118181036a002400c4005802a001418a800f000e003403280bf00223bcc778922b1da900360078007000a0d940008023001a005c1a880b90752006c00f8e7d030a39fa00fd2ed007607146fb401b9c6a06b40a7401781ce38d477a8ef724c21884976400f800a) (q (ReplayFast.packedGroup 2 0xc000800500b617041ab86fd000e000c01480010b91001e0038013000600042684009802a000c00580011f110016001809d0003000400292130442008c3ca800d001202ea006c0190301002618a856506d2170401e803700021e5401180052426088418181810032006c33f800d002e0f7c07f8c23079a) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37598 : (runProg 6 (evenMask 217) (s37598,get4 s37598 0) p37598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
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
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h21 h50 h51 h54 h57 h66 h68 h75 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s37598 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7438 u89 89),(R u65 Z28 65)⟩,⟨(R u96 Z1247 96),Z5413,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,Z6144,Z2021,Z2021⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z6842 u68 68),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z372,Z4800,(R Z7717 u89 89),Z372⟩,⟨(R u21 Z1484 21),Z5621,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2169,Z6312,Z2169,Z2169⟩,⟨Z2993,(R Z6989 u89 89),Z2993,Z2993⟩⟩,⟨⟨Z666,Z5100,Z666,Z666⟩,⟨(R u96 Z1649 96),Z5772,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2314,Z6543,Z2314,Z2314⟩,⟨Z3151,Z7133,Z3151,Z3151⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5256,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1870 u68 68),Z5942,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u48 Z2460 48),(R Z6723 u68 68),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3434,(R (R (R Z7321 u11 11) u75 75) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z3885,Z7468,(R (R Z167 u2 2) u132 132)⟩,⟨(R u82 Z1351 82),Z5475,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2058 112),Z6197,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2827,(R Z6865 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z472,Z4875,Z7751,Z472⟩,⟨(R u32 Z1530 32),Z5692,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2201,Z6340,Z2201,Z2201⟩,⟨Z3028,Z7019,Z3028,Z3028⟩⟩,⟨⟨Z704,Z5144,Z704,Z704⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5807,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2339,Z6580,Z2339,Z2339⟩,⟨Z3191,Z7168,Z3191,Z3191⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5283,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1919,(R Z5998 u68 68),Z1919,Z1919⟩,⟨(R u112 Z2483 112),(R Z6747 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,(R (R (R Z7350 u11 11) u75 75) u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z277,Z4560,Z7591,Z277⟩,⟨(R Z1408 u89 89),Z5526,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2110,(R (R Z6244 u11 11) u75 75),Z2110,Z2110⟩,⟨Z2873,Z6907,Z2873,Z2873⟩⟩,⟨⟨(R Z507 u66 66),Z4932,Z7784,(R Z507 u66 66)⟩,⟨(R u32 Z1573 32),Z5722,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2241 u75 75),Z6422,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3060,(R (R (R Z7057 u11 11) u75 75) u89 89),Z3060,Z3060⟩⟩,⟨⟨(R Z749 u11 11),Z5186,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u3 Z1774 3),Z5836,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2375 112),Z6628,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3248,Z7218,Z3248,Z3248⟩⟩,⟨⟨(R u21 Z1161 21),Z5312,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1957,(R (R Z6038 u11 11) u75 75),Z1957,Z1957⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R (R Z6770 u11 11) u68 68) u75 75),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3654,(R (R Z7368 u11 11) u75 75),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z310,Z4762,(R Z7696 u89 89),Z310⟩,⟨(R u96 Z1450 96),Z5562,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2139,(R (R Z6271 u11 11) u75 75),Z2139,Z2139⟩,⟨Z2965,(R (R Z6929 u11 11) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z621,Z5062,Z7830,Z621⟩,⟨(R u96 Z1605 96),Z5746,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2281 112),(R Z6506 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,Z7080,Z3105,Z3105⟩⟩,⟨⟨(R u82 Z920 82),Z5230,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1834,Z5864,Z1834,Z1834⟩,⟨(R u48 Z2408 48),Z6691,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7262,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u32 Z1210 32),Z5377,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1993,Z6104,Z1993,Z1993⟩,⟨Z2674,(R Z6791 u68 68),Z2674,Z2674⟩,⟨Z3741,(R (R Z7387 u11 11) u75 75),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3864,Z7445,(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5427,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2027,Z6156,Z2027,Z2027⟩,⟨Z2796,(R Z6847 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z379,Z4808,Z7734,Z379⟩,⟨Z1502,Z5643,Z1502,Z1502⟩,⟨Z2176,Z6320,Z2176,Z2176⟩,⟨Z2997,Z6997,Z2997,Z2997⟩⟩,⟨⟨Z670,Z5110,Z670,Z670⟩,⟨(R u96 Z1653 96),Z5781,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2319,Z6553,Z2319,Z2319⟩,⟨Z3155,Z7138,Z3155,Z3155⟩⟩,⟨⟨Z1009,Z5260,Z1009,Z1009⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z5958 u68 68),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2471 48),(R Z6730 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,(R (R Z7325 u11 11) u75 75),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4124,Z7478,(R u65 Z231 65)⟩,⟨Z1362,Z5480,Z1362,Z1362⟩,⟨(R u112 Z2067 112),Z6208,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2834 u115 115),(R Z6872 u68 68),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4889,Z7756,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1534 32),Z5704,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2217,Z6348,Z2217,Z2217⟩,⟨Z3037,Z7031,Z3037,Z3037⟩⟩,⟨⟨Z714,Z5152,Z714,Z714⟩,⟨Z1749,Z5813,Z1749,Z1749⟩,⟨Z2343,Z6589,Z2343,Z2343⟩,⟨(R Z3210 u118 118),(R (R Z7178 u11 11) u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5289,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1924,(R Z6006 u68 68),Z1924,Z1924⟩,⟨(R u113 Z2507 113),(R Z6754 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,(R (R Z7354 u11 11) u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z287,Z4720,Z7602,Z287⟩,⟨(R (R Z1412 u75 75) u89 89),Z5534,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2119,(R (R (R Z6252 u11 11) u75 75) u89 89),Z2119,Z2119⟩,⟨Z2891,Z6911,Z2891,Z2891⟩⟩,⟨⟨Z565,Z4957,Z7793,Z565⟩,⟨(R u32 Z1577 32),Z5728,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2253 48),Z6436,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3077,(R (R Z7061 u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨(R Z773 u75 75),Z5197,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1812 u115 115),Z5849,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2385 112),Z6638,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3258,(R Z7242 u89 89),Z3258,Z3258⟩⟩,⟨⟨Z1180,Z5359,Z1180,Z1180⟩,⟨(R Z1971 u118 118),Z6044,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2647,(R (R (R Z6775 u11 11) u68 68) u75 75),Z2647,Z2647⟩,⟨Z3680,(R (R Z7373 u11 11) u75 75),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z335,Z4767,(R Z7701 u89 89),Z335⟩,⟨(R u96 Z1457 96),Z5576,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2144,(R (R Z6280 u11 11) u75 75),Z2144,Z2144⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6939,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5066,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1627 32),Z5750,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2295,(R Z6512 u89 89),Z2295,Z2295⟩,⟨Z3121,Z7101,Z3121,Z3121⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5234,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1845,Z5868,Z1845,Z1845⟩,⟨(R u112 Z2428 112),Z6700,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,Z7280,Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1218 32),Z5387,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z6110,Z2004,Z2004⟩,⟨(R Z2678 u115 115),(R Z6811 u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3761,(R (R Z7395 u11 11) u75 75),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3877,Z7450,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1311,Z5453,Z1311,Z1311⟩,⟨(R u48 Z2038 48),Z6164,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6853 u68 68),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z404 u68 68),Z4848,Z7739,(R Z404 u68 68)⟩,⟨(R Z1515 u89 89),Z5652,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2181,Z6325,Z2181,Z2181⟩,⟨Z3006,Z7003,Z3006,Z3006⟩⟩,⟨⟨Z678,Z5133,Z678,Z678⟩,⟨(R u96 Z1657 96),Z5786,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,⟨(R u54 Z3163 54),Z7145,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u82 Z1017 82),Z5264,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1900,(R Z5978 u68 68),Z1900,Z1900⟩,⟨(R u112 Z2475 112),(R (R Z6737 u68 68) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,(R (R Z7330 u11 11) u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z4212,Z7487,Z247⟩,⟨Z1373,Z5496,Z1373,Z1373⟩,⟨(R u112 Z2074 112),Z6224,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2839 u115 115),Z6884,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z491,Z4900,Z7768,Z491⟩,⟨(R u96 Z1548 96),Z5708,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2227,Z6411,Z2227,Z2227⟩,⟨(R Z3047 u115 115),(R Z7042 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z721,Z5164,Z721,Z721⟩,⟨Z1759,Z5819,Z1759,Z1759⟩,⟨(R u48 Z2350 48),Z6600,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3225,(R (R Z7182 u11 11) u75 75),Z3225,Z3225⟩⟩,⟨⟨(R u82 Z1138 82),Z5303,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u54 Z1932 54),(R Z6016 u68 68),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2516 113),(R Z6758 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R (R Z7359 u11 11) u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4736,Z7619,(R Z295 u66 66)⟩,⟨(R u32 Z1426 32),Z5541,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2128,(R (R Z6260 u11 11) u75 75),Z2128,Z2128⟩,⟨(R u113 Z2927 113),(R (R Z6919 u11 11) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z590 u11 11),Z5034,Z7805,(R Z590 u11 11)⟩,⟨(R u32 Z1581 32),Z5734,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2260 48),Z6446,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3082,(R (R Z7066 u11 11) u75 75),Z3082,Z3082⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5217,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R u112 Z2389 112),Z6648,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3264,Z7249,Z3264,Z3264⟩⟩,⟨⟨Z1193,Z5369,Z1193,Z1193⟩,⟨Z1977,Z6072,Z1977,Z1977⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6780 u68 68),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3708,(R (R Z7377 u11 11) u75 75),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4774,(R Z7705 u89 89),(R Z348 u67 67)⟩,⟨(R u21 Z1474 21),Z5583,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2154,(R (R Z6290 u11 11) u75 75),Z2154,Z2154⟩,⟨Z2982,Z6962,Z2982,Z2982⟩⟩,⟨⟨Z648,Z5070,Z648,Z648⟩,⟨(R u32 Z1636 32),Z5757,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2305,(R Z6528 u89 89),Z2305,Z2305⟩,⟨Z3132,(R Z7120 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z936,Z5240,Z936,Z936⟩,⟨Z1852,Z5872,Z1852,Z1852⟩,⟨(R u112 Z2432 112),Z6710,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3392,(R (R Z7298 u11 11) u75 75),Z3392,Z3392⟩⟩,⟨⟨(R u96 Z1232 96),Z5394,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2013,Z6120,Z2013,Z2013⟩,⟨(R u113 Z2724 113),(R (R Z6831 u68 68) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3826,Z7414,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3881,Z7457,Z158⟩,⟨(R Z1333 u18 18),Z5462,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u48 Z2045 48),(R (R Z6172 u11 11) u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2817,(R Z6859 u68 68),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z450 65),Z4857,Z7746,(R u65 Z450 65)⟩,⟨(R u32 Z1520 32),Z5671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2185,Z6334,Z2185,Z2185⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7008,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z695,Z5140,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5798,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2334,Z6574,Z2334,Z2334⟩,⟨(R u54 Z3175 54),Z7155,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u82 Z1030 82),Z5269,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1907,(R Z5990 u68 68),Z1907,Z1907⟩,⟨(R u112 Z2479 112),(R Z6741 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3467,(R (R (R Z7345 u11 11) u75 75) u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z267,Z4248,(R Z7582 u89 89),Z267⟩,⟨(R Z1385 u11 11),Z5502,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6236 u11 11) u75 75),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u54 Z2844 54),Z6892,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z498,Z4916,Z7776,Z498⟩,⟨(R u96 Z1558 96),Z5715,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2237 u75 75),Z6415,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3052,Z7047,Z3052,Z3052⟩⟩,⟨⟨Z739,Z5179,Z739,Z739⟩,⟨(R Z1763 u66 66),Z5831,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2360 48),Z6608,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3233,(R (R Z7187 u11 11) u75 75),Z3233,Z3233⟩⟩,⟨⟨(R u21 Z1151 21),Z5307,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1946,(R Z6028 u68 68),Z1946,Z1946⟩,⟨(R u113 Z2551 113),(R (R (R Z6764 u11 11) u68 68) u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3617,(R (R Z7363 u11 11) u75 75),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z300,Z4757,(R Z7690 u89 89),Z300⟩,⟨(R u96 Z1440 96),Z5550,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2134,(R (R Z6266 u11 11) u75 75),Z2134,Z2134⟩,⟨Z2946,(R (R Z6924 u11 11) u75 75),Z2946,Z2946⟩⟩,⟨⟨(R Z614 u75 75),Z5058,Z7819,(R Z614 u75 75)⟩,⟨(R u96 Z1601 96),Z5742,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2274 112),(R Z6497 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3100,Z7073,Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5222,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,Z5859,Z1828,Z1828⟩,⟨(R u48 Z2403 48),Z6668,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7255,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1198 u85 85),Z5373,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1989,Z6080,Z1989,Z1989⟩,⟨Z2670,(R Z6786 u68 68),Z2670,Z2670⟩,⟨Z3733,(R (R Z7382 u11 11) u75 75),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z353,Z4780,(R Z7711 u89 89),Z353⟩,⟨(R u21 Z1480 21),Z5603,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2164,(R Z6308 u89 89),Z2164,Z2164⟩,⟨Z2988,(R Z6983 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z654,Z5083,Z654,Z654⟩,⟨(R u96 Z1645 96),Z5765,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2310,Z6535,Z2310,Z2310⟩,⟨Z3143,Z7128,Z3143,Z3143⟩⟩,⟨⟨Z967,Z5245,Z967,Z967⟩,⟨(R Z1866 u68 68),Z5914,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2436 112),(R (R (R Z6715 u11 11) u68 68) u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3397,(R (R Z7303 u11 11) u75 75),Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1241 96),Z5408,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2017,Z6136,Z2017,Z2017⟩,⟨(R u54 Z2750 54),(R (R Z6836 u68 68) u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3831,Z7422,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7441 u89 89),(R u65 Z30 65)⟩,⟨Z1255,Z5414,Z1255,Z1255⟩,⟨Z2022,Z6146,Z2022,Z2022⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z6844 u68 68),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z375,Z4802,(R Z7719 u89 89),Z375⟩,⟨Z1485,Z5622,Z1485,Z1485⟩,⟨Z2170,Z6314,Z2170,Z2170⟩,⟨Z2994,(R Z6990 u89 89),Z2994,Z2994⟩⟩,⟨⟨Z667,Z5101,Z667,Z667⟩,⟨(R u96 Z1650 96),Z5775,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2315,Z6544,Z2315,Z2315⟩,⟨Z3152,Z7134,Z3152,Z3152⟩⟩,⟨⟨Z989,Z5257,Z989,Z989⟩,⟨Z1871,Z5950,Z1871,Z1871⟩,⟨(R u48 Z2461 48),(R Z6724 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,(R (R Z7322 u11 11) u75 75),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3886,Z7473,(R u65 Z221 65)⟩,⟨(R u82 Z1353 82),Z5476,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u112 Z2061 112),Z6200,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2828,(R Z6866 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z475,Z4878,Z7752,Z475⟩,⟨(R u32 Z1531 32),Z5694,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2203,Z6342,Z2203,Z2203⟩,⟨Z3031,Z7020,Z3031,Z3031⟩⟩,⟨⟨Z705,Z5145,Z705,Z705⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5810,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2340,Z6585,Z2340,Z2340⟩,⟨Z3194,(R (R Z7173 u11 11) u75 75),Z3194,Z3194⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5284,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1920,(R Z6000 u68 68),Z1920,Z1920⟩,⟨(R u112 Z2484 112),(R (R (R Z6748 u11 11) u68 68) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3536,(R (R (R Z7351 u11 11) u75 75) u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z281,Z4576,Z7593,Z281⟩,⟨(R (R Z1409 u75 75) u89 89),Z5529,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2113,(R (R (R Z6249 u11 11) u75 75) u89 89),Z2113,Z2113⟩,⟨Z2876,Z6908,Z2876,Z2876⟩⟩,⟨⟨(R Z509 u66 66),Z4933,Z7786,(R Z509 u66 66)⟩,⟨(R u32 Z1574 32),Z5723,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2243 48),Z6424,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3061,(R (R Z7058 u11 11) u75 75),Z3061,Z3061⟩⟩,⟨⟨Z764,Z5189,Z764,Z764⟩,⟨(R u3 Z1783 3),Z5837,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2376 112),Z6630,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3250,(R Z7238 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R u21 Z1163 21),Z5330,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1959,(R (R Z6040 u11 11) u75 75),Z1959,Z1959⟩,⟨Z2628,(R (R (R Z6771 u11 11) u68 68) u75 75),Z2628,Z2628⟩,⟨Z3656,(R (R Z7369 u11 11) u75 75),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4763,(R Z7697 u89 89),(R u3 Z319 3)⟩,⟨(R u96 Z1451 96),Z5563,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2141,(R (R Z6272 u11 11) u75 75),Z2141,Z2141⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z6930 u11 11) u75 75),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z622,Z5063,Z7831,Z622⟩,⟨(R u96 Z1606 96),Z5747,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2285 112),(R Z6507 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,Z7081,Z3108,Z3108⟩⟩,⟨⟨(R u82 Z922 82),Z5231,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1838,Z5865,Z1838,Z1838⟩,⟨(R u48 Z2409 48),Z6692,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,Z7264,Z3331,Z3331⟩⟩,⟨⟨(R u32 Z1212 32),Z5380,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1996,(R (R Z6106 u11 11) u75 75),Z1996,Z1996⟩,⟨(R Z2675 u115 115),(R Z6792 u68 68),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3758,(R (R Z7392 u11 11) u75 75),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3873,Z7446,(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5429,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2028,Z6158,Z2028,Z2028⟩,⟨Z2797,(R Z6848 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z382,Z4811,Z7735,Z382⟩,⟨Z1508,Z5645,Z1508,Z1508⟩,⟨Z2177,Z6321,Z2177,Z2177⟩,⟨Z2998,Z6998,Z2998,Z2998⟩⟩,⟨⟨Z671,Z5116,Z671,Z671⟩,⟨(R u96 Z1654 96),Z5782,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2326,Z6556,Z2326,Z2326⟩,⟨Z3156,Z7139,Z3156,Z3156⟩⟩,⟨⟨Z1014,Z5261,Z1014,Z1014⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z5964 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2472 112),(R Z6731 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,(R (R Z7326 u11 11) u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4148,Z7483,(R u65 Z233 65)⟩,⟨Z1364,Z5484,Z1364,Z1364⟩,⟨(R u112 Z2070 112),Z6212,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2835 u115 115),(R Z6878 u68 68),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z486,Z4894,Z7763,Z486⟩,⟨(R u32 Z1535 32),Z5705,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2218,(R Z6406 u89 89),Z2218,Z2218⟩,⟨Z3041,Z7035,Z3041,Z3041⟩⟩,⟨⟨Z718,Z5160,Z718,Z718⟩,⟨Z1750,Z5814,Z1750,Z1750⟩,⟨Z2344,Z6592,Z2344,Z2344⟩,⟨Z3211,(R (R Z7179 u11 11) u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5290,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R u54 Z1927 54),(R Z6008 u68 68),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u113 Z2508 113),(R Z6755 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,(R (R Z7355 u11 11) u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z289,Z4732,Z7612,Z289⟩,⟨(R u32 Z1419 32),Z5537,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2121,(R (R Z6254 u11 11) u75 75),Z2121,Z2121⟩,⟨(R Z2892 u118 118),Z6913,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z580,Z5001,Z7797,Z580⟩,⟨(R u32 Z1578 32),Z5730,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2254 48),Z6437,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3078,(R (R Z7062 u11 11) u75 75),Z3078,Z3078⟩⟩,⟨⟨Z774,Z5203,Z774,Z774⟩,⟨(R (R Z1814 u67 67) u115 115),Z5850,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2386 112),Z6639,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3260,(R Z7244 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z1181,Z5362,Z1181,Z1181⟩,⟨Z1972,Z6052,Z1972,Z1972⟩,⟨Z2648,(R (R (R Z6776 u11 11) u68 68) u75 75),Z2648,Z2648⟩,⟨Z3684,(R (R Z7374 u11 11) u75 75),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z336,Z4770,(R Z7702 u89 89),Z336⟩,⟨(R u96 Z1458 96),Z5577,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2145,(R (R Z6282 u11 11) u75 75),Z2145,Z2145⟩,⟨Z2976,Z6940,Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5067,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1628 32),Z5751,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2300,(R Z6517 u89 89),Z2300,Z2300⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7104,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5236,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1846,Z5869,Z1846,Z1846⟩,⟨(R u112 Z2429 112),Z6704,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,(R (R Z7294 u11 11) u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1219 32),Z5388,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,Z6111,Z2007,Z2007⟩,⟨(R Z2679 u115 115),(R Z6815 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3762,(R (R Z7396 u11 11) u75 75),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3878,Z7452,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1314,Z5455,Z1314,Z1314⟩,⟨(R u48 Z2039 48),Z6166,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6855 u68 68),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z405 u68 68),Z4850,Z7740,(R Z405 u68 68)⟩,⟨(R Z1516 u85 85),Z5658,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2182,Z6326,Z2182,Z2182⟩,⟨Z3009,Z7005,Z3009,Z3009⟩⟩,⟨⟨Z679,Z5137,Z679,Z679⟩,⟨(R u96 Z1658 96),Z5787,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2331,Z6568,Z2331,Z2331⟩,⟨Z3165,Z7149,Z3165,Z3165⟩⟩,⟨⟨(R u82 Z1019 82),Z5265,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1901,(R (R Z5986 u68 68) u89 89),Z1901,Z1901⟩,⟨(R u112 Z2476 112),(R Z6738 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3458,(R (R Z7331 u11 11) u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z261,Z4224,(R Z7578 u89 89),Z261⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨(R u112 Z2076 112),Z6228,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,Z6888,Z2840,Z2840⟩⟩,⟨⟨Z492,Z4903,Z7769,Z492⟩,⟨(R u96 Z1549 96),Z5709,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2229,Z6412,Z2229,Z2229⟩,⟨(R Z3049 u115 115),Z7043,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z723,Z5167,Z723,Z723⟩,⟨(R Z1760 u66 66),Z5825,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2351 48),Z6602,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3226,(R (R Z7184 u11 11) u75 75),Z3226,Z3226⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5304,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1934 54),(R Z6020 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2518 113),(R Z6760 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,(R (R Z7360 u11 11) u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4751,Z7620,(R Z296 u66 66)⟩,⟨(R u32 Z1430 32),Z5543,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2130,(R (R Z6262 u11 11) u75 75),Z2130,Z2130⟩,⟨(R u113 Z2930 113),(R (R (R Z6921 u11 11) u75 75) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z591,Z5053,Z7806,Z591⟩,⟨(R u32 Z1582 32),Z5738,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2261 48),Z6448,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3086,(R (R Z7067 u11 11) u75 75),Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5218,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1821,Z5856,Z1821,Z1821⟩,⟨(R u112 Z2390 112),Z6652,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7250,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1194,Z5370,Z1194,Z1194⟩,⟨Z1978,Z6074,Z1978,Z1978⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z6782 u68 68) u89 89),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3716,(R (R Z7379 u11 11) u75 75),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4775,(R Z7706 u89 89),(R Z349 u67 67)⟩,⟨Z1476,Z5585,Z1476,Z1476⟩,⟨Z2156,(R (R Z6292 u11 11) u75 75),Z2156,Z2156⟩,⟨Z2983,Z6964,Z2983,Z2983⟩⟩,⟨⟨Z650,Z5071,Z650,Z650⟩,⟨(R u32 Z1642 32),Z5758,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2306,(R Z6532 u89 89),Z2306,Z2306⟩,⟨Z3133,(R Z7121 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z941,Z5242,Z941,Z941⟩,⟨Z1856,Z5883,Z1856,Z1856⟩,⟨(R u112 Z2433 112),Z6712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3393,(R (R Z7299 u11 11) u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u96 Z1235 96),Z5401,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,(R Z6128 u89 89),Z2014,Z2014⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z6832 u68 68) u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3828,Z7417,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3882,Z7458,Z159⟩,⟨(R u82 Z1347 82),Z5463,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u48 Z2047 48),Z6174,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2821,(R Z6860 u68 68),Z2821,Z2821⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4858,Z7747,(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1521 32),Z5679,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2188,Z6336,Z2188,Z2188⟩,⟨(R (R Z3022 u57 57) u187 187),Z7009,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z697,Z5141,Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5799,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2335,Z6575,Z2335,Z2335⟩,⟨(R u54 Z3176 54),Z7157,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R Z1040 u68 68),Z5272,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1911,(R Z5992 u68 68),Z1911,Z1911⟩,⟨(R u112 Z2480 112),(R Z6742 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,(R (R (R Z7346 u11 11) u75 75) u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4384,(R Z7585 u89 89),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1395,Z5505,Z1395,Z1395⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z6241 u11 11) u75 75),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z2852 54),Z6894,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z501,Z4923,Z7778,Z501⟩,⟨(R u96 Z1559 96),Z5716,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2238 u75 75),Z6416,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3054,Z7050,Z3054,Z3054⟩⟩,⟨⟨Z740,Z5183,Z740,Z740⟩,⟨Z1765,Z5832,Z1765,Z1765⟩,⟨(R u48 Z2361 48),Z6616,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,Z7193,Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1152 21),Z5308,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1951,Z6029,Z1951,Z1951⟩,⟨(R u113 (R u82 Z2552 82) 113),(R (R (R Z6766 u11 11) u68 68) u75 75),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,⟨Z3618,(R (R Z7364 u11 11) u75 75),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4759,(R Z7691 u89 89),(R u3 Z305 3)⟩,⟨(R u96 Z1444 96),Z5551,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2135,(R (R Z6268 u11 11) u75 75),Z2135,Z2135⟩,⟨Z2958,(R (R Z6925 u11 11) u75 75),Z2958,Z2958⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5059,Z7820,(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1602 96),Z5743,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2275 112),(R Z6500 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z7075,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5224,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1831,Z5860,Z1831,Z1831⟩,⟨(R u48 Z2404 48),Z6670,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7257,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1199,Z5374,Z1199,Z1199⟩,⟨Z1990,Z6088,Z1990,Z1990⟩,⟨Z2671,(R Z6787 u68 68),Z2671,Z2671⟩,⟨Z3735,(R (R Z7384 u11 11) u75 75),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z354,Z4781,(R Z7712 u89 89),Z354⟩,⟨(R u21 Z1481 21),Z5604,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2165,Z6309,Z2165,Z2165⟩,⟨Z2989,(R Z6985 u89 89),Z2989,Z2989⟩⟩,⟨⟨Z656,Z5091,Z656,Z656⟩,⟨(R u96 Z1646 96),Z5767,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2311,Z6536,Z2311,Z2311⟩,⟨Z3144,Z7129,Z3144,Z3144⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5247,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1867 u68 68),Z5922,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u112 Z2437 112),(R Z6716 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3399,(R (R Z7304 u11 11) u75 75),Z3399,Z3399⟩⟩,⟨⟨(R u96 Z1242 96),Z5409,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,Z6138,Z2018,Z2018⟩,⟨(R u54 Z2754 54),(R (R Z6838 u68 68) u89 89),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3832,(R Z7434 u89 89),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7443 u89 89),(R u65 Z32 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5416,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2024,Z6148,Z2024,Z2024⟩,⟨Z2787,(R Z6845 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z377,Z4804,(R Z7728 u89 89),Z377⟩,⟨(R u21 Z1486 21),Z5624,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2171,Z6316,Z2171,Z2171⟩,⟨Z2995,Z6992,Z2995,Z2995⟩⟩,⟨⟨Z668,Z5103,Z668,Z668⟩,⟨(R u96 Z1651 96),Z5776,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2316,Z6546,Z2316,Z2316⟩,⟨Z3153,Z7136,Z3153,Z3153⟩⟩,⟨⟨Z999,Z5258,Z999,Z999⟩,⟨Z1873,Z5951,Z1873,Z1873⟩,⟨(R u48 Z2466 48),(R Z6725 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3437,(R (R Z7323 u11 11) u75 75),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3984,Z7475,(R u65 Z225 65)⟩,⟨(R Z1356 u89 89),Z5478,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2064 112),Z6202,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2829,(R Z6867 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z478,Z4879,Z7753,Z478⟩,⟨(R u32 Z1532 32),Z5698,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2212 u11 11),Z6344,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3032,Z7023,Z3032,Z3032⟩⟩,⟨⟨Z706,Z5146,Z706,Z706⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5811,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2341,Z6586,Z2341,Z2341⟩,⟨(R Z3205 u118 118),(R (R Z7175 u11 11) u75 75),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5287,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1922,(R Z6002 u68 68),Z1922,Z1922⟩,⟨(R u112 Z2485 112),(R Z6749 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3539,(R (R (R Z7352 u11 11) u75 75) u89 89),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z282,Z4620,Z7598,Z282⟩,⟨(R (R Z1410 u75 75) u89 89),Z5530,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2115,(R (R (R Z6250 u11 11) u75 75) u89 89),Z2115,Z2115⟩,⟨(R Z2888 u118 118),Z6909,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z510 u66 66),Z4934,Z7791,(R Z510 u66 66)⟩,⟨(R u32 Z1575 32),Z5724,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2247 48),Z6428,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3066,(R (R Z7059 u11 11) u75 75),Z3066,Z3066⟩⟩,⟨⟨Z765,Z5191,Z765,Z765⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5847,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2377 112),Z6632,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3251,(R Z7239 u89 89),Z3251,Z3251⟩⟩,⟨⟨(R u21 Z1164 21),Z5336,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1963,Z6041,Z1963,Z1963⟩,⟨Z2645,(R (R (R Z6772 u11 11) u68 68) u75 75),Z2645,Z2645⟩,⟨Z3660,(R (R Z7370 u11 11) u75 75),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z320,Z4764,(R Z7698 u89 89),Z320⟩,⟨(R u96 Z1452 96),Z5564,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2142,(R (R Z6277 u11 11) u75 75),Z2142,Z2142⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z6931 u11 11) u75 75),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z628,Z5064,Z628,Z628⟩,⟨(R u96 Z1607 96),Z5748,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2286 112),(R Z6508 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,Z7097,Z3109,Z3109⟩⟩,⟨⟨(R u82 Z924 82),Z5232,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1840,Z5866,Z1840,Z1840⟩,⟨(R u48 Z2410 48),Z6696,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,Z7266,Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1215 32),Z5381,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2001,(R (R Z6108 u11 11) u75 75),Z2001,Z2001⟩,⟨(R Z2676 u115 115),(R Z6808 u68 68),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3759,(R (R Z7393 u11 11) u75 75),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3874,Z7447,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1307,Z5430,Z1307,Z1307⟩,⟨(R u48 Z2032 48),Z6160,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2807,(R Z6849 u68 68),Z2807,Z2807⟩⟩,⟨⟨Z383,Z4812,Z7737,Z383⟩,⟨(R (R Z1513 u85 85) u89 89),Z5648,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2179,Z6322,Z2179,Z2179⟩,⟨Z2999,Z7001,Z2999,Z2999⟩⟩,⟨⟨Z676,Z5122,Z676,Z676⟩,⟨(R u96 Z1655 96),Z5784,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2327,Z6557,Z2327,Z2327⟩,⟨Z3157,Z7141,Z3157,Z3157⟩⟩,⟨⟨(R Z1015 u18 18),Z5262,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R Z5966 u11 11) u68 68) u75 75),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2473 112),(R (R (R Z6732 u11 11) u68 68) u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,(R (R Z7328 u11 11) u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4172,Z7484,(R u65 Z238 65)⟩,⟨Z1369,Z5487,Z1369,Z1369⟩,⟨(R u112 Z2071 112),Z6217,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2836 u115 115),(R Z6879 u68 68),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z488,Z4897,Z7765,Z488⟩,⟨(R u96 Z1546 96),Z5706,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2223,(R Z6408 u89 89),Z2223,Z2223⟩,⟨Z3044,(R (R Z7037 u11 11) u75 75),Z3044,Z3044⟩⟩,⟨⟨Z719,Z5161,Z719,Z719⟩,⟨Z1752,Z5815,Z1752,Z1752⟩,⟨Z2345,Z6596,Z2345,Z2345⟩,⟨Z3222,(R (R Z7180 u11 11) u75 75),Z3222,Z3222⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5293,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u54 Z1930 54),(R Z6013 u68 68),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2509 113),(R Z6756 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R (R Z7356 u11 11) u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z293,Z4733,Z7614,Z293⟩,⟨(R u32 Z1420 32),Z5538,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2122,(R (R Z6256 u11 11) u75 75),Z2122,Z2122⟩,⟨(R u113 Z2921 113),Z6914,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z581,Z5007,Z7800,Z581⟩,⟨(R u32 Z1579 32),Z5731,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2255 48),Z6440,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3080,(R (R Z7064 u11 11) u75 75),Z3080,Z3080⟩⟩,⟨⟨(R Z775 u75 75),Z5211,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5852,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2387 112),Z6640,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3261,(R Z7245 u89 89),Z3261,Z3261⟩⟩,⟨⟨Z1191,Z5363,Z1191,Z1191⟩,⟨(R Z1974 u118 118),Z6062,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z6777 u11 11) u68 68) u75 75),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3686,(R (R Z7375 u11 11) u75 75),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z342,Z4771,(R Z7703 u89 89),Z342⟩,⟨Z1466,Z5581,Z1466,Z1466⟩,⟨Z2146,(R (R Z6284 u11 11) u75 75),Z2146,Z2146⟩,⟨Z2978,Z6943,Z2978,Z2978⟩⟩,⟨⟨Z645,Z5068,Z645,Z645⟩,⟨(R u32 Z1629 32),Z5752,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2302,(R Z6520 u89 89),Z2302,Z2302⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7118 u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5238,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1847,Z5870,Z1847,Z1847⟩,⟨(R u112 Z2430 112),Z6706,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3340,(R (R (R Z7296 u11 11) u75 75) u89 89),Z3340,Z3340⟩⟩,⟨⟨(R u32 Z1221 32),Z5389,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2009,Z6112,Z2009,Z2009⟩,⟨(R u113 Z2718 113),(R (R Z6829 u68 68) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3763,(R (R Z7397 u11 11) u75 75),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u11 11),Z3879,Z7454,(R (R u3 Z113 3) u11 11)⟩,⟨Z1317,Z5459,Z1317,Z1317⟩,⟨(R u48 Z2041 48),Z6168,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6856 u68 68),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u65 Z437 65),Z4851,Z7741,(R u65 Z437 65)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5661,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2183,Z6327,Z2183,Z2183⟩,⟨Z3018,Z7006,Z3018,Z3018⟩⟩,⟨⟨Z692,Z5138,Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5788,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2332,Z6572,Z2332,Z2332⟩,⟨(R u54 Z3166 54),Z7152,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z1024,Z5266,Z1024,Z1024⟩,⟨Z1905,(R (R Z5988 u68 68) u89 89),Z1905,Z1905⟩,⟨(R u112 Z2477 112),(R Z6739 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3460,(R (R (R Z7343 u11 11) u75 75) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z4236,(R Z7579 u89 89),Z262⟩,⟨Z1378,Z5499,Z1378,Z1378⟩,⟨Z2083,Z6232,Z2083,Z2083⟩,⟨(R u54 Z2841 54),(R Z6890 u89 89),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z495,Z4904,Z7773,Z495⟩,⟨(R u96 Z1556 96),Z5712,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2232,Z6413,Z2232,Z2232⟩,⟨(R Z3050 u115 115),Z7044,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z724,Z5173,Z724,Z724⟩,⟨(R Z1761 u66 66),Z5827,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2352 48),Z6604,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3228,(R (R Z7185 u11 11) u75 75),Z3228,Z3228⟩⟩,⟨⟨Z1148,Z5305,Z1148,Z1148⟩,⟨(R u54 Z1936 54),(R Z6024 u68 68),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6762 u68 68),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3615,(R (R Z7361 u11 11) u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4753,(R Z7688 u89 89),(R Z298 u66 66)⟩,⟨(R u32 Z1431 32),Z5547,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2131,(R (R Z6264 u11 11) u75 75),Z2131,Z2131⟩,⟨(R u113 Z2933 113),(R (R Z6922 u11 11) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5056,Z7807,(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1599 96),Z5739,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2269 112),(R Z6493 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3087,(R Z7071 u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5220,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,Z5857,Z1822,Z1822⟩,⟨Z2401,Z6660,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7251,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1195 u85 85),Z5371,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1980,Z6076,Z1980,Z1980⟩,⟨Z2668,(R Z6783 u68 68),Z2668,Z2668⟩,⟨Z3719,(R (R Z7380 u11 11) u75 75),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4776,(R Z7708 u89 89),(R Z351 u67 67)⟩,⟨(R u21 Z1477 21),Z5586,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2159,Z6298,Z2159,Z2159⟩,⟨Z2984,Z6965,Z2984,Z2984⟩⟩,⟨⟨Z651,Z5072,Z651,Z651⟩,⟨(R u96 Z1643 96),Z5759,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2307,Z6533,Z2307,Z2307⟩,⟨Z3139,(R Z7122 u89 89),Z3139,Z3139⟩⟩,⟨⟨(R u3 Z953 3),Z5243,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1858,Z5887,Z1858,Z1858⟩,⟨(R u112 Z2434 112),(R Z6713 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3394,(R (R Z7300 u11 11) u75 75),Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1236 96),Z5404,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2015,Z6130,Z2015,Z2015⟩,⟨(R u54 Z2748 54),(R (R Z6833 u68 68) u89 89),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3829,Z7419,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3883,Z7459,Z160⟩,⟨(R u82 Z1348 82),Z5464,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2048 48),Z6184,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2822,(R Z6862 u68 68),Z2822,Z2822⟩⟩,⟨⟨Z459,Z4860,Z7748,Z459⟩,⟨(R u32 Z1522 32),Z5681,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2189,Z6337,Z2189,Z2189⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7016,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z702,Z5142,Z702,Z702⟩,⟨Z1712,Z5801,Z1712,Z1712⟩,⟨Z2337,Z6576,Z2337,Z2337⟩,⟨Z3181,Z7159,Z3181,Z3181⟩⟩,⟨⟨(R u21 Z1044 21),Z5280,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1912,(R Z5994 u68 68),Z1912,Z1912⟩,⟨(R u112 Z2481 112),(R Z6744 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,(R (R (R Z7347 u11 11) u75 75) u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4512,Z7588,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1404,Z5507,Z1404,Z1404⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6242 u11 11) u75 75),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z2853 54),Z6895,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z504,Z4926,Z7779,Z504⟩,⟨(R u96 Z1560 96),Z5720,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2239 u75 75),Z6418,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3055,(R (R Z7053 u11 11) u75 75),Z3055,Z3055⟩⟩,⟨⟨(R Z747 u11 11),Z5184,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1770,Z5833,Z1770,Z1770⟩,⟨(R u48 Z2362 48),Z6620,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,Z7196,Z3235,Z3235⟩⟩,⟨⟨(R u21 Z1159 21),Z5309,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1954,Z6032,Z1954,Z1954⟩,⟨(R u113 Z2556 113),(R (R (R (R Z6768 u11 11) u68 68) u75 75) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,(R (R Z7366 u11 11) u75 75),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z308,Z4760,(R Z7693 u89 89),Z308⟩,⟨(R u96 Z1445 96),Z5557,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2136,(R (R Z6269 u11 11) u75 75),Z2136,Z2136⟩,⟨Z2959,(R (R Z6926 u11 11) u75 75),Z2959,Z2959⟩⟩,⟨⟨(R Z617 u68 68),Z5060,Z7822,(R Z617 u68 68)⟩,⟨(R u96 Z1603 96),Z5744,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2279 112),(R Z6504 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3103,Z7076,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5225,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1832,Z5862,Z1832,Z1832⟩,⟨(R u48 Z2405 48),Z6672,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7259,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u32 Z1203 32),Z5375,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1991,Z6092,Z1991,Z1991⟩,⟨Z2672,(R Z6789 u68 68),Z2672,Z2672⟩,⟨Z3738,(R (R Z7385 u11 11) u75 75),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z356,Z4782,(R Z7714 u89 89),Z356⟩,⟨Z1482,Z5606,Z1482,Z1482⟩,⟨Z2167,Z6310,Z2167,Z2167⟩,⟨Z2990,(R Z6986 u89 89),Z2990,Z2990⟩⟩,⟨⟨Z657,Z5093,Z657,Z657⟩,⟨(R u96 Z1647 96),Z5770,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2312,Z6540,Z2312,Z2312⟩,⟨Z3145,Z7130,Z3145,Z3145⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5253,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1868 u68 68),Z5930,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u48 Z2457 48),(R (R Z6720 u68 68) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3432,(R (R Z7305 u11 11) u75 75),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z1244 96),Z5410,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2019,Z6140,Z2019,Z2019⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z6839 u68 68),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,⟨Z3858,(R Z7435 u89 89),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3863,Z7444,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5417,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2025,Z6154,Z2025,Z2025⟩,⟨Z2795,(R Z6846 u68 68),Z2795,Z2795⟩⟩,⟨⟨Z378,Z4806,Z7733,Z378⟩,⟨Z1489,Z5628,Z1489,Z1489⟩,⟨Z2172,Z6318,Z2172,Z2172⟩,⟨Z2996,Z6995,Z2996,Z2996⟩⟩,⟨⟨Z669,Z5104,Z669,Z669⟩,⟨(R u96 Z1652 96),Z5779,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2318,Z6548,Z2318,Z2318⟩,⟨Z3154,Z7137,Z3154,Z3154⟩⟩,⟨⟨Z1008,Z5259,Z1008,Z1008⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z5956 u68 68),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2467 48),(R Z6728 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3439,(R (R Z7324 u11 11) u75 75),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4032,Z7476,(R u65 Z227 65)⟩,⟨Z1360,Z5479,Z1360,Z1360⟩,⟨(R u112 Z2065 112),Z6204,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2833,(R Z6868 u68 68),Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4881,Z7755,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1533 32),Z5702,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2214 u11 11),Z6346,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3035,Z7024,Z3035,Z3035⟩⟩,⟨⟨Z707,Z5147,Z707,Z707⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5812,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,⟨(R Z3208 u118 118),(R (R (R Z7177 u11 11) u75 75) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1095,Z5288,Z1095,Z1095⟩,⟨Z1923,(R Z6004 u68 68),Z1923,Z1923⟩,⟨(R u112 Z2487 112),(R (R Z6753 u68 68) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3564,(R (R Z7353 u11 11) u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z283,Z4716,Z7599,Z283⟩,⟨(R Z1411 u75 75),Z5531,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2116,(R (R (R Z6251 u11 11) u75 75) u89 89),Z2116,Z2116⟩,⟨(R Z2890 u118 118),Z6910,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z511 u66 66),Z4935,Z7792,(R Z511 u66 66)⟩,⟨(R u32 Z1576 32),Z5727,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2249 48),Z6433,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3075,(R (R Z7060 u11 11) u75 75),Z3075,Z3075⟩⟩,⟨⟨(R Z772 u75 75),Z5192,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1796,Z5848,Z1796,Z1796⟩,⟨(R u112 Z2378 112),Z6637,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3252,(R Z7241 u89 89),Z3252,Z3252⟩⟩,⟨⟨Z1173,Z5337,Z1173,Z1173⟩,⟨Z1968,Z6042,Z1968,Z1968⟩,⟨Z2646,(R (R (R Z6773 u11 11) u68 68) u75 75),Z2646,Z2646⟩,⟨Z3672,(R (R Z7371 u11 11) u75 75),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z334,Z4766,(R Z7699 u89 89),Z334⟩,⟨(R u96 Z1456 96),Z5574,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2143,(R (R Z6278 u11 11) u75 75),Z2143,Z2143⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6937,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z634,Z5065,Z634,Z634⟩,⟨(R u96 Z1608 96),Z5749,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2287 112),(R Z6509 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,Z7098,Z3115,Z3115⟩⟩,⟨⟨(R u82 Z927 82),Z5233,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1844,Z5867,Z1844,Z1844⟩,⟨(R u48 Z2411 48),Z6698,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,Z7276,Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1216 32),Z5386,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2002,Z6109,Z2002,Z2002⟩,⟨(R Z2677 u115 115),(R Z6809 u68 68),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3760,(R (R Z7394 u11 11) u75 75),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3875,Z7449,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1310,Z5451,Z1310,Z1310⟩,⟨(R u48 Z2035 48),Z6162,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z6852 u68 68),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z403,Z4816,Z7738,Z403⟩,⟨(R (R Z1514 u85 85) u89 89),Z5649,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2180,Z6324,Z2180,Z2180⟩,⟨Z3005,Z7002,Z3005,Z3005⟩⟩,⟨⟨Z677,Z5127,Z677,Z677⟩,⟨(R u96 Z1656 96),Z5785,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2328,Z6560,Z2328,Z2328⟩,⟨Z3158,Z7144,Z3158,Z3158⟩⟩,⟨⟨(R u82 Z1016 82),Z5263,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1899,(R (R (R Z5968 u11 11) u68 68) u75 75),Z1899,Z1899⟩,⟨(R u112 Z2474 112),(R Z6733 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,(R (R Z7329 u11 11) u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4200,Z7485,(R Z244 u85 85)⟩,⟨Z1371,Z5495,Z1371,Z1371⟩,⟨(R u112 Z2073 112),Z6218,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2838 u115 115),(R Z6882 u68 68),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z489,Z4899,Z7766,Z489⟩,⟨(R u96 Z1547 96),Z5707,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2226,Z6409,Z2226,Z2226⟩,⟨(R Z3046 u115 115),Z7038,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z720,Z5163,Z720,Z720⟩,⟨Z1755,Z5816,Z1755,Z1755⟩,⟨(R u48 Z2349 48),Z6598,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3223,(R (R Z7181 u11 11) u75 75),Z3223,Z3223⟩⟩,⟨⟨(R u82 Z1133 82),Z5298,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1931,(R Z6014 u68 68),Z1931,Z1931⟩,⟨(R u113 Z2515 113),(R Z6757 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R (R Z7358 u11 11) u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4734,Z7615,(R Z294 u66 66)⟩,⟨(R u32 Z1425 32),Z5540,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2125,(R (R Z6258 u11 11) u75 75),Z2125,Z2125⟩,⟨(R u113 Z2924 113),(R (R Z6917 u11 11) u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z588 u11 11),Z5028,Z7801,(R Z588 u11 11)⟩,⟨(R u32 Z1580 32),Z5733,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2259 48),Z6444,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3081,(R (R Z7065 u11 11) u75 75),Z3081,Z3081⟩⟩,⟨⟨Z777,Z5213,Z777,Z777⟩,⟨(R (R Z1817 u67 67) u115 115),Z5853,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2388 112),Z6644,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3262,Z7248,Z3262,Z3262⟩⟩,⟨⟨Z1192,Z5368,Z1192,Z1192⟩,⟨(R Z1976 u118 118),Z6064,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z6778 u11 11) u68 68) u75 75),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3688,(R (R Z7376 u11 11) u75 75),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4773,(R Z7704 u89 89),(R Z347 u67 67)⟩,⟨(R u21 Z1471 21),Z5582,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2151,(R (R Z6288 u11 11) u75 75),Z2151,Z2151⟩,⟨Z2979,Z6961,Z2979,Z2979⟩⟩,⟨⟨Z647,Z5069,Z647,Z647⟩,⟨(R u32 Z1631 32),Z5755,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2304,(R Z6524 u89 89),Z2304,Z2304⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7119 u89 89),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5239,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1850,Z5871,Z1850,Z1850⟩,⟨(R u112 Z2431 112),Z6708,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3341,(R (R Z7297 u11 11) u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z1229 96),Z5393,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z6118,Z2010,Z2010⟩,⟨(R u113 Z2719 113),(R (R Z6830 u68 68) u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3764,Z7413,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3880,Z7455,(R u3 Z146 3)⟩,⟨(R Z1329 u18 18),Z5460,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u48 Z2044 48),(R (R Z6170 u11 11) u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2815,(R Z6857 u68 68),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z441 65),Z4854,Z7745,(R u65 Z441 65)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5662,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2184,Z6328,Z2184,Z2184⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7007,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z694,Z5139,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5792,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2333,Z6573,Z2333,Z2333⟩,⟨(R u54 Z3167 54),Z7154,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u82 Z1028 82),Z5267,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1906,(R Z5989 u68 68),Z1906,Z1906⟩,⟨(R u112 Z2478 112),(R Z6740 u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3465,(R (R (R Z7344 u11 11) u75 75) u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z263,Z4240,(R Z7581 u89 89),Z263⟩,⟨(R Z1383 u11 11),Z5501,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2084,(R (R Z6234 u11 11) u75 75),Z2084,Z2084⟩,⟨(R u54 Z2843 54),Z6891,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z497,Z4910,Z7775,Z497⟩,⟨(R u96 Z1557 96),Z5713,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2236,Z6414,Z2236,Z2236⟩,⟨(R Z3051 u115 115),Z7046,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z738,Z5178,Z738,Z738⟩,⟨(R Z1762 u66 66),Z5830,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2359 48),Z6606,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3229,(R (R Z7186 u11 11) u75 75),Z3229,Z3229⟩⟩,⟨⟨(R u21 Z1149 21),Z5306,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u54 Z1943 54),(R Z6026 u68 68),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2550 113),(R Z6763 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3616,(R (R Z7362 u11 11) u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4756,(R Z7689 u89 89),(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),Z5548,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2133,(R (R Z6265 u11 11) u75 75),Z2133,Z2133⟩,⟨(R u113 Z2936 113),(R (R Z6923 u11 11) u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5057,Z7813,(R (R Z613 u68 68) u75 75)⟩,⟨(R u96 Z1600 96),Z5741,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2273 112),(R Z6496 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3099,Z7072,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5221,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1824,Z5858,Z1824,Z1824⟩,⟨(R u48 Z2402 48),Z6664,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7254,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1196 u85 85),Z5372,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1981,Z6078,Z1981,Z1981⟩,⟨Z2669,(R Z6784 u68 68),Z2669,Z2669⟩,⟨Z3724,(R (R Z7381 u11 11) u75 75),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4779,(R Z7709 u89 89),(R Z352 u67 67)⟩,⟨Z1479,Z5597,Z1479,Z1479⟩,⟨Z2162,(R Z6306 u89 89),Z2162,Z2162⟩,⟨Z2985,Z6967,Z2985,Z2985⟩⟩,⟨⟨Z652,Z5077,Z652,Z652⟩,⟨(R u96 Z1644 96),Z5764,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2308,Z6534,Z2308,Z2308⟩,⟨Z3140,(R Z7124 u89 89),Z3140,Z3140⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5244,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1865,Z5895,Z1865,Z1865⟩,⟨(R u112 Z2435 112),(R Z6714 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3395,(R (R Z7301 u11 11) u75 75),Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1238 96),Z5405,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2016,Z6134,Z2016,Z2016⟩,⟨(R u54 Z2749 54),(R (R Z6835 u68 68) u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3830,Z7420,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3884,Z7460,Z161⟩,⟨(R u82 Z1350 82),Z5467,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u48 Z2050 48),(R Z6190 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2823,(R Z6863 u68 68),Z2823,Z2823⟩⟩,⟨⟨Z471,Z4871,Z7750,Z471⟩,⟨(R u32 Z1523 32),Z5684,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2192,Z6338,Z2192,Z2192⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7018,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z703,Z5143,Z703,Z703⟩,⟨Z1723,Z5803,Z1723,Z1723⟩,⟨Z2338,Z6578,Z2338,Z2338⟩,⟨Z3190,Z7160,Z3190,Z3190⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5281,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1918,(R Z5996 u68 68),Z1918,Z1918⟩,⟨(R u112 Z2482 112),(R Z6746 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,(R (R (R Z7349 u11 11) u75 75) u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z276,Z4536,Z7590,Z276⟩,⟨(R (R Z1407 u75 75) u89 89),Z5508,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6243 u11 11) u75 75),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2865,Z6898,Z2865,Z2865⟩⟩,⟨⟨(R Z506 u66 66),Z4929,Z7781,(R Z506 u66 66)⟩,⟨(R u96 Z1561 96),Z5721,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2240 u75 75),Z6420,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3056,(R (R Z7055 u11 11) u75 75),Z3056,Z3056⟩⟩,⟨⟨Z748,Z5185,Z748,Z748⟩,⟨(R u3 Z1772 3),Z5834,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2364 48),Z6624,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3236,(R Z7216 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u21 Z1160 21),Z5310,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1955,Z6036,Z1955,Z1955⟩,⟨(R u113 (R u82 Z2557 82) 113),(R (R (R Z6769 u11 11) u68 68) u75 75),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3620,(R (R Z7367 u11 11) u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z309,Z4761,(R Z7694 u89 89),Z309⟩,⟨(R u96 Z1446 96),Z5558,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2138,(R (R Z6270 u11 11) u75 75),Z2138,Z2138⟩,⟨Z2962,(R (R Z6928 u11 11) u75 75),Z2962,Z2962⟩⟩,⟨⟨Z618,Z5061,Z7827,Z618⟩,⟨(R u96 Z1604 96),Z5745,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2280 112),(R Z6505 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3104,Z7079,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5227,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1833,Z5863,Z1833,Z1833⟩,⟨(R u48 Z2407 48),Z6689,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7261,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u32 Z1209 32),Z5376,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,Z6100,Z1992,Z1992⟩,⟨Z2673,(R Z6790 u68 68),Z2673,Z2673⟩,⟨Z3739,(R (R Z7386 u11 11) u75 75),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z357,Z4783,(R Z7715 u89 89),Z357⟩,⟨(R u21 Z1483 21),Z5608,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2168,Z6311,Z2168,Z2168⟩,⟨Z2991,(R Z6988 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z665,Z5097,Z665,Z665⟩,⟨(R u96 Z1648 96),Z5771,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2313,Z6541,Z2313,Z2313⟩,⟨Z3146,Z7131,Z3146,Z3146⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5254,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1869 u68 68),Z5938,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u48 Z2458 48),(R Z6722 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,(R (R Z7306 u11 11) u75 75),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1245 96),Z5411,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2020,Z6142,Z2020,Z2020⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z6841 u68 68),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,⟨Z3859,(R Z7437 u89 89),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37598 ok37598)
