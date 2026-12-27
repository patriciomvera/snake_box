import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27024 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 1116987276527599660) (lf 2113542) (lf 2113542)) (node (lf 3288719377) (lf 141301337702420) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 891802890870751252) (lf 14027448465) (lf 14027448465)) (node (lf 114852675792886373586534460) (lf 134153707094086) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 918828892453707908) (lf 963882481382768716) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639541) (lf 17248911468) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 90170020102166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375389)) (node (node (lf 84628054252200188107210772) (lf 8043483061248158040088) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564857) (lf 7453367386077380771848) (lf 1564857) (lf 1564857)) (node (lf 1827031) (lf 7748542322750639390746) (lf 1827031) (lf 1827031)) (lf 3277139)) (node (node (lf 774711505958748292) (lf 8855392017465150701620) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 181425459019851) (lf 9529622542) (lf 181425459019851) (lf 181425459019851)) (node (lf 1974385) (lf 1107994367903711270) (lf 1974385) (lf 1974385)) (lf 963859940119330832))) (node (node (node (lf 1543626759) (lf 837768497676632116) (lf 1543626759) (lf 1543626759)) (node (lf 16174686353) (lf 1157560354231730198) (lf 16174686353) (lf 16174686353)) (node (lf 120410819158163) (lf 107756703334420) (lf 120410819158163) (lf 120410819158163)) (node (lf 2105599) (lf 135256305746036) (lf 2105599) (lf 2105599))) (node (node (lf 82208726765350394861289480) (lf 1080980469741125716) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341811) (lf 9002650693891923230728) (lf 4228341811) (lf 4228341811)) (node (lf 14564384969) (lf 7453367393773962166294) (lf 14564384969) (lf 14564384969)) (lf 3162411)) (node (node (lf 155037179789339) (lf 9371864807339775852568) (lf 155037179789339) (lf 155037179789339)) (node (lf 1459212463857270853) (lf 134149546344456) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990819) (lf 891802890870865956) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 89462576903014139050622984) (lf 9372081006510169096264) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100344827939109294114897932) (lf 882783596853903374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867093) (lf 909834881834975282) (lf 68727597867093) (lf 68727597867093)) (lf 878304192119652376))) (node (node (node (lf 9740205152083657170950) (lf 927841589735833654) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 93091568025198314593222676) (lf 107756703236129) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771155) (lf 1107994367903711252) (lf 134704738771155) (lf 134704738771155)) (lf 3482023)) (node (node (lf 14161207443) (lf 1117024659922944112) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 7453160220494521352200) (lf 8389107741) (lf 8389107741)) (node (lf 12765570287955625000986) (lf 9076897045045469675542) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3424565)) (node (node (lf 85837127663781805736230924) (lf 7896125283639350624284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4899528711) (lf 882782497342275596) (lf 4899528711) (lf 4899528711)) (node (lf 1925323) (lf 7748542328248197529636) (lf 1925323) (lf 1925323)) (lf 3252619)) (node (node (lf 3288703013) (lf 9372081016405773746266) (lf 3288703013) (lf 3288703013)) (node (lf 12322848423588720590862) (lf 9002902898769591320590) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8523817079) (lf 13556596786) (lf 8523817079) (lf 8523817079)) (lf 774708756574732316))) (node (node (node (lf 42334217707533) (lf 963872585778118714) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 1157554859760517188) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 6051225692985136201750) (lf 119311441748167) (lf 119311441748167)) (lf 3490065)) (node (node (lf 1252047977019793414) (lf 9371720687753653223440) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 8523341879) (lf 9002749773083725561864) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 1098962979258679322) (lf 6241820701) (lf 6241820701)) (lf 3342663)) (node (node (lf 122056126677134) (lf 9371765739143089799212) (lf 122056126677134) (lf 122056126677134)) (node (lf 110514274869385) (lf 108861046964236) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399415980) (lf 115454224252966) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3441023)) (node (node (lf 1062952877965025444) (lf 738667307118895116) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14966972559) (lf 945838390622994452) (lf 14966972559) (lf 14966972559)) (node (lf 2039929) (lf 111063828348996) (lf 2039929) (lf 2039929)) (lf 927833893154439208)))) (node (node (node (node (lf 1597587) (lf 819750800632234030) (lf 1597587) (lf 1597587)) (node (lf 3288670225) (lf 141303753916436) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 1098968476816801812) (lf 16174948553) (lf 16174948553)) (node (lf 140754468831420) (lf 115462277578826) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 1215997189231337478) (lf 1135019267223158860) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12416639157) (lf 630578717172793352) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 909809593067290646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077)) (node (node (lf 119307280507017) (lf 7527046284777389129752) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548465) (lf 8707754990291166740488) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 129752707727386) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539285)) (node (node (lf 25841275035655) (lf 9371864823832450269238) (lf 25841275035655) (lf 25841275035655)) (node (lf 981897982156300482) (lf 9076473702282449567758) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13577380161132188794928) (lf 1107996566926999590) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 1116982327450206224))) (node (node (node (lf 4764917767) (lf 954862087988478004) (lf 4764917767) (lf 4764917767)) (node (lf 168228903354419) (lf 90162503909409) (lf 168228903354419) (lf 168228903354419)) (node (lf 8043744303020015894674) (lf 129749620244500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162371)) (node (node (lf 82209907429036952849055752) (lf 1144030864524427348) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 104466222637210) (lf 74769340989448) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885013) (lf 107762206408726) (lf 16711885013) (lf 16711885013)) (lf 3326251)) (node (node (lf 120407060603027) (lf 9298275989428408090648) (lf 120407060603027) (lf 120407060603027)) (node (lf 178126521466949) (lf 9395404812) (lf 178126521466949) (lf 178126521466949)) (node (lf 581671) (lf 1107975676205875236) (lf 581671) (lf 581671)) (lf 3285391)) (node (node (lf 11879653541) (lf 9372026965513663807564) (lf 11879653541) (lf 11879653541)) (node (lf 130305886871693) (lf 1062927584633077774) (lf 130305886871693) (lf 130305886871693)) (node (lf 1675405039931916340) (lf 1107993268392067122) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 927831143637172248))) (node (node (node (lf 110511187370117) (lf 963877534855512118) (lf 110511187370117) (lf 110511187370117)) (node (lf 1098981675520925860) (lf 141300532297766) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134154915848402) (lf 1098989367538040852) (lf 134154915848402) (lf 134154915848402)) (lf 3383707)) (node (node (lf 46731190542357) (lf 1135043456478969976) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 82472499068936) (lf 16980091067) (lf 16980091067)) (node (lf 122610245001371) (lf 738675004639838234) (lf 122610245001371) (lf 122610245001371)) (lf 3375425)) (node (node (lf 103364630364300) (lf 9298113862040845713436) (lf 103364630364300) (lf 103364630364300)) (node (lf 118211393167559) (lf 1062926485121449996) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129722466349) (lf 111061680865316) (lf 62129722466349) (lf 62129722466349)) (lf 3473785)) (node (node (lf 7315365933) (lf 1157502079175065608) (lf 7315365933) (lf 7315365933)) (node (lf 14027448519) (lf 9076707889463073259534) (lf 14027448519) (lf 14027448519)) (node (lf 69826975031351) (lf 14093533234) (lf 69826975031351) (lf 69826975031351)) (lf 918823944650850332))) (node (node (node (lf 1207006484530167821) (lf 1116994973108994106) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 135252682408119) (lf 909835981346619425) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441649815) (lf 7305604289999667413014) (lf 119311441649815) (lf 119311441649815)) (lf 3326229)) (node (node (lf 100615582834835) (lf 9371864802941729341456) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564859) (lf 891787497707978760) (lf 1564859) (lf 1564859)) (node (lf 6376087639) (lf 909811792090644506) (lf 6376087639) (lf 6376087639)) (lf 3162443)) (node (node (lf 270365) (lf 9371909854331165917228) (lf 270365) (lf 270365)) (node (lf 13490512009) (lf 9076743917160580661260) (lf 13490512009) (lf 13490512009)) (node (lf 17114734827) (lf 409638) (lf 17114734827) (lf 17114734827)) (lf 734170311808974864)) (node (node (lf 8707709976289488437388) (lf 1157540562351046668) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 10066509844) (lf 5436465225) (lf 5436465225)) (node (lf 13872528070710125068344) (lf 9003074065242245660740) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 1080956280485314600)))) (node (node (node (node (lf 13221568645) (lf 954858789453594670) (lf 13221568645) (lf 13221568645)) (node (lf 11879702697) (lf 141297310908438) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 107756703236116) (lf 1728595) (lf 1728595)) (node (lf 17114783935) (lf 9003074072938827055186) (lf 17114783935) (lf 17114783935))) (node (node (lf 13892722831) (lf 963883583041880142) (lf 13892722831) (lf 13892722831)) (node (lf 12416622761) (lf 639585915219591176) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 10066640918) (lf 8120901719) (lf 8120901719)) (lf 3309861)) (node (node (lf 118757524684936) (lf 9371720692151699734552) (lf 118757524684936) (lf 118757524684936)) (node (lf 2105521) (lf 7748542312855034740744) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 882795691481808932) (lf 1777873) (lf 1777873)) (lf 3539287)) (node (node (lf 2751782919) (lf 9371909859828724056118) (lf 2751782919) (lf 2751782919)) (node (lf 1679437) (lf 7748326143371455447054) (lf 1679437) (lf 1679437)) (node (lf 1974449) (lf 1108000964973576230) (lf 1974449) (lf 1974449)) (lf 756694357796782104))) (node (node (node (lf 22541666164743) (lf 981891933230809140) (lf 22541666164743) (lf 22541666164743)) (node (lf 31339638579237) (lf 1157533966891794468) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 891820483057057812) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 114910844559503) (lf 1117010366271782998) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124085) (lf 1098953083653881864) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 108861718052886) (lf 16711884953) (lf 16711884953)) (lf 3457327)) (node (node (lf 14698373275) (lf 8855211860285916020764) (lf 14698373275) (lf 14698373275)) (node (lf 117111747289221) (lf 7305604284502109274124) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711753897) (lf 7748515306650433257508) (lf 16711753897) (lf 16711753897)) (lf 3457393)) (node (node (lf 11879653513) (lf 9372081009808703979598) (lf 11879653513) (lf 11879653513)) (node (lf 1062963875027697860) (lf 909805195020877838) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104933028021) (lf 1062958370958917682) (lf 139104933028021) (lf 139104933028021)) (lf 963859940656201752))) (node (node (node (lf 756688309946753156) (lf 1135007172595253302) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1098981675520925860) (lf 2105382) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470487) (lf 1098993765584617492) (lf 52232641470487) (lf 52232641470487)) (lf 3244301)) (node (node (lf 1243039678521868309) (lf 5756068777307456864272) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12684992669) (lf 7748326140072920563720) (lf 12684992669) (lf 12684992669)) (node (lf 122060489244826) (lf 9002749782979330211866) (lf 122060489244826) (lf 122060489244826)) (lf 3522881)) (node (node (lf 14966546583) (lf 9372080982320913285148) (lf 14966546583) (lf 14966546583)) (node (lf 117661570228418) (lf 909804095509250060) (lf 117661570228418) (lf 117661570228418)) (node (lf 1639378441399271468) (lf 9003074047650059616292) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3375485)) (node (node (lf 97318390243469) (lf 1157532865501102088) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 129751902421006) (lf 13893198023) (lf 13893198023)) (node (lf 136905775308983) (lf 16375513138) (lf 136905775308983) (lf 136905775308983)) (lf 963859940924637212))) (node (node (node (lf 95118293049477) (lf 918844288233209928) (lf 95118293049477) (lf 95118293049477)) (node (lf 135252682399894) (lf 945866977925742625) (lf 135252682399894) (lf 135252682399894)) (node (lf 122609976631447) (lf 84672461881366) (lf 122609976631447) (lf 122609976631447)) (lf 3408153)) (node (node (lf 12282159251) (lf 6346382606463792283672) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 1098953083654029320) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 7305793443383040573466) (lf 8523604055) (lf 8523604055)) (lf 3342667)) (node (node (lf 1351717) (lf 9372026949020989390894) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 134149814779916) (lf 13490495625) (lf 13490495625)) (node (lf 16174932143) (lf 1062957271447273510) (lf 16174932143) (lf 16174932143)) (lf 774708755769425936)) (node (node (lf 3154436111) (lf 1157507577135939598) (lf 3154436111) (lf 3154436111)) (node (lf 7583965261) (lf 891797393312530452) (lf 7583965261) (lf 7583965261)) (node (lf 16712130745) (lf 8707773038774536716358) (lf 16712130745) (lf 16712130745)) (lf 819749701120606252)))) (node (node (node (node (lf 1006706695) (lf 1080971124630487086) (lf 1006706695) (lf 1006706695)) (node (lf 11879686289) (lf 1157536164975558678) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 129749620146196) (lf 185823505580115) (lf 185823505580115)) (node (lf 1056895) (lf 135254024044626) (lf 1056895) (lf 1056895))) (node (node (lf 1187857) (lf 963886879429279828) (lf 1187857) (lf 1187857)) (node (lf 16711622825) (lf 639585917232857096) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 1098960780235522070) (lf 8120901705) (lf 8120901705)) (lf 3424553)) (node (node (lf 1269787) (lf 9371765728147973521432) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9002956938666584981512) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1062939679260983332) (lf 1990891) (lf 1990891)) (lf 3408225)) (node (node (lf 3691307015) (lf 9371873833230728282170) (lf 3691307015) (lf 3691307015)) (node (lf 59928551710733) (lf 7748371179367729233934) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 1108019656671526950) (lf 16577896691) (lf 16577896691)) (lf 878297595049787416))) (node (node (node (lf 40134926016521) (lf 1144013272338382900) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 17248321572) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 13153894420) (lf 64327135043605) (lf 64327135043605)) (lf 3326211)) (node (node (lf 936845489248256140) (lf 1080983768276009050) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4094074909) (lf 675614713446580232) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 9002956946363166375958) (lf 52232909905995) (lf 52232909905995)) (lf 3277107)) (node (node (lf 85835946946058649289785356) (lf 7896026204447548293148) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 954875284410613892) (lf 7453223273088327909388) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16644636840) (lf 7748524313849688014884) (lf 16644636840) (lf 16644636840)) (lf 3178869)) (node (node (lf 19998818348) (lf 9372026971011221946454) (lf 19998818348) (lf 19998818348)) (node (lf 1695823) (lf 9529868302) (lf 1695823) (lf 1695823)) (node (lf 1117027414004367540) (lf 945866977925742642) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 1116982327987077144))) (node (node (node (lf 900812294652559497) (lf 918836589504331834) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 30239992635415) (lf 141303753916466) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907479) (lf 15838576660) (lf 65427317907479) (lf 65427317907479)) (lf 3375377)) (node (node (lf 30238247673863) (lf 6641512492847125954576) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228341815) (lf 738665109035188232) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 882790193923670042) (lf 6241869901) (lf 6241869901)) (lf 3227973)) (node (node (lf 12819030159) (lf 9372080988917983051816) (lf 12819030159) (lf 12819030159)) (node (lf 12101460473106039095304) (lf 9395650572) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104396091565) (lf 135250937036836) (lf 139104396091565) (lf 139104396091565)) (lf 3473789)) (node (node (lf 130304812884133) (lf 1157559253780561928) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197967) (lf 82466727706644) (lf 13893197967) (lf 13893197967)) (node (lf 1144050661371822262) (lf 108864805060676) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 819747502097350696))) (node (node (node (lf 774704907479523460) (lf 1117002669690388552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825655833) (lf 1098993765584617505) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 7453223278585886048278) (lf 135804653068487) (lf 135804653068487)) (lf 3522841)) (node (node (lf 1253401) (lf 7379400274593406222360) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 909801896485994504) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 7748524308352129875994) (lf 17114587355) (lf 17114587355)) (lf 3359055)) (node (node (lf 160532187676709) (lf 9298077846437966217268) (lf 160532187676709) (lf 160532187676709)) (node (lf 1663051) (lf 78068681179150) (lf 1663051) (lf 1663051)) (node (lf 139654084772014) (lf 909835981346619430) (lf 139654084772014) (lf 139654084772014)) (lf 819744752043212816)) (node (node (lf 12819226767) (lf 107756703195156) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 1107970178647539732) (lf 7583965201) (lf 7583965201)) (node (lf 16711884985) (lf 9002956972751445442630) (lf 16711884985) (lf 16711884985)) (lf 954870334929666092))))) (node (node (node (node (node (lf 1204357) (lf 1135001675037114412) (lf 1204357) (lf 1204357)) (node (lf 7583703087) (lf 141303082745876) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 909817289648668692) (lf 14027432137) (lf 14027432137)) (node (lf 139104664527037) (lf 135253218738246) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7527046286980976582788) (lf 981896879892283468) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825541145) (lf 17248977012) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 82466727837718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391773)) (node (node (lf 84628054252200188107210760) (lf 9297861658262689251352) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 107761266884616) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 9076707896060143026202) (lf 17114587343) (lf 17114587343)) (lf 3293523)) (node (node (lf 810740302977712260) (lf 9372026952319524274228) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 120410416455883) (lf 675618011981463566) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657395039200706640) (lf 13288128550) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 963877532305375248))) (node (node (node (lf 2617368583) (lf 900818892459933748) (lf 2617368583) (lf 2617368583)) (node (lf 8855234388183685070992) (lf 17248206870) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 133604958691475) (lf 108856349179924) (lf 133604958691475) (lf 133604958691475)) (lf 2105597)) (node (node (lf 82209907356971112272592904) (lf 1117009266760155220) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3959840795) (lf 78074452492296) (lf 3959840795) (lf 3959840795)) (node (lf 16711885015) (lf 7748515298953851863062) (lf 16711885015) (lf 16711885015)) (lf 3244331)) (node (node (lf 10537361555) (lf 9371909843336049639448) (lf 10537361555) (lf 10537361555)) (node (lf 1459212463857270853) (lf 135249057988616) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 133056612024482) (lf 909817289648783396) (lf 133056612024482) (lf 133056612024482)) (lf 3244397)) (node (node (lf 10920724719606218145828) (lf 9298113888429124780108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 114912724082829) (lf 891790796242862094) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867061) (lf 945863679390810162) (lf 68727597867061) (lf 68727597867061)) (lf 900809545872900120))) (node (node (node (lf 92918464454789) (lf 954863187500105782) (lf 92918464454789) (lf 92918464454789)) (node (lf 134702591025317) (lf 107760797122598) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 13288128532) (lf 134704470319301) (lf 134704470319301)) (lf 3514795)) (node (node (lf 14161240211) (lf 1135039058432458864) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 7748308125674411048968) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287955624935450) (lf 134150485868566) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3359031)) (node (node (lf 103914386186381) (lf 8043699236229295472668) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839118407) (lf 891789696731234316) (lf 5839118407) (lf 5839118407)) (node (lf 1941613) (lf 8707773020082839044132) (lf 1941613) (lf 1941613)) (lf 3408249)) (node (node (lf 7315267629) (lf 9372063014101892137072) (lf 7315267629) (lf 7315267629)) (node (lf 114912858300615) (lf 9076689875064563744782) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827109511255) (lf 1062964968028782642) (lf 69827109511255) (lf 69827109511255)) (lf 810737553593761820))) (node (node (node (lf 42334217805837) (lf 981886984287633466) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 1098986069003108385) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 693636808537489430) (lf 135804250415315) (lf 135804250415315)) (lf 3178773)) (node (node (lf 10256777044238889312262) (lf 7822230214356251344912) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8523341871) (lf 90169080578056) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1107970178647638042) (lf 8389369933) (lf 8389369933)) (lf 3424585)) (node (node (lf 122058542629014) (lf 9371783753541599313964) (lf 122058542629014) (lf 122058542629014)) (node (lf 14027399367) (lf 9076707888363561631756) (lf 14027399367) (lf 14027399367)) (node (lf 1080994218401956012) (lf 129749620244518) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3473791)) (node (node (lf 1062946280693858444) (lf 1157515273583230988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8191291231262545068174) (lf 1062931982679457812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872528070710259515480) (lf 8707809066472044118084) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 954870334661230632)))) (node (node (node (node (lf 106663500726404) (lf 837765199141748782) (lf 106663500726404) (lf 106663500726404)) (node (lf 7583703081) (lf 2105364) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 1107975676205760532) (lf 14027399313) (lf 14027399313)) (node (lf 2089087) (lf 129755928952906) (lf 2089087) (lf 2089087))) (node (node (lf 1216014781417381894) (lf 1144026466477916236) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12416639145) (lf 7453115184498247565320) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 945838390623125526) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 119309428007063) (lf 7600833261072361553944) (lf 119309428007063) (lf 119309428007063)) (node (lf 2105533) (lf 9002902895471056437256) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 134150754304026) (lf 1827033) (lf 1827033)) (lf 3359063)) (node (node (lf 3154452519) (lf 7822347328837284118582) (lf 3154452519) (lf 3154452519)) (node (lf 1053955576194228418) (lf 82472901722126) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1974509) (lf 13556596774) (lf 1974509) (lf 1974509)) (lf 1144003925214478352))) (node (node (node (lf 4765048839) (lf 954870335466537012) (lf 4765048839) (lf 4765048839)) (node (lf 168229171789875) (lf 141298250334244) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929188018558074372242) (lf 134148203626516) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3187075)) (node (node (lf 79724190736521) (lf 981902377450422358) (lf 79724190736521) (lf 79724190736521)) (node (lf 12617998490) (lf 74770146295816) (lf 12617998490) (lf 12617998490)) (node (lf 14564368537) (lf 7453376400973216923670) (lf 14564368537) (lf 14564368537)) (lf 3391789)) (node (node (lf 120409073885339) (lf 9372062965723380514840) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747322053) (lf 7453160222693544607756) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712081609) (lf 11006263332) (lf 16712081609) (lf 16712081609)) (lf 3375473)) (node (node (lf 101716168319113) (lf 9372062994310682837068) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724033677) (lf 1107963581577871374) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675407238955171892) (lf 13153894450) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 927848735823216664))) (node (node (node (lf 92919001391241) (lf 981884785264377910) (lf 92919001391241) (lf 92919001391241)) (node (lf 134153036562613) (lf 141303082745894) (lf 134153036562613) (lf 134153036562613)) (node (lf 134154714497220) (lf 1107996566926999572) (lf 134154714497220) (lf 134154714497220)) (lf 3178761)) (node (node (lf 46732801155093) (lf 1144050655733727352) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 693629111956094984) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 7231862351899992031258) (lf 120410684874907) (lf 120410684874907)) (lf 3408193)) (node (node (lf 12617752716) (lf 9371909845535072895004) (lf 12617752716) (lf 12617752716)) (node (lf 963883583378350274) (lf 1107962482066243596) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 68726792233005) (lf 9002956954059747770404) (lf 68726792233005) (lf 68726792233005)) (lf 3506553)) (node (node (lf 7315234829) (lf 141296371138568) (lf 7315234829) (lf 7315234829)) (node (lf 114912858267791) (lf 111060204470286) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775538391) (lf 1099008059235991602) (lf 136905775538391) (lf 136905775538391)) (lf 927831143905607708))) (node (node (node (lf 95118293082253) (lf 1135009371618508858) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287310998) (lf 1157540566243360838) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415255) (lf 7453178242589612261398) (lf 135804250415255) (lf 135804250415255)) (lf 3277079)) (node (node (lf 118207768879251) (lf 9372026932528314974224) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325179) (lf 909801896485896200) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 945840589646479386) (lf 6376087631) (lf 6376087631)) (lf 3244363)) (node (node (lf 270361) (lf 9372026947921477763116) (lf 270361) (lf 270361)) (node (lf 14027399365) (lf 115458116829196) (lf 14027399365) (lf 14027399365)) (node (lf 16175161551) (lf 891820483057057830) (lf 16175161551) (lf 16175161551)) (lf 878285499884830736)) (node (node (lf 1433647) (lf 1062926485121409036) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 738675003700232212) (lf 7583965263) (lf 7583965263)) (node (lf 16712130805) (lf 129755526299716) (lf 16712130805) (lf 16712130805)) (lf 1144006675268616232)))) (node (node (node (node (lf 11074117765) (lf 954870335063883822) (lf 11074117765) (lf 11074117765)) (node (lf 11879702673) (lf 1157532866440626198) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 108856349081620) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114587327) (lf 9076861049233799479378) (lf 17114587327) (lf 17114587327))) (node (node (lf 113811198713999) (lf 1080977171206242382) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 5534662808028219293704) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 891795194289471510) (lf 5973401625) (lf 5973401625)) (lf 3326245)) (node (node (lf 118759605084310) (lf 7527082313574408159256) (lf 118759605084310) (lf 118759605084310)) (node (lf 1153025970829459632) (lf 9002920909869565952008) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 2105561) (lf 891802890870767652) (lf 2105561) (lf 2105561)) (lf 3359067)) (node (node (lf 30239724199943) (lf 9372026953419035902006) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710789) (lf 9076491716680959082510) (lf 59928551710789) (lf 59928551710789)) (node (lf 16174948529) (lf 14093533222) (lf 16174948529) (lf 16174948529)) (lf 774708756306296856))) (node (node (node (lf 40133852209159) (lf 1080962877555081268) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339638579221) (lf 1062939679260966945) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 909834881834975252) (lf 64327135158341) (lf 64327135158341)) (lf 3260675)) (node (node (lf 97316510998665) (lf 1135024764781297750) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124077) (lf 1107960283042840584) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 7748542320551616135190) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3522863)) (node (node (lf 981886983818403986) (lf 9371720694350722990108) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 954875284611965122) (lf 84671790792716) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16644964552) (lf 8707745998485074772004) (lf 16644964552) (lf 16644964552)) (lf 3482023)) (node (node (lf 12416524425) (lf 9372026969911710318676) (lf 12416524425) (lf 12416524425)) (node (lf 936861435992506508) (lf 945833992576712718) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104664330421) (lf 1098987168514752562) (lf 139104664330421) (lf 139104664330421)) (lf 981874339165716504))) (node (node (node (lf 900803498022609028) (lf 1144014371850010678) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1499191) (lf 141300398063666) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1108000964973576212) (lf 65426781003847) (lf 65426781003847)) (lf 3260685)) (node (node (lf 1243039680132481045) (lf 6198790635077291409424) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091053) (lf 9076491713382424199176) (lf 16980091053) (lf 16980091053)) (node (lf 122060489179290) (lf 9076536759274302636058) (lf 122060489179290) (lf 122060489179290)) (lf 3547567)) (node (node (lf 12819062927) (lf 7822230227550390878248) (lf 12819062927) (lf 12819062927)) (node (lf 1646665) (lf 945832893065084940) (lf 1646665) (lf 1646665)) (node (lf 139104127639757) (lf 9076861023945032040484) (lf 139104127639757) (lf 139104127639757)) (lf 3391869)) (node (node (lf 130304007577765) (lf 1157533965012746248) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813078204559) (lf 693636807732150292) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310421719) (lf 16509747250) (lf 140204310421719) (lf 140204310421719)) (lf 1116982328255512604))) (node (node (node (lf 112710479093893) (lf 954873083104755784) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515577) (lf 1062960569982205985) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 738672804811276310) (lf 135804116164807) (lf 135804116164807)) (lf 3424537)) (node (node (lf 14429642899) (lf 6420169582758764707864) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 1107960283042988040) (lf 1564847) (lf 1564847)) (node (lf 8523604047) (lf 7748515301152875118618) (lf 8523604047) (lf 8523604047)) (lf 3391821)) (node (node (lf 29140078370853) (lf 9371765743541136310324) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399305) (lf 135249326424076) (lf 14027399305) (lf 14027399305)) (node (lf 17114685647) (lf 1098986069003108390) (lf 17114685647) (lf 17114685647)) (lf 783715955024183312)) (node (node (lf 4228243471) (lf 141297310679060) (lf 4228243471) (lf 4228243471)) (node (lf 5436448785) (lf 909811792090447892) (lf 5436448785) (lf 5436448785)) (node (lf 16712114393) (lf 9076707920249398837318) (lf 16712114393) (lf 16712114393)) (lf 837764099630121004)))) (node (node (node (node (lf 1543577607) (lf 1116988376039227438) (lf 1543577607) (lf 1543577607)) (node (lf 16174686381) (lf 1157540563022135318) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 134148203528212) (lf 185823505596499) (lf 185823505596499)) (node (lf 1056893) (lf 9076897092324469669996) (lf 1056893) (lf 1056893))) (node (node (lf 9346855575561) (lf 963886881576763476) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622809) (lf 7305550239107557474312) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 1107967979624480790) (lf 5973286937) (lf 5973286937)) (lf 3457321)) (node (node (lf 50031738724379) (lf 7822338305145354944536) (lf 50031738724379) (lf 50031738724379)) (node (lf 1728707) (lf 9076743914961557405704) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1098968476816818212) (lf 1925315) (lf 1925315)) (lf 3440993)) (node (node (lf 10846928735012546469894) (lf 9371927876426256826426) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 59928820162629) (lf 9076536752677232869390) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 16375513126) (lf 16443662547) (lf 16443662547)) (lf 810737553325326360))) (node (node (node (lf 40134926082057) (lf 837769597188259894) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 3355754529) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 945864778902454292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3350935)) (node (node (lf 936845489248256136) (lf 1080983770423492698) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8389107765) (lf 675614714251886600) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 9076743922658138800150) (lf 52232909905947) (lf 52232909905947)) (lf 3309875)) (node (node (lf 85837127537679366701088780) (lf 9371765730346996776988) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 8707601870102859120652) (lf 1630279) (lf 1630279)) (node (lf 136355549610152) (lf 9002902910864219226148) (lf 136355549610152) (lf 136355549610152)) (lf 3277173)) (node (node (lf 19998916652) (lf 9372062999808240975958) (lf 19998916652) (lf 19998916652)) (node (lf 43435743043599) (lf 107761669537806) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041812513849524) (lf 1062960569982206002) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1134996726496591896))) (node (node (node (lf 1155085) (lf 927843788759089210) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 2105394) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 1108019656671526932) (lf 65426780905495) (lf 65426780905495)) (lf 3408145)) (node (node (lf 47832447000599) (lf 6862873421732043227152) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 7231862342004387381256) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 891797393312628762) (lf 8389369947) (lf 8389369947)) (lf 3260741)) (node (node (lf 14966513807) (lf 7527082324569524437036) (lf 14966513807) (lf 14966513807)) (node (lf 12101460473106039078920) (lf 107761535320076) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507057627309) (lf 107756703334438) (lf 132507057627309) (lf 132507057627309)) (lf 3506557)) (node (node (lf 130303739076749) (lf 17248092168) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 882787994900283412) (lf 14966972615) (lf 14966972615)) (node (lf 1117028513516011702) (lf 7748542345840383574084) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 837761900606865448))) (node (node (node (lf 918820095555379332) (lf 1135017068199903304) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639543) (lf 17248698450) (lf 8120639543) (lf 8120639543)) (node (lf 122609976533143) (lf 7748371183765775745046) (lf 122609976533143) (lf 122609976533143)) (lf 3244315)) (node (node (lf 13745439023113) (lf 7526974227183351070744) (lf 13745439023113) (lf 13745439023113)) (node (lf 466993) (lf 1098953083654127624) (lf 466993) (lf 466993)) (node (lf 1827035) (lf 9002902905366661087258) (lf 1827035) (lf 1827035)) (lf 3457359)) (node (node (lf 99517413531813) (lf 9371864822732938641460) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081294923) (lf 891790796242714638) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957100495022) (lf 945864778902454310) (lf 131957100495022) (lf 131957100495022)) (lf 837759150552727568)) (node (node (lf 104465417232526) (lf 141300398063636) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448525) (lf 10334978068) (lf 14027448525) (lf 14027448525)) (node (lf 9445854497302812229816) (lf 9076743949046417866822) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 963864889196724268))))) (node (node (node (node (node (lf 1335429) (lf 1144008874291871788) (lf 1335429) (lf 1335429)) (node (lf 3288702993) (lf 134148203487252) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 945846087204503572) (lf 16174948557) (lf 16174948557)) (node (lf 140754468897004) (lf 9002956974950468698186) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1171471) (lf 1080976071694614604) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 17248993398) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 882787994900414486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440925)) (node (node (lf 84628054252200188107194376) (lf 9371648634557661675544) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105535) (lf 7453376393276635529224) (lf 2105535) (lf 2105535)) (node (lf 1827023) (lf 111061009776666) (lf 1827023) (lf 1827023)) (lf 3342675)) (node (node (lf 810742502000967812) (lf 9372080995515052818484) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206509478091) (lf 7453160223793056235534) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200706608) (lf 945866977925742630) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 981874338628845584))) (node (node (node (lf 4764852231) (lf 918833290969448500) (lf 4764852231) (lf 4764852231)) (node (lf 32439284441139) (lf 1157540563290570778) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 111055640870932) (lf 133605092909203) (lf 133605092909203)) (lf 2105593)) (node (node (lf 82209907429036952849072140) (lf 1117009268907638868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 104466222637210) (lf 675614712372822024) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384921) (lf 9002893895968383074326) (lf 14564384921) (lf 14564384921)) (lf 3260715)) (node (node (lf 12550643867) (lf 9150666008041444212760) (lf 12550643867) (lf 12550643867)) (node (lf 178125984563269) (lf 7305550241306580729868) (lf 178125984563269) (lf 178125984563269)) (node (lf 974919) (lf 945846087204618276) (lf 974919) (lf 974919)) (lf 3309933)) (node (node (lf 10920724719606218145800) (lf 8855401037858544992332) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 130305886871749) (lf 909805195020779534) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528305913909) (lf 1062957271447273522) (lf 66528305913909) (lf 66528305913909)) (lf 918823944382414872))) (node (node (node (lf 110510650499205) (lf 954870335600754742) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702859460773) (lf 141300398063654) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 945866977925742612) (lf 134704738771141) (lf 134704738771141)) (lf 3547567)) (node (node (lf 115459056910483) (lf 1144046257687216240) (lf 115459056910483) (lf 115459056910483)) (node (lf 12685107373) (lf 9002686722688942260232) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 135249997512726) (lf 122610245066955) (lf 122610245066955)) (lf 3473719)) (node (node (lf 10537353356) (lf 9298077833243826683932) (lf 10537353356) (lf 10537353356)) (node (lf 5839052807) (lf 909804095509151756) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930637) (lf 9002920925262728740900) (lf 68727060930637) (lf 68727060930637)) (lf 3424633)) (node (node (lf 3020201997) (lf 9372081028500401651824) (lf 3020201997) (lf 3020201997)) (node (lf 14027448523) (lf 108861181181966) (lf 14027448523) (lf 14027448523)) (node (lf 69827109511223) (lf 1098993765584617522) (lf 69827109511223) (lf 69827109511223)) (lf 819744752848519196))) (node (node (node (lf 1206988891270283277) (lf 981891933633462330) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 135802505322647) (lf 1107993268392067105) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 693636809342795798) (lf 119311441748119) (lf 119311441748119)) (lf 3277077)) (node (node (lf 1252047979033059334) (lf 9371765723749927010320) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12819325111) (lf 74770146443272) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 10335076378) (lf 6241755165) (lf 6241755165)) (lf 3457353)) (node (node (lf 122058542629006) (lf 7896125292435443646508) (lf 122058542629006) (lf 122058542629006)) (node (lf 14564270279) (lf 111060070252556) (lf 14564270279) (lf 14564270279)) (node (lf 1135037413930401964) (lf 134148203626534) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3506559)) (node (node (lf 1062952877965025420) (lf 1157532865769537548) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712209) (lf 1098960780235292692) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950812216) (lf 9002956971651933814852) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963862690173468712)))) (node (node (node (node (lf 9463472261) (lf 900815593925050414) (lf 9463472261) (lf 9463472261)) (node (lf 7583703057) (lf 738672804677034006) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 11006148628) (lf 16174948497) (lf 16174948497)) (node (lf 14093889002893308837950) (lf 134153975529546) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1216014783430647814) (lf 1144026468625399884) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416639129) (lf 8707493781512778776584) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 1062931982679588886) (lf 5973401685) (lf 5973401685)) (lf 3227941)) (node (node (lf 119309428007049) (lf 7895981166252251250712) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515697) (lf 9076689871766028861448) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 135250265948186) (lf 1827025) (lf 1827025)) (lf 3424599)) (node (node (lf 30239321546759) (lf 8043735279319965663286) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053962173263995074) (lf 693632410490978318) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16175177905) (lf 1062964968028782630) (lf 16175177905) (lf 16175177905)) (lf 734172511369134104))) (node (node (node (lf 79187223900077411688054791) (lf 963869287243235380) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 168229171806259) (lf 1157532867380150308) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929206032956583854226) (lf 135247849472020) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3195139)) (node (node (lf 114908697059469) (lf 1080981569252753494) (lf 114908697059469) (lf 114908697059469)) (node (lf 12752216218) (lf 891787497707831304) (lf 12752216218) (lf 12752216218)) (node (lf 16711885001) (lf 7748524306153106620438) (lf 16711885001) (lf 16711885001)) (lf 3506477)) (node (node (lf 12550627475) (lf 9372080980121890029592) (lf 12550627475) (lf 12550627475)) (node (lf 112713432342661) (lf 9076473701182937939980) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712081577) (lf 7305793448880598712356) (lf 16712081577) (lf 16712081577)) (lf 3408241)) (node (node (lf 12416524453) (lf 9372081008709192351820) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 9529769998) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664576181) (lf 909835981346619442) (lf 139104664576181) (lf 139104664576181)) (lf 954852741401444376))) (node (node (node (lf 110512261177481) (lf 1080963977066709046) (lf 110512261177481) (lf 110512261177481)) (node (lf 134152768102564) (lf 141303619682342) (lf 134152768102564) (lf 134152768102564)) (node (lf 134154915848388) (lf 13556596756) (lf 134154915848388) (lf 134154915848388)) (lf 3211529)) (node (node (lf 46732801187861) (lf 1144052854756982908) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058205) (lf 7231817306008113594376) (lf 12685058205) (lf 12685058205)) (node (lf 122060489244874) (lf 7305649328194964455450) (lf 122060489244874) (lf 122060489244874)) (lf 3440961)) (node (node (lf 10403111055) (lf 9372026939125384740892) (lf 10403111055) (lf 10403111055)) (node (lf 113263121064130) (lf 9395552268) (lf 113263121064130) (lf 113263121064130)) (node (lf 1639378441600868428) (lf 9076743930354720194596) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3187075)) (node (node (lf 59926403915789) (lf 141296371286024) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448463) (lf 8707809036785230168078) (lf 14027448463) (lf 14027448463)) (node (lf 140204444672215) (lf 15838576690) (lf 140204444672215) (lf 140204444672215)) (lf 954852741669879836))) (node (node (node (lf 112710479126669) (lf 1144016570873266234) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252279746710) (lf 1157554859894734918) (lf 135252279746710) (lf 135252279746710)) (node (lf 122609976631495) (lf 8707556839604143472662) (lf 122609976631495) (lf 122609976631495)) (lf 3326231)) (node (node (lf 12282175639) (lf 9372080975723843518480) (lf 12282175639) (lf 12282175639)) (node (lf 12819292335) (lf 945830694041731080) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 1062934181702942746) (lf 8523604059) (lf 8523604059)) (lf 3260747)) (node (node (lf 270353) (lf 9372062976718496792620) (lf 270353) (lf 270353)) (node (lf 14564270277) (lf 9003074034455920082956) (lf 14564270277) (lf 14564270277)) (node (lf 17114734799) (lf 909834881834975270) (lf 17114734799) (lf 17114734799)) (lf 734172510832263184)) (node (node (lf 3288719375) (lf 1157554856002420748) (lf 3288719375) (lf 3288719375)) (node (lf 5436465169) (lf 84664945688596) (lf 5436465169) (lf 5436465169)) (node (lf 136905775554777) (lf 134153572876356) (lf 136905775554777) (lf 136905775554777)) (lf 878297596391964716)))) (node (node (node (node (lf 13221601413) (lf 963865988708352046) (lf 13221601413) (lf 13221601413)) (node (lf 16174686383) (lf 1157533965952270358) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 111055640772628) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153061708849987774) (lf 129756465823826) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 13892968591) (lf 1117005968225271886) (lf 13892968591) (lf 13892968591)) (node (lf 16711622837) (lf 6051171642093026263048) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 909809593067388950) (lf 5973385289) (lf 5973385289)) (lf 3211559)) (node (node (lf 972878684850667656) (lf 7822230218754297856024) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 9076707886164538376200) (lf 1614019) (lf 1614019)) (node (lf 2105553) (lf 909817289648685092) (lf 2105553) (lf 2105553)) (lf 3318163)) (node (node (lf 3691372583) (lf 9372062982216054931510) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 84671925010446) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177937) (lf 1108015258624950310) (lf 16175177937) (lf 16175177937)) (lf 878296495538143256))) (node (node (node (lf 22541666230281) (lf 1116991674574110772) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834789) (lf 1157554857613033508) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 945863679390810132) (lf 46734814781461) (lf 46734814781461)) (lf 3293443)) (node (node (lf 114908697043081) (lf 1144031964036055126) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124061) (lf 9126969352) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 111060741341206) (lf 1794139) (lf 1794139)) (lf 3162419)) (node (node (lf 1286173) (lf 7527082315773431414812) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 738667307253137420) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16644964520) (lf 9002893903664964468772) (lf 16644964520) (lf 16644964520)) (lf 3506545)) (node (node (lf 828759099802157192) (lf 9372062998708729348180) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1062963875027697804) (lf 1062927584633176078) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135043461982863572) (lf 1107994367903711282) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 981891931351760920))) (node (node (node (lf 900812294115631236) (lf 1144021519950659638) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 31339772796967) (lf 141303082745906) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 14093533204) (lf 47834326425623) (lf 47834326425623)) (lf 3211535)) (node (node (lf 1243039680132513813) (lf 6346364587667236257808) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091037) (lf 84671522357256) (lf 16980091037) (lf 16980091037)) (node (lf 120410617757850) (lf 90170288537626) (lf 120410617757850) (lf 120410617757850)) (lf 3178821)) (node (node (lf 14966546575) (lf 9371765736944066543656) (lf 14966546575) (lf 14966546575)) (node (lf 40136939708425) (lf 1062926485121548300) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900154029) (lf 129753378816036) (lf 130307900154029) (lf 130307900154029)) (lf 3416479)) (node (node (lf 130304007577741) (lf 1157540562082611208) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 738672804676943892) (lf 14966972619) (lf 14966972619)) (node (lf 140204310192311) (lf 7748524331441874059332) (lf 140204310192311) (lf 140204310192311)) (lf 774711505823563816))) (node (node (node (lf 112711552835717) (lf 963880282359513160) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825655861) (lf 17248632906) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 738672805616582678) (lf 118211661586583) (lf 118211661586583)) (lf 3473689)) (node (node (lf 14429905047) (lf 6641530511643681980440) (lf 14429905047) (lf 14429905047)) (node (lf 17114325167) (lf 9127116808) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 9076680874462378754074) (lf 14967070935) (lf 14967070935)) (lf 3457357)) (node (node (lf 160531650773029) (lf 7822338320538517733428) (lf 160531650773029) (lf 160531650773029)) (node (lf 14564270217) (lf 693632409685622798) (lf 14564270217) (lf 14564270217)) (node (lf 17114456239) (lf 1107993268392067110) (lf 17114456239) (lf 17114456239)) (lf 878297594512916496)) (node (node (lf 11142112670088899641358) (lf 141298250317844) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965257) (lf 945840589646282772) (lf 7583965257) (lf 7583965257)) (node (lf 16712114361) (lf 111063962566726) (lf 16712114361) (lf 16712114361)) (lf 918828892922937388)))) (node (node (node (node (lf 2617319431) (lf 1144009973803499566) (lf 2617319431) (lf 2617319431)) (node (lf 11879653521) (lf 1157554856673509398) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 135247849373716) (lf 120410953392339) (lf 120410953392339)) (node (lf 1056889) (lf 134156257230956) (lf 1056889) (lf 1056889))) (node (node (lf 26939175837705) (lf 981901277938794580) (lf 26939175837705) (lf 26939175837705)) (node (lf 9150418326558640242840) (lf 7453124191697502322696) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 10066739222) (lf 8120901657) (lf 8120901657)) (lf 3506473)) (node (node (lf 155035032059931) (lf 8855355973274968883224) (lf 155035032059931) (lf 155035032059931)) (node (lf 1613893) (lf 115457848393736) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1107975676205776932) (lf 1925283) (lf 1925283)) (lf 3473761)) (node (node (lf 1384489) (lf 9372080998813587701818) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 90169483231246) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 16509747238) (lf 16577880275) (lf 16577880275)) (lf 819744752580083736))) (node (node (node (lf 9740061028098951421958) (lf 900819991971561526) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 64324987412501) (lf 8657453094) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 1062958370958917652) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3416479)) (node (node (lf 936845489248239752) (lf 1117012565295038554) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4094009373) (lf 7231799291609604079624) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 115458787917846) (lf 52232909840411) (lf 52232909840411)) (lf 3326259)) (node (node (lf 85837127663781805736280084) (lf 9371783744745506291740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 90169349013516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941739) (lf 9076689887159191650340) (lf 1941739) (lf 1941739)) (lf 3309941)) (node (node (lf 19998916654) (lf 9372081014206750490710) (lf 19998916654) (lf 19998916654)) (node (lf 100948774286038799349235726) (lf 7453376396575170412558) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135043461982617780) (lf 1098989367538040882) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 1135014318682636312))) (node (node (node (lf 24740957921293) (lf 954865386523361338) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 1157533969039278148) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 16375513108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440913)) (node (node (lf 47832446984199) (lf 9371630615761105649680) (lf 47832446984199) (lf 47832446984199)) (node (lf 8523341883) (lf 7453223270889304653832) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 909811792090546202) (lf 6241820749) (lf 6241820749)) (lf 3293509)) (node (node (lf 14966841495) (lf 7822230229749414133804) (lf 14966841495) (lf 14966841495)) (node (lf 119310502125765) (lf 7453376395475658784780) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127393965) (lf 108856349179942) (lf 139104127393965) (lf 139104127393965)) (lf 3359103)) (node (node (lf 130304812884109) (lf 141296639574028) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439662223) (lf 891795194289242132) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371592886) (lf 9002920942854914785348) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 900812295390167080))) (node (node (node (lf 918828891648401540) (lf 1144024267454660680) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639465) (lf 1157559260491448428) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 9002749780780306956310) (lf 135804116066455) (lf 135804116066455)) (lf 3277083)) (node (node (lf 31337759301653) (lf 7600761203478323494936) (lf 31337759301653) (lf 31337759301653)) (node (lf 96718788214909369626001440) (lf 1107960283043086344) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 9076689881661633511450) (lf 14967038159) (lf 14967038159)) (lf 3162451)) (node (node (lf 99517145063557) (lf 7822347327737772490804) (lf 99517145063557) (lf 99517145063557)) (node (lf 181424653697099) (lf 909805195020632078) (lf 181424653697099) (lf 181424653697099)) (node (lf 139654084542638) (lf 1062958370958917670) (lf 139654084542638) (lf 139654084542638)) (lf 900809545336029200)) (node (node (lf 1450033) (lf 108856349040660) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 90162503909396) (lf 14027448521) (lf 14027448521)) (node (lf 2072701) (lf 115462009143366) (lf 2072701) (lf 2072701)) (lf 981891932693938220))))) (node (node (node (node (node (lf 1335443) (lf 810743601377476654) (lf 1335443) (lf 1335443)) (node (lf 7583703085) (lf 141303619682324) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 1062939679260966932) (lf 14027432081) (lf 14027432081)) (node (lf 140754468896956) (lf 9076743951245441122378) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 43433863553039) (lf 1117004868713644108) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 630578715964833800) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 891795194289373206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473693)) (node (node (lf 101715094462601) (lf 7379472332187444281368) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548473) (lf 7748524298456525225992) (lf 1548473) (lf 1548473)) (node (lf 2089183) (lf 115459056353306) (lf 2089183) (lf 2089183)) (lf 3391829)) (node (node (lf 30239724216359) (lf 9371846809433940754486) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 7748308128972945932302) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200477232) (lf 1098989367538040870) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 981891930814890000))) (node (node (node (lf 2617434119) (lf 927840490224205876) (lf 2617434119) (lf 2617434119)) (node (lf 1378133375436881971) (lf 17248239642) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8929206034056162730178) (lf 115454224252948) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2105585)) (node (node (lf 82209907429036952849072136) (lf 1135023665269669972) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12752224443) (lf 738665108095533064) (lf 12752224443) (lf 12752224443)) (node (lf 14564368585) (lf 9076680872263355498518) (lf 14564368585) (lf 14564368585)) (lf 3309867)) (node (node (lf 14698127515) (lf 9372026936926361485336) (lf 14698127515) (lf 14698127515)) (node (lf 178126521434181) (lf 76968364245004) (lf 178126521434181) (lf 178126521434181)) (node (lf 974887) (lf 1062939679261081636) (lf 974887) (lf 974887)) (lf 3342701)) (node (node (lf 97318121808009) (lf 9298122895628379537484) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713566560397) (lf 945833992576614414) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329169461) (lf 1098986069003108402) (lf 68727329169461) (lf 68727329169461)) (lf 918841536568459288))) (node (node (node (lf 92919001325701) (lf 963870386754863158) (lf 92919001325701) (lf 92919001325701)) (node (lf 103366442524836) (lf 108860308766758) (lf 103366442524836) (lf 103366442524836)) (node (lf 118761551708356) (lf 1062960569982205972) (lf 118761551708356) (lf 118761551708356)) (lf 3358983)) (node (node (lf 29139004497941) (lf 1144046259834699888) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 9076473698983914684424) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 738675003834531866) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 12617752730) (lf 9371864809538799108124) (lf 12617752730) (lf 12617752730)) (node (lf 12027664488512367419398) (lf 945832893064986636) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 68727060930605) (lf 9076707901557701165092) (lf 68727060930605) (lf 68727060930605)) (lf 3449251)) (node (node (lf 7315234853) (lf 9372081032898448162936) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300559) (lf 7748542316153569624078) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440148023) (lf 1108000964973576242) (lf 66528440148023) (lf 66528440148023)) (lf 900809546141335580))) (node (node (node (lf 1207006484530069517) (lf 1080966176089964602) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 104465954168982) (lf 17248583748) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804250415303) (lf 7231817313704694988822) (lf 135804250415303) (lf 135804250415303)) (lf 3293461)) (node (node (lf 10268893331) (lf 7896125277042280857616) (lf 10268893331) (lf 10268893331)) (node (lf 12819325103) (lf 882780298319020040) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 882790193923768346) (lf 8389369885) (lf 8389369885)) (lf 3539273)) (node (node (lf 122058542596238) (lf 9371864818334892130348) (lf 122058542596238) (lf 122058542596238)) (node (lf 119310502125705) (lf 9002956940865608237068) (lf 119310502125705) (lf 119310502125705)) (node (lf 1135039063399170220) (lf 135247849472038) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3539327)) (node (node (lf 1062952877763625100) (lf 891789696731193356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465229) (lf 1107967979624251412) (lf 5436465229) (lf 5436465229)) (node (lf 13872528070710259286072) (lf 115461874925636) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 981891932425502760)))) (node (node (node (node (lf 11074084997) (lf 927837191689322542) (lf 11074084997) (lf 11074084997)) (node (lf 11879702701) (lf 141297310810134) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 3355754516) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114783967) (lf 135253487173706) (lf 17114783967) (lf 17114783967))) (node (node (lf 11745239183) (lf 954876383787122766) (lf 11745239183) (lf 11745239183)) (node (lf 16711622839) (lf 76974940848136) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 1107967979624382486) (lf 5973401673) (lf 5973401673)) (lf 3260709)) (node (node (lf 101165338640520) (lf 8043555118842196099096) (lf 101165338640520) (lf 101165338640520)) (node (lf 2105529) (lf 108860778528776) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 90163309232164) (lf 2105567) (lf 2105567)) (lf 3473751)) (node (node (lf 3691323431) (lf 9371900852629469298742) (lf 3691323431) (lf 3691323431)) (node (lf 1053962173398212802) (lf 7453178238191565750286) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974481) (lf 1098993765584617510) (lf 1974481) (lf 1974481)) (lf 878287699444989976))) (node (node (node (lf 1122313) (lf 981883685752750132) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 891802890870751265) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 409620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3227907)) (node (node (lf 114908697059465) (lf 1080981571400237142) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 945830694041583624) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 9076689879462610255894) (lf 14564270233) (lf 14564270233)) (lf 3359023)) (node (node (lf 14698111123) (lf 7527046286976412385308) (lf 14698111123) (lf 14698111123)) (node (lf 117111478853765) (lf 693631310979350540) (lf 117111478853765) (lf 117111478853765)) (node (lf 16174882985) (lf 7453367401470543560740) (lf 16174882985) (lf 16174882985)) (lf 3441009)) (node (node (lf 11342749833) (lf 9372026966613175435342) (lf 11342749833) (lf 11342749833)) (node (lf 130305886822541) (lf 891790796242960398) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028053) (lf 945864778902454322) (lf 139104933028053) (lf 139104933028053)) (lf 954870333587488792))) (node (node (node (lf 110512261243017) (lf 1116992774085738550) (lf 110512261243017) (lf 110512261243017)) (node (lf 134153036538020) (lf 141303753916454) (lf 134153036538020) (lf 134153036538020)) (node (lf 1761367) (lf 1062964968028782612) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 1243022086335823893) (lf 1144052856904466556) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091061) (lf 7305604282303086018568) (lf 16980091061) (lf 16980091061)) (node (lf 999919527894007962) (lf 7453223280784909303834) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473729)) (node (node (lf 12819062935) (lf 9372062967922403770396) (lf 12819062935) (lf 12819062935)) (node (lf 117661167575234) (lf 891789696731332620) (lf 117661167575234) (lf 117661167575234)) (node (lf 1639371844329504812) (lf 115459727441956) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3219847)) (node (node (lf 90673421238059478307602444) (lf 141296371384328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439695047) (lf 115458251046926) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204444672183) (lf 1108019656671526962) (lf 140204444672183) (lf 140204444672183)) (lf 954870333855924252))) (node (node (node (lf 112711552868493) (lf 918844286085726280) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974287310998) (lf 17248600134) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804653068499) (lf 9076491721079005593622) (lf 135804653068499) (lf 135804653068499)) (lf 3375385)) (node (node (lf 14429659287) (lf 6198808653873847435288) (lf 14429659287) (lf 14429659287)) (node (lf 1564855) (lf 1062924286098194440) (lf 1564855) (lf 1564855)) (node (lf 6376054863) (lf 10335174682) (lf 6376054863) (lf 6376054863)) (lf 3293515)) (node (node (lf 1351843) (lf 9372080991117006307372) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 129751768203276) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114734767) (lf 945863679390810150) (lf 17114734767) (lf 17114734767)) (lf 756694357259911184)) (node (node (lf 4228243495) (lf 17248124940) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 882790193923571732) (lf 5436448841) (lf 5436448841)) (node (lf 16712130777) (lf 135253084520516) (lf 16712130777) (lf 16712130777)) (lf 810742501865848876)))) (node (node (node (node (lf 13221798021) (lf 963877534318641198) (lf 13221798021) (lf 13221798021)) (node (lf 11879686313) (lf 909809593067249686) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 115454224154644) (lf 185823237144659) (lf 185823237144659)) (node (lf 2105473) (lf 134154512400466) (lf 2105473) (lf 2105473))) (node (node (lf 113261375783055) (lf 1135020366734786638) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416524441) (lf 639585916427550728) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 945838390623223830) (lf 8120901717) (lf 8120901717)) (lf 3309863)) (node (node (lf 118759605084296) (lf 9297969744653746339864) (lf 118759605084296) (lf 118759605084296)) (node (lf 1630403) (lf 111059801817096) (lf 1630403) (lf 1630403)) (node (lf 140752388292816) (lf 945846087204519972) (lf 140752388292816) (lf 140752388292816)) (lf 3375457)) (node (node (lf 3154436103) (lf 9372080996614564446262) (lf 3154436103) (lf 3154436103)) (node (lf 51132458688525) (lf 7453223274187839537166) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177905) (lf 15838576678) (lf 16175177905) (lf 16175177905)) (lf 783715955561054232))) (node (node (node (lf 40133852274697) (lf 1135006073083625524) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834773) (lf 1157559255659610148) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 1062957271447273492) (lf 64327135158293) (lf 64327135158293)) (lf 3318163)) (node (node (lf 936828446616682632) (lf 1144031966183538774) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389107771) (lf 6051207670890045292552) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 8707809041183276679190) (lf 51133398278219) (lf 51133398278219)) (lf 3227955)) (node (node (lf 15944730714125) (lf 7822230220953321111580) (lf 15944730714125) (lf 15944730714125)) (node (lf 954873085387358340) (lf 7231862344203410636812) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16107765928) (lf 107763145932836) (lf 16107765928) (lf 16107765928)) (lf 3539313)) (node (node (lf 3959808045) (lf 9372081013107238862932) (lf 3959808045) (lf 3959808045)) (node (lf 1062963875027648652) (lf 1098956382189010958) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1135043461982863540) (lf 13288128562) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1080953530968047640))) (node (node (node (lf 900812294652502148) (lf 900822190994817082) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34638307680295) (lf 141303619682354) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003799) (lf 1099008059235991572) (lf 65426781003799) (lf 65426781003799)) (lf 3244303)) (node (node (lf 1237015) (lf 6420151563962208682000) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 738665108229881864) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 84665751093274) (lf 6241869909) (lf 6241869909)) (lf 3195205)) (node (node (lf 14966841499) (lf 9372026945722454507560) (lf 14966841499) (lf 14966841499)) (node (lf 48933166964745) (lf 1107962482066341900) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091597) (lf 134151425392676) (lf 139104396091597) (lf 139104396091597)) (lf 3441021)) (node (node (lf 103915460010125) (lf 1157554855733985288) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 82465922400276) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144050661371822294) (lf 9076689904751377694788) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 810740302842593320))) (node (node (node (lf 112711552966797) (lf 981894680869027912) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655849) (lf 1157554860700041298) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 7305649325995941199894) (lf 135804116164759) (lf 135804116164759)) (lf 3490073)) (node (node (lf 963870386017198226) (lf 6862891440528599253016) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2089151) (lf 891787497708077064) (lf 2089151) (lf 2089151)) (node (lf 14967070927) (lf 107762474844186) (lf 14967070927) (lf 14967070927)) (lf 3490125)) (node (node (lf 160532187643941) (lf 8855355988668131672116) (lf 160532187643941) (lf 160532187643941)) (node (lf 7969930299079227113608) (lf 78067875872782) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139654084772046) (lf 13153894438) (lf 139654084772046) (lf 139654084772046)) (lf 810737552788455440)) (node (node (lf 11879702671) (lf 17247387668) (lf 11879702671) (lf 11879702671)) (node (lf 5436416017) (lf 1062934181702746132) (lf 5436416017) (lf 5436416017)) (node (lf 136905641107641) (lf 8707809067571555745862) (lf 136905641107641) (lf 136905641107641)) (lf 954857689941966892)))) (node (node (node (node (lf 4764803079) (lf 819754099167117364) (lf 4764803079) (lf 4764803079)) (node (lf 16174686377) (lf 1157559254720086038) (lf 16174686377) (lf 16174686377)) (node (lf 118211795902611) (lf 311316) (lf 118211795902611) (lf 118211795902611)) (node (lf 1056881) (lf 135255768875116) (lf 1056881) (lf 1056881))) (node (node (lf 44531361882121) (lf 981901280086278228) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 7748272096877392019464) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 7305793441184017317910) (lf 14564384981) (lf 14564384981)) (lf 3522857)) (node (node (lf 1270064576834273307) (lf 9298077831044803428376) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 46734412161093) (lf 129751499767816) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 11006165028) (lf 1990851) (lf 1990851)) (lf 3490145)) (node (node (lf 22542605918217) (lf 9372026963314640552008) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 78068681326606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007157) (lf 891820483057057842) (lf 2007157) (lf 2007157)) (lf 837759151089598488))) (node (node (node (lf 9740205143287027277830) (lf 918834390481076278) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64324987297813) (lf 17247387686) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 1098987168514752532) (lf 119311307530437) (lf 119311307530437)) (lf 3449251)) (node (node (lf 10403111059) (lf 1144034163059310682) (lf 10403111059) (lf 10403111059)) (node (lf 8389107757) (lf 7305586267904576503816) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 129752439291926) (lf 50033349713947) (lf 50033349713947)) (lf 3391797)) (node (node (lf 85837127663781805736280076) (lf 7822338307344378200092) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5839069255) (lf 76969169698828) (lf 5839069255) (lf 5839069255)) (node (lf 15906726091) (lf 108862657576996) (lf 15906726091) (lf 15906726091)) (lf 3342709)) (node (node (lf 1417261) (lf 9372026973210245202010) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720623630) (lf 8707754993589701623822) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 2023543) (lf 1107996566926999602) (lf 2023543) (lf 2023543)) (lf 1144003925751349272))) (node (node (node (lf 42333143965709) (lf 954870335869190202) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 945863679390810145) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 16509747220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3457297)) (node (node (lf 1252030384833748998) (lf 9371648630159615164432) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 4228309039) (lf 7748371176069194350600) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1062934181702844442) (lf 8389369941) (lf 8389369941)) (lf 3342661)) (node (node (lf 104463940632718) (lf 8855247897879028072492) (lf 104463940632718) (lf 104463940632718)) (node (lf 13490512069) (lf 8707754992490189996044) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416012) (lf 111055640870950) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3383707)) (node (node (lf 846773498580074636) (lf 1157507577001721868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893165199) (lf 909809593067159572) (lf 13893165199) (lf 13893165199)) (node (lf 1144050111280234678) (lf 9076707919149887209540) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 918826693899681832))) (node (node (node (lf 918828892453732493) (lf 954875282128011340) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639449) (lf 1157560360003092588) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 9076536757075279380502) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293467)) (node (node (lf 48929945346069) (lf 7895909108658213191704) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 9127215112) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 108861986488346) (lf 17114587351) (lf 17114587351)) (lf 3227987)) (node (node (lf 99517413499013) (lf 8043735278220454035508) (lf 99517413499013) (lf 99517413499013)) (node (lf 181425459003467) (lf 1098956382188765198) (lf 181425459003467) (lf 181425459003467)) (node (lf 139653681889454) (lf 1098987168514752550) (lf 139653681889454) (lf 139653681889454)) (lf 918823943845543952)) (node (node (lf 3288719401) (lf 115454224113684) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 882795691481792532) (lf 16174948559) (lf 16174948559)) (node (lf 14020102025498824769596) (lf 129755660517446) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 1080958479508570156))))))
set_option maxRecDepth 524288 in
private def p27024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x265c289859f0b42263c31fc32b089901de2c2802f05f6188431389930c46265c28a85130a8e3c1c4b08ee911ca27641db805b00ee24ec737898f1dea3c0431f4ef58b0a00bc3108625132a144c187849d1dfd18fe3118621132e0b04273862713260fe4106816d0c4a265430b863e9cdf188c31089970582139c313899307f208340b68625132a185c2d084970c7f17a43a187450c7a18fc341865d027e029408c80851d85276631086271326188c4cb854712c23c1c2c2802f0c4a265430b8513061e0c2c18e832b131e168424b84df0bd21d0c31e8707087a045c48c80c91de9261e31086271326188c4cb854505f627b402f8edb1275161617d86210c4a265431389930c46265c42988550a2a144c2c285470a8a25844c48f0713b23bec1db805b00de01dc472893b02da083427382c1130e196c31e8683027e050477c8447092212744c88919083e39bc77e4f078c4218944ca8513061e0a1c7838eff822e24624ecc6210c4a26544c784970c46265c2d08627132616142a289890a8e258417d861706220c2c2f487450c7e197477f8ee913b2239410685bd130e3c260f48f0582f614d277fc6210c4a26544c784970c46265c2d086170bd21d1431f865d0c4e264c2c285451312151c4b082fb0a2a3bfc4c38371076d261e02d806f11ca05b44c3458585f6188431289950c4e264c31189970c2e275c77f85850e5e18fc3a28f071e0a263c2d084970bd13c163108625132a0bec4eb8f0706d2189c4c98eff0b0a1cbc31f869914da3c1424e8919009e255429481a49e0f0a141438955009e2462782c2fb13ae0dc4310862713263bfc2c2872f0c7e1d1431289950c2e144c781c5e91e03167c22645858c42189c4c986170b093bfe105820d12aa01344724efd8a260c3c08b4efb85f6188431389930c46265c19589890a8a0dc44eb4ef982320bec3108625132a189c4c98623132e185c28a8513061611340a3859f127617a477781370e8a151c2a2863f12c2262432e83b700de2394748c20d130f0fe405442fb8a7a188431289950c4e188c289855f1d220bec24b8499131e261c19584469def08341fc85889de30aec30042fb9d22189c311853d0abe1584310830b1de20bec77ac93b1de701dc0a542fb8a86188431289950c4e264c31189970c2e144c18784e705821804777875305f60a14143863d12aa246439681170b12013c1fa89869de3188431289950c46265c289859f0b4211244c74eef8582139c2f486011ddb1d0c775c7550ea53ba628a831100de02f2748ce911dcd3b9677283289dcf189431385349dcb1b7c34981789dc71a4436ec7150db93a4631386230a7a15843108625132a265c4298855061e3b8474889730b462a0a770c59b0a453b7e73b87429dbb27b40e28a349db70c2c0a542a986160c141544ed98c4e188c29e855e9daf106c380c0010e021ca43194ed5837a389437f4ed381f6000402086290c971d343254ed188ea0d42767c0c300153b3611f81789d97188428185169d93124430e827b05be171c763c2fd0bce3b1675086cc9d67100c7594ec3860a143c0b24ec18c32135c75fc5091cf63a6c38b4129859a04a40a34ebd863612023aec75d0ebe1d4275dc2c705ca0c4a75cc2ed04cd3ade1868eb5860207ea759c32b06ed3ac6253844886bb0c541fe84f706ba145c1c184a7067127964f283129d5f0cac1d949f593ea0c4a756c38307c51b2e36582fc86bb0ff41ae85169d57134c2144ea9862a0cda753c16f03693a962cc85d886bb0d741f14ea384b23072364c2e10d913a8631f87449d3f142434187550e311c7e321871f0a113a7669e84551a991bde28583e28d5b138c2a581cf07421ab439086f68d9309d42e482fd1cf61b2474dc75f0eb93a666a784bf1a913a5e20c81210dfe19ee3a0867a9d2b278c1894e93842e0b2c0bd81de947328e418946c1822a144c18946858282090434287470d813a460bd82cb04913a3e17282a49d1b0c5c0054e8b8cfa1a9639486a49d130e441be4e87895e0452742c4191d070dfc740c6eb0dfd39e61608e789cff1d0432b460d8c3213c4306434b862e0d2a73ec61909e6183273dc6190c1939e630d84e705fa05043658e778eaa1a0a73ac61f0b0e0bf439887330d9d1c2e3af870a9ce71cac738c75f0df10d4618b83508e07106431bc7030b5618dc39e466b8e5219aa097c50f060a04bc26880c102c539be28a800b002200341db4e6d86220c2c00b801503d139ae73381bc9cd307c40de46a99c7619ea31dc63b0d51399e3538635800218dc31a46558e9e195271ece3d070118be31780009ccb004400546eb8e821baa351c6d50e9a1ad2318c6a302ea18c434646938c761a4a731c319002a0e9c19c4e618d161a8272fce330df938a60008e2902f1198e3a68662823f04dc08f4e5d8456394c20c4e5b8e2a1c0a72cc7290e01395e1af85329cab106c1168e538e061c5435d4e5184b6392a727c0150015393609b80d49c9709645104e4984b608b2723c6b50d171d343454e45848e16da721c23b0455193e3a6864e9c831ca435c4e3f86fe38f600086eb1c771d043174e399c6a0c92377c7150ddd38de1c9837e9c6b1ba4719c74d0da938c6312862108e6175a717c0ab012d38b60bb8e2b800238a6345874d0c51389e09b80689c4b1d043514e2388ea10ba34ac74f0d29) (q (ReplayFast.packedGroup 6 0x17c4b5824102f60edc4c185430d0903a6289830f13be045c223844d018211d44c780f681cf188c3108627138a0b040b480f30c4a270c30b85150a260c44338874314aa260c0738927093a0a1c0818101005e032405e89b311d600d401b8957133e03a40b8817b12d601747818205063a0cac04183f30d5903a630b830f06162962073c513061e044c31086250c4e270c074828501ce255a074c6210c4e29544c180ef1372188431386170e8618944e184910a260c3c185811701d2003c52cc2510b3e17a2074c30f0c42189431389c30922231446386170616002c074824b0b3e1792073c30f0a26045c3108627118a231c02380e70015295633886210c4e18944e18a19124e295424889b901de28d252ac6210c4e18944e182810c4627142d18743149f185c2f440e98c42189431389c301d603a44dc85c700ed28661408169093a031c080469b8e661a6a509c6250c423a924b8c6250c46110c2cd85b48dcb091c0e7426f8616048c0a340f38c4e188446288c70c4a270c509826f001603c40798077137217742e38a848cbf18f43a185e884df284c3108627149e249c46288c7061e0c2c4b8800b0cbe092c31386250c461884289850f061e0c1413782670b6a01dc06d89b9083e1b94241465f8c4e189431186211306286431186210c4e271431289c30b46197a50cc5b704df189c31085130a1e0c3c18285990b3609bc2418a54942b0c3c18582509427189c3128311061e004c00681b50a6925c64b88a1493e3167c1254971941e25c44f886210c4e231c1ef834d0aee14f42a0835f1432287428a8a1307620e4c04149718c4e18841888305010a07c40fd8970942b283c2948a1494af3b1417e46738ce61d1c32e4a559372036c03b4a4f946a039c52586270c422314463800a8d871d7c3614a4d8b3e168c12589829497144c187800d022d28d618785130225287e74f813e94070a1c2f2810513b31d2c4ebc7210ced26ae29e857682830b040a046858b463bc232fca57149a0c3c1828a1f04ce1a12320c6410cbd26a629e8578932b189431186210b32175c2ec85b7089e094c1178993882e394c11449898c4a18844c44991943a2954187830504d629fc12e8076931f1894310830f060a099c1348599131311f42eb49678c4a188c29085b691d3189c311862111d2259c4e2418382de060a4c3c92b0b8e248a4bdc6250c4618844e385c71379259e2a4896e91d3189c31088e892c3189c312853a928f29647258a4e91d315142a5896a8107020c76c86210c4e26a431189ad11d2151c3ac8966924328dc52b8239140d23a676c8a55010628d4310888d12f608e4501488d861e0c2c12346bf86e20cd2355cee302ed1a1612c80768cb7168c0638a0684830c4404186211db2188c4d6862713520c2c0f489670a8e3b72041cee70c4a189c0418532839f189431185130b6e16f42cd84468107020c02d81710c42188c4d6862713521a14017804d11d205b410683f90152196c31e86ab048225ec0bd89670a8e0afc0e742418c421a140278921009a23a431289ab0c4626b42d182408d0b188431289ab0c4626b4187830b0d0a167c2d1824b12f51a16041801300b605c431286211356188c4d68513061e1afc474888d128e020427382c102f625ec1408685018e2582342c1690d09223628a83110176020c76c86210c4626b431389a90a260c3c185806b12ce151c4eb81171406051c49080fb029a287235fc0830026026435f817b00f91afe3108513061e25ec4b082418c42020c009830b0482031c4a381470c4222344458123001509063128621135612741408623135a0aec31389a907f208340b6808300b605c4287830504821afc31e865b0ce20294080808501ae059a4b9c5150622013405e40838c421894313830b0296251c041853492c3045c49040838c4225844bd8ed90c4626b431389a90a2a0c440bd817d035e259c05e808311d1258676c86250c4226ac31189ad061e0c1411785a312e629f42db8a550b3229fc4b08a4a92e70c2c76c83110c42189c4d48623135a151c0f2896692c309a412d807692ab0c94771817492771a0c3aa86708e6319043984919893a3bba42ac3110616002c0bf800d03d11d66188830b03c1020e09a81bf0a8e017404189ec8e5b189c3128535009e14ca372c6250c42176234fc7490e661b92322c01300151626006800a85f7191434f407780ee0be631386250a6501de17d86210c4a265431389930c46265c42a80771312151417c898f0b4229f42c28a610b6a166c53b8435140516163128623061e0c2c2de8339002e091a17cc919063a1884313899300ee26241f88623132e15142718625132a185c187830b0b0a016c1d086f30dea18f4320872d0eb2162417c8207041618044b089550b3e168c4b988e582f609422c2c62100ee26242c2802f0a2a0c4405e898711c924662c2802f0a2614541bb86210c4e264c311899700ee26242a282fb061e280c08b8447123203ec50e80c108ea03da1c2c0bf001501de03b82fb127629f41c8838506a60bec31086250c46144c28785bd0b6a08bc2cc859b14fe29dc52a82290d6a18ac36a832514c20d7c536847f08a626421c2c2fb00ee24ec53e8585005e188442988550a2a144c187832b1d660ec45018117088e24642cd80fb0a4628741c28ed09277188431289950c46) (ReplayFast.packedGroup 6 0xc5c29140e98616052418b86250c46188428a850f06220ef426984d10482166c43680e90b6e16d4210800b001e05fc1c380bd01e50e1e28a8387028225c41db40e986160c440ef809f0c4618844ce89630a8e03a476e838702810ef676182410616052422c8a27010a1884311899d0582139c4cd859f0676027c30b850f060a058c3158a7b0bfe12fc25d875114ea19241e986f913320fac1de462b862e03042cd8e2288b3188449e8241944e0a8c52d41418c4e188c2b040f38c4e188c041856711d21884188830b13da0794073c0e711be018c47040e780be0184499409f8c4e188418580f3013e052c4a6409f81e61884313851506220c3c185830501ce035c0a080bd0d8223ac493809f0106017c4e480fb13b904be2b388e913d9027e31086250c4e270c188830506160c3c07380d702821b04493851501e602f4475812f0c46271404f82410b42168c4d989831d5e267c4b0803713920174472896a84831454079812f076a150c31086250c4e270c188830506160c3c07380d702821b044938287093a188c4e286171ddd027e28a80f3025e0ecc1da85430c42189431389c306220c14185830f01ce035c0a086c1124e0a1c24e80bd11d6188c4e282c109ce05a430b85130a1e167c4b886010ea618f438c87430bca16fc24189b908ae11644f489d5013e14220a0c12f01ce035c31186210c4e271416084e701e6231c31289c30c2e1454289850f005e05044d986ad124e1274143862b0b3e18fc1208eaf076a0ecc2a184430c021d4c31e87430bca16fc24189b908ae116c1a78a6a8c7f05a431186210c4e271427382c10c7e197c09f80f306220c2c031896b03ca18843138623138a139c16086ad124e18944e1849d050e18ac2cf80e701ae185c18783050a8618043a9863d0e8617942df826b00ee097412f8a3e8c57188c3108627138a139c160802f0c7e1ab4493862513861274143862b018e260c187830b0495197e3108627005e1ab44938623138a139c160863f0c4a270c24e82870c56031c4c1830f061627c4341863d0e86188431386ad124e18944e1849d050e293a315c1690c5518fe07380d70a1e0c1431f414181ce035c2878305028218fe08c81628283188431286271386188c4e280e701ae0b042738513061e18fa097c0e701ae188c3108627138a0b0427386251386144c187870702320504017812f136618fe31f849702d20a1c064862b820a24ec09e412f82821c1c3138621135e26fc2658513025e111c3138621118a231c73241418c4e18844d789bf025e189c310862b028226ca315c6210c4a189c4e18311060a0c2c18780e701ae1b044938287093a188c4e286170b42197c4ef41418c42189c46288c7001610c4310862706220c14185830f01ce035c36089270a2a03cc05e88eb0e0e26bc4df84cb142a267c01b89c913aa017c20c82410dfa050431589d10daa0ca250ac513065e111a4d7c6270c42285427489b901ce035c289850f09d626bc182816707a6120438384b5018604d4099830b054d2856383811906f2188c3108627138a0b0427386251386185c187830b09861c4c3248751149a17fa383c0e701ae143c18281628d5b039c06b8a348c7f044c493443d8582139c2ff82859dda17920a0c6270c4200441968331133e26cc1428a5481d30c2c18881df0c4e188c041856711d23b72073c6230c42189c4e282c109ce18944e18617061e0c2c073863d0ea603a40a085430d0a18044c1859f04a1050607480f30c4e1884188830f06160c140f4896b028210f40e38e94887b0504310862701e60c2c18880e903d2072c4b541418c42189c07480e70c7a1d4c31189c50582139c31289c30c2e1a1430089830b3e2852074c0e91db2189c3108623138a18944e182c101ce18f43a984e70c2e03a42a186010b4226cc2cf81410a2618fa074c14101d2003c073863d0e0e188c3108627138a139c07988c50c4a270c28a831106161ab41db831d065626cc2d08497087a0324493804f03ca0602356c08314b2020c079831106161ab44f64a5981e6189c31083110616018c0f2896a92af19dc321874b0bd11ab60f288e8828303a40d7896081d3039c31e86830c46188431389c509ce05a407986251386145418880bd11d629642cf85a313061ab40a0805d12d605ec4b086210c4e039c31e89df01d226ca356c6270c42277c4d98515062203cc05e88eb0de6188c4e284e70a260c3c3568117089a249c18e832b0106017c1f9895707412966313862101ce18f44ef89b30ea61a0c31189c50582139c30b86010a86296407486ac92af23a44e4817b006a255a356c6210c4e0c3c2898117124e031c4c18515062203cc05e88eb133e2584356817b00ba25aa52cc6210c4e145418880f3017a23ac31189c509ce05a40a0805f04820edc195899f14ab18843138515062203cc05e88eb0a260c3c08b89cb006e249a4efc6210c4e145418880f3017a23ac3a987070d06188c4e282c109ce05a431289c30c2e168424b86010a860a140a0843d00be0c741db8240850b189c3108513061e032414246ad8c42189c28a831101e602f44758513061e272401b8285822e249a074c6210c4e145418880f3017a23ac074832b0106017c4f740e98c42189c28a831101e602f447580e70c7a1d4c31189c509ce18944e186170a260ddc29a80e900ba))) (q (q (ReplayFast.packedGroup 6 0xe8630f8586873f102c05c43878b66181a1a4c21903c90cbe00886be865b14341da42a9894213f41fe8516850b14ac296805484df0c7c1f783a0840f186c26f85a70c0104be11d823f184503a600086a90239039e2528112808f04bc07386230c422334467800b008e09bc4a840e781ce003400980e8825f188c3108edb12a2011e07380470c461884289830f061611344db812f019a081a097c6230c42011c28980e7089a26dc31289c7061e0c2c1548a0681cf039c02386230c4218944e385150a260c44187830b0022005400b814b017a094408b895111da261449680c7140e272c2d28037136e0cbc4d040e78c46188446688cf001604bc02386230c4218944e38513061e0c2c17c8a0706e2045c49680e7065904be31186210a260c3c17c8371022e24b407389b7019204bc4a840e7808e144c2248423083e030414280e68663189c3128e5681d3011c31186210a260c3c1858251022e03a42268985125a281c06589b6865b26dc154c5a5040d09062ce8e30840f092c4c241418da61b9a097c0470c46188446688cf0a260c3c1858117028e24b400580c31d62092c4db80cb130903a602386230c4218944e38513061e0c2c128844d130a16944db40a98e6a01de3908660809308341fc80a4808f167c31186210c4a271c3138617061601dc02382f90092052c4a8812f125a0a1c24e85e90e8a1d1c32e872f015225cc29a40a982d200bc04f86230c42185c188830b11da014410683f91dee06bc07480a8825f1cb403b404980ee188c31080490e5a24b2024c05b00ee00bc2cf86230c4218944e3809f0c2e05ac143849d0bd21d143a3865d00923a4447640498c4a01dc17c8627009a14d2023c077005e167c31186210c4a271c46688cf013e189c30b830b0006004400681cf029625440b48049134214ec1fa8499008e010c49688ed050e08342f487450e8e197439780a91dee01742a1885512dd01263118621061600340a5895102d2003c017859f0c4a271c04f861706220124022892d11da0a1c24e820d07f217a43a287470cba1cbc0548ef701d301742a181e912dd01de2cf86230c4218944e386170a2a144c187830b022e24b417c80e901ae192409781cf06ee01dc0a08013048d05063108623125a2334467851306160e140a38951019226dc22380c1001504be31186210c4a271c1878513022e24b424e82870b3e185c2f4874b0e4219dc0b580e901ae040c17c87450e8e1c6c3a187550de6233c28a831106160c744b88141040e0cac4d68241029602f44a888ed143200d402f898512b23a4c0974241813e0fc43118621119a233c30b850f0616016c1c2814712a21394284839f06f2133c4e084b9097a2892103c6230c42233c17c81410c2e167c1878513022e24b431289c701d2035c324830b136e0ce40648951028e02fc1204141865a0cbc2c240e985f2188c3108625138e167c1878513022e24b41438617093a17a43a287470e5e05041af8ee701d20d244d8809f07d6073c31186210c2e0c3c185824702f625bc103858681d31884311830f0a26045c496862501d1050617c86230c420c3c2898117125a14541bb897102810a1631286210bad0506289850f0902189431080e981ce16642eb40e78c461884187830504d60ef44cb4077855203a418b86210a2a0c44185814b00ee02fc0a08083025e039c0a680b8828309040a0412f8c4e188c097808284831894311830f061609040058331002e091c2de4241861e0c2c0b7824712cd01de120898f00ed09ee18b801106c20cd2120c2a904a6284c12089710282020c47486230c4e09ec0a0c51507660edc29f814084f7159c4c8424184a6284c187851302260c2c0a582a90b3e027c31286210a1e120c13d83bd070e151c142894f0482252a1c3c6250c4225b44b482418b8e0902142c2531426144c28784830b3e0aa4185814b061e044c13d83bd02d603a408c83170c4e189431186210c2e0a1431f89bb0192036c4da8a1d088e0e1c2b343bd8c4618844bd824113790a1630b84ba84f7027c31286230c42185c4888905125624b449183bd057e139c13d854709220a1430042a981d2167c18b86250c46188430b85130a1e0c44187830b03ca077c2a1816f02960aa400580bf01861ab4089865f120a24ac49684e7058218043a9863d0e86108403b8a1304f6120c49183bd09221792210c621061e0c5c074830b0622077c289816f0552002c05f811302961ab432f890502d2188c49684e7058204640f285430b3e185c300875b0c861a2409f80c30a2a0c1413584210b3200bc29180bd0aaa237402f80828d5b03a418b830b0622077c0b782a90016030c05f86250c460c3c1828a1114361ab4508825314263944507465f81f20c2c18881df062e03a40b782a9001602fc061865f029607942a1859f0c4a188c31086170a26143c07d842100ee284c06d8483137a26ec25d894a88430c2c18881df055218943118513061e0c1413585990b6e16d47498431088e10844ea8995139d197e3128623061e0c144fb89f31402197c356c07704d61a0e2cc8995086216d232fc25304ba284c504464982d60a1c24e8957020118fe27382c10c0204f43ad862b8e421a2225dc287123111662cc852288430d8402b43bd8c4a18844c3438786560d3a154c17f002e073a120c0db144103a615480e881e7) (ReplayFast.packedGroup 6 0x2554198853306e214f42b081bf139a274c52481b9003a399a4e6c529139a06e400f8e66945708fc0bb49558c4e189431185150a2614d4299819d14fa0ddc0d7853d1db215841c881bf148a255451585291461291652e8529148929fe1928e330d411076287841d099929f64d286270c420c4418281fb0a7a0f7c2bb4a7787220cca536c53d0a4529ae313862107a215da52cc19d037e05d252ac3950e2526a60b785228c6318c40dd465d8cba02a4024438387061332372c30f06161b922eec47d0bb9269e0e2868b02e91d8e29f83a907151abe3578762934b189c31089a892cb14fc1c548e780b6189c4d28623134e14542b3896500ba151c47380bd035e3b72527c017066929361798164809f013c14b811694970a341344a3f803a2c1a51ac01d004e2afa513c181030609c60df822f04e11b2e77586ca92c7094c4b14a2587260ca41bf8431096a10b2510ce67037501a609b80690ca218ba50ec087014d23360df88cc94370c6c7674a198136019a4e5ce67037125ae4e586d90dd60df41dc896b06a128562198c1a9427000471989b49423060c0c0822f037e08a430081b8941f12ac0894a099d4217a2501c01d0c712806375837e93e715ec110809693e310d460949e99826277e4728740835b06b44eec243030527562038498937b115c4de48cf919e273e35386bb0de9272e1908353069e25ae227896a8dff1bfc3828e2513931ac437a40678396019a4e3c1af06d214da4e2c3211387105c4e0c353089e0d3a4dfc391067126f612e885493770a8c30b493d86e224f24dcc4b5136f0dfc3748e33065126d61c983289367006c38ac62f12d21bac38a49b1845a26be7208584935b003402b49a1854608b24cdc99b00f50f261e483630699267e12e822c92470ee4491834c84e306ec300822a84db09c4180826c933b0a8c724499b85a207824ccc35f0669265e25a842d0862265647283289323008431c498f88860ce24c3c6a7130b1b7437783250e2b1c541be498384b62aea4bdc5370a660a642fd4973802a0cd24b7c4430856000c19c496d9c660c924b5c4170dfe1bf43758e3306fa1c54190441b9d06106a4b4c8e50649259e00d858492c708bc1144947928e0df24b0c437082d2566740838091d3097447449578e02105a4a8c351069e0ee41a98e3906f9253e1af834c929b067c0ba4947928e1bb24a5c5850862251e72c8416927b004475449338d5e1422496c35f069d24ae11c8c12924f0054754849f0a2d248e1a987448c670df41c886330665246611d8c1a922308e46084905862a148a476c71b182523ae71a837c91d308ec11448e59c660002470c02b0c69237e0e3817891bb07c40dc48cf802e396c37784bf06fe10641c88431067123360ce8180918f006431c485581f6006c3afc0e30eab19ac2c24753803218d23a7c6350d7608a23a6c6390de20df23a3c23d04511d0e3a18eeb0bfd1d161c983248e830e4c21a83288e771b3439cc3810e67113c1dc83508e5b12fc1a6834f0772113c1c08e810d991ca61a686ff07721bac1c04723803618d2390ce5b0d211c761ef834c8e3708e43864719886e08f44c9471783d606e238ac35307720d32389c4350dc51c3e00c809b0c5e1944033470d84521c1e72381788df70a8c31e46f98db219dc2a846f5854608ac0dd822f037e06122a6c5fd0b021532379c01706711b9e00b81848dc7105c36ace5f06511b4e18b83848da30e641be46cf897e0a8c1c0822d0d621bc2366c4bf0835050624d81408d8f0b74760443d8c3610f2360c61d14051afe1458eb88d7b0c6c755463f82d218fa35cc1691cf1192630e864884df137413746858c3a1a122f4c61d0bd1179e30e85e68bc718742f1413f82d204fa09ec169027904e60b48138827705a409d40a182da0282051c16d0145179630e85e4814b05b405245838c3e160a082c16b020904060b58100820705ac08145ff8c3617fa359c6d30d6518e636386388d631b1c35e466d8d8e19b2334c6c70cd119fe38a867e8ccf1c5433346af8e661bea356c7330de91aa639986b08d4b1d1c38646998e8e1b8a016c75f00591a263af87128cfb1ca439d46798e5219f2332c7290cc919de3a087228ca31d04328464d8e9e1932330c74d0e71142638e85088c8f1c6c28446298e2e142217ec6cf05f900b6323802c800318a400046398c72000232fc3151c9d029e0b680a6883f13dc20f43878c460e1a210c62308410cde00b8336840f0aec103404982da012232ec61f1ded0cd618a833487170c641c54339862a0ce2215c31b085510a618d8428884f0c6c2134333862a0cca1a7c317069d0d3618b834c885b0c6c216442f863610ba1c7c319071d0e2618c8388871b0c641c645fb8c4a17ea0c0c16f030106160b781848c2b188430a46098c461822303c6230c0d18163118604865f0c541974657834a0bf436686438e8e1a6231ec22d0c0206ea319c431082d18b617e86d30da1185e11681bd0c031a9435c45bd87be0d422d9c0ab00f9161e3af86ae8b0b18cc00045558a5229ba29dc62d0001133e37d87330e1d12f65258eda897712ec507894704ba28fa25dc94704b6097c50844b993de0e64540408d804202340008e3b0cad05060828359028219e224cc2190171108e20682210175108616a8608883f0fec75643f1801a05121dec4030a2d)) (q (ReplayFast.packedGroup 6 0x13f4217462589420ab2311c2ef01ea14040b346218a0a141c2bf45dd8772026404b45d5842e0b1412845c188720c9a2aec3291cbe10622aac017059e155c1c383388a2f158428ac2cf0c0d144e28081608a1f13f413544c187260df225ec0ab001a12ee2d9807b05f70b440a34257818211dc2ce842a83470bec3168257034512e606384930201113627f82f10baa185220ec3a512c90ef6169855d0c110d76258829b022d0cc625084af01ed0cae2588112862700340a5431188fa0d42187c3af12e50c2e2c585330b621582182c58b05f20bd42bb42f98b1615ea15fc58b0ac5011e0238926855b011c1de42a9808e0aa2155c04706b909ee0238eba84d7011c28b4251808e0c4a127c2ab05fe0ab2126c24f060e0932120c8e5064d07a60378054839f1c8420c40838d6208aa038c6ab064d011e0388a6f008e150453540718a522942023c07114ce26945288083008e288c53a85550c4e189431085350a660da40ce89db0e8a007436b86950a4e2a142ee898904a6146450f819a82fb072c0dc404782fa011c06b80830aaa144c187827b022a276c0e780fb1415073e31386250c4624942a2892882fb01c417c835314ce15541b489db003625a2039c9670cd6037a023c0d70aaa0c5c311850f060a058c023817d024601cc005875902de278c40140738c460c2c03984bd039e273448f814b141603ec00689da839f0c2c00a814a82fb1554198817c82ff02ac029417d82fe011c06b850f060a058c4aa86230a2a144c18783b102fa073c06181131416111c4e6891f0192268a0e7c555062e2554311800b0eb205bc401808113a505f6289830f01ae044c28a89550762011c31386250c4607a448f8241039e05f44bc41cf8c46144c11780c7039e281c22685a5134509063118311061e0c2c182824113ea22340e7897913ee08ec50342418c460c3c18580c7048e25e20f4c513061e035c089808314ea188c185839313ca27ec009800d145a274407d86e514a6092c11c891682ff011c4aa86230a2a01c41d889cd128901c61988554808f035c04189550c4e011c15d82bf058209ac128832b00e2001425c817f1cda24bc2a2893082ff2734497893502fe1b92023c0d70a1e0c140b1804703d209ac195800509720944038859f0aaa090419881190a262734533894309da136c2ff87510d1213042088a0b088e10d449f42418aaa1894311850f099a09044b8859b150a27342da85c3083a2502038c0d70656001425c80830c4e0c2c25e814b0cbe00340388a0b139a276c07d891d0a8e242225cc9550a2a0ed432f83b084a3011c2aa82510482170454242519506168c2d0808301ae143c182816304d60cac26684b90d7612ec09980730616052c009807104a112ee14f822b14b512e633380d5141509ae06b850f060a058c187830b0246030c53d8a5b04d61a0c12584b884d7296c53d80d70a26143c187830504d6120c542825d08ae24e225cc51308922a0c2d085a3126d0cae0418555062e189c3128621061e0c1400587590a42099c2ec84bb0fe2151c42641e981ae144c187811309ce035c287830502c604640418a7512aa189c312851506220c2c19583b503d216842ff875b0c5604f409f80c9019a0e6448e89130a8e3c2448441e981ae143c18281630656255428a83b514ea144c0f486870972005c0e789e5089a25d432d891a897305bc4aa8515076a155453a8a1b0972388c2898a830892168c4ba468783d20cac4aa8515076a189c31289ef1e0a189c312817d14ea020c1cc816f01ae143c18281630a260c44187830b1436060453d824b14b61a0c2418a8508ae239a0bec17d0a6907a606b850f060a058c19589550a2a0ed4273811901060c44187830b03d209442ff875b0c5604fc12385551c4629d40418399146e0734490895a84a3189c187830b0b3e168c128868712be152c4bb46878a8a151c4ad432b89ce04d406b850f060a058c08c804700b604fc34086870c5639c4320875b0bfe167c2d085a301ae143c18281670106155419d89550c4e1454187830b11c624541d8801500f202441a6832b049625744c04915810a189c289830f0616020403f801500260244226825112fa260427983eb0781238e06b850f060a058c0b380830c4e144c187830b11c624543ac80150026113412889750a8a26023acc555062e25543ac800a922b035c287830502c6059c289830f0616000c061807b049611240558a0b122a03ec4ed48e380b602143138513061e0c2c0378a810186238c125844900922602540c51512aa0ec432f875982de1d62471c513061e0c2c061824b0892238a023c5550a2a2554041804706620ec2041c9551501011e02380828e930a1c24e85e707421cc43a44e238662073a55fc01703011a0e31286230d0529f600d8ed28aab15545284a6184b208a252ec6dd064d177631286210bb929260ce853480e7255428a8073076927b623a842e939b25544e68a8092bb151c4ae49e586220c3c185830513da0e644f2839313db2554530839513d916ce00685b2948b12fc20c4a399d42191a04fce410451011e04f8545008d28c61d3838a943f07ac2bc427b872209ec4e649e392aa0c44187830b060a2a040e38a3893a73b740e381cb13c5273653a839314cd0af60b482bd00c6287a4aac955134b0d4c17c4955934a07ac31386250c46) (ReplayFast.packedGroup 6 0x3db60e28e2899d7325c05f8cea97eb2f8405f8bf49ed308fc7b44f6b8a0a058a7b4c1cd1c513d9e11f8dca9ecb07147664f63873a26527a5c43506830cfc1a086389e07198c35a43459e060a8c7a54341868a0d0448f4f61843a39b27afc051073e015a7aec4350866315a7adc23b0e0f0a8c0e287069eb302fc5f64f57886e244a7aac65501153d4e090867f0d753d4625384ab02fd3d3e1518efc9e9b08e40bb468d8bfa1a3279cc01f1e713d2e35381ba9c871a9c46e4ba1804a00ac5d040838546020a642ccf7054636aa4fac5291909237e11c88de8c030a8c721860113e93d2605580509e8f02ac03c4f45804a18e27a1c1c71e830a8c0dd4f3f8866265279ec43513292fde5ea80bf17d52f8e5fb80bf17c53cee07c80d29df7007c77d4f3980522aea767c4331d9d25c611f843712e13cde11e80d292e3034c4b88a2a806300c40694a8381f6006c11f84391506034a2e0c3550b813cd621a83269da70d5421a8ed3064d3cc605580031e61384621c8e1084ef12fc13b4f33886e09da798c17f1e5f39bc02a4f2d821e0142795c43913293ca610982509e4f10cc21a8c3e9dbf3b7c69a4f25837e16ca791c2f302c53c861ec87629e3f10dc723410f821e044c25780549e3b127c2234f1b828e01e278cc4f709a53c5e4c286909e2b05e43488f138dba396c4e1c9c3064d3c4623a834e9e1f0074786c3930e293c2e1c784f509a13c26001836900ad3c1e16581e09e0b071c7144f03805218d2780c2c304913bfe25f8e848d1b05e42a886770d1904a609480809dfb26bc1154efb86aa25a277cc2a313c53bde0e3870c9deb0ec404043a3874609aa17dc07b05f601f21b3c367069d143e1c789d10a1d2556151895504553bce11480db01a53bc636f83269ddf0bcc2bf4eed80f60b4403e4eeb85e6059a774c21301753b9e230868f86ca0d3a0eec177013f027c34741d583ba07541284edd838e3b3276dc4bf0546397276cc4bf06fd3b4e36d8e5912253b3e11d84170c6e1bf43458e3302f2152c194433f8e0a1b7c20b833f064d3b1e1b28469069d3b161e283a307153b0e3588639033208a2760c393038e3b0c00086350d161a9c7604ec3930e065c0dc4ec1838e06e40c581749d770da41a74eb9804e1c52759c4bf1c7d3abe01389af14c308ec5304a01936a0e4c50086d89d5b0a8c4d78e4293c7071c4f189f49d57094c2ed4ea58bde175a74fc59103f53a5631a81c70d223b32748c38b071e0e4425a855c8e0312d43804e8387a20e2c3adc75b071d3a061e88a229c8f00a422a89568e030e441c642778e0210620d1c27703451b2630c86c8946f05ac51b430b8a7a0c2a15ec4e5057905060b581408d8f13b436342d985b2391a516c16b145924860b6892091c7238c1c546c182d61b0272fc3fb1cbd395e2cd8e56926b0a2c49a4965874a25924c4c16f131112e613f84b882ff00340bf463f8c3618fa69ac49d1a6927de29f89f692f30db44bc49ed818227b217cc53d05f10c1629e830493f70bbc4fd4e7985a23bca4c0c2f71301076617b81d886570a6c195404f895e013a737c297022539b620080b89ccb0b4c3044e618b1614d272fc3fd0669395e221842b1ca7000c7544e5186060c341334e4f841e07ea726c2930495392e00981db0301392610183a09c8f0ac413a82fc9c770844718c2ed03f5388e1868309048d1b0e2c480b88cdf040c13086c30cdd34d614385e697ff11f41a74a858a7a1162541c663000118de11d8637082d2a062c5853294f70d7c1874a758a7a162c2bc4a6f8b3a11cc2174a6b87b225d2533c3d9071d1a2629f83a907191a06344868094bb15041c644c389b6130a52dc1af0301294e2f5853294a317ac29a4a37850e127476347438e8617a2323c6470d4a1172516c61d050e127451c85e694470d341a88353089e247a475ca23181210d469a4741872623ac3a04a23886610dc5ff4a1f86d21cb2505c1c502e9281e0b4816d00c927ee07a850102c526b605c89ad01751116222826a93ef0e941c649f5838e06ea4f7c02b0c7127961a783fd06a1278e730817893b70b2c12349d385a6083c0ef49d1871a0fec1c7455583b624e41d785630aaa15924e6c0d5023608aa4d2c6f1070126260f187f49303141c30a497d8b6a0a542dd4979887e3aa24bbc435083125d62a0838e866f0c5419b4973838a39340bc89718cca1a3a4b2c41d09ee0e324afc2390e0f1c1c115495d8bd616da4adc5eb0a71255652e86ba928717642b485329283193429d40338cce1b7431a80d300660c9a49cc01303b606120f3c3690699078e0f1830903cd24de01283bb0e9924d614481829263015c028892f8942102c13549298422085429a4673841a0fe41d04489850e12740818673014d1216244850b090911fe18d8317063213f41f1851108fd249e18d8317094211fa492c31706320ff41f1492187e6137432341d98a0e059a0ebc4a7093e0d3a0e9c1d903a609420e8c1d103ae094248fc417123b397c1934387859e0e1a48dc3d30715245e2a0891587b20e2a489c455082d239e17b850702c92396178861491c7005c19c838d149e129c27b888d87fa09aa3adc34d06a21d6627a86248dcb0e5419246d7801e06ac0c046ab801e06ac0c1468783020b2c0c1468388fa03da32dc2c3030918ae1668080808303ec020462789ee)))) (q (q (ReplayFast.packedGroup 6 0x3dcc1c986a3017e149c5fc831107be2bac5ba46a397be280407e8741170a3dcc1c984c10d462a925c2cb85171f0e4c7e84b85886a3ef45118b85017e0f7c7df8b8e970b0f7c7df8b84940303f44b68a011899333e2f585b8940310d45118a011f7a3efc1ef8bca97bf03f40138f0d17bd31be11780d297bf31345e3c0271f492e1e2938dbe95873c2c1a847418e8230324ddc5990bd6175a3a0cfdb0e81254611e87128e83254407e84351376288c1dc8741199d26ee07e802713be35224a8cfdb01fa10d45008a2307be3f1c5cb44c1835e0da42608f0881fb03f46c98fdb12a203f44dd8c6b07262bac5c383df03ce1a8c5614aeb80461c524ddc0fd0a4e26ec7ee8db89377149c08c80c515d606640cb89ba95d73c34703831105460f7c31a8bc715a31a9c734495181fa25447ed8ad11b0a0e4c38a802100362e9c6c48aec95a3009c5688f0d1b712b460138259000618d435d8229045e060c0d78e091e1e2c72508c5eb030a271e73285b692a3035c07e8fdb1a820e4c7ef87148ad73aec1b48f3089830cac29c40fd81fe03f406084c11ef22f7c1c98f850d4615ac55246a3803a1c522b5c009000e3aec2b589c6898303f426086a30012001c1c98fd90e2a109400d80270a4615ac55446a3982a1a8c2938c4a8d4711cc1a885bd077202345be44c198060e4c38a802717f903f607e80ff8012001c7d740fd818603f407f8c6519d20e4c75c8cd681ff030407e80c301fe31ac1c98c6312a211cc2938c6e81ff03f40618009000e03fc2608a1107262b4412e85270d4633842cd85230ad63902568c39301863ae46714a118186340c2938cdc898303f40618cd481ff000c0608009000e16742398523069e0d442b985d70bbe17c429885eb04ce0bfc12581831a020e4c07f40fd8182002400380fd09823e3c64a83931fb2320c38a8425003a148c2b58aba8983130407e8009000e284456883931fb21c54212801b004e148c2b58ae495a336fc2938d5e942334a42938d0e898303f406084731faa0d4464a83b907be2ec40468d5e81fb030407e84c11422149c6484a11818233124e3c4250a45130607e80c10012001c001859d08e63f54291834f06a23e042b983df0bae177c5c28c890a62094c0f88a1081fb002400380fd09822b442938aeb07263f6438a84250036148c57a856b83ce15ac4e34aeb8006149c12e82a30c7a267c0df86bb03021c8c0d78aea95a32b441c987150042006c0138bab15e636261ef81e695a336241cdc259004e0e6a260c0fd05462b44293899f0d761b7437784c11a292b466a383930e2a009c56840fd8012001c001859d08e63f54291834f06a23aec07e85730bae17c429885eb03061a1c12540fd88e6167419d8add00360a8c07e4e4193662b2a6a2ce410d4e1bd25c8c2f104cd03f607e85851a8a39042f58eab04592b4668a8fd51a39010600d804095872b4405f8ac2970f2e4405f8b869fc309140c249239b0a130649184c09e633cc40bf4fdf98f6009c68b4fdd9faa371a7edc5411d053ebe7ed84251f5d3f6e2a085229fb30e4c4a84fd587263f527ebc5fd045e16ea1cdc63507353f5608c8cf912a1340e68180c31c0d33e623e8473018932b65ee80c1187531a663480bf018233e2634cc69018632b27e9c23d1a75280625f8a009fa310d44b54fcf88fa16f27e6cd5f1f97071c7214fc98d263ef2721c0231c853f1e0118f9e9f8b1a4c46f4fc388663b6a740c4351d010c8619084169f83066431a4fbf804618e27dec4351f3926c611e89a184b21d3a351c4390e8e1a8c4da469f84be30b233ec25913610e6e35d89a0811b07c404640ff88e6254207ec23d087226542c2863907361994720867d0dbe034c11485a9064e03f407f80fb04ba0d662f3869f06b13eee1d6826a9f6f03ec7db89669c6b130471a89b48b57034c2d585a90c3628da7dcc0fb01a5089e15182269f6f19940694fb5872626143538f429f670e4c4c24fb187220c927d7c3d106a10f761ee83cb04d53cc62528f309ea73d4c1164717837e1c5a7d6c23d01b11cee25f87050de21cea4acc4bf12b225da06cc0d301b208a27d5c26b08f20f6e1ed83509f5310cc7cf4fa7886a3b627d2c4351f3d3bce21a8ef28e031c144ca870112ed390e31a8e429f47009c4ca4321889e12d41a7838d06a60e441904fa1872625aa4b6c39312d93bce4c88f9c9db30f7c5114679889e16f2090c679024125b676c872d0dd20d4c4b647138e260ca436f86690d623bca7cfc6391f3b1c1436f89c29f3710d47894f998dba396c7cbc3291f2b1c0420c4f93823203127c8c36508ce0d3a48dc1cd0e1d1d6e48d83d30eb538de25f8e369f1f34940608c749f1b10dc20c4f8b8442087c02a4f8987263caa4d2c3bb1e8a2692675cc95017e33a2632cceb01860304632434188660d027c3cdb9018633a277ac5111de9333e63c80bf199d3e165eb80c1182d3d667ac8bd68d9b1b341a1838097db305c0618bec9f070eec0464f819a82030463c4d019a82030c66745878b0e07d2635cd01018603046354d019a0202fc6594f7f9a6a3df64ec810297e731140618bf29ef70a8c5104f7997aa03046024f77818630127bacea11a692fd621a8e4697a73dd45fa80c117a53dd608c80c317e93dce5f980bf17bd29162198a449ee30a8c0e581ba9edf07144afc2a312bd) (q (ReplayFast.packedGroup 6 0xda455948c7897e0f0c07e8739003a006460c853d0b1632445bb83df0b7a0c142bb847b0c291c965c785271eb1174e358863b0006174c05f86f515a6231c5c945d3958e231c5c443c38e4a174c1e149238b32248a4d0c02713411c962e98b80878700240038a850e4a0f0c6c98e17004e26c25c0c0fd1c29288e12c89c1847208a43588fbc8ba7288c1e187250ba600240038a6d0a7a3e940138021079e2eb248ec53d079d174e48e80fd1382174c0f3491d886a03f448e8d97033e3552511c7250786288c5d28009000e2a1406b84c117012e96392897f07852e0621a8fbd0cd21ac431c8fad1641288e1e18725139b03f456185d39f7a18e41ef85d2938303f458f497f886a000c07d891d12ce06743328c6f0305247600d8967000239643258417138201021e1c72501ae3e4c1e1467d872a1c521e1c3c317f1174e0138021175115ae013867c879f0f7c2de858b0ba615da1e1c725123a3e4400380090a46166406b8c5d0866288c1e18c4d1f3a25ac31c83950042006c5948b810ad62ad21e1c3c3079e09aa4aac39512d51ce631c8ed70de21ce248ec53d01fa3162392c91d17fe1c944aa8009000e25fc291859913992e1e21c8e04939b0d4c6c98c551c2e08e421c8071033e0da458e497f8e4a03f45ef491d997a1c964aa8009000e2e1c2918599174a2f4c1888bff06a61c9448e875b17f6020e11c8082923b05c4126831d0896046426a891d047210d47de897f0cd21ac44e64bd3974a001c0048b870a4616644aa8cc30866288c5f18cb507860f3c5e94be384763f0a385c70b08bd2e960038009170e148c2cc8955174a02fc5ff8ce506a6342c219823b00e2067c1b48ad4974b32445f4818d84723ef434986b11e9a08a40c68638970f25545c3831108fa15045f6853d16fb03f45f182391f7a1a4c3588f4d0452063c64680bf19bd25560048007174a02fc5ff835316fa2fcc29185991a0e315470b823d087225525f9c0fd16fa2f7e29e8e1496fb2e945ff835306220ee45be8009000e2f7c291859907a22fca5fdcc5d170210cc7df8ef097e72fcc48e89591c1a08f4041c0831f792476626891d18b92fce05f8bfb1a1608f47618fbc97bf15045d2831108fa02fc5ef8bed8a7a03f428c83b90ae6177c1298bed12b2382a5f6c6cf188d2f7e29e80fd1a112e965d28cbc845b06541164bd39f2209aa5d2cb7d190213045f48ac914063ef25c3c009000e146453680fd197d2df66488a451b261c941884a5780322bd2522cc91017e339248ec433123a2912392c3b907a21c924b6c4bf1b151c9660f89591b151a8e0cf8ad4884b295c2f240ff838e05d40c481b881fb3f6c35184251abe2e1c21280ff0d4603f423985bd1f9a2ec2212c6a30e4a35a207fc0ff0d4610946dc88e99abe2b0c7de874187be3efc5d840ff81fe25b43518d610a4e3f72389c99f004226ba351c0fd084a08e477c80ff8d4603fc3a046a38e26030c20880fd0d463e1c7608cd68d4703f4212871301861a8c0e3871b04b233923a0cfdb0e271c4c3a088e91b71248e2238cce91d303f47608d60813f027c7a647418e263824389842501fa3f1437886df1d82248a389c6a3084a3ef456183b90e260f7c21a8e3513222ec2389c425086a03f411c871307220e741c98fbd0472000c33486930d6203540bc8229026a06fc12c808116891a8e3518c6b18ca109407e86fb91be3ecc34846a3884a10d43518fa119d51a8e07e84251f8a3ef2212cc2f000e002437d85230d46166c2ce8425174a03f407f85bd1fb22df46258c49004226bc47446a397a604643a08bd30d4603f45ef863d1b092f7e7da80fc97a71a8c5e98bf30df63a0a5e9c6a301fa3b045f646fb974a1a8c07e8bdf17a6097437d8bec97f331540618bfa97bf1a8c07e863d0e4a15045f94bd3974a1a8c07e8bed02323d0c35386351f66008460a8b7707a6307467c8350974b1a8c5e980fd0c7a3e12072c0e50b091bee0e386fa8d471a8c2938c1e8d471a8c62f80fd174a3b047ed8c4c974b03f40e380070012148c2cc8ba5189a2f7c7cc869102f22fde11d8c5c97bf001c00485230b3228525d2c393142a25aa351c6a3174a1c942a08c4a974b3074351c0fd0d462e9431ec1c71e860a8c3538fc10c792e9607e81c70e4a2e945118e430a820f7c5be4ba581fa071c3928519086210cc2a08f731892096438689c3845e333a392cec101f91a8e39286a28243008409085848e4b03f477c86011e8608bc35386dd1cb63ecc392843113851c9628c8ccf0a82361a351c72514460ee471a8c1507a61a8c7ce4725886210cc392854118291a36117868c8e4b03f40e385190726261460d86910e4a05e47eb8550971f2fe405f8be681cb19ac0724b8d99a602fc63f40fd9fb603f25c2cb8d017e2e0a5bac8c7159526ce5c188c715711a8e7ac899116ed03f607e86a316ea2e141c989b3171e3f447ac4b8f81fa1a8c5ba896d170b26cc0018c15191202fc66e8d5f1f7a272631d89c893672e145c7839301ae13044d98aa8972f161431a8d44971f30545c2cb8f1709254621a8950970b2b0c1ef8ef317492dd607e8b75170a300c4b68bf6970b03f421a8fa10d4634525bacc0d01fa10d47d08ac307be3bcc5cb4aeb8b32333a351cfdb0d452b0e21a8a229403327405f8cee8e830f442a08ac28d4703f45ef8a01170a) (ReplayFast.packedGroup 6 0x166c2164a2d85da08541284a018b1627c62b1855f139b0b4c30349c38b36110c215450f893e143a4d9c49f09ea09aa4b5c96b0b691d663ac8ea893131014299488987fe14ca2a3c8891312151c4424991872a0dfa085c109021625de29c89758a66087c75345f78bee12c407b896f85de09a24b5c2cf048d259617482a68eb30ce43ac842c929b0a2c0da492b8522247e14a8538922b208c413833d105923b67548695893e09aa2aec60f0bb110661d3833487a3071472140dd8a52150401380dd086618e44ca87051f2903761e880dd02de0c642938e0108b2380a06ec5290a82037469f83d1804e0f4206ec0dd0a82001431b8eaf0632149c01383d108320f641c784b507160e442ae825911da1a5231bc259004e18da476c239086a25ac11440dd8a520372364c4f10d911bfe7c889908dc70fac72446db8a7e259234bc59b12dd066e2a08ec481bb037400d819b0a820f461e8838f071612d41c886968337066c69f46979dae25a4227835306951a5637f8f26833703740cf825900361c8c2b586910d2e25340db819a8c6f14ec4d0869503e2066c0b98e4288332f0422c8bc281bb0374072cfdb1a7d037606e831901a6002c7ed80e4846308bc4d040e58a3a03945d180210c7227c44c540e58a3a009c75780e5089e115c31c898b086210d406b8c3f0c6e310206ec31901a6002c28e80d70eb608c4227845701ba34f448a8419086210cc31b8d3a88330e4419486db1cb225d206ec457089e14743ad80d70832360406e8431086618dc6bf40dd93161ac437180dd0c711b8e49582288833147422b875b0a42106231bc52112ed10667578027134218e41178239131610c461f8ccf1c0508c60698319001608c418c80d3001614743ad84191a26009c76b84b514d5106618c80d3001614743ad841108322d0c57489cd0156247c6bf84331d9e18dc37188ed1afa17f41c882850abd247e3ad85eb13e223b64c5891f0dc61a4c1a983910a7229642d94419804e26cc76b42318a3a1d6c500845711da18e428e875b083210c421982310a42344c69e8d3b13862682118c0010d1618bc7128651038a3db45058a07037206ec118823503fe062c16d8a470cad106638289b3083123b601380dd1a2607144764a0194020396013825901c9280628e875b1b05273606b848504da360412e8846938b07c430b49c186a63ec2068c66501a119160b786448d6f0a8c11586b71c4a3d024d9c4b514cd26c6715894c93230f247d5498d835e003c0c1498b8e0a1b7c7cb497587b2106425a897492ff0c6400549778bd6333c2ed85d705122e424aec59912b904a6001812892e714946b343cf8bfa0f3a4a8c7050dbe10cc7cb43cf837e159214ec1b305390c862938df281a70c841e780d30d6a14a452246b599fe02fc65840d381a60c846db8bf5185d034e0698bf501a614a460f40d38642310c21a8009000e360c01380d30a4629b42a08dff142637d2069c3211886149c12c8e0301a61664700466182d205ac0684451893e176a06fc16b01bd034e21a823d0e3225443a384510d761ad433386dd0cc2035406983270b5213941f78a2c831b009c12c818c92d73e6435d46ff88b231021e7c3cf0a523d2c60f43cf86420f3c6c146d587b22f121e7c3211b6e310c21a896b1a7e000c37f8977096a0f3c4ba854107b21b545e2496b854608e477c8edb12e639746ff8df516c212d434449598a4a374a474c22f15d51d061ec85d28e6716642f585b48e4b149c6da46ed8a821162260c1af1c950f3e25f8df48787149c1b3c52918810c86208832082531a241d481db025224e2191c21d01750c8619080831fb6357c1b38c248643020c190832315863ef41ef86391322009c5cf43238646303c013858b000e002429e85230e2a149c1c88c2d0ac60f3c0df8e4316f10c8e07e8c2915863ef41ef899117690c86041832315860f444748ac307720c821b3cac31f7a0f443a04323810630ba190c9591401064e2c58536831b08e43a74083831a149c1e180831c3106366c9808386ce020c19183c3031a096429389c11ab106360c6852701fa354c5c6853d0326351c190875b1f7e2e6a0c9c2a3086a12fc260827712ee064c76a46cf851609a21b3c6cf01050366234836681070c8c0418c1f086a347c11c8fbd0cd21ac406c86388107307c7408c1f06461bb404184351a2a0a8c25f8e968ddb1ccc3808239086a3ef4349896b07222df429e858b0dda05e2380cc73017e331a376c1bf0ac51b5621a80231f7e1c022e9c43507160e3c1c884b50ba50c8e7ed8322864310d438286df064225da2e9c6d512ed0c8e2e98323178e1bb237ac1eb05f11bb619186cf8786149c62f43238646362a071c01b01f6038a191cc1f086a0f0c2e980d704da2734376825d08ae0c8c20b83b90e0a1ac4114822f12721b3c4bf839501d62a22376c97f01d62bca367c43506fa1ba43768e331cb22712191c435063a0d341a88353089e1284241841709ea1bf42238e33131626341bd83228ba71c941e1800315863ef431d86b10d9e0f7c37a80eb0ba6149c399ccdd017e3222367c3b912b21b3c29380eb07be174a367c0eb07be26cc5c280bf16e9130625f82a30d9e1ccc72a40eb89823aec0d780eb1e11231e00e87388e4b0f0c3928c4b0a4e3052392c3c30e4a1cb41e188c71362149c1b48aa89363))) (q (q (ReplayFast.packedGroup 6 0x23ac6988d4b08723012538c16f1a560a8c66a4a6984722fda514ca6914523d747084a699bc637a421b8c36949f05bc10b8a4e94b705bc527c2c503bd1d5e14b8005010201ec10b804b1d4d1a1614086850b461d5a519c2d302de1564517c21b03c128a661b8f5d189d285e50b82391ecd285e614823b18ad0f9e1f3837b077d28361628132941307145a44a078a4216ec60d4a058546071c6e649fd8a52364a161c2c312c927ae6d283951b75279e5ac82a3166527860b781c7166e0e4c59c49b182de2e324c9c52901e124d643588690b42217202fc05d00be1fd2487c51d0af524360b781c51a660e546a1490b82de388a484cbe518360964615490785e2175a053c20d014d240e184830d049524060e2817888eb3b444f684751d8e13dc4f2826a91ff0b540a348fd91fa2b64570823d154d23f647e8afb047e2aaa47ec23b04722ac247dc36b066923e627e833507f623b247bcf19085d23d62cd84430eb1011e19a83ab008d1e6670985271b1919263cc87a10c9221a23ccc8710f3206dc324880090e31e5c324881a8eb31d64215486f90de21c429148f388663a122adc0170302293c2ad853686c30d8478848f1889e24b201ec0fb007923be1dd837c91b70e9429f855e91b31de40c3877291ab162c2b040cf81f6259c33280ce91a3003c52d470f838a1c3a3dec39513291ed60df8a208f570ee471e47a7896a38f23cac1c503711e3e7a286f08ed70d4c19b475d8e0a007c31c403d928200f204fc239013d1d561d283348ea3067c716466184a6113c4c9465386be2ffa2b3c3951e550fc61cc874c873f39840f24389836a14da03ac07500150ca676684391dc60ca21a5c01d13610b1e14b80e6822312ac088427b8426044a10cc4a90855084e25284ab085505ee0bd85ba840f0bbc07b8160831303dc0b141458bb61852096c4f11cf61d742ff40f19bea37f406fc4bf19fd00b63ca802c808b0a341334043867a0f02016c0df02d605a40b688d105de00b431188ff008601140b381d902be143427d8505120223f4078812d11e201bc47d838906f6285c0a2835114d105160b581690f1a115450d8a70825b05ac06f8169005a0bbc022815f03b2059c286850501e205b446880b3025a07ec479412d808605ac0b4878d0f1e06dc47b812d001503c60b4816b02da23444ff8a08808b037c016816902d6010c3c6878f1711010e0b4816b02da23440068043008a27fc29b402d82d205ac06f878d02da23443c7802f010a02ac047809111e623f40a280d701e203d400588ff001e010c02288ef11f20d2c19e89e713fa28bc0e288f1140e298c0f186530ca20b4c16585430cca18bc48188f50cc206240168751040d0516177826702d205ac06f816d11a2023c479814511e206dc47b82ef02930c1c153414582d205ac0b680df11a202ac09183070f55048e177826681bf09ec06f81230289037e17780df059a0a24128821314f208645be879502d60524469421384261e54166816b02da2df4177828904a2235c3aa87bc84270b341448149801e091a06fc27b05de037c10982c702920c4e0a68266858f084c06f879505de05ac0b682c704ce0534189876b0ed20fc400543138f6a1e540b5808f07e2234a109c7b50f2a09ec177816b02da188c1098309058e0b5471887bd017214340b281270626003c469431393fe02e41cf8e6d080e0e241a585670f4e241a109c0df0f6a1e5413d82ef02d6235412883130f421e6410988d78422014206fc7b50f2a09ec129830d060e0a2c06f83131ebd037e0a488d5029a037a46ac1250291037e06f808f02d60c4c469c7a10f331e64485800a81bf05ac0b688d911a623540288173001e28a4506802701bd1ef646b88d5036e236a3dac79504f60bbc16887ab0eaa0b4418947ab861a077c00789348f2b0bbc3ca47a793c228cc0e289ea84f70bbc13d8795851a1b0e076826684f70034177816b02da09ec055876b00a21da400580f10246058c28286bf1c5d09ee00682ef02d609ec03580b300da2df4486825102860b540af816501e213ec28287a107121e5436187931c6224223cac16b0a361e9c3da87950f7a1eac2b2854b06f629ca486c27b01662df4035800d05de05ac48681230f42243c00581fb0f31243e75b890a921b02cc00682ef02d6057c0788e310f421e64361890b8f2624260db87968f331e540db87988f431e7c3d0800a84f70034177816b02da281402888d5051638ec46b81b711b6049413d88e702ca087c282857c920f05ac487890b121a2424483837b067a29a25c9c2d103bd2e4610b81de94f30bb47944a638432077a4f0c1c70396278252fc2d100d6052252cc21303f5126603584989413282405c46c3815602cc3614a09842615f2502c05105161d52361c2ef02be0594078850d0d851d5e504875693ff103452c49f993f2297c4ff843914f127e650289f9086e298a502c433086a28125c7c17315852e361668246971303c40054b85804618d23aac2d104a2085c3aa4b7d824a0b1c74747558432014206fc75501bd2de6166814a933b26bc4ce4b7786d614da5bac4f904d52d0e67b8de7097e3782561ce9919a92a2674e8c7e92db364c4b68ce4942b28546b78d73086e304250aca89142a305a544c439086a363a241c485090612841a64a679ed6025a359c6b30ecd296611080b8948f) (ReplayFast.packedGroup 6 0x11462548450922f0e9c48b4bd784523c0c7dc4b8f85fe0c240fd476b81fa3a32020c0170dce0604117819d1f720104218876a96731674215846304d52bf60498ee895e3084475a81b495af015c5078336958b0e9448b46a58d4a1d820bbc69102ed2aee40781328e570bdc3954a9981da059a54ac21f05160942021c3e900850a062d2828093a702440ec46b39cf61acc0fa46e387d61b8c73983c0814b2fe40528bd693070bd430a497b847208f466848d98abe274c2b148d3894209aa054c31b063213e426640a78ce602a405348c5853209421b6c36d1d5122fe2f7826a915b18545298604911b2a0430246478be609aa2f2c5ef0c29125e24b85e489d3104c274864690d70a6c2588114901f0ba40b347e181da1cae28381628d7300342d982d100f5010e2778042814f0fe405345e9894a09aa140c2810bd1190e2ce846f085d17e62c589aa88db0f24773826b08da0f6a2fac41d13ee0aac3aa4581887e09aa147c541074e238a01dc03b0a0a0a3a1d0c4ad11190b66249826a851f00ec14c85f90e5609aa0d2cc07186e1da2052c25d1d4500ee01d87e10bea00140b78299052a0a3c14d85f90be209ac39880a5034a14ac02b820b057723f440f420b8b02260c56341a58fc217e440740a5807602942fa800502de0a6414a828f053609cc15d881f10820b6402b852b109a082c1f581a50c861cbc1d042bb85761f842fc826b0be200ec002829905360c3435c80570a56203e27f826a8f67001c00288d28e63001c28080f68d7302ec5728c470d710aee3f085f904d617c401d80a50bea00140b78299052a0a3c14d805105762b9416c881f12f6311c75b86b982b62ae215dc29b000a0a6402887e10bf209ac2f8803b0a42001c28e828f057613fc280815b02aa13ec2958351071e10bc5648581108220f44238bfb10951606623825f15f90aee052828f1d6e236414780a51d6e0aec14d8299000a014401d85f502de0a542c0881f1012021c5508a9504762a622c0c16f11fa25ea15dc841030e203a01dc7e1014a0a6c2fc826b00760aec3b480390f4614ac27fc51d0a0e15da15dc7e10bf209ac01d8abb014a17d428e828f0536301c2f8852b09fe00d43bc800702de03dc3c080db18ca1724283878a854b11e41a8403b861a1f8401780bb05320a3c14d803b0f6502f61588e7480770c343f0802f017600ec2c08731014a082c05e8abb0bea1484003851d02de0a641478273060e0c040b5850702aa13ec04782a5071e10bc30382bb0d7221ac45586c9117d21ae4b6819f15851ae602d8853101221445c782e3018e1ae215dc2b1057621aa01dc30d0fc200bc05d8299051e0a6c01d87b38f3a1484003851d0a02055427d808f071e10bc3d98bed12d900ee2f8830d0fc200bc05d8abb014a17d414c828f053600ec456852b17ee231406d850110e923161a68521000e023c406850102b613ec0c38875085e2fca456c521000e05bc426873106a203dc45680db18ca172446284f9085e2fcc0cf825b18e92aee01787e1014a0a5414d830d0f362ce401d8777104602ec55d852b10652aee28e8581156f023c2bd497b8eee209c4038097030e021c54b47e18a3a1f8420485770be226023f0c2990f97163c29b43bf8a3a163c2bd42d995ca2bc411d8ad6814b17d414c8295051e0a6c3eb85f105b20efc0528c808e63147427fc4ff0aed0efe16c82990e5631aa16cc2d9052a0a643eb85f5000a0a3c14d84a3095a015c1df472b87fa124e1ff8536877f1e44003816f01ee1f2c55b8abb04762b1216cc5f105b10e5e28e857685b30a6414d87911902315c2fc82950fae0a3c2fa80a5814a14343c8816b0fb2147418383010792163c2bd84870fd225ec75b861f081605343b782a5041a19cc3ed873105b102963f083e50f2205ac28e87e509de124c2c7857b0fd225ec75b861f0816100c042876f0fbe0834339872b0e6a39c403b871f077e0e5c0524c818bf20a5414c87d705361e4414787d90bea1484003816f04d631ac2f88c8106a203dc3f287cb18ca17243f584f9085e2fcc12d8c899926114c64b4c818bf231be280826a98d714141354c65993631fc11d8cc098af10041fe876f0fbb00dc3ee4c4784ba09645794c3780721e8a417c84b105e08944314c298fc21f7419e87e4980f00d401d877c82730ae409c4bfb867a03c25fcc25904b62f9a5fbc7d9007620f23e5c7d901b61f923e3c7c70fa20cf43e54be38196031c3e64b8f82de1f645f18b8f10952fd627e84ff0afd2fce6438c8f08a6322a5f6c791030e1e5a5f1c7f100d61f122f2c5a5050217925efc16f048d2f0e2828bc297a714a46fd4bc38a022f0a5e3c51d0afd2f0e29483511c052f0674f8576976b0d941354ba38a42001c5d14ba9908e0cf441e4ba5842207ea5d1c4a7094210aa1b1cc8f06c62e262948cae96fb1484003842b09ea10b21b1cb7d171232ec5cd836304d52e6e290800708da0d4427b842e9713323c5c4801d06d22b1a5c4c35f194e18e47de8be696fb323c2948365195d272e0e289ca967300dc01a88230a621f5a59bc3fb00f92cce06680cb0f192b86200807a914f232445385a5106d25ae290816f049a0a4c4b549898806262256cc4af052e25d2555c2171d4d081e1038164954f0b241534a799a4e354411e8c0694e7260417b847702c528be0b78a2e91d7)) (q (ReplayFast.packedGroup 6 0x1fda2d3c5a7114e168441a4ba585ce2e9272ac42d0905186e30d861d11912cee2a28a16926705bc59d45a78b4e229a2afc00500aa157c057c0af1265392e2948c3e875b0eb403e45e980aa24c420085e89c9314a463247c395561d2e01d85328ce312842518aab19d214cc1838a2e88cf0f84651428188ce09aa09dc67113ae39dc3a5813b0f861f4c14087cc816f09ac25280b69c83308421b84391b4502de05c80b7043a24c25b6c2590c7e20a4112885c96ab06cc4984b3b96762d5411d8b6c9c7f0f345ea48338eee19744194e39925625da71ac0051466155c03e4e3187f615ea715c52102de16d41264e2384d6128c29c4e1384b2096c7bf4be3893a13ac1f34a1d97c628743e14e118ba214e2690c51d0e563bbc0b1412f9a4e36cc0978d209c0b05bc12687b10f721e6c3d187bb0f52168c19e8d271b65178e2f182871ef937ee17b84b10b9e062256cc4b115b12d5e5ab84569bd305b46f44df38ada14ca6f4c16b0ed12d5e12f8b2d965a09645ab4de384b22fca400c81b10d206dc40049f38a3a07dc4f944e989ae13a250ecbe3143a1e6a6d2c5b91211364600380f7066212c408547dd8b7e12c446587c88f2306943b787dd0f21319650a885d0fee06dc4084b338f361eb43c680cd0f75242600380f70a42176c5998c650f721e6c3d6879d0b4a2f8c4844c6598ca213c40f88430b4a032c62d4c6582de036c647887318ca28743e14b33800e03dc4588847113220b42d28b331211361e6578c65122929e61a8845702de097c06d8caf18fe326c53c8872935b02444d64d7f969209aa5f1cb3317c61eb26b9c03b0a712d26253853880bf20b440f825f08ad017602e805f0fe9292e28e85790aee0f3417983fd03f6084429b48cb85de292a3e4c7c9119622c253cc23912291f2653c88b50b8a211a3e0c2ef0d9d040614381008c93001c00286488edb2d242948b5e891300d4244454b8f821fbc063879280bf017402f87c080bb1db402e854a8edb1db403087c89aa71de4112877a8a97017c3bf45458a961512546c16f16922cec0cf8a8c80bf017c031877090071dc401b8792809705bc10e804b03691ffe02d865c8a9301842a4865c8a8b1ffc2a288029aa30a5c6a24ab7881a14742008ab71265352e578857a926714742008a590af50f9e1f384d9126532ee01780a699130f3428e8097081a15ea058c3cd03ee02c404b4bf39b6a11546e3487f881a0014142455f800a1034204805489c7137c271887e88a714741fd83ff0abd037629084b10bb6001c109834f08ae00142558ea902de037464d8c7f1976329c229896b086a08e441440dd800a12ac7548521000e084c01385291bf6375c6da80dd04b237cc41e8843063e104c71f445b92d616e222bcbf308ae360422a8d9088af115c22d8d7a84bf096c12f8c88992f32ec12d8c9695b32b6429c4d458a72102429a4d43941e22625eccceb17b1170e40e85c3103534ee43685c310d11c2e385886c9a6721a40db881a9a4f349c11c823b187d349e7e98c009a0720e42e1883494f3170c2e388529197232c2e4884e918714a46b34495891a125443a44e189c213743e442ed85da15fa385c805036e2072314c48f067a0fa438586288a9715242a588c2942f05bc50b8a789973100402a4ca582de3c0224ac495091e2262651c3cd04d5276630f861d11810b9617282688d4b1494671454d8b921a9430641019a6a12744ec810089731ccc2a68a52866f0dbc19b84ab00a50cfe31c86e10de212e419f4755874a1d54253833891cb173c472470387420d3a1e7c59d085d073e38183cf039e3b3263ec32f127a0dc4468898d035e01bc02c8c758526283a0f4c32f06e223440d781e88253004c0b78129001523ce1c988f298a31b441cc809b0dd2193c0334be18156299a2e0c5c11dc628aa5eec21b14a1156e0d783710ab52f6e00f863488530d7c2144bd59e46025a4d1c31b0b3a29b24a4cd4b047a3492229cbdd08a62f9a31fc63f17ca329421a8cb88c7f18fc5f084391945251663e8c75047a2f5231fc43708662f6a306c5c90c190e0e285838288a7114c5f040cd8b4e033431f493f89e23142272c4e5127e137c2708944927f139449f84e71345139626e84e309ca2522680c317063202441f14cf9932625b2675c239047e3262628c6191d7d09261678248984f155c1d84a1d818e0324414487397f22f62356c26d10fa21cc411883d0f4621d406580db0b922f9a284c1ff006a2872137c4dd092a1424356826e9843309c6158433184130166028c510476309a306c2e10c191a96352845c94cb0c7c278861905c217245328ebe8b63186427885c91d7d154e2a9860884930a542d8824899d312842518a8099c31434288848099bb17ac5298539043e06d2523c443148d1b6e36d8445078e1072381c437047e1c0a66bc3931c720dfa669c3c7071510a61a788f90699011e00a8046868f0d5400f83470702113c25a8327086210a2668c4cb14d5333e2638642998712ac1354cbd869e2794198826a95fb100457e4941928200fa640c46104d51b3625f86ef1cb61b3262bc1a903011bde28886f6986f13ec2684c078032026c7aa853a89730d1c209838083af10ac1a889e509ee075c13542b9818e0ae425c893b02792fee27b83fb04d52fde27e88ec97db004475d893d03ce127c27e8e5f04d5) (ReplayFast.packedGroup 6 0x35a429483db1b6d02360568cef011a372406c8dcd01fe36ac0ba8b591ad200147dd84d104d61a246e08e4111060d842278327063e21dc4978409075a1e1445c81bf1c861972193cd69082a1bf43828e3313de0c9c6db83530e5102b60468dc901b2373407f8dab02ea2d64677850b09a21a246e08e41015a0d866b4852913ca36da056c44f0942127c43b889d063e106a046c521000e0234056850b09a610b424f842e815b02346b48521015a0d8426989ed07a50d86056808d01b23734290800708e210bc47b84f90bf102b6232836101fe36ac0ba8b591ad2327431c86df015a2df45cd84311b6e3e8c1938355072212f457f40ad82ea2d6413580ad1c7d11960468dc11ad22ee40f88465193a3e0c74b8db688cb02346e083610a42001c2328b9b08e236dc21783bb0f4d11960468521000e134c21789ed08ee25646db408d81b237340ba8b591ad21d8c34483a9077213147908bb9011a327458683a38a42001c1098465040d03660b78d2b01fe36ac0ba8b591ad214840038005038e03646e483610c72390c1a58a2517722bfc6e083a301562e8c1098052874714741e3838b071e13141d143619ad2148428e80230056009c5dc8db7193a2e6c4f6875b09a503660b78d2b038e03fc6d5817516b233bc6b4851d0822390c1a58bb915fe02ac1b0802b004e36dc64e875b01b2370472084d50726220a1b0cd6902de34ac0e38e43177218d431c86a70de206e471b81eb1b820f6404b40ff82ea2d64002851d01fe37341d78361037e020447f856486c305d45ac8d6902de34ac7218bb9097a0d2c57f40ff849e33bc0ba8b5906c237246b4816f1a56071c1a58e4315fe2ee425e8391074e370423d8eb30dd21bc4345863b01fd0d866178d6902de34ac2908007000a1d642218dd1049a08fc41089f11b9a2814782834b0056009c57f8db706c232724f8c521000e00143ac8443087e35a428e830f075e27c4204826b17360f4e2948db682eb05d46d583d3000a0cd47798d6902de34ac1a5837115fd0f4e0ba8dab1de633bc6b4839107a636dc0158e2688f73704720837e87a7001421441759de633bc6b4816f1a5605d41c8834b15fe0f4c011802b177236dc06c80271939036606c83dd08f50f4e7798e2682eb05bc6958ef319de35a41a58aff02ea0f4c713c62f0ca2389a1e9cd69004600ac0138bb91b6e327406c83dd03cd05d66b4816f1a563bcc1a58aff0a3a0e741ca8dcd1b820e341c584f709a205d45c28635177200ac1e98db682eb3bcc0b78d2b0d2205d40ce819306ea2c32713ce27185d143e2ce842d0a1e0f3a779c16f038a34aa778cdcd054634225c0c0d317013bbe0a8826a97af10241354b398b3a2ce4262842c952f0f1454b49cd88861a5c154833291b714fc46d89cd0ac50f5e1fe8eca878f0f1c1eb440d881a025a586c54107160e341e28c569207078477681e28d7b09ac25184a90d791a061de8609059e1b9a26dccff054636da0f2c90305960792213c4430b36109a261c09100a50b0658680fb188104fe12c8bd682370b0426d811b09861a0409f4479802625fa140c47905013ba6234826a9dcf14f415f82f90b160c140e988d89373095c23b843113720f3a512c6f114492ed60ec8e8e93cb27945da834e94ff0e7453f4ee38c2a07ec2bf4c57898a09aa4a4c23f129129fe53f817c934f315c128447b869a0d4423d82ac8d43269c3504edf84723db276bc5f10366398276ac24504a11d561af871c8d7302ac35c46db874a1d5419c86db08911a36575868d0e653b4625580f69d9f128c2994ecd88923aa2462c217118904f676f813c9d8f003c0c04729897e1ca420a4ec594d605340ad84d09d87149c5b44631838e18c2760c58d0af126d65c7857a8df326d41c986f89d7f006c1c88e291f6e033c0df831f026a154403fc09900fd3af67e48f4c9d730e5478b8a0a9d6b10d44c54eaf8c5e18e43758a258dbe2892755c50101de058a2d8c48f0b61275618b8ebc80df01bc4ea48ad851622b2751c4a109010afe29e82be9c4b398c20c8a31094e0f5e1eb826a970711042318426952f0f541354a938c420582515ca2b004e2a5a515ca2b170600745494a2b80460084712472194561c844b04e9f894a05fa74bc51307b60582720cdc9097e3702712c01915712a5e010801b152d34062278960984f10dc7db4bfb84b23a5a5bac2530e9d2b5e1c88efe864b0e4c4da832508620d4c25c4abf8a0a081a2c8c5910a692a662538b74915b08440da46b385c61aca337c01115ad13a627c88ac891b123427442b784f219ba096c2b70259154600d855094e7167c720454d89e21532500c53d1401169e21885a68a130fb4284433780220cda4dbc50714e51bb618c86ec892b10c424a4129863204a21c1c38317f5266e2828d009283101461347e185de2a6236cc2ef0fc1106600a84188d97129c15646938bd616642da82cf15d50c8e0f1821713350136205804d064517fe12881d103522afa2a8c0fb128112de1c981c7136e26d425b86d90dbe389433b8693037606e42a8817502f20b6c0ff82b70bfe09f43654e99800610a274bc25d1ae93a3e2ef85d919c21404742c4a304d52c9e2948b269d0715c42994e818522091a73bc279050e213a73aceb7048d39ce20185369cd30b9c74f4e6586aa029a72fc2a31cd5396e3f787930196))))) (q (q (q (ReplayFast.packedGroup 6 0x187c0b5808f0ef605b404281870fb6001c6fd826b0a3a05bc33980a70e6a1cdc01c80770346215c024840300b6071446c836e830f32ec7534165849e058c08d85750c1e01bc28e872b136e3f3c2688f0b0eb6218a08dc24f008620ec0b185bf00de148400380050a3a21b42ef85d90c320594170803b101607dc0fc8251055e023c75580950ef61e8442d85771cfa14b43ed8de904f21d9c104862c8087093c08d886913f6010a08dc163049e173c0c3886c8087046c0b1824f0a4217842eb80430aea15b4405820310cd010e15b824f10b6058c29085e10bae2184248811b0b7e01bc04280d70086215c0b5851d101615ec0ff852f0fb505ae037824f0ade023c433820d0ef5046e0b185bf049e001c002823510da11342e7886110d21b6439587a104c60954143816b0e56035c30e849102c6184430785bf00de0214127880b191209ac08d885b13e613bc12882af0086215c5d184a709a23b1442e886308ca104c22e81ef0c5a1c42021c4ef067a010c267845e823705ac39580d70c3a058c2df806f049e0f642b680911e32219c3bd886307f2046c2468857094e217212ac5750ade216c43383eb0e9108d60b185210c16061c4fd85d6830f01bc1278165101607e40b1803b0ba2099c0ad860b00de1484003851d030e10bc21584d309520f1c1c5832718ad061e03785bd049e13444318a6b19f1059630581630b7e01bc127851d03d60b8c644857f07b20f8478c826b10c613b473d87611d4217bc127806f07c209ac0b185bf0a42001c00288690bae129469a87a082c701bc046824f0a42001c28e816f130221b40b1880b0c4232242bf82e304d60f64048848b1e321dec431816d0402059441d89fb12de218447b827300760a2456188691a7608d44104165849e2604436851d02c615fc03783d91e32218c276880b0c423224135848b05c615e4046816504b609540c38e7b0fb61d842968ea10bce21a20b2c24f130221b428e81630afe01bc1ec8f1910c613b440580910ef608046448621010a001c35984650b8a1af4434416380de02341278521000e0bcc0b280d704da058c41d850109f6096443085bd085e115a0b2c24f00de025442d808f0ef60fb40428007000a0594465896f0f821e8401d87db10d208242444165849e01bc04a885b011e26044368085000e20ec1d18bd507aa09ac198885702ca218430686af00850596127898110da0b84003800501de05943d043d5849e260443682e100de025442d808f0ef60fb40b684f30a3a15dc30c80850812101442b838b10b217e443184d907ce16c424d886101de1e7a1d1c24f130221b40378521000e140427d815b10c216f421785c91786115a11ac61d047608d421242b784da148439582ef0bae00ec133416581ae0234127848b08d211ac24f84a3094205d443488570b8a05947018def04f20d547094165856e35d41aa8d8080df12f4037851282c3175c2b6861104ce0a2c29a411b87ea1d2206cc5210bde176a037c1610c4a001c55f862500de0aa4249806f0c4a13f40b0816506060c04154826b135a128c3b1406f8c4a13f40b0806f02ca0c0c18082ff05520f5447380d708e20de4046824f0a4200140b781b500a61004736826b048e051c02d83a3093e128c2dc8a1d09a214cc5408607105e28bc385864909da229c2d3893502361f32037c625055211c40b0800500de10041ff86fd00a611dc29b828b1d4e0c0c367406f8c4a13f415483d504d60e8c234846b094601bc145853880df11c428e862509fa13441c6826b0946127c154800517ee093c290816f04d20bfc181876300de091c2dc8e4901b11d8e0b0800502de014c0da853887ab11c431282f307aa0592238c4710ec61434526476388e218942b884bd055213f4381cecf04d512f6312850502c2001c103447182c2189400384bd0e0611942388abf09fa3ba41f147038c4a1484003862711ee32041f1447191ce12f4312808d049e1d8c12c87030f0a13f41f1826b08c211c23c2c24f0c4a12f44738763011a09643818521000e23dc2384703907609b4282852107c60a0438185d68ec7093c23d880b03e22e2a394c7a110ae00dc3bd463b8a3a15e225ec62507fe1474473857882c3189428e850511ce29340b0872907fe15e20b0c8e70a421894282816101de1f842ef8007197a12f4002851d078a18ec135838d095612bc3ee810907223aa467e8cf51df62b4a3adc99308c912f6312875b097a1ca41ff851d11ce29342bc44bd8eb618942908007097a084c1e2826a897b1d6c04682a3049e134437e886304d6122c25284ab10c22174209875b011a0a8c12788e702c21f8443680d709791d6e28286248e5309ac1f184a5095e0d3a31dc4f70c751bf628e850d09a22742313c521000e189a374c16f171e39d231dc521000e1344109826a8c4b147447385658aca15fa2fcc4fb09a5159628e854d85e62f02262c57f0a3a2e3c75b8a2d0aed12f62a6883a88f702341518c7088e3119404682a314e231c431b8b9488cb1354046824f12da218c20dc2a319c910665d48840882b396c0f581b70f660f6e42e80cb10410eb628e83c50715086610c826a86df078c3f943618b8a359a193c4050aed05d60028ea90c4a0ce207fc52909b503660b7824d049e136c0978820815b001428e8419074e28c41c682ab06de0f1a046c08d0a02) (q (ReplayFast.packedGroup 6 0x24c29984b302a60f8c4ff858b015a1824722844a812702f405d850501b214b431d80931dd502f64e980bb806e0364021800500a6068c75389750606394428280bb028232240b340bb806e036400280531d4e0c0c18482a70a0a394410f81fd1556068c02186150176242c09d40bb800a014c00380bb00ee0624394800500a601dc6f482b1017a06dc40140bd90fa1b2443a40bb9bd2202441e879d10761de442683f704fe0b6c05e403781b2010c2908005060200ec14581490522176c28286150f921d2c2b880bb00a604ec591818902d620f43ce80370ef105ae6f4816b0f621da43dc879f0402082a0b5c5210bb605ac01b820110ea21e442b820b85623b220b5c7811aa6036c64d413b800a014c40f88230f361ddc01b80768177036409d830d0366024405d413b80762222082c13b111204ec290804301b205ac14585db05220414003842f0072132c2158627069e05bc1f1826b0882058c03b82ba82d704ec00380430a4210bc01c84cb0c4e03641a7800512ea014c20084c307c504ee08280d900860d3c002851d007614b40b583fb0802014c7538aab0612158c03e860900de2bbc2948b08820b010c31380d9005e068c09d803b0a5a05ac75383031ca2082c64481048417147430a85788277036401781a3000e010c290842b0c4e06741a7816f12ea14cc183828b02920ffc2b685db04d61f2421f84410b1628bc3d9813b01f6317a09dcbe7194e330465785c118fd036609d80d90072054c6b9826682770364048813a82d7148400386270431050629085df0bde3b2a09dc0d9000a015c02187910a7214dc1ff80390a4205bc0aa856d02810366002805701b21e44021853707fe04ec29c852102de14140ec814184d6177c2f98077049a0aea09dc53707fe010c290826d0a0a09ac2b68ea4820b14840ec85de81b3010c28e840115fa02ec21183031ca21414135857901b21852021c4fd0086388c2498043858e010a05bc90d16761fba037c51d0ac615142a340438086001427e816f00de09ac1ff840100a614cc01d81b50606059a037c16b093e128c245851100de010c00288f909fa00e408c8521000e05bc1058975005e014c7418533016e016c407816705fe091c2dc860702822aec50e820d01021394517813b0a86041459941418a4216e401c8007024e1264036842d090a319419d814104ab10543d988110196201a0a0c2350f6620f441f8e7707de0502082ce770209083620f84610705082e02184fd0602059a0c4c80d0f2e00dc3b9416b894601bc0c4411b8a5204ba037c623008700140b7804304da39442e8811b00de0a2c26181b480df010c708826c808713f400280430bd201bc290816b0a5a15b42ec42098f661b04400416b89fa0f34381404389fa010c2518ca28087010c4bb406f808613f4106826b094601bc4bb407784160824572406f89fa083413584a502c5010e03781eb008613f40028c8904d612942614043807614840b5803b00ee010c3dc879d02921e7c18084fd0a42185410687bf04d6171424f87ad0a720a443cd85b9044a16946e740438076010c29c420d89fa14441e584868413082c6238ab8808701dc0a4803b00de07ac27e8521052214cc021856d04d61764245849f0412083411a8671082908d65fc869f10e50836183803b0a4216e4303814904e6213c41d881f1086214415885a509be1d0a104caf5192203ec60f406f8a420254406806f041201dc3cb820d1012095411a803b0522052440d8533100e202c2b68225103a17641b0425589fa14e425182d8846b05bc0da821d0ee600dc57a420d82de09b472885d1129a14e2104c005098613f400284a504d61004163805480df14a403741a382de0844741803b036901be04a806f101a068c03b879707be2ba401b80910ee501de27e8076834701bc0b184a507ba360a0a4c30102910626290816b9be617620b1c0050985046e27e84a5011b2224135406f89fa01bc03bc4a5194501be27e8ca300de128c24f80910a4200140b780531c723a0c40385b9025d01be00283dd07960a04252826d012a0244261880d0f2e20243b98037041500e603b803900de05ac03b80390412068c03b8039011a067c0c481e70235023604681630a5e13fa046c16300ee00e4037808d02b6140423d82b704b21f620d1ca710071062601c808d05462b520b1c0770072058c13583c901fd058e0c4816300de07e40d1803900ee08261a680fe83df14742bb85e50a65068e290851d02de12b42978375094215dc4568144831300e40c4803b1a8a14e41358365023506260b1806f03f207dc0f58039000a14740b78251011e34840c4826b0b1e1f2c5bb840306a6321477689e711b229fc778418982c601bc0fc8007034614e425185ef096209a40c441a38a42001c2568331094214d44b7856f0bad059620587ca82c714740b181650af5046e08d84da82c701dc01c816502c60d4407f416380de059401c816308f6010c024826b0a3a11ac4c0857e830f0b3c715416580720594037416b87be03fa0b1c06f009200e40b1816582360f7c26d416381ae348208dc52900ef00e420d808c80931474310404387fe103201cc06f0a42001c0b180430236183c3088039191209ac395846b1bf6051201cc08d049e010c41d806f03ee058c08d86110c1e14840b2814500760944157856f10ce) (ReplayFast.packedGroup 6 0x322085c05d00de2dba080c35d00850326037876c812300dc046c1510071010e0808043000a024402b81b3011a00dc04880050086015c064810b0442035c01c8521000e3a0c0a7814d0ada09447b08143150204b407b849f030e28742dc8605026204162d38105105104c64388b7f03e2306a096c5210c46175c3e0409182160324048842282570a2c4ba410b811a010c01b80d70a4200140b7810b094a127c029812b034625d44958307029216e43038671025a23f40828189082a1922096c821100e06dc3f7412b808614e2085c0c9008600dc2908007020203dc2b685d70f8214e2080c08d0086042c01b40c9808614ca046c037008600e40a8808c809b0c0c18482a6808700dc01c83fd1dde0aa401b80d7007204642908007000a12bc2538ba3066205340a7812b01920a2c367804d0b7e175c6f4856d008622c43dc88a3025a0e0c098812700f613840a087d31d260ae441a4043807200dc154814d01921a3c37b80d7000e0cc4145814f0d9e16fc29085d70ada04ac0b0804302620dd425384af1d4e2aac09e890b0f5a2874080416193b2129c25780390a3a0494093838d1cf20504450885d10221eb43fb820305b60acc51b414186ea04f625384af0a423a9c184890b0b72181c2d382550c9104b64ec88b11146230445e878907f21232064c037000e0cc4253816f01920a2406cc187048d03261548007006e0cc401c814d029e04ac29080d902920b9406485d6825714842ba8eb70bae09a206cc4a70a4216e401b8039055212bc003833104a6053429a856d0bae25bc183860701760364082c5a7114e168c45140d98a42175c2dc81051c4203642e18814820b14842eb85b910c234ec3cf83db18b503660db80d91aca07c45db40d982de355c38d8c5c817720b44108829100e340c41c88370b4e0b6c26f812c806f02ec1368521006e0aa428283a102c102ee01b82a90a4202ec2ef85db0a060e8205dc037055203640ce80bb020a12b43e480c98ada14d205dc037019a036405d803705520324082850b174605041ba812a820b00dc1fe8c6a8193213c05d803707fa0aa401c8119020a1e74282826b094e2e8c4218163107605ac4258383024e13843e280c9056a04f20b5c4131c31058e01c8521024a0b0c6d2412b82de323c63f819f158d041601b83fd095e31aa06cc03707fa31ac01b82a9020a1f64298812b0f92213c28584af01b21e740b38091012a1de440482010a5e21341fc874882570ff42818ecb01b21852082c0bb006e0ff41548505130209ac0958105174605064f2813b9bc6115a095c7c90b9214c43f5410586c600da06cc16f06020c0c06c40bb806e0ff4154852102de02ec45a85031d960e840a2856d06020c0c52487e501b30dd40da40bb806e0aa430580bb0f92033628283a0817700dc15480ad8a42182c2ef88471ba63674025c2591989010e1fe8039000e05bc099896502920c2428281b506ea09aa01bc039000a010c01b80ad017603640668105149e050419a812b10ea22d43fd8131052e012c3c0888100c218641f9816d0a3a0e3445589e109da09bc6a1412b949e14842ef829700960d3c003812b10a6222c3c5880500c204ec2178b56827704c401c412b949e14842ef829700960d3c01c813b0b92058c095805d165a2d2a0b1c5c9149e00e42908007085e115c596812500b904ee2788619000a0cd401c81190a3a20f43bc883f0fe2123c1f7816d00c20af43e2813b025609bc1c689e0828302ec01b82970281041601b80bb052e04140a0c11301b200dc05d8297009602b40218521000e122c258821309561f241c1896b01ba21d43c088b51162226441688ab07ee05b430c849709ae13b451c4105819a00dc05d8039024a1d5a066c0d9006e02ec14b804b015a010c290800502de04140668eed00fa2f7c1918113141e0cac2dc854309161f2430380dd116622c441684e30d09041628280d9006e02ec14b804b015a010c2908007000a0fec135848b0962084c25587c907063aa44b580dd115616e443a8781116a218444c89f907ee1b1a066c0ad0a42010c06c85df006e02ec14b804b069e001c0028335019a041421884950856050426e816b02c61df43bc83ef14c905ae22b885310fa097c18f8da904b2329a0b1c49502d620ec42b82e102c505ae0b6849507e6137430c84f10e3e1d9416e81630c1a20f20b1c4f10c32248434c83f302da137418f81630f9224fa0b1c86b005e0d6a0a0c0ad0a42010c06c8007086210ac24a8505006e02ec14b804b0a3a21bc41f877f10b2222c1fb85c902da1b1c06e888304d60eb42664105806e02ec14b80ad020a283c454410581b200dc05d8297020a04ee5078842820b033402180d9006e02ec2e480dd1cdd0336021803701760a5c0258d430f0221d44408005066a00e408c816f063e04143fd821706463a4c0ef8b9305a6150c41687d1019a22ca082c06116b5036605d80ad0086148428e826d0d7e175c2968578817714e41958036815b00dc05680bb017b12c429c40bb808600dc28180ad01760c04002826b1972045205dc521017601140a240bb896221ac2af826a815b00dc0568ecb096237ca056c037052e14440894093838a288201bc03701b205bc05d821d036a024c0b1850502cd024e17f80bb08021414135803701b205bc10e81b5020a010c1a780390a42))) (q (q (ReplayFast.packedGroup 6 0x1c0b7826b012e260406c8351085e1f24056818906c6129c09d8bf31d3a03340b64097806e14842ec85db094215bc0f74049808614842db8039000e025c099829f009209ac05d8451020a28745038c2b0ad62f9205dc48b0a4216dc01b8007130203641a8842f0f9224247588e05031239dc45888b30fa220b42d1843c812f148404b80918a0e157404840978072049402185210b6e00dc13580bb0bb2176c228828108c607640828175012e068c0c38e4b18c9068e0b782d100d6298a05dc039024a00dc290800702de260406c8351085e1f24056818906c6129c5f98e9d017608e40b64189806e0d4429085b71c0a29e4096418782de093412a416d8a4217640b785b5049a307c11a884f10a2207c2d18c5c82d708e477e416782de093401b83510fae30a409740a5806e05bc20c8915128a2f6467580a482c700dc1a8816f1b0d04c627a88d28237128429c41018a3a159206cc0370a42001c24f8e54812309b428087c902d901b60b780d8808701b455380430072001c0b7810102660b542108091048e0a447304091800e01b45538039020204cc16a86070842010c048850704d614842dc84a71501040608d80910a0e0404266411b808601b4048850704d618545d1811b11190406021806d0122141c1358615007214840808307059e04c40a68267028a11442dc8ce90c0904c608082cf061200dc28e838b077a01b404885070072010c1358615024e16fc2458aa70a42059c0fd80d708d615ec2ed85570fc218142cf85b9153214e4095802f04121ecc2a585e31a65040603680370a3a0e2c02186090aae15ec080803700da02443048607008614844f98251026216e454c8a8082630a4429a411b8a42001c5d18463042611042594101925207ea048c043006e00e428e810102620244280826b0942129408d814d0ac9046e01b85010a42176401c800702de120c216812702d6061c0b18037069a14842ec816f0b72287411a811b103d061e01b834d0a72061c50e85251825061e0b781871d0105ae6ce8037069a0d9c0b78a1d02c7061c12382910a7102462908043020217643e4816d02c6040402187c90262001c290842b006e0d442ec806d154e00e41358091096606242dc81a3024e0d8c056813b108605ac42540ad815a22d20d1c1870c1200dc01c80070a3a04cc266838b0aae26aa0c4c6070a2a0b544844091812212bc4464163820200e40a88d9104d504c60808039000e04c40b18151198603da0b1c101008604c43e485210bb23314080804302621f2401b8351070e14842ec806d154e05bc0b6826b02c6129c0968161122a06246b38d1d047636620c4c16f046a09646e7823f1a5105b65e18d9c82c700dc1a8800704d6129c22084ab01ee04b40b08915118600dc1a8816f014a089411c8a8910c105866578d8104b236d2096c03706a205bc40f8419188236d411c8d3c820301b402180390a4204b414581010262175c13681511afd04c62808694825b1484134826701ea175a080c521060e0a242dc8606819b08e440f406d85fe01b2048c5210956116a021c12d01221824021852b006e26044d5406d8c1200dc1824043812218240218193007600dc080404386ba02443048043019a052c2f9826b026201b403582be826300dc30480050a3a05bc0298e350216352c29b412d8bd6010a085c1550071033600280370122182401d80cd00ae04060d8830504a1033601c816f0492010c2d78a1d0be609ac0aa803b000e001475480910c1214740668ea7043a14b4555830300f2158c15383b3099204ca066c0050a6e108c519855700f601740b64091808600e400382d5059204cc27d8646808700dc01c8521000e1474303860505fe0b54164813309f609ac25684a3095210ac266838b0aae07ba01bc039000e00dc021803b019a0404048810b025a09ac2518161029a03dc3038605171e25bc2e78a74825b04c40668101000a04b4021816f0216092401d851d07fe0fec20081630ac6014c02e86050c1216bc1848a1d036a05b63c88a868263033408080050216024451982d30c0e0584135840100a604c20b0c043006e001c25185ed0bed042e04880cd0202010c01d8037000e042c0b6845302c105b604880cd0202010c01d8037000e05bc0f1816102c704b400283fb15c1042e0b184530215058e04880cd0202010c01d8037000e058613584a301ee05062f7896e821704b400283ff07f6100403e810a825b05040668101000a04b427e8043094609ac200805307fe00ec0b78309071105060668101000a04b427e8043094609ac200805307f60ffc0a5807d02631f0c29b412d819a0404021803b006e00e4003851d01ee0544093896f025a274445f412d808600ec0668101006e00e400380f712de173c0a8814d069e0f8c1ff8a4a819b03340214101806e03bc02184b118d6040402184b100721484003800502de0ffc1fd8401066a0154096813108420c8c03e8b7900de2dbc0308a170b76111c093842e827b1fc43f987f5044a27aa030c7770fde01844124131825a0014080840100aa0fec1ff8037008600e428e84530ac60b540a788c4825b0014080840100aa0fec1ff851d02de01ec09684530ac60b4c5c8412d806e00141fd840100f60ffc1a78039000e14740b781e300ba032430482ff059204cc0a684e9171e15e2064c16f03c6) (ReplayFast.packedGroup 6 0x1240218007000a3adc3748113141e09ec2db850b095e04144c180bd1d521f245d28d9d025a2db46e74077809200dc28e80770989021e02e80c880ef00b414682f10d850116026802d0a42021c03b886b0bae176c1788044810f00b401c8087095609ac0a88110810f00b403b8087022a3a1c56c40878a42010c016807710d616d4136804d0526260408287c91c4101de016803900ee12bc7774077805a023456c826a80bf00dc01c851d02a2053c771404d809a00b2024c02d009201362528c6e809300b401c8049095e0132024c02d00720124258804c809300b401c85210092176c2eb828d05e20c4a024c02d1302232c3e4804300720534024802d0a42017c458807718ea16d444c85a11c4101de45885210b6e025a02fc039029a00b406e804d82aa09aa024c03706a2225c459887b10a2232419e85c702c100b602180370072001428e816f005a00ec024808f00ee14b402681b50a62079c043817f0216296c1358561094612a42f9836d0bde05340638ca5076e0b940378a1700be386a043c02d00ee023c01b852d0a3a2e942bd4077811e01240168043014a01dc13584a30952001402b8039024a0b0c0664077800a029402b8037069a023c016803b0a3a02b417287310a6e042c73484230f2201dc42087791012021c54d8bf5083102b6016803b0159029601684ad04d6042c016808f0a5600dc28e80a5136a0a9a052c08f006e0bac1738bc6811f00b400280a501b209ac283808f00ae14ac05d408f805a023c05280d90076001c01c826b02aa055c09980050a6206c40298251028602e206cc037000a147425680570bde14b44c08576814b00b401d80a50a5a3a9c1088037121d029601c8037005a00ec052826b02a2055c0aa85070a0202b41338351017614ac211879100ee106458740bb806e0e5a052c0070072023c0998049005a010c29084a3085e02ec01d816f171a001425684a91d5200dc1a684a30a4205bc2dd85ef130209b435680d9025e23f420c80a506aa2fec6d340d984da00147548037069a20a43cd805f122a0b0431f40bb800e128c01b850b007214740a680f711ca1312047c02d007602ec27d826b011e05046c8408f8072049c01684fb04d60124021808e819b14840b785bb143a03340b38c1b033e3022047c0370a3a023c2bf85ef1301023e00284a9095a00ec01b816f1dd6023c4f98053036a1e4406685f30499033629085bb143a2ac205dc4f51d09024601b8bc6809300b4048859f009102b605d8037054a00e429080ac817700e40038cce815b05440ab815504ce2ed2048c091005a031c0568c5502de167c12680bb105210cc0b7824d000a30e460f8ea90a621f5c49e819f156902ee0b78c0c815b02442cf80bb0476303c0b785270a5202b461640bb8b3e05bc5fe8527181614a4056c6ff025d02462cf802d02de09340248091105208f411f8d2a812300b42cf8049018e05bc1268091087210dc4a4802d018e00ec05680bb0bf5031e01c8521000e10b42638e85085502ee01680ad04d61404290860f0bbd02b601b8005095a128c1a68ea9122a3752048c02d007600dc01c8091029a25bc2e78100809300ec00384a9009209ac22486430bf50246016803b006e147413682670b9e0bb2024c039095209ac2638448805b010c01c804904a60bbc0168267060e0a2c144809102aa09ac0568b49020902b629085b718ba2d2401c8521000e2874093814b085a02ec08d80ac817700147a440ad819a366c05680c7164102b601b8351193236cc6e28afb08aa03ec3d8409184da1484036c62303b2175a016c04904a6010c01b80390a4214740a680f506a20244131802d0b6a01b408280ad18ba2874093838f1b36317401b80bb019a08e4063882715422c2c1dd8b12819b05bc6ab40c7833e027a05dc5291b6502b601680490072054413580f506ea12ca016c0490072054407a809104c616fc135848b006e035c021861b02de129c056824d1362167c71c802f005a031c2f187b10f521e8c3dd80bb0f19031e30d8037112a1f4c4588879119202ee27784e70c5102b602480910b7e00e40a8826b091600dc07a8351029a0bbc0218521000a05bc2db8e050176296471d80530f2223f405640bb806e012407a8351008614842db8e0500720544135848b029a035c002851d02de15ec05d805702ce108c14181a5020623f433a8827100e1ddc3208508817700dc02480f506a2010c29085b71c0a02442df803902a209ac245814d01ae0bbc08c800502de04ac54a821f005e014c05c805b028602b4097827f0f8e040c063893b027102b601b8915104e20d4411828707d20d62048c039029a00dc28e8090809300dc01c80070a3a01240a8814d01ee09ac235809193021592024c04300721484024812709f609ac04885b7015a11440828a1d18b902b6048804909f609ac01c81270086260405689b3143a05b2056c5210b6e00dc1a887c91212129c7028163025a036c45888b3012f20b42d18e208123012427d826b091600e40938043006e148428e816f049a38ac2cf8445088210c44d98451099a26043e48d9d0122025c64b8e91194d025e6ce82591ba502463ce884f10a21f1473b843c8093010c01c8521000e05bc024824d0b6a024413584a7012e0b0c0994097925626c2048c52101210126290809100920bcc0218521006e)) (q (ReplayFast.packedGroup 6 0x2ca40f18b3c856f10d44aa42b388da020c15542af81d611b4154808303ae0aac1578d4f072a261c3ca818b1d710abe2368b6a85570c5c08541e7981a10d475d81e7089e0ee44a342a981d6075c1548d371d7611f461c818d19510aa60eb82a58a4e37ba0ebcd77050e11b418b80830216075c5a6428788da364a0ebc3951fa2307a0ccc4351819065e236814d06a205542414167832e059c6e04197850e0a8c0eb8199032e185a143cd8b02cf362423682871c82287c0b3429f9aca04446b1416788da35840b38bb2850f287c14341678046059a143c46d179e05146c9428388da364c2938e188503172c540427f826e033a13dcc9110aa307a134c26f1a29097e12f823904d1069e0d38ec682bf239c0af82ef0bbd09e67ed8d4884ef167406d426f84723052134c23d1a35097e48c8bfc84ab149c5914249845e3eda11aca57175903ae0758317001e002a116c5991421080e18e8202844f0e9446d42258a32250a093c31b024d0886200899a839f10dc0e7421d88623cea10cc9af044d084e0558f2d06020c1c53387171e35083625f82a31ea5082e35486c48413081474c8c3a840b30ec0418c348407308453984351b8907f600e867c83df2abc0f1c187029105d60ba81778c6a1a440bb40978c721b7c71480971c59077e31c86f1072a265c4c841d7854606d631a8e5f0d7608b20d2cead047603220d1c39105f21c5c15f4193803a009c560419183622f720c4c5290e49061e0cc8191013d05de4e5818b141505d60cb81910d421e520b7c01d153d05b61c98f3e811f0c5404741678f56079a0a5c32f029624f20b2c4bf1349058e13b843106720e44759407780ee390a0b0c35f0e59052e2188ad6829308e40634145970a0a8c5684141874e334c712413d847604aa09dc01d153504b600a83a714620e341558334814b030406e408f8022002a02fc4311f6d016602c8ce4806b167401a405980be023c29480a500b233fa095c01d0ea101663298bed016233bc6388ad500b2342a052ccc9199a194c0588c61004e09640528bea81b307141a5405d86e20172058cbed06be013202fccf70162023c66a80d9025a33bc685823b134231c423e8ebb0d46017a06cccd5025604b4682804501b23bc4676856b18d901162cc8045062211f42b989ba825716642948cff01770c5c08240b1811e02ec6798ccb19ce04ac0584139847208a2095c59d08ea11cc6338ebb04b22b340cf809f17dd02ee683812b011e04b42ce80bb1a1104b62948cfe8257023c08d8d06800b001423c4127800a3b8208dc00513450466002876a822f00143764075800a01d208ac0051d19044e002897e82230014542410b800a1622082c00514d904060028a1a81fb001448240f5800a1b4a079c00508b103be002838481bb001432f400b800a002a06dc0050a4503660e380b8819b031c064c19103320772063ce2d031e1d3a05ec01d13bd02ee23980fd03ae29ba05cc3930d1a10c437c8ee50bfa08bc4ae40b7838e0d2a058c52919e102be11c8750815b001418a8a6c814b25ec3a7408f811e343204bc19d037e02460c989c1057d021e0028086811f149c672408d8a9e13ac3714087959e1624598407787220182037c53d0aa901860df82be80bf10cc11d8f1302ed0176008805702123b3202cc23b006d013600283150b3217ac22c8cdd0a720a2c4a140499f22248a022c00501e5010e4c6893d18ea06bc19783710ab631f41968581080e016201dc4271cae1a5c4dd84f9055900e600b8428806f067c12c81dc806b142c2698b82805b110459c40079e5e014a002c035005a00dc2018005080e014c00385111e5d00de01c8037008a14742bd857705ea00d4057802c807300dc0228035005a0dcc2074035805a163c003802d0a1a0f9401b8039000a14740b7857b0aee260c2df803515e21afc1088043010a3a9c183803b02920a444c48533081637a4024805b00fa01ec19181270a86013402e85830cba1cbc3b48f750f1101764ec802d07ca00dc3db889311822f8c45c404d910a19743bf4049805a14cc1b5840b006e14744c4838b0b7e0f940b781df11b21824037895d0092018405b813d0f4a22143bf8887040a1d22024c933106500d60168165008600d401b851d0af6001c016850d1dd500d601680370a3a00d4739838a806b012401b802d0162143428e857b0aee260c17a800502de01343c8840314a214d45bb803b04a23bb477381e30c0a00d40378a8d00ba24341668a17104901360168537080600b4058850d006e14742bd857713060bd4002816f14a214d401d82511dda3b9c0f1860500de2c7a024c02d0162021401b851d0af61fa43b780a70ede1fa4016851d02de1e4420187df0a9200d402485430ffe2362024c00502de240a021c007005a144408a886b1aa1001e016858f008600b428680370072001c28e85770af6260c17a814d03f6084402480f70b9a351201ac7930ee200d43ea4049805a14344728d44808b163c0164043805a14440218045061a045a022c0370072053c0a6802d03f60efa021c0ef0072053c076814d0a42010c2ef805f005a00dc28e85930aed010e01b8351005a143429080050a3a051443f8ab70af62e3c0fd8e4f0422157c201807d0ac6052c3048086805b00e4016804500860424777404380920764048804d0a4201dc016832b0bb6) (ReplayFast.packedGroup 6 0x37fa138c4db11a209c44c6436583021a1c1a4805084ef0c6c13b436388da0d8a181c46d02360c0a1b1c11b1c05077e2ce81de86c3008c00e8aa286bb00ac0138c9286b73efc700854112a10d6677e822f0f6a06121a8c61113010d3e015801d16090d363038560866b076c19a893880c326547b18e43072201844f5434b872a37f40758715003a2c721a3cf9f16c10cf6011830f01d62ef219ac53d06210cb62f685b8865703ac57c416f804605ba194cfdb1bb50c9e0e881808643149c7ed8dde863f017417c41d383a6269a189c01d161d0c462c58516861f008c00e8a9c8277008c09d43038a520c82085c10b16bd0be60d783710cdd0bc62948dfc827700ac09d405d835e0172176c52705d714a470142b98a4e380a14fc01505710506236829e825b0504096403182e200c2172c46d1701059e1bc8166810711b40414279818226e203bc14f04a101ce5ce82e305ba01dc69c8fdb00e501de68f82dd1a7e09e418b807705ca008c175852702223562175cd371aaa277c60642e780463ea2172c02301b101de16e80771a7d039650187051f1901de07282e305ca23ac69b802305ce355403b899485cf3e8469b415f8a26057a172c0230c7224b46ab8c0d0e0a3402072c2dd01ca3522171c2dd08da34fa16ec5291a3d0b6e63d846d18ed01fe0df807e85b3049c11342c98b3a0b22168c3bb0da10b3e6258111189104d61d78a00819f04d406742278b16089a164c31901b7150406d4089803214ec32a809b01110b1e2218e62858737f40698dd8840b08140698c30824f150409340b7925a253c22783b9016d0126117804885833f6c07542bd9d7e3bea15dc11118b10ae64bc826a8567154c4c7429f9bb600cc6d141b5800608ac72e86bb08621bbc0da4073853e349200dc01b01f601ca158c079059a3c6a157c0ab001a3cb2154c0ab001a0142152c2450b7507b606081ec853f00cc6a042878e661a4c30442838b0a000472c8e33082e113c1a783531e690a062ce801501861d6421f8047079e131c135827d875623ea023c46f03de011a134c63903e71b8437886df068d07be1b5869483db11dc1e741e7862a004407783af015612ea0ebc9630ab907161d385b28377030c2658a468337399c0be419780061b6c2fa4161874a0582016c5410336143c0168c5682c3273420e4113802a044a018c19702c200c401981bb003a036631c80d88377075c59141b5937e0dfa0cbc52702c305840eb8af30062253c21483b9002a2d2c6038755175505860cb8031006624b4227894f0772307c4de8c9106be0de40b081b500b205345d641b5803202de31c89570de202da0cbc1d715e9036638286f106be24b44a7844f077218ca05bc37d086229da018c0310a4e02dc0f180d90a4e00741a58715037e0e441c982bf1c3d03660eb8ab2816f0a94018cd770066075c57a8031183d022e2198954806308e421a8ebd1f7a19a40188638806711b46a7808b0066075c23680b7036a065c09e80d916ce02c476141b588da2d1c0eb8aed036a006400d8ba7029a322a0dacedf182d02de0458a7b03ae065c0da801d00021a2c0cf846d1e9a02da0dac08b14f6075c0458033002a03d40cb846d19161c8c3488d8d11be02da05cc46d062e2d9c0888b68811702e4045846d062e0a1c0958527047230140d2c11118a502e6045846d016e08e40958d6f0df6363205bcc17016e313a045c1d708da07bc576403386f211b402c80331a2e11b40eb8adf003a05141cd899d173231ec7e78d4c80670de402c8033036a022c15181a508da0d7c1878b47038a02e435b41b588da06d431e814503761e620dac2a31b1a278c05cc239182d022e0eb819680670de402c808b01720a8c01981a5803a06d2019c46d06f20164151808b01720a0c0d28c17047208ac35d87230066322c0228a14834b11b418b8d6f027a04446f240b983ae11b418b8aed034a149c58c81111635022e1bc805908da022c05c8d8d028a06ea05cc601038e18f46c780b91add06ee2368d8d179a0e6c7e78cb6811711b43cc8f430c7a1a9c7d98d6e80ff0e44317867b1cfe048408e837b026a01fc045419788da2c72075c0eb08da079c0b38db903da065c0f381671a460c5c08581bb16a107b60698bed1b4106ee0f38167038a36247218bb0832f079c6af816797da03ac0f3819702ce034c6d5416783ce065c0b3846d1b462e0475d83690a4e371c14080ba832f079c0b383170216065c6d58b591d76113c52a8c2e832f0c5c085846d1b4634945a98395038a261435388dd1b122eca0b3cbed01d609a40f3816702f3034c6ad416782ce016413481e7062e042c0bc83df1ab628f451d8d0f167e303c0e28395086a0ca40cb84b7053d05e618b810b03ce00bc6ad8a3d14762e7c6878b3f038a3ae41ca89850d221a9c0bc8795037609f40f681f30562195a134c1e708da35820f3c0eb17da075c6a481d703ce09a423683170552020c08582af0a4e0acc75d847d189a288c65a42b39b122f22157c3d116c90aa60eb81e704d20aa46ef8c331d760da4227847d1942096404f8719033a256c6ee42a98a4e079a134c46d1a8231142938e071d7611f40c68cb283cf079c0eb846d062e35b468a808302162d140e28c1504d210d478a41e783ae11b46c241d797da03ac15782a903ae0acc1ca817503cd0ace0eb82a90566)))) (q (q (q (ReplayFast.packedGroup 6 0x8bc07782248253004c13e81ad0b36263c221829f0d023aa42da82a50a560d942ff41158186136a072c8d103a2076c0ac800e817b14a46fa8529017a001415c837b0626001431c86df0e4e0d9c17640bd817a037e2948dd8817b02f418a80050a5237fc29381111c0503560d589dc817b043c2948b611bea14a40468b0e80c706bc4c68371123e0c7a030c3110dcd006e5ae80eb1515001600d8fdb0a52310c00d80050252079405e83d300c2006c002853f01aa018c1c687410275018e29480630c723ad46fc40d58a52006c002812916c102f6294801b000a089c6ec4061803600141ce859d05d9001600d8fdb0a52310c00d80610a5200142a08dfd0ba60d6c36a400580363f6c2948c430a52006c002828f1bb1001600280bd021e0df205ec5291c0214a46ff823d0a522d84189819a80c3006c23682c905d9001600d80610a4e14a405e80d50406037c172800481bf149c29480bd1b5e1504748898b07b23efc5d740d58a523f6c1478d9e80c3006c293852900c202f623682c91b6901867ed8c23003614a47ed81e5169e36bc6d98db115ee072c0728e43096a29ac5d7405d82da3762011c31b01a9006e00d802300ba022c6f0846d179638241738e0c80bb008c00d806100ba037c0b380bd022a0e7c62a8c3918ba10cc509833518b1045619a8167022a05bc6f68e1d086a0d84509416f82ce004c11e843713423b6c0b6836113be0b9c5e8416d99ee03d4654411582de379c70b8f891c2902f6617833502ce045405e8dab05ce2ee205ecdcb15f602f46d341159b4605bc6e28f891b85037e2948c431bb237f406f8e0080bb11b4294805d014b23440df8e4317890176294852706c60652011c01b00c2008c02e4075802610a202ec0390a52310c294806f1b6e0174294852702762f140f882f11c0210dc11e8b0f1bfe280c72180011cd61cfc0e481c30cc60a842d54023803601842938529004611b4009827d053e2f14176846d0b3a0a04237860f09b6177c12989c4804711b45d78db5004607c414084db1cd5006e0308013003601d4052808b01d604540b680891bba30cc6ed8321160208f421b8fcf027e32820b6cda101a636e2052c52908da37d203ac01b00c207bc00980a500ea02240b3817d1605029619a80a5002606bc4c686871c9a0aa2052c529014a0e5c61f8c3d187605b461841ef866a14a4009807508da06540808270832b11b42948c4308da02962948dd91bfe38041898f8880eb0cd40098075022a0b946d5407580ea14a46d98c231b5e037c6cf40758a52149c2368db3184636d46cf83351b620e4c13c835d1e55006e0308013003610a4045401b80c2004c03a801b01560cdc1b88ecc8037004c21485291886065429480130036233c700823d014a035c35a80dc814b38045878c271961006e2948b07071a37e400d823d01ba3d3c6344075814a01d42368529188611b42948b0f003632c20cac0130a5210a46db40d581821912044c0830229017602e8c7c80eb0c6c63e88d1065e030403a406183de02240f283030a4e14a40308b65189a149c0458193056e03520c9c01d03260c3c7e78b1481ab378470680638002198c31a86bb0d4e08f421c8f2b0e8e03540ca806303710ade01c808b8a5237d2030cb51184a36f46df8dad1b722be405d8039086e007448e8da100c22ec2044c37f02ce11b419d803906960d1c0448c5d011630e2044c2b702ce2c0c0be8bbb03e202221a3cb2916b62dc45478437003a0d1a1bec37d074d0dfe0f785291b6e0794294852716c20dfc1b18dd9062637f479387bc86ff0e241b182f08337066c0ca874e811b14a400e8a030de21c9c000864f0732072c0cd83f1143202341bf41ef83de03ac1be82ec83df07bc1d783851c122d947068b171bc2382c219801d1ec50e16294838506960ecc1da8955086a10cc62e43b59bd62c0c0e5817d1c862eea1d9cb29151e2dbc05e8b5a869714a45b5834b1bcd0ebe0f7846d0a520e165b08c431c0237fc18983851bb107be08781ef0a5200e46db8df507133804621823d071208964d08cb083df043c29481ef007237f20f7c46d062611b4176852903de136c00b835914422d840e58db083df030c00b859d0eb211b4621846d0c6a1aec39e8e01086211b411285e103de094c3a38db6844b16a411e8db683df167407e82250bb615740f743ad8056008c5df432780260c9a007c1af055e003a1d5cce11d4623b2067c22f019d0e9e29385291bad0e8e015802316f50e86015802719610e7e011801d15210e7618c853f13510e5e015801d15590c4e0158312871f00ac51a438d805628fa06fc3351bfe277c4798023004e037c5e2838b829a32c21c4c017062a2c3c70080e501de037a020c01d004e2b2200dc01d0e46259c29d86a70cca193402081bf0372065400d438588723d8a1b2c1f907c2184c2be4349997e3edc58f41a784a207440d3410f8ab60e12007c00f035e23444c6868706ca0d24149810e870f05347964385801e06bc46883710d0e0d2402a438381a631a21bec37b03cb003c0d788d1131a1a1c0f2824b052a39821bdc00f035e23442f586870b220e7a1b7c1270886263c7548403015a0ed20bec46d003a379c31c8705187237b433c896080cf05f41cc86d103d61774033436d8a7e0e944714369873a3cf21b3cb610dca0d4c2f583251502) (ReplayFast.packedGroup 6 0xc5418c895d1246180c16a8ef482a317c414e4147817201cc18b810d0a52051c71682391885051e05c818f03161fb40b9874e821b0c5c0c383a281ff04340c880b300da00340d880ff00a90436059830900da0c5428d8319001a043410b821f00fa181c2b08e3107610436059806d0a36003402a80ff043604341fe857a821b0c24006806d016601540258051021203fc18a830d03aa0c6408683b100f50436025826b02a2051a07fc3150632088c03e84090b2e0ec2036c3150a360c6400681fb061202cc1078211042a015403e840314a20d341d8404b801a012c07f81450be201b42f8851f0bb615744ea810d16a901b628f806c828b0c6c28f8317024605142ed855d09023a8c74f412385320a6c15440ff8a4e0c5c5c4831b04da0c5c24285291b6a096407f884881e3149c18b82ea80970c6c078826d062e121402588490a4e03fe18b831b01fe2f4c18b84551c0503fe18b8b88809703fc12d804a81ff0c5c0c440a99d1e099c004800d015205b2078c0ff01e20c6c004851f062e00340918e2f02a6099c0548e8f02db05b41e6856d062a147c28d831904a20abc12382171d9616cc7a883b10ac20cb4303412382460c6c28f8317176902a618d851f0632133405484f50bbd05f618d851f062e2f84177872b1d1d03fe18c831b09aa093c07f819510c903fe18b80fe82df05bc0be419586360c5c18c899281e303c40bec00d05e607ec05982111e5903c60f580f102df0c6c0048319001a07dc0fc806704a205b60a18a0d1e8d03c618c805901720a8c0de86a706320c6c18b84d5049e219447080f082ab20c43f381730ff90516146828b055104fe1498291055104f61668f46804300840138bac81b328ac06c413b82223672098c435170d04ae05f841d074a27dc1e28a9706620ccc4d98ed082530a4c14b8182823316642f58aeb14a615742ed83730d2900ae015833c822b121450a84571135042e30388d48163001405880b7803634da058c00500e611b46a785bd089e010431c87050332105a020c0051fb6007402080eb15c501060208fdb01d60d82020c01d1fb603ac58b804115fe3f3c018401b8a4e001400d80b1016e3f6c70740b786be042c002801b016200c46e9401b86be042c00d8c5d17da2ad409e8c2e8037045400e801b1fb638341af846d016e385a00dc01b022b0d7c0858bed164208fc08a8bff04a904565f68ac913422bfa00dc35f0216067c00d88f10e41006e2368bed06be042c62a8e1700362c72085c0050e3a01ca07ac46d190e149408d8c8e81e70c8c03e40e59aee0c5405ec0f31b3502ee2928d9c8173149c6e986ff07a50296039846d0eaa34c2046c10b1611022e1b8895a8113029c45d406789aa0554266404d948e270c002804d06d604c202ec6350c7218bc35386f10ca2019a024c1ed02b60534269401b847e04aa009c01301aa07447f081a6800b006c7ed82ed0036045c002401b80920c5c044805d003600142cf8527059d022602e8005011224e40ed808b017614f42d688d48117022400d805d03b6234400280a5127201bc18582bf060a100c1bb86f703f229d430883c2811302f418b800500ba03ac236801b0a4e02240d280d9011619f4594405d8036017462640758bd6166405280130c2208b414389bb0bb208bc218866080bb006c62c805d00ea006c0248013023230e203ac01b18b2012402e80eb00362ca403a80898a4e0074013839f154a3f3c559407587321c5461c405d8072012600d80238a52310a00dc5270046001418b805d0092149c02e8e0f000a008c02e801b01ca01d40758193014a16642f58013045a18441178b750bb101d6009846d065636e46df8da1086a011411682491929006e011805d062e0014293801b00930444707401b81ca008c075805d0a4e064c2368e091bc210d400d8f631c15006e011846d00ba149c03a8e0901ca378421a833b000a006c5b180451656012409f4075804603ac02e8527032611b45a88dbb1b7200e41b48de080bb008c18b800500ba01d4009806f0a4e0234044808a811b149c02e8023000a0c5c0888dd280eb008c18b800500ba03ac29380e500ea022c21a895502222dca045c1111bdd01d6293800508da167c05c8b1d03fa379a02ec02301d6023403a808b0a4e001408a80130252007402e843506b2284c7788e1f01ea08b4117834880bb0cec009800506b237bc151805d046208b2094c0891605045657f801d1b5610d45098dcc8117149c2368005163a280c36f87271bce022c1928e1881cb00e40114075804601d4046c02301d600e423680e5022a2c0c5ad808d1bd5045621a89550765039658e8b6b011a3852045c46d1c2900ee072803a8047008c04540e588de0a7a052c013035a0744193818503523b52011c0230a52029429480e500460f4c05e8013000a06b408a8939045e09140e98bc5028a268467f814f1961045609d800502da04542cd80c11bb23abc6ff40e5817a004c0f48529017a008c1e9800500de004c13e8b0f178a0ae43a985990bd60a1c11686bb03ae1112011c0bd002600140d680e5025214a41e980bd004605b449c822f06263d3c4d0838b19fd05b66ec8dff1bfa0c4c4ef40238026001418d859b0046041408ac38f000a166c6ec8dff06b2045475741298a520f4c05e800500de004c18a81291bfa0bb4467822d19fe)) (q (ReplayFast.packedGroup 6 0x15605c8d5c80a71cec6c5405187222662025c1c71411008611d89008027097422a80291c8e1d3c065875e801b10d41204007801a002c006802f062a0c6c0038171000a004c1808273035604a436b80d50d560aa402881bf00d6112c50a8289052a393c3e78813108a1ebc3f188a502d20b7c0ff861d093a068434e869b13ae0bf408182b500422882009c3170a360c64029801300960764179807900cd012e00981f90156004c1778085062e014c18d8007000a012c22b848500b600bc05088168097004c029804b00aa054c0be4055809607e4009404b80260bcc02980130a3e012c0ab815e8097001c002805306360c5400980550096285400685eb00da039c0d7893080ab0c6c18a844b00aa17ac036c51f120e176a02ac31b062a3c72025c319062a0c6c003800500a63244010801311a2076c0258d6f1b0a284c6c6404b86320c5c18a831b0a3601540258d6a80ab008418b831900aa35e44f48d7c80ab0c6c18b851b0632012e22a889b19c218442bf8bf507c5004e003800506360c5400981d1034e012c02a8b8f08962854409885f036e1fe2029c00700a6146c0ac814f02ba0bcc17b80a90afd019e28d857e80ab001c00681d1034e04f40c24053835e0c9a025c007001a074432d81a6800f146c0038089010a01b4044808503b201dc029860f009602d4084826a809701dc04480850096015413181d880ab01dc025800d0be2019c02b80530c1e147c49785da809701dc308805301660944006806700ae183c025824d012a1b2c349404b80ee184402980b304a2003403380570a36001c02a857b0c1e0224042807300960c6c18a8317063201f4053808105a60dd44ae810b0145029e042807306360c5428f83170632250436585bb01472854415888f025e0eec07b407d8286297c07f406780a602cc05a851b000e01542bd80770c1e1844025831b062a0c64006858b036614b412884cd0762025403e814314be25b40b6806680fb0c6c004851f063202044e3807c812b276c31540538a36001c02a857b001a028c04a80528147146c00380550af601dc3088315063200347c5811504a23bb42c7858b076101f62ea807c812b146c00380550af601dc30784af17ad01f6099810c80ab01dc30786110112021400681fb0422083c04a80b300aa01f425782ac8113001c025831b063200bc5d680ab1c5e028c0a680a7011230dc4b68786814f028c00380ab0a3600342bb80a701da014a053c51b000e15dc05580770a3e003414285d881130c6418d856f186e25b404440a3800e38bc0fc80770636147c18b814504ce3a3c0b7872a80ef001c025831b062e016c0178077010a02ac71780f1090a09b422b889110921e0c1f680a30cb23a6c73880f3116e15bc05388ae81e713cc1708e7d0a4a0f02078c00700ee38bc0fc81f70a3603c40ad8109020e094435c89810aee10141354077930201da029c0530a5e014204ac00d05ea07ec05988d680ef001c28d806d8a9a15fa003c51b012a001c0798077000e0464036810908cd046603b8007012a012c28f851b00b6046404280ab02b204942bc81231d5627ec154852d0bb1049618c805906360c5418b856d09aa093c4b688650f0e22ec64282a309b619747328cd71abd048e055851f0a3600342bc82850bad046600380950a3603ce31080a9862e0c6400683e308020fec17d4077800e025403b817d0a3e057a03bc007012a012c18d831700b600bc242826d08ae205c03b80850156028203bc51b152501b6282800901e211fc10340078442001c025831b0a3e0c5c02d802f00ee02140a6815300da099c05480a186360c5c24284570f06212410080a105be161c32c406d86360c540368f51088d01de04a807706a20c5c18c851b00f315e41ff80f280ef0c5c18c86f7012a003403b830d060e01e40f0811507ae29d208ac055052e014a03cc3170632146c03e83fb01e501de18b83190dee025428d800d00ee075403e80791f76050c2818ec104a101de04a83170a360c6403b80f38c420f8a03bc00d07f60ff40798054800f025400483170a360c6400681150442046409986210286048c37b83e3124a0fec02a8053000e01f414b821700ed048e0048115023204cc0a1851b012a1884110877500960c6c18a800d00b602141e6814d02a609ac7a88813142a049403e806d04a2085c1c3406d827e048c0a2806c824b0c5428f83190762150c32e8819128216344be8250823313dc18d831909990456006822105d2049403c82c5054d0256006831706320bcc11080950a0a393c59b83e2821b25b403340ff86360c6426a896d02a903de1378d5e80db0c6c18a851f062e16e408a406786360c5450a844b113d012e05c806d00960c6c18b831900ce053402c824f0546264c43240f180120aa40bf815b124e03dc07f896e80db01b4078410b86360c5422340ff8012041c14580f680db01b417f8301048e012c036826505fe147c07f85eb12ba2bac08c85db0aba1a542ca860881ff146c03680ff05fe01cc18d8315062e112c08681c70a5204bc0858a29105503fe025806d04ca06fc07f810d80e60c5c08680b881ff147c2f5895d138e156408c406d81fe01b40a382cb1e0e3b5c128414780da06fc05c80ff00e6012c18b814704a20b4c4ae810d821a14a40978e28828f098c083815080db01b40a3416d8636) (ReplayFast.packedGroup 6 0x196061852519c6167401a801d000629f40ce81830d0e01b4125403d9ad2012c026806b018600f4032807b19ca0d5400e8003068a233453e407b80d6007401480c3198e2cd409b82a301d101960358355003a00a406180d70006019466380731cbe0d142a881eb037e026478d82ff14cd019e061805480cb0d5400e80290006019453e8969033a0e440c180cf00f5019600e83550132154201ecd69003a012c026806b0052030c0018d1119b2290c52080651682019c0c2807f030202640ce803c80ff030c00182b080cf06fc1a240659ad20074025804d00d600a4001827f026e18bc117823d046608dc0338651030a060c6cd8431037e06742cd817b00d2019453e85b905a6137404e8357118a10ec16b862d0e1101ae2368d5d08da344c061846d19b60a8c00e8003139e289c39181af15d101366b481710096030c236804d00b2336c02ac2c90d49014e2cd80da809b012c151805300aa013402982a3003a01ac6c58083175a0d1431a81c70d76267c790807e810701ac6c582a3003a0d143898121038e12d4344807f85923652035c05300d62eb4151801d068a01fc49b406b80a63ab46cd8035183e35dc11c8c1f0c6a1a9c061801d01ae000c716819d04260af457a40558096014c151846d02d6304a029c46d003a00a46c1404b8096014c6b080051a49014e4fe8053009727f40258c171ac201546bd404b8172007412c89fd0112012c11c808304521c340ee86bb037e067436e809100d502264fe820880ab020c025405380aa014c0418d39000a35ea029c053011235ea029c00500a5015600e80d7018a305c0028f7680a734c40298055000a14a403b4053800a11b401a80530a52349a02ac01d0096015411c80810116096429482290d76199c01b809f033a015c061846d003a0e6c567408b8472030c0b8801d0116024c01482d91e9e0162049c46d1b05022e0458093047211b477c8d7c8127030c2368cda8117030c0b88525011601641648ce2811700d46cd801d00523ab2040cd7708da037a02ac04b08da01546cf85291ab5015602a80810116358c08d8972811714a4040c46d1b62046c0c48d5c80ab02042368054810300d400e80290a523a546cd404b8096368c6b080030a5210a46d7404b8096364a03cce99003a035c00185990bd615741d585da80af000c1b8893d043a015a035c01d04b23bdc6fb405393420072025c18d003b0254060801d0096014c002806b00f202e40294079810601e2035c06b1baa3f6c0a040798096025406082c300d714a4029404b8096014e00e80950182364a025ce99003a025406082f0805736e411c8c44803b00ac0018429005602540258053017e034c0608b430039014e7ed802a803b03ac0698de10e720074581404b81a6012c6888095018201e405f8cd900560284029404b812a030403c80d3182202fc66c802b04720a8c11586b100a500ae0158529148a01ac01585290096362c04086cd0d4e3d040e082a3037a14a40b286cd0d760834115852504ea0b7c0fa820b04c1020601585290096362c04a80c100f2000c0b1801f02962b92025c04b01a600ac294806b0126356c6088081054605ac11c8d71003e2e8435b83a91e4a2b9a025c06b005614a4069804b1ab630447b78b40809714a404a80c1032e012c0458d6312be3062045c529012a03040cb804b1ad205c429482a31ef63be4318801f0472097c292819d1552022c60e406b805614a4069806b01521c046878bfd00e634441518917158a29ac59a8d19096a3dc4745811e815300ac2948095017e33942948c1f000602a44e7852901a635dc055828f169902ae33f82a3026e0472054c5291ad101ae01582dd005614a46b4802b0a52362c2948a4500061b344e7402b81a63764054806b0d6a015404a8c430056028e0028d3e80570a8c051823902d6278c383802b069e37c40f38b5c815301ac02a80d30d6a0a8c0018d791ad6304c25f88cf036a08e4689406b80d600146c1406b80aa034c35a82a3012a03040548d131ad601ac0cb89e31af902a635a8055012a030405482051802065c31e8c3c8153034c6ec80c1032e34fc15182390c7a05ac38386b7075a00745af81bf038a2c22051cdb70006058c0c38c428143000c4e44095815202ac05a80a30142025465080831955025605080b50146032404a8c9f028203ac25f8abd118e324204ac0c9014202ac069808305b632b411c80951921032605080ab0192020c1c140c9816a32a2050c0b513ea14a406980ab191631cc0508f8504723be407a8c8c816b029c74c8cb0816714a46c540ab8172320a054c0051921029e2948c90814b00d46cd40a3992214a47ed8cb08143318c0618c8a812b03247a740938a8204b2044ce991add02066ad81c712221ada029cfdb00a501f66c984351aed01e60bc8d6080ef029469c406d81fa0a4414a82890a6a15a42ec404d82d6024c593403b871e3ce46ae4035809a110c2368d83006a095c05d4035809a11b46c18c91006a362c0b081bb058e365c6728b4d03960d146b44035809a32442368d830052166c18a8035000600545238b4d096a38f41dd8105175a01746cb403586f201342368d830b36110c47a898f1d52030c20185251b3a0dbc01a803a80d7304c11c8d5c809b11b42948443127a0ae42218733009a09dc34980030565019e07d80d112cd))) (q (q (ReplayFast.packedGroup 6 0x11b404983a1001e149c1b18dfe803300d404040178172343a00ac46d016637d2009c5290001000e001808c8023000c016400f80063aba006c003010d002e00186828013000c32240078006001a000c0091aee00042368d830016362c006805316990036001800108da360c0068c91005200246bb800b1b1614940ef8d9c801b00042368d83001a167405d400d800600246bb800108da360c0058d8b001a2d340118639144a0062006c0091aee00042368d830016362c1ca8279017500260018009000200d40088d9b0202001c6728b4d001e003468f400f80420022006cf5b1ad10026000846d1b06002c6c58af5001a007c6bb80351b36003c67280091a3e3ab46b44009800211b46c180bb000600040058d8b08da360c57a800d1aee005c0048c91006a366c2ce8c1f0eb203ec4b384310cca3cdc6b4400f8002002c6c5846d1b062bd40068d77008e2eb400f802f1b2e003c6ce828100ba2d32007c057000100260058d8b000211b46c18af5001a35dc0238bad009202ea000c00f0002347c00480391b0500260008d1f001e002c6c5802115ea364c00b83150012007c64880ef02c63392000c00f00be307c00780011b0600745a68af5003e0052000cc1f001e004c5d6800117da2bd2009c755001f364c60f8d77001e3d2c6c1400f9aee364c60f84350016362c007803c801701340328c1f009a019c5a6800b00260e441d28d9700be2bd40258d1f039a246c0348bad19ca015401a8d93001205346484055983e019c5a6800b00260e946cb804b00da347a025c00306320152005c003009a0c6400f80590015004e0258d9700d6347c60f8067169a004c6c9803500db3da46cd406b8a82238a009c06b1b3a297425a8c1f1e66004a035c5250099012e60f804d06320b6429f89f706da364c25a8d1f039e012a033c0671b06003c00e8d7680cf0074032cd770a820c642928d9d04ee02f41a08d9280a7000c003800d15e9004e08b8d9a801f000c155801300a611b40078d9280c7064c1a740618c6e02e2029c361046901462368328807f0c841d34025873602e2010c003000e043a00cc0211b2d005676f8d68801b0d5400f86350c721a9c36f87451b2e00341dc81a31df50036001801f0c720d540f9833f1b25000604280011b06003400a801d169a0144387400d803211b46c98d7700fa0a0a000c0030002362c00c8025077635dc00682691b2500060008d68801b0d5400640018472000400c8f4f0ea61d3c672869104a6237c6cb8097025635da000cfdb000600045a68c911b06044c6bb8ed31b260c6454180531b35000664880fb0032026c3a980010d22192c01f8fdb1b060d546bb80091b263d940524015975a00540088b4d15ea253c1dc8c0680bf000c0474025877600943a68391065e2bd402f8d9718a200745a6405980222bd2023c003077614946ce859d0236365c3c7838105a212d45a683cf008e10b2017c46d1b060086292811b1b390026014802f0042347c2928d9d0b3202b460f8d97038e0022010c021169a00bc6b4806f0a4a01d46ce402f9b363c7c60f402180422bd422a8029129624f2010c02f1a3e1d74014891308623db45ed8525045e1a446ce8aeb1ad200846cd402f805e0cec18a80611b2e149409d805880c31d7448984310de6150c34085251b3a1ccc6cd8f57183d01661b68d8b15ea360c02c81bf17b6017c35383b90dea06e202fc01f00be1d341c88a0080bf0c5408880ba80b314f4030405788da14946c14055802e002a026cfdb1b05012e05e80ba807b25545a640238006007c0038af4802700740098d76803b000c06e4013983e11b47d28d92801f3e9c60f40099c5208e46b440038012012c011800f0822007406b8d1f00062bd44c682f90486018a001c023009a00740078003009610a46c184550eba25846cd80430822035c009827b007a3672026c023183d0026001804b0852008c6c1801d0052008c02180090472307a004c00900463c146cb40098096008c021800f01a60074004804d005214946ce853d0222039409a823b1eda2d32026c0230096000c2148d828097003c0698d770047008c025800f01a630e2025c529000a010c00e82590046012c026800f01a637640118fdb001e034c0758b02809b010c11c80370039012e00780d3003a01cc69682c10b7a2b6c22788548047012c021801d004614a4001842904b204e411c809f0d7600dc0ce866700ae2c3a025c005000610a42948d3e8047000c2148022808702e46b4403d84a601e2007c00f0172003c00e804b018611b401e804307362fc2021c03d0096030c236800f0086007412c8027000a08e410c852700b20b2467e4043807a007400780050096030c236839b199900f6294800f983e35a4025804d007a347c035800f003a00a40018b96801f030c56580671b16003c061804319b2007401484c119be0e4c50989690d4a3cac317843106a6366c33b84b8801f030c0218cd9003a00a406b800900062cbc0338d8b0ace0e543178d9b0dd6166c06a88ef175a041400740438186015400e80d7008500f66b4804b009a01ac01e805f006a366c11e801d01f600a400189670c5e3edc33586eb08620384731833906863a246c5405f806a366c11e806b0186007402f8cc704fe2cd202fc0351b3608f400e80291e9e00d46cd823d003a01941a9805f1ca5) (ReplayFast.packedGroup 4 0xc2938fdb01d6018c0a48c4c8007000c7ed80eb0a4e001456e80731806351c2de8fcf1f7a113c63c866d04b2038a004c18f0271000e7ed8003063a149c0028d411c0e03ac622802b1622067c01b81dd1966094c0228bff0016112c1268131009e254a003c0030002149c0028013000e00cc03b80511fb6381c075802b0ca62c4401b8cb2800f000400380091fb600fc0028c3301d62c046978239033e00dc0ee8ca104a601140058ddd01f225c2004c01b0001001e0008167001200c40068755000d0036000800902ce2c0c61c8041015d002600280b6800f194c06c4003800214a4001846d178a00040038fcb001e11b40098dfe8007000c236800900262d82004c00702ea0002003c001000a0b8a001c001000611b4176400385920c6c0048007009211b4001800d007618d4348800f0172005c6b18c0f1dba366a007c11b08da004c15c8d82801b00440074003802a00640008013003a009c236802500c2000c0bb8b3119a22c92001c025000a11b402d800d09961a240018127025d000e12c846d063600dc38681c70005003602d846d0636003401b823b024e33ea00ec00508da01cc53584cb004a333200cc001002a009c12c8005002611b431a86bb00321d1c5308c00803311b40078e00802b029c2368cb0801f005400c80130b36)) (q (ReplayFast.packedGroup 2 0x2c400081e30002001c00480030062059c0028033001610c42198ab517d231744748036801700040038009000a000c01981671db228ac0638001000e0024001803102ce0c5c515899514d20e4c15d4009819a08ec00480030062011462e4009800600c45ff8353000a00cc11c84351f3601c435d80088007) (ReplayFast.packedGroup 0 0x43000a0004001801303c6310a002c0130006028c00040038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27024 : (runProg 6 (evenMask 217) (s27024,get4 s27024 0) p27024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h61 h67 h69 h74 h79 h83 h85 h89 h110 h114 h116 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have good : Claims4 f s27024 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z4358,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1209 32),(R Z6208 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R Z7206 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3184,(R (R Z7795 u61 61) u125 125),Z3184,Z3184⟩⟩,⟨⟨(R Z298 u69 69),Z4598,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1426 32),(R (R Z6688 u61 61) u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2237,(R (R Z7319 u61 61) u125 125),Z2237,Z2237⟩,Z3451⟩,⟨⟨Z588,Z4916,Z588,Z588⟩,⟨(R u96 Z1644 96),Z6840,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 (R u79 Z2434 79) 112),Z7461,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3703⟩,⟨⟨(R Z932 u114 114),Z5634,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7052 u61 61) u74 74) u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2840,(R Z7603 u83 83),Z2840,Z2840⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4426,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1247 96),Z6288,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2116,(R (R Z7238 u74 74) u89 89),Z2116,Z2116⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7852 u61 61) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z374,Z4658,Z374,Z374⟩,⟨(R u21 Z1477 21),Z6745,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2273 112),Z7354,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3517⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z5028,(R (R (R Z644 u5 5) u9 9) u15 15),(R (R (R Z644 u5 5) u9 9) u15 15)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6882 u61 61) u125 125),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2519 113),(R Z7513 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩,⟨⟨Z1010,Z5788,Z1010,Z1010⟩,⟨Z1950,(R Z7097 u83 83),Z1950,Z1950⟩,⟨Z2958,(R Z7689 u89 89),Z2958,Z2958⟩,Z4080⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4482,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1333,(R Z6409 u83 83),Z1333,Z1333⟩,⟨Z2165,(R Z7263 u74 74),Z2165,Z2165⟩,Z3335⟩,⟨⟨(R u65 Z447 65),Z4710,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1535 32),Z6771,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2318 u61 61),Z7395,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3566⟩,⟨⟨Z697,Z5159,Z697,Z697⟩,⟨(R u51 Z1775 51),(R Z6961 u83 83),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7539,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3854⟩,⟨⟨(R u21 Z1096 21),Z5868,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2002 u55 55),Z7142,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u51 Z3004 51),(R (R (R Z7711 u61 61) u89 89) u125 125),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4130⟩⟩,⟨⟨⟨Z263,Z4530,Z263,Z263⟩,⟨Z1385,Z6552,Z1385,Z1385⟩,⟨Z2217,Z7293,Z2217,Z2217⟩,Z3397⟩,⟨⟨(R (R Z534 u9 9) u15 15),Z4812,(R (R Z534 u9 9) u15 15),(R (R Z534 u9 9) u15 15)⟩,⟨(R u32 Z1579 32),Z6803,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),(R Z7420 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3651⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z5453,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,⟨Z1848,(R (R Z7008 u61 61) u125 125),Z1848,Z1848⟩,⟨(R Z2782 u114 114),(R (R Z7581 u83 83) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3883⟩,⟨⟨(R Z1143 u85 85),Z6045,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u119 Z2023 119),(R Z7181 u74 74),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3052,(R (R Z7747 u61 61) u125 125),Z3052,Z3052⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4374,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1218 32),(R Z6228 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R Z7212 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3208 u110 110) u125 125),(R (R Z7802 u61 61) u125 125),(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4614,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,⟨(R u96 Z1440 96),(R Z6718 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2241,(R Z7324 u83 83),Z2241,Z2241⟩,Z3456⟩,⟨⟨Z600,Z4957,Z600,Z600⟩,⟨(R u96 Z1649 96),Z6851,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),(R (R Z7482 u61 61) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3715⟩,⟨⟨Z942,Z5679,Z942,Z942⟩,⟨(R Z1919 u69 69),Z7066,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2866 u52 52),(R Z7610 u83 83),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4442,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6349 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2131,(R (R Z7243 u74 74) u89 89),Z2131,Z2131⟩,Z3317⟩,⟨⟨Z379,Z4670,Z379,Z379⟩,⟨(R (R Z1515 u89 89) u125 125),(R (R Z6751 u74 74) u83 83),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2280 112),(R (R Z7361 u61 61) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3525⟩,⟨⟨Z651,Z5054,Z651,Z651⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z6916 u61 61) u74 74) u125 125),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7520 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3823⟩,⟨⟨(R u116 Z1028 116),Z5813,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1960,(R Z7102 u83 83),Z1960,Z1960⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7695 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4090⟩⟩,⟨⟨⟨Z182,Z4492,Z182,Z182⟩,⟨(R Z1355 u89 89),(R Z6416 u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7269 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3341⟩,⟨⟨Z472,Z4722,Z472,Z472⟩,⟨(R u96 Z1549 96),(R (R Z6778 u61 61) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2336,(R Z7400 u89 89),Z2336,Z2336⟩,Z3614⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5176,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1796,(R Z6966 u83 83),Z1796,Z1796⟩,⟨Z2750,(R (R Z7545 u61 61) u125 125),Z2750,Z2750⟩,Z3862⟩,⟨⟨(R u21 Z1104 21),Z5956,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u119 Z2009 119),Z7150,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3018,(R (R (R Z7717 u61 61) u89 89) u125 125),Z3018,Z3018⟩,Z4154⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4542,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1408 u83 83) u89 89),Z6569,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2224,Z7298,Z2224,Z2224⟩,Z3420⟩,⟨⟨Z541,Z4875,Z541,Z541⟩,⟨(R u96 (R u79 Z1601 79) 96),(R Z6809 u83 83),(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨(R u48 Z2402 48),(R Z7436 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5498,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1854 116),Z7020,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u119 Z2815 119),(R (R (R (R Z7587 u61 61) u83 83) u89 89) u125 125),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3974⟩,⟨⟨Z1147,Z6076,Z1147,Z1147⟩,⟨(R u48 Z2035 48),(R (R (R Z7187 u61 61) u74 74) u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3078 u52 52),Z7760,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4394,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1232 96),(R Z6252 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R (R Z7217 u74 74) u83 83),Z2083,Z2083⟩,⟨(R u119 Z3255 119),Z7824,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u79 Z335 79),Z4628,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 Z1450 96),(R Z6731 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z7331 u61 61) u83 83) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3495⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4965,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨(R u96 Z1656 96),Z6856,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),(R Z7491 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3724⟩,⟨⟨(R u51 Z946 51),Z5697,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1924,Z7075,Z1924,Z1924⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7616 u83 83),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z4058⟩⟩,⟨⟨⟨Z149,Z4452,Z149,Z149⟩,⟨Z1309,Z6368,Z1309,Z1309⟩,⟨Z2136,(R Z7248 u74 74),Z2136,Z2136⟩,Z3322⟩,⟨⟨Z389,Z4682,Z389,Z389⟩,⟨(R u32 Z1520 32),(R Z6761 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R (R Z7369 u61 61) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3540⟩,⟨⟨(R u79 Z660 79),Z5098,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1756,Z6937,Z1756,Z1756⟩,⟨(R u116 Z2674 116),Z7524,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3829⟩,⟨⟨(R u116 Z1034 116),Z5837,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1971 u110 110),(R Z7120 u89 89),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2985,(R Z7700 u89 89),Z2985,Z2985⟩,Z4098⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4506,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1359 u74 74),(R (R (R Z6448 u61 61) u83 83) u125 125),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2202,(R Z7275 u74 74),Z2202,Z2202⟩,Z3375⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4733,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),Z6786,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7408,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R u79 Z763 79),Z5192,(R u79 Z763 79),(R u79 Z763 79)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6984 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7558,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3873⟩,⟨⟨Z1133,Z5992,Z1133,Z1133⟩,⟨(R u119 Z2015 119),(R (R Z7166 u61 61) u125 125),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3035,(R (R (R Z7731 u61 61) u89 89) u125 125),Z3035,Z3035⟩,Z4166⟩⟩,⟨⟨⟨Z290,Z4556,Z290,Z290⟩,⟨(R (R Z1412 u83 83) u89 89),Z6601,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2228,(R (R Z7306 u61 61) u125 125),Z2228,Z2228⟩,Z3433⟩,⟨⟨(R u79 Z550 79),Z4906,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1605 96),(R Z6815 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),Z7444,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3670⟩,⟨⟨Z883,Z5583,Z883,Z883⟩,⟨(R u116 Z1860 116),(R (R Z7035 u61 61) u125 125),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u119 Z2823 119),(R Z7592 u83 83),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3990⟩,⟨⟨(R u21 Z1160 21),Z6108,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2044 48),(R Z7193 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z3087 116),Z7771,(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4408,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1241 96),Z6264,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7222 u74 74) u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7832 u61 61) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z353,Z4650,Z353,Z353⟩,⟨(R u96 Z1457 96),(R Z6737 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R Z7350 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3510⟩,⟨⟨Z618,Z5001,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6866,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7496 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩,⟨⟨(R u51 Z956 51),Z5731,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1934,Z7088,Z1934,Z1934⟩,⟨(R u113 Z2921 113),(R Z7630 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4068⟩⟩,⟨⟨⟨Z160,Z4466,Z160,Z160⟩,⟨Z1315,(R (R Z6400 u61 61) u125 125),Z1315,Z1315⟩,⟨Z2156,(R (R (R Z7256 u61 61) u74 74) u125 125),Z2156,Z2156⟩,Z3327⟩,⟨⟨(R Z403 u80 80),Z4694,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1531 32),(R Z6766 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,Z7380,Z2306,Z2306⟩,Z3559⟩,⟨⟨Z692,Z5132,Z692,Z692⟩,⟨(R Z1763 u114 114),Z6951,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7532,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3842⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5859,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1977,(R (R (R Z7127 u61 61) u89 89) u125 125),Z1977,Z1977⟩,⟨(R Z2996 u114 114),(R Z7705 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4110⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4518,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1374,(R Z6528 u89 89),Z1374,Z1374⟩,⟨Z2208,(R (R (R Z7286 u61 61) u74 74) u125 125),Z2208,Z2208⟩,Z3392⟩,⟨⟨Z520,Z4738,Z520,Z520⟩,⟨(R u32 Z1573 32),(R Z6795 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),(R Z7413 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3635⟩,⟨⟨(R u79 Z767 79),Z5417,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1843 u52 52),(R (R (R Z6991 u61 61) u89 89) u125 125),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2775,(R (R Z7566 u61 61) u125 125),Z2775,Z2775⟩,Z3877⟩,⟨⟨Z1139,Z6020,Z1139,Z1139⟩,⟨(R u119 Z2019 119),(R (R Z7177 u74 74) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z3047 u115 115),(R (R Z7740 u61 61) u125 125),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4266⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4578,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1419 32),Z6641,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2232,Z7312,Z2232,Z2232⟩,Z3439⟩,⟨⟨Z565,Z4911,Z565,Z565⟩,⟨(R u32 Z1633 32),(R Z6831 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),Z7454,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3680⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5623,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1871,(R (R Z7042 u74 74) u89 89),Z1871,Z1871⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7597 u83 83),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z4002⟩,⟨⟨(R u119 Z1194 119),(R Z6193 u74 74),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2050 48),(R Z7200 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z3098 116),Z7779,(R u116 Z3098 116),(R u116 Z3098 116)⟩,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1210 32),(R Z6216 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),(R Z7207 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3202,(R (R Z7796 u61 61) u125 125),Z3202,Z3202⟩⟩,⟨⟨Z299,Z4602,Z299,Z299⟩,⟨(R u32 Z1430 32),(R (R Z6708 u61 61) u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,(R (R Z7321 u83 83) u89 89),Z2238,Z2238⟩,Z3452⟩,⟨⟨Z590,Z4919,Z590,Z590⟩,⟨(R u96 Z1645 96),(R (R Z6847 u61 61) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z7466,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3704⟩,⟨⟨(R Z933 u114 114),Z5649,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1899,(R Z7055 u83 83),Z1899,Z1899⟩,⟨(R (R Z2861 u52 52) u55 55),(R (R (R Z7604 u61 61) u83 83) u125 125),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4430,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1250,(R (R Z6292 u61 61) u125 125),Z1250,Z1250⟩,⟨Z2119,(R (R Z7239 u74 74) u89 89),Z2119,Z2119⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z375,Z4662,Z375,Z375⟩,⟨(R u21 Z1483 21),(R (R Z6747 u61 61) u125 125),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2274 112),Z7355,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3521⟩,⟨⟨(R u79 Z645 79),Z5046,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6883 u61 61) u125 125),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7514 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3813⟩,⟨⟨(R Z1011 u52 52),Z5800,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1954,(R Z7098 u83 83),Z1954,Z1954⟩,⟨Z2959,(R Z7690 u89 89),Z2959,Z2959⟩,Z4082⟩⟩,⟨⟨⟨Z179,Z4486,Z179,Z179⟩,⟨Z1348,(R Z6411 u83 83),Z1348,Z1348⟩,⟨Z2170,(R (R (R Z7264 u61 61) u74 74) u125 125),Z2170,Z2170⟩,Z3337⟩,⟨⟨(R u65 Z450 65),Z4714,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1546 96),Z6772,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2319 u61 61),(R (R Z7396 u61 61) u125 125),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3572⟩,⟨⟨Z705,Z5160,Z705,Z705⟩,⟨(R u51 Z1782 51),(R Z6962 u83 83),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2734,Z7541,Z2734,Z2734⟩,Z3859⟩,⟨⟨(R u21 Z1099 21),Z5870,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2004,Z7143,Z2004,Z2004⟩,⟨Z3005,(R Z7713 u89 89),Z3005,Z3005⟩,Z4138⟩⟩,⟨⟨⟨Z267,Z4534,Z267,Z267⟩,⟨Z1396,Z6557,Z1396,Z1396⟩,⟨Z2218,(R Z7294 u83 83),Z2218,Z2218⟩,Z3412⟩,⟨⟨(R Z536 u9 9),Z4831,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1581 32),(R (R Z6805 u61 61) u125 125),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R Z7421 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3654⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z5463,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨(R u116 Z1850 116),Z7014,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2783 u114 114),(R (R Z7583 u83 83) u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3884⟩,⟨⟨(R Z1144 u85 85),Z6048,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2025,(R Z7183 u74 74),Z2025,Z2025⟩,⟨(R Z3073 u52 52),Z7749,(R Z3073 u52 52),(R Z3073 u52 52)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4378,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u32 Z1219 32),(R (R (R Z6232 u61 61) u74 74) u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R Z7213 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3211,(R (R Z7811 u61 61) u125 125),Z3211,Z3211⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4618,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,⟨(R u96 Z1444 96),Z6723,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,(R Z7325 u83 83),Z2242,Z2242⟩,Z3488⟩,⟨⟨Z601,Z4958,Z601,Z601⟩,⟨(R u96 Z1651 96),Z6853,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R (R Z7487 u61 61) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3716⟩,⟨⟨(R u51 Z943 51),Z5680,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1920 u69 69),(R (R Z7067 u61 61) u125 125),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R (R (R Z7611 u61 61) u83 83) u125 125),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4444,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6352 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2133,(R (R Z7245 u74 74) u89 89),Z2133,Z2133⟩,Z3318⟩,⟨⟨Z380,Z4674,Z380,Z380⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R Z6753 u74 74) u89 89),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2281 112),Z7362,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3528⟩,⟨⟨Z654,Z5055,Z654,Z654⟩,⟨Z1749,Z6924,Z1749,Z1749⟩,⟨(R u116 Z2671 116),(R (R (R Z7521 u61 61) u89 89) u125 125),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3826⟩,⟨⟨Z1029,Z5815,Z1029,Z1029⟩,⟨Z1963,(R Z7105 u83 83),Z1963,Z1963⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7696 u61 61) u89 89) u125 125),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4092⟩⟩,⟨⟨⟨Z184,Z4494,Z184,Z184⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6432 u83 83),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7270 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3351⟩,⟨⟨Z475,Z4726,Z475,Z475⟩,⟨(R u96 Z1556 96),(R Z6780 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z7401,Z2339,Z2339⟩,Z3615⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5182,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R Z1812 u115 115),(R Z6969 u83 83),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2754,Z7549,Z2754,Z2754⟩,Z3863⟩,⟨⟨(R u21 Z1105 21),(R Z5964 u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2010,(R (R Z7151 u61 61) u125 125),Z2010,Z2010⟩,⟨Z3028,(R Z7724 u89 89),Z3028,Z3028⟩,Z4158⟩⟩,⟨⟨⟨Z287,Z4546,Z287,Z287⟩,⟨(R Z1409 u89 89),Z6576,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2225,Z7299,Z2225,Z2225⟩,Z3427⟩,⟨⟨Z542,Z4900,Z542,Z542⟩,⟨(R u96 Z1602 96),(R Z6810 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R Z7437 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5505,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1856 116),(R (R Z7021 u61 61) u125 125),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u119 Z2816 119),(R Z7588 u83 83),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3976⟩,⟨⟨Z1148,Z6081,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R Z7188 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z3080 116),(R (R Z7762 u61 61) u125 125),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4396,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1235 96),Z6256,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,(R (R Z7218 u74 74) u83 83),Z2084,Z2084⟩,⟨(R u119 Z3257 119),Z7825,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z336,Z4634,Z336,Z336⟩,⟨(R u96 Z1451 96),Z6732,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),(R Z7344 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3496⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z4982,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6860,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u112 Z2482 112),(R Z7492 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3733⟩,⟨⟨Z953,Z5704,Z953,Z953⟩,⟨Z1930,Z7080,Z1930,Z1930⟩,⟨(R u119 Z2876 119),(R (R (R Z7617 u61 61) u83 83) u125 125),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4062⟩⟩,⟨⟨⟨Z150,Z4454,Z150,Z150⟩,⟨Z1310,Z6381,Z1310,Z1310⟩,⟨Z2144,(R Z7249 u74 74),Z2144,Z2144⟩,Z3323⟩,⟨⟨Z391,Z4686,Z391,Z391⟩,⟨(R u32 Z1521 32),(R Z6762 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,Z7370,Z2292,Z2292⟩,Z3543⟩,⟨⟨(R Z669 u69 69),Z5101,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1759 u114 114),(R (R Z6945 u61 61) u125 125),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7526,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3830⟩,⟨⟨(R u116 Z1035 116),Z5849,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1972 u110 110),(R Z7121 u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2991,(R Z7702 u89 89),Z2991,Z2991⟩,Z4102⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4510,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1360,(R Z6496 u89 89),Z1360,Z1360⟩,⟨Z2203,(R Z7276 u74 74),Z2203,Z2203⟩,Z3376⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4735,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1560 96),Z6791,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7409,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R u79 Z764 79),Z5345,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1818,(R Z6985 u89 89),Z1818,Z1818⟩,⟨Z2768,Z7559,Z2768,Z2768⟩,Z3874⟩,⟨⟨Z1134,Z5996,Z1134,Z1134⟩,⟨Z2016,(R Z7173 u74 74),Z2016,Z2016⟩,⟨Z3037,(R (R (R Z7732 u61 61) u89 89) u125 125),Z3037,Z3037⟩,Z4178⟩⟩,⟨⟨⟨Z291,Z4562,Z291,Z291⟩,⟨Z1413,Z6609,Z1413,Z1413⟩,⟨Z2229,(R Z7307 u83 83),Z2229,Z2229⟩,Z3434⟩,⟨⟨(R u79 Z551 79),Z4907,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u79 Z1606 79) 96),(R Z6816 u83 83),(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨(R u48 Z2409 48),Z7446,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3672⟩,⟨⟨Z894,Z5597,Z894,Z894⟩,⟨(R u116 Z1863 116),(R (R Z7036 u61 61) u125 125),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u119 Z2827 119),(R Z7594 u83 83),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3994⟩,⟨⟨(R u21 Z1162 21),(R Z6172 u74 74),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2045 48),(R Z7194 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z3092 116),Z7774,(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4410,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1242 96),Z6268,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7224 u74 74) u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7846,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z354,Z4652,Z354,Z354⟩,⟨(R u96 Z1458 96),Z6739,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R Z7351 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3512⟩,⟨⟨Z628,Z5022,Z628,Z628⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6867,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7498 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3760⟩,⟨⟨(R Z957 u17 17),Z5746,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1936,Z7093,Z1936,Z1936⟩,⟨(R u113 Z2927 113),(R (R (R Z7631 u61 61) u83 83) u125 125),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4070⟩⟩,⟨⟨⟨Z161,Z4470,Z161,Z161⟩,⟨Z1316,(R (R Z6405 u83 83) u89 89),Z1316,Z1316⟩,⟨Z2157,(R Z7258 u74 74),Z2157,Z2157⟩,Z3328⟩,⟨⟨(R Z404 u80 80),Z4696,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u32 Z1532 32),(R Z6768 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,Z7381,Z2308,Z2308⟩,Z3560⟩,⟨⟨Z693,Z5137,Z693,Z693⟩,⟨Z1765,Z6954,Z1765,Z1765⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7536,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3847⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5861,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1990,(R (R Z7136 u61 61) u125 125),Z1990,Z1990⟩,⟨(R Z2997 u114 114),(R Z7707 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4114⟩⟩,⟨⟨⟨Z247,Z4522,Z247,Z247⟩,⟨Z1375,(R (R (R Z6532 u61 61) u89 89) u125 125),Z1375,Z1375⟩,⟨Z2209,(R Z7290 u74 74),Z2209,Z2209⟩,Z3393⟩,⟨⟨Z522,Z4740,Z522,Z522⟩,⟨(R u32 Z1574 32),Z6796,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R Z7414 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3637⟩,⟨⟨(R u79 Z768 79),Z5434,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R Z1844 u52 52),(R (R Z7000 u61 61) u125 125),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2776,(R (R Z7578 u83 83) u89 89),Z2776,Z2776⟩,Z3878⟩,⟨⟨Z1140,(R (R Z6028 u61 61) u125 125),Z1140,Z1140⟩,⟨(R u119 Z2020 119),(R Z7178 u74 74),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z3049 u115 115),Z7741,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4270⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4582,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1420 32),(R (R Z6652 u61 61) u125 125),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2233,Z7313,Z2233,Z2233⟩,Z3445⟩,⟨⟨Z567,Z4912,Z567,Z567⟩,⟨(R u32 Z1636 32),(R Z6836 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 (R u79 Z2431 79) 112),Z7458,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3684⟩,⟨⟨Z920,Z5624,Z920,Z920⟩,⟨Z1873,(R Z7044 u74 74),Z1873,Z1873⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7598 u83 83),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z4006⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6196 u74 74),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),(R (R (R Z7201 u61 61) u74 74) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3101,Z7780,Z3101,Z3101⟩,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1215 32),(R Z6221 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),(R Z7208 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3205 u110 110) u125 125),Z7800,(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨Z300,Z4606,Z300,Z300⟩,⟨(R u32 Z1431 32),(R (R Z6712 u61 61) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2239,(R Z7322 u83 83),Z2239,Z2239⟩,Z3454⟩,⟨⟨Z591,Z4920,Z591,Z591⟩,⟨(R u96 Z1647 96),Z6848,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 (R u79 Z2436 79) 112),(R (R Z7467 u61 61) u125 125),(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩,Z3706⟩,⟨⟨(R Z934 u114 114),Z5652,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1900,Z7060,Z1900,Z1900⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z7605 u83 83),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4434,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1255,Z6324,Z1255,Z1255⟩,⟨Z2125,(R (R Z7240 u74 74) u89 89),Z2125,Z2125⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z377,Z4664,Z377,Z377⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6748 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z7359,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3522⟩,⟨⟨(R u79 Z647 79),Z5051,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6892,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7515 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3816⟩,⟨⟨(R Z1014 u52 52),Z5803,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1956,(R Z7099 u83 83),Z1956,Z1956⟩,⟨Z2962,(R Z7692 u89 89),Z2962,Z2962⟩,Z4086⟩⟩,⟨⟨⟨Z180,Z4488,Z180,Z180⟩,⟨Z1351,(R Z6412 u83 83),Z1351,Z1351⟩,⟨Z2176,(R Z7265 u74 74),Z2176,Z2176⟩,Z3339⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4718,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1547 96),Z6776,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R (R Z7397 u61 61) u125 125),Z2332,Z2332⟩,Z3577⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5163,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u51 Z1785 51),(R Z6963 u83 83),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2748,Z7543,Z2748,Z2748⟩,Z3860⟩,⟨⟨(R u21 Z1101 21),Z5871,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u119 Z2006 119),(R (R Z7144 u61 61) u125 125),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3006,(R Z7715 u89 89),Z3006,Z3006⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4536,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1405,Z6561,Z1405,Z1405⟩,⟨Z2219,(R Z7296 u89 89),Z2219,Z2219⟩,Z3417⟩,⟨⟨(R (R Z538 u9 9) u15 15),Z4848,(R (R Z538 u9 9) u15 15),(R (R Z538 u9 9) u15 15)⟩,⟨(R u96 Z1599 96),(R (R Z6807 u83 83) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7422 u61 61) u83 83) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3656⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z5475,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,⟨(R u116 Z1852 116),(R (R Z7015 u61 61) u125 125),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2785 u114 114),(R (R Z7585 u83 83) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3885⟩,⟨⟨(R Z1145 u85 85),Z6064,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2030,(R Z7185 u74 74),Z2030,Z2030⟩,⟨Z3075,Z7751,Z3075,Z3075⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4382,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1221 32),Z6237,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),(R (R (R Z7214 u61 61) u74 74) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3236 u55 55),(R (R Z7816 u61 61) u125 125),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4620,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,⟨(R u96 Z1445 96),Z6726,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),(R Z7327 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3491⟩,⟨⟨Z611,Z4960,Z611,Z611⟩,⟨(R u96 Z1652 96),Z6854,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R (R Z7488 u61 61) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3719⟩,⟨⟨Z944,Z5688,Z944,Z944⟩,⟨(R Z1922 u69 69),(R Z7069 u83 83),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u119 Z2870 119),(R Z7613 u83 83),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4050⟩⟩,⟨⟨⟨Z113,Z4446,Z113,Z113⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6364,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2134,(R (R Z7246 u74 74) u89 89),Z2134,Z2134⟩,Z3319⟩,⟨⟨Z383,Z4678,Z383,Z383⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z6755 u74 74),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2285 112),Z7363,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3533⟩,⟨⟨(R u79 Z656 79),Z5056,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1751,Z6930,Z1751,Z1751⟩,⟨(R u116 Z2672 116),Z7522,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3827⟩,⟨⟨(R u116 Z1030 116),Z5816,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1966,(R (R (R Z7106 u61 61) u83 83) u125 125),Z1966,Z1966⟩,⟨Z2979,(R Z7697 u89 89),Z2979,Z2979⟩,Z4094⟩⟩,⟨⟨⟨Z186,Z4498,Z186,Z186⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6440 u83 83),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R (R Z7271 u61 61) u74 74) u125 125),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3352⟩,⟨⟨Z478,Z4730,Z478,Z478⟩,⟨(R u96 Z1557 96),Z6783,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7402,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3616⟩,⟨⟨(R u79 Z761 79),Z5189,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z6970 u61 61) u83 83) u125 125),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7550,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3866⟩,⟨⟨Z1114,(R Z5980 u83 83),Z1114,Z1114⟩,⟨(R u119 Z2013 119),Z7153,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3031,(R (R (R Z7726 u61 61) u89 89) u125 125),Z3031,Z3031⟩,Z4162⟩⟩,⟨⟨⟨Z288,Z4550,Z288,Z288⟩,⟨(R (R Z1410 u83 83) u89 89),Z6584,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2226,Z7302,Z2226,Z2226⟩,Z3430⟩,⟨⟨(R u79 Z544 79),Z4903,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1603 96),(R Z6811 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R Z7439 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3666⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5507,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1858 116),Z7028,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u119 Z2821 119),(R Z7589 u83 83),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3978⟩,⟨⟨(R u21 Z1151 21),Z6084,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2039 48),(R (R Z7189 u74 74) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3081,(R (R Z7767 u61 61) u125 125),Z3081,Z3081⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4398,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1236 96),Z6260,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7219 u74 74) u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3260 u125 125),(R (R Z7826 u61 61) u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u79 Z346 79),Z4638,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 Z1452 96),Z6734,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),(R Z7345 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3500⟩,⟨⟨(R Z616 u80 80),Z4984,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6861,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2484 112),(R Z7493 u83 83),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3756⟩,⟨⟨(R u51 Z954 51),Z5706,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1931,(R (R Z7081 u61 61) u125 125),Z1931,Z1931⟩,⟨(R u116 Z2878 116),(R Z7625 u83 83),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z4064⟩⟩,⟨⟨⟨Z158,Z4458,Z158,Z158⟩,⟨Z1312,Z6384,Z1312,Z1312⟩,⟨Z2145,(R Z7250 u74 74),Z2145,Z2145⟩,Z3325⟩,⟨⟨Z392,Z4690,Z392,Z392⟩,⟨(R u32 Z1522 32),(R (R (R Z6763 u61 61) u74 74) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z7376 u61 61) u125 125),Z2295,Z2295⟩,Z3553⟩,⟨⟨Z671,Z5118,Z671,Z671⟩,⟨(R Z1761 u114 114),(R Z6946 u83 83),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7528,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3831⟩,⟨⟨(R Z1036 u83 83),Z5851,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1974 u110 110),(R Z7123 u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2993 u114 114),(R Z7703 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4104⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4512,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1362,(R Z6516 u89 89),Z1362,Z1362⟩,⟨Z2204,(R (R (R Z7277 u61 61) u74 74) u125 125),Z2204,Z2204⟩,Z3384⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4736,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6792 u61 61) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7410 u61 61) u125 125),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3632⟩,⟨⟨(R u79 Z765 79),Z5362,(R u79 Z765 79),(R u79 Z765 79)⟩,⟨Z1822,(R Z6987 u89 89),Z1822,Z1822⟩,⟨Z2770,(R (R Z7560 u61 61) u125 125),Z2770,Z2770⟩,Z3875⟩,⟨⟨Z1137,Z6004,Z1137,Z1137⟩,⟨(R u119 Z2017 119),(R Z7174 u74 74),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3044,Z7734,Z3044,Z3044⟩,Z4254⟩⟩,⟨⟨⟨Z292,Z4566,Z292,Z292⟩,⟨(R u32 Z1414 32),(R (R Z6628 u61 61) u125 125),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,(R Z7309 u89 89),Z2230,Z2230⟩,Z3436⟩,⟨⟨(R u79 Z557 79),Z4908,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1607 96),(R (R (R Z6817 u61 61) u83 83) u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z7451,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3675⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5618,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1864 116),(R Z7038 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u119 Z2833 119),(R Z7595 u83 83),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3996⟩,⟨⟨(R Z1173 u55 55),(R Z6180 u74 74),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2047 48),(R Z7195 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z3093 116),(R (R Z7775 u61 61) u125 125),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4418,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1244 96),Z6276,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R (R Z7225 u74 74) u83 83),Z2110,Z2110⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7847 u61 61) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z365,Z4654,Z365,Z365⟩,⟨Z1463,Z6740,Z1463,Z1463⟩,⟨(R u48 Z2261 48),(R (R (R Z7352 u61 61) u89 89) u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3514⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u15 15),Z5025,(R (R (R Z639 u5 5) u9 9) u15 15),(R (R (R Z639 u5 5) u9 9) u15 15)⟩,⟨Z1712,(R (R Z6868 u61 61) u125 125),Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R Z7499 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3761⟩,⟨⟨Z989,Z5752,Z989,Z989⟩,⟨Z1943,(R (R Z7094 u61 61) u125 125),Z1943,Z1943⟩,⟨(R u113 Z2933 113),(R (R (R Z7632 u61 61) u83 83) u125 125),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4074⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4474,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1317,(R (R Z6407 u83 83) u89 89),Z1317,Z1317⟩,⟨Z2162,(R Z7260 u74 74),Z2162,Z2162⟩,Z3331⟩,⟨⟨(R Z405 u80 80),Z4698,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u32 Z1533 32),Z6769,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,(R (R Z7382 u61 61) u125 125),Z2310,Z2310⟩,Z3561⟩,⟨⟨Z694,Z5147,Z694,Z694⟩,⟨Z1770,(R (R Z6958 u61 61) u125 125),Z1770,Z1770⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7537,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3848⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5862,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1999,Z7137,Z1999,Z1999⟩,⟨(R Z2998 u114 114),(R Z7709 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4116⟩⟩,⟨⟨⟨Z261,Z4526,Z261,Z261⟩,⟨Z1376,Z6536,Z1376,Z1376⟩,⟨Z2212,(R (R (R Z7291 u61 61) u74 74) u125 125),Z2212,Z2212⟩,Z3394⟩,⟨⟨Z532,Z4750,Z532,Z532⟩,⟨(R u32 Z1576 32),Z6798,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),(R Z7415 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3639⟩,⟨⟨(R u79 Z769 79),Z5436,(R u79 Z769 79),(R u79 Z769 79)⟩,⟨Z1846,Z7001,Z1846,Z1846⟩,⟨Z2780,(R (R Z7579 u83 83) u89 89),Z2780,Z2780⟩,Z3880⟩,⟨⟨Z1141,(R Z6036 u74 74),Z1141,Z1141⟩,⟨Z2021,(R Z7179 u74 74),Z2021,Z2021⟩,⟨(R Z3050 u115 115),Z7745,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4274⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4586,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1424 32),Z6680,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2235,Z7317,Z2235,Z2235⟩,Z3446⟩,⟨⟨Z568,Z4913,Z568,Z568⟩,⟨(R u32 Z1642 32),(R Z6837 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),Z7459,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3697⟩,⟨⟨Z923,Z5625,Z923,Z923⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7045 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7600 u83 83),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4010⟩,⟨⟨Z1201,(R Z6197 u74 74),Z1201,Z1201⟩,⟨(R u112 Z2061 112),(R (R Z7202 u74 74) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3158,(R (R Z7781 u61 61) u125 125),Z3158,Z3158⟩,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4370,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1216 32),(R Z6224 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),(R Z7210 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3207 u110 110) u125 125),Z7801,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨Z310,Z4610,Z310,Z310⟩,⟨(R u32 Z1432 32),(R Z6714 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2240,(R Z7323 u83 83),Z2240,Z2240⟩,Z3455⟩,⟨⟨Z599,Z4956,Z599,Z599⟩,⟨(R u96 Z1648 96),Z6849,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R (R Z7473 u61 61) u125 125),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3708⟩,⟨⟨Z941,Z5671,Z941,Z941⟩,⟨Z1905,Z7061,Z1905,Z1905⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7609 u83 83),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4438,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6348 u61 61) u125 125),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2130,(R (R Z7241 u74 74) u89 89),Z2130,Z2130⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z378,Z4666,Z378,Z378⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z6750 u74 74),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2279 112),Z7360,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3524⟩,⟨⟨(R u79 Z648 79),Z5053,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6904 u74 74) u83 83),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7517 u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3817⟩,⟨⟨Z1027,Z5805,Z1027,Z1027⟩,⟨Z1957,(R Z7100 u83 83),Z1957,Z1957⟩,⟨Z2965,(R Z7694 u89 89),Z2965,Z2965⟩,Z4088⟩⟩,⟨⟨⟨Z181,Z4490,Z181,Z181⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6415 u83 83),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z7267 u74 74),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,Z3340⟩,⟨⟨Z471,Z4720,Z471,Z471⟩,⟨(R u96 Z1548 96),Z6777,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,(R Z7398 u83 83),Z2334,Z2334⟩,Z3613⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5164,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R Z1787 u33 33),(R Z6964 u83 83),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2749,Z7544,Z2749,Z2749⟩,Z3861⟩,⟨⟨(R u21 Z1102 21),Z5872,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2007,Z7145,Z2007,Z2007⟩,⟨Z3009,(R Z7716 u89 89),Z3009,Z3009⟩,Z4150⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4538,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z6568 u61 61) u125 125),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2223,Z7297,Z2223,Z2223⟩,Z3418⟩,⟨⟨(R u79 Z539 79),Z4870,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1600 96),(R Z6808 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R Z7434 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3660⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z5480,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨Z1853,Z7019,Z1853,Z1853⟩,⟨(R Z2786 u114 114),(R (R Z7586 u83 83) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3886⟩,⟨⟨(R Z1146 u85 85),Z6065,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2032 48),(R Z7186 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3077 u52 52),(R (R Z7753 u61 61) u125 125),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4390,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1229 96),(R Z6244 u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2079,Z2079⟩,⟨(R u119 Z3254 119),(R (R Z7817 u61 61) u125 125),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u79 Z334 79),Z4624,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 Z1446 96),(R (R Z6730 u61 61) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),(R Z7330 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3493⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4961,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1654 96),(R (R Z6855 u61 61) u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R (R Z7490 u83 83) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3721⟩,⟨⟨(R u51 Z945 51),Z5692,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1923 u69 69),Z7074,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7615 u83 83),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z4052⟩⟩,⟨⟨⟨Z141,Z4450,Z141,Z141⟩,⟨Z1307,Z6365,Z1307,Z1307⟩,⟨Z2135,(R (R (R (R Z7247 u61 61) u74 74) u89 89) u125 125),Z2135,Z2135⟩,Z3321⟩,⟨⟨Z386,Z4680,Z386,Z386⟩,⟨Z1519,(R Z6757 u74 74),Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z7368,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3536⟩,⟨⟨(R u79 Z657 79),Z5093,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1753,(R Z6933 u83 83),Z1753,Z1753⟩,⟨(R u116 Z2673 116),Z7523,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3828⟩,⟨⟨(R u116 Z1031 116),Z5834,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1969,(R Z7119 u89 89),Z1969,Z1969⟩,⟨Z2984,(R Z7698 u89 89),Z2984,Z2984⟩,Z4096⟩⟩,⟨⟨⟨Z187,Z4502,Z187,Z187⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6444 u83 83),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2189,(R Z7273 u74 74),Z2189,Z2189⟩,Z3372⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4732,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),Z6784,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2343 u110 110),Z7403,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3617⟩,⟨⟨(R u79 Z762 79),Z5191,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6983 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7551 u61 61) u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3868⟩,⟨⟨Z1121,(R Z5988 u89 89),Z1121,Z1121⟩,⟨Z2014,(R (R Z7157 u61 61) u125 125),Z2014,Z2014⟩,⟨Z3032,(R Z7730 u89 89),Z3032,Z3032⟩,Z4164⟩⟩,⟨⟨⟨Z289,Z4554,Z289,Z289⟩,⟨(R Z1411 u83 83),(R (R Z6600 u61 61) u125 125),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2227,Z7305,Z2227,Z2227⟩,Z3432⟩,⟨⟨(R u79 Z545 79),Z4905,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 (R u79 Z1604 79) 96),(R Z6813 u83 83),(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7443 u61 61) u89 89) u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5508,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,(R (R Z7030 u61 61) u125 125),Z1859,Z1859⟩,⟨(R u119 Z2822 119),(R Z7590 u83 83),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3986⟩,⟨⟨(R u21 Z1159 21),(R (R Z6100 u61 61) u125 125),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2041 48),(R Z7192 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z3086 116),(R (R Z7768 u61 61) u125 125),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4400,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1238 96),Z6261,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7220 u74 74) u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3264,(R (R Z7831 u61 61) u125 125),Z3264,Z3264⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4642,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),(R Z6735 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R Z7346 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3505⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z4989,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6862 u61 61) u125 125),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 (R (R Z2487 u80 80) u110 110) 112),(R Z7494 u83 83),(R u112 (R (R Z2487 u80 80) u110 110) 112),(R u112 (R (R Z2487 u80 80) u110 110) 112)⟩,Z3758⟩,⟨⟨(R u51 Z955 51),Z5707,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1933,Z7087,Z1933,Z1933⟩,⟨(R u116 Z2879 116),(R (R (R Z7626 u61 61) u83 83) u125 125),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z4066⟩⟩,⟨⟨⟨Z159,Z4462,Z159,Z159⟩,⟨Z1313,Z6392,Z1313,Z1313⟩,⟨Z2146,(R Z7252 u74 74),Z2146,Z2146⟩,Z3326⟩,⟨⟨(R Z401 u80 80),Z4692,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u32 Z1523 32),Z6765,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,Z7378,Z2300,Z2300⟩,Z3557⟩,⟨⟨Z676,Z5120,Z676,Z676⟩,⟨(R Z1762 u114 114),Z6949,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7530 u61 61) u125 125),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3832⟩,⟨⟨(R u21 Z1044 21),Z5852,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1976 u110 110),(R Z7125 u89 89),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2994 u114 114),(R (R (R Z7704 u61 61) u89 89) u125 125),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4106⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4514,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1371,(R Z6524 u89 89),Z1371,Z1371⟩,⟨Z2205,(R Z7284 u74 74),Z2205,Z2205⟩,Z3385⟩,⟨⟨Z512,Z4737,Z512,Z512⟩,⟨Z1572,(R Z6793 u83 83),Z1572,Z1572⟩,⟨(R u48 Z2349 48),(R (R Z7412 u83 83) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3633⟩,⟨⟨(R u79 Z766 79),Z5414,(R u79 Z766 79),(R u79 Z766 79)⟩,⟨Z1827,(R Z6990 u89 89),Z1827,Z1827⟩,⟨Z2774,(R (R Z7565 u61 61) u125 125),Z2774,Z2774⟩,Z3876⟩,⟨⟨Z1138,Z6012,Z1138,Z1138⟩,⟨Z2018,(R (R Z7175 u74 74) u83 83),Z2018,Z2018⟩,⟨(R Z3046 u115 115),Z7739,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4262⟩⟩,⟨⟨⟨Z293,Z4570,Z293,Z293⟩,⟨(R u32 Z1418 32),Z6636,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2231,Z7311,Z2231,Z2231⟩,Z3437⟩,⟨⟨(R Z562 u67 67),Z4910,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 (R u79 Z1608 79) 96),(R Z6830 u89 89),(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨(R u112 Z2429 112),(R (R Z7452 u61 61) u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3677⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5621,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1866,(R (R Z7040 u74 74) u83 83),Z1866,Z1866⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R (R Z7596 u61 61) u83 83) u125 125),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3998⟩,⟨⟨(R u119 Z1184 119),(R (R Z6192 u74 74) u89 89),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2048 48),(R Z7197 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3094,Z7777,Z3094,Z3094⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4422,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1245 96),Z6284,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2113,(R (R (R (R Z7226 u61 61) u74 74) u83 83) u125 125),Z2113,Z2113⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7848 u61 61) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z366,Z4656,Z366,Z366⟩,⟨Z1466,Z6741,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z7353,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3515⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5027,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1723,(R (R Z6877 u61 61) u125 125),Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R (R (R Z7500 u61 61) u83 83) u125 125),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩,⟨⟨Z992,Z5785,Z992,Z992⟩,⟨Z1946,(R (R Z7096 u83 83) u89 89),Z1946,Z1946⟩,⟨Z2946,(R Z7688 u89 89),Z2946,Z2946⟩,Z4078⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4478,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1327,(R (R Z6408 u83 83) u89 89),Z1327,Z1327⟩,⟨Z2164,(R Z7262 u74 74),Z2164,Z2164⟩,Z3333⟩,⟨⟨(R u65 Z443 65),Z4706,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1534 32),Z6770,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,(R (R Z7391 u61 61) u125 125),Z2313,Z2313⟩,Z3564⟩,⟨⟨Z695,Z5158,Z695,Z695⟩,⟨(R u51 Z1773 51),(R (R Z6960 u83 83) u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2713 113),(R (R Z7538 u61 61) u125 125),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3849⟩,⟨⟨Z1095,Z5865,Z1095,Z1095⟩,⟨(R Z2001 u55 55),Z7140,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2999,(R Z7710 u89 89),Z2999,Z2999⟩,Z4118⟩⟩,⟨⟨⟨Z262,Z4528,Z262,Z262⟩,⟨Z1380,Z6541,Z1380,Z1380⟩,⟨Z2214,(R (R (R Z7292 u61 61) u74 74) u125 125),Z2214,Z2214⟩,Z3395⟩,⟨⟨(R (R Z533 u9 9) u15 15),Z4767,(R (R Z533 u9 9) u15 15),(R (R Z533 u9 9) u15 15)⟩,⟨(R u32 Z1577 32),Z6799,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R Z7418 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3641⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z5439,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,⟨(R u116 Z1847 116),Z7004,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2781 u114 114),(R (R Z7580 u83 83) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3881⟩,⟨⟨(R Z1142 u85 85),Z6040,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u119 Z2022 119),(R Z7180 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z3051 u115 115),Z7746,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4278⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4594,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1425 32),Z6684,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,Z7318,Z2236,Z2236⟩,Z3447⟩,⟨⟨Z569,Z4915,Z569,Z569⟩,⟨(R u96 Z1643 96),(R (R (R Z6838 u61 61) u89 89) u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),(R (R Z7460 u61 61) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3701⟩,⟨⟨Z926,Z5633,Z926,Z926⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7050 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7602 u83 83),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z4014⟩,⟨⟨(R u32 Z1206 32),(R Z6205 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),(R Z7205 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3181 u61 61),(R (R Z7790 u61 61) u125 125),(R Z3181 u61 61),(R Z3181 u61 61)⟩,Z4354⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27024 ok27024)
