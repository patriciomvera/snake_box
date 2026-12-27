import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s18906 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7822320294045380313118) (lf 2113540) (lf 2113540)) (node (lf 11879702673) (lf 74770146426888) (lf 11879702673) (lf 11879702673)) (lf 51133398212635) (lf 3539285)) (node (node (lf 113811198828687) (lf 7600977387255553949740) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 693632411296284686) (lf 4094009373) (lf 4094009373)) (lf 66528037642281) (lf 7527046280379342618640)) (node (node (lf 10671595675) (lf 725157614459142152) (lf 10671595675) (lf 10671595675)) (node (lf 1630279) (lf 882790193923653658) (lf 1630279) (lf 1630279)) (lf 2072701) (lf 7822203197156533583896)) (node (node (lf 161631833489447) (lf 8657453092) (lf 161631833489447) (lf 161631833489447)) (node (lf 122609439662223) (lf 107757106135090) (lf 122609439662223) (lf 122609439662223)) (lf 3440925) (lf 8043537106642709839900))) (node (node (node (lf 22541666230281) (lf 7600833269868454576168) (lf 22541666230281) (lf 22541666230281)) (node (lf 1499191) (lf 882780301137838088) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3309933)) (node (node (lf 46731190542357) (lf 7527172397661583638574) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341883) (lf 882783597793673230) (lf 8523341883) (lf 8523341883)) (lf 1639378441600868428) (lf 6862891440528599253016)) (node (node (lf 86322065875085) (lf 88520081571852) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964745) (lf 891797394118197274) (lf 48933166964745) (lf 48933166964745)) (lf 2105597) (lf 8043600154838469885976)) (node (node (lf 101716168335497) (lf 1157552658723962918) (lf 101716168335497) (lf 101716168335497)) (node (lf 16174948497) (lf 7382646834) (lf 16174948497) (lf 16174948497)) (lf 3326247) (lf 8855274910680699322396))) (node (node (node (lf 1269903) (lf 7379535391378320605224) (lf 1269903) (lf 1269903)) (node (lf 3825655833) (lf 675616913275142156) (lf 3825655833) (lf 3825655833)) (lf 8523604047) (lf 3506553)) (node (node (lf 1252030385236410391) (lf 9150485880549023481910) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 9371806279240076607646) (lf 81369363677204) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 140753663492304) (lf 7895918115857467949080)) (node (node (lf 52228882915343) (lf 88520215904270) (lf 52228882915343) (lf 52228882915343)) (node (lf 8560262142083443769480) (lf 107757106135076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3449251) (lf 7822347312344609701912)) (node (node (lf 7315234853) (lf 141300532330566) (lf 7315234853) (lf 7315234853)) (node (lf 121510330671253) (lf 108859033796678) (lf 121510330671253) (lf 121510330671253)) (lf 3359035) (lf 9372080982320913285148))) (node (node (node (lf 112710479126669) (lf 9150548923247225389096) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622809) (lf 76973062111244) (lf 16711622809) (lf 16711622809)) (lf 1827033) (lf 6346364587667236257808)) (node (node (lf 84628054252200188107194376) (lf 9372062994310682837068) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105529) (lf 1044916484793237524) (lf 2105529) (lf 2105529)) (lf 17114800311) (lf 8043537104443686584344)) (node (node (lf 270361) (lf 88520753037334) (lf 270361) (lf 270361)) (node (lf 121509793800333) (lf 891803990382493734) (lf 121509793800333) (lf 121509793800333)) (lf 3440913) (lf 6420178592157042720796)) (node (node (lf 4228243471) (lf 17247879250) (lf 4228243471) (lf 4228243471)) (lf 8120901719) (lf 3227975) (lf 7379481342685233922078)))) (node (node (node (node (lf 4630585349) (lf 9298059819944828796958) (lf 4630585349) (lf 4630585349)) (node (lf 11879653521) (lf 74774172958728) (lf 11879653521) (lf 11879653521)) (lf 12765570287955625000986) (lf 3318163)) (node (node (lf 44531361898509) (lf 9371864818334892130348) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107373) (lf 747675606824828942) (lf 12685107373) (lf 12685107373)) (lf 136905372803273) (lf 9371720687753653223440)) (node (node (lf 120409073885339) (lf 74772293885960) (lf 120409073885339) (lf 120409073885339)) (node (lf 179226167279687) (lf 84669643391002) (lf 179226167279687) (lf 179226167279687)) (lf 2072797) (lf 9150368770466037219352)) (node (node (lf 12215189671) (lf 141300532297764) (lf 12215189671) (lf 12215189671)) (node (lf 999913480378695822) (lf 107759522054194) (lf 999913480378695822) (lf 999913480378695822)) (lf 3408159) (lf 8043555121041219354652))) (node (node (node (lf 9740205152083120300036) (lf 7379508369780556333096) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 34638307680279) (lf 74774039052296) (lf 34638307680279) (lf 34638307680279)) (lf 14832853149) (lf 3285391)) (node (node (lf 117108525703317) (lf 9150485876150976970798) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523341871) (lf 891790798927478798) (lf 8523341871) (lf 8523341871)) (lf 69826572574799) (lf 8043483061248158040088)) (node (node (lf 103914386137229) (lf 891801246301208588) (lf 103914386137229) (lf 103914386137229)) (node (lf 114912455614661) (lf 84669777985562) (lf 114912455614661) (lf 114912455614661)) (lf 3187075) (lf 7600896311467144855576)) (node (node (lf 1044936280432255142) (lf 108862456250418) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6107619411) (lf 891820483325509700) (lf 6107619411) (lf 6107619411)) (lf 3309867) (lf 8043681221830785957916))) (node (node (node (lf 42332338626565) (lf 8043618178033072422952) (lf 42332338626565) (lf 42332338626565)) (node (lf 8120639541) (lf 76969169682444) (lf 8120639541) (lf 8120639541)) (lf 14967070879) (lf 3375485)) (node (node (lf 100615985504407) (lf 8855419042361449857082) (lf 100615985504407) (lf 100615985504407)) (node (lf 96718788214909369626001440) (lf 81369363791892) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 679987) (lf 9297870665461944008728)) (node (node (lf 86441664369572614550798358) (lf 1157552657113350158) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 181425459019851) (lf 108857154650148) (lf 181425459019851) (lf 181425459019851)) (lf 3383707) (lf 9150512885654113337368)) (node (node (lf 90673421238059478307602444) (lf 141300532625478) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641470487) (lf 7382646858) (lf 52232641470487) (lf 52232641470487)) (lf 3408193) (lf 6715371534432717832222))) (node (node (node (lf 1171471) (lf 7527055302971760164908) (lf 1171471) (lf 1171471)) (node (lf 4228341787) (lf 891789699281633292) (lf 4228341787) (lf 4228341787)) (lf 1810649) (lf 6420169578360718196752)) (node (node (lf 7969714099905612644488) (lf 9372026969911710318676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9445588753034933305504) (lf 882787994900512790) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139654621479094) (lf 9371702677753190219800)) (node (node (lf 1319065) (lf 88520753250326) (lf 1319065) (lf 1319065)) (node (lf 120960239378572) (lf 91266713272358) (lf 120960239378572) (lf 120960239378572)) (lf 3178773) (lf 7526983236581629083676)) (node (node (lf 105015105872015) (lf 630578717038575624) (lf 105015105872015) (lf 105015105872015)) (lf 5973286937) (lf 3162443) (lf 6863008537417445982238)))) (node (node (node (node (lf 2483200005) (lf 8043744273325080887326) (lf 2483200005) (lf 2483200005)) (node (lf 3959857203) (lf 891787497708077064) (lf 3959857203) (lf 3959857203)) (lf 6241869909) (lf 3473761)) (node (node (lf 82209907429036952849072136) (lf 8855392013067104190508) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 747675610851360782) (lf 12685058205) (lf 12685058205)) (lf 136355549880520) (lf 7896125277042280857616)) (node (node (lf 15944730714125) (lf 141296371859464) (lf 15944730714125) (lf 15944730714125)) (node (lf 14362935495) (lf 882790193923768346) (lf 14362935495) (lf 14362935495)) (lf 14093889002892771967038) (lf 7379508360984463310872)) (node (node (lf 31338833174565) (lf 17247649828) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965201) (lf 108858899480626) (lf 7583965201) (lf 7583965201)) (lf 3227941) (lf 6862999529118679597084))) (node (node (node (lf 110512261177481) (lf 8043591156435308150824) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639143) (lf 1044909887723470856) (lf 12416639143) (lf 12416639143)) (lf 14832738461) (lf 3408241)) (node (node (lf 116558702772373) (lf 9298239972726016966702) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819325087) (lf 78072574001166) (lf 12819325087) (lf 12819325087)) (lf 1648379043718479918) (lf 6420178589958019465240)) (node (node (lf 8117414157133615939732) (lf 88520082161676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128107132035271) (lf 91266847391780) (lf 128107132035271) (lf 128107132035271)) (lf 3252619) (lf 7822320290746845429784)) (node (node (lf 3959808045) (lf 8657715250) (lf 3959808045) (lf 3959808045)) (node (lf 102762089264516544363790356) (lf 107759522103364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3457325) (lf 8043735265026314502172))) (node (node (node (lf 42334217674757) (lf 9150485872852442087464) (lf 42334217674757) (lf 42334217674757)) (node (lf 12416639157) (lf 76973061996556) (lf 12416639157) (lf 12416639157)) (lf 14966972575) (lf 3473789)) (node (node (lf 117659959230615) (lf 9372026955618059157562) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564833) (lf 882786895791685652) (lf 1564833) (lf 1564833)) (lf 16980287669) (lf 6641584554839210524696)) (node (node (lf 7010483411371519295630) (lf 88520618442772) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 59928551710789) (lf 7248363556) (lf 59928551710789) (lf 59928551710789)) (lf 3178765) (lf 8043744270026546003992)) (node (node (lf 103365905588364) (lf 141302814277706) (lf 103365905588364) (lf 103365905588364)) (node (lf 14967038151) (lf 7382859858) (lf 14967038151) (lf 14967038151)) (lf 3522881) (lf 7822176178857304195102))) (node (node (node (lf 43433863667727) (lf 9371729710346070769708) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548349) (lf 666610813532012558) (lf 1548349) (lf 1548349)) (lf 1777873) (lf 8043483056850111528976)) (node (node (lf 1269787) (lf 9298276037806919712880) (lf 1269787) (lf 1269787)) (node (lf 1459208065542299652) (lf 882787995303313430) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 2039929) (lf 8855211858086892765208)) (node (node (lf 29140078338053) (lf 84671052791834) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535523139655) (lf 891803991187963942) (lf 44535523139655) (lf 44535523139655)) (lf 3408153) (lf 8043492070646436053020)) (node (node (lf 3288719401) (lf 639585917232857096) (lf 3288719401) (lf 3288719401)) (lf 14564384921) (lf 3293515) (lf 7822257243650597011486)))) (node (node (node (node (lf 13745036271621) (lf 9371927861033094037534) (lf 13745036271621) (lf 13745036271621)) (node (lf 29140480991253) (lf 74774038855688) (lf 29140480991253) (lf 29140480991253)) (lf 6241820749) (lf 3309929)) (node (node (lf 7674638256168252850316) (lf 9298276000423524368428) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564735) (lf 78070828908558) (lf 1564735) (lf 1564735)) (lf 68727060930637) (lf 5829873772398985314328)) (node (node (lf 85837127537679366701088780) (lf 725160913262510092) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166964805) (lf 1044919782925025306) (lf 48933166964805) (lf 48933166964805)) (lf 1056893) (lf 7379517368183718068248)) (node (node (lf 57728185999397) (lf 91262820859937) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027448465) (lf 7248363570) (lf 14027448465) (lf 14027448465)) (lf 3211559) (lf 7379535384781250838556))) (node (node (node (lf 109962438246537) (lf 7896026211044618059816) (lf 109962438246537) (lf 109962438246537)) (node (lf 855785096552431766) (lf 666609713080860684) (lf 855785096552431766) (lf 855785096552431766)) (lf 8523604059) (lf 3252619)) (node (node (lf 1237015) (lf 9371864822732938641460) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 693635709831168020) (lf 17114325175) (lf 17114325175)) (lf 62129856946281) (lf 7379409281792660979736)) (node (node (lf 17044242358287) (lf 1157507577135939598) (lf 17044242358287) (lf 17044242358287)) (node (lf 128106595131529) (lf 5503336484) (lf 128106595131529) (lf 128106595131529)) (lf 3318163) (lf 9150485864056349065240)) (node (node (lf 1417261) (lf 1157533969039278148) (lf 1417261) (lf 1417261)) (node (lf 14564368581) (lf 107759522381892) (lf 14564368581) (lf 14564368581)) (lf 3309875) (lf 9298140883638609985564))) (node (node (node (lf 13758505101) (lf 7822347321140702724136) (lf 13758505101) (lf 13758505101)) (node (lf 12416622761) (lf 891789696731332620) (lf 12416622761) (lf 12416622761)) (lf 1056857) (lf 3383707)) (node (node (lf 13745439023113) (lf 9372081006510169096264) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548449) (lf 81371108818964) (lf 1548449) (lf 1548449)) (lf 16644735156) (lf 7527028270378879615000)) (node (node (lf 8191210140627843072142) (lf 88520618754068) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59929625468941) (lf 7382646820) (lf 59929625468941) (lf 59929625468941)) (lf 3244303) (lf 9372026936926361485336)) (node (node (lf 3288719375) (lf 141302814277714) (lf 3288719375) (lf 3288719375)) (lf 999917878962077846) (lf 3293509) (lf 7379472335485979164702))) (node (node (node (lf 10671497359) (lf 7527172396562072010796) (lf 10671497359) (lf 10671497359)) (node (lf 8389107771) (lf 666610817424326670) (lf 8389107771) (lf 8389107771)) (lf 1712289) (lf 7526983229984559317008)) (node (node (lf 50031738740763) (lf 88520619204628) (lf 50031738740763) (lf 50031738740763)) (node (lf 116561924391109) (lf 1044917583901966358) (lf 116561924391109) (lf 116561924391109)) (lf 2040041) (lf 6862972505321892069400)) (node (node (lf 1368103) (lf 88521021702170) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 1044926379995054118) (lf 43435743043599) (lf 43435743043599)) (lf 3195163) (lf 9371657643955939688476)) (node (node (lf 7583703085) (lf 666607517144612872) (lf 7583703085) (lf 7583703085)) (lf 14564270233) (lf 3490125) (lf 9150422816960100646942))))) (node (node (node (node (node (lf 872488965) (lf 7896107270340352737310) (lf 872488965) (lf 872488965)) (node (lf 16174686383) (lf 882780298319003656) (lf 16174686383) (lf 16174686383)) (lf 52232909905947) (lf 3424599)) (node (node (lf 927837191354318991) (lf 8043699245025388494892) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107757) (lf 693632413443768334) (lf 8389107757) (lf 8389107757)) (lf 62129453998121) (lf 7600833256674315042832)) (node (node (lf 102815008792731) (lf 88519813251080) (lf 102815008792731) (lf 102815008792731)) (node (lf 47834058006599) (lf 891797393312612378) (lf 47834058006599) (lf 47834058006599)) (lf 1711438235534458940) (lf 7895990173451506008088)) (node (node (lf 161631833538599) (lf 17247387684) (lf 161631833538599) (lf 161631833538599)) (node (lf 122059751022790) (lf 107757643006002) (lf 122059751022790) (lf 122059751022790)) (lf 3473693) (lf 9371702679952213475356))) (node (node (node (lf 40133852274697) (lf 6641611585233067819048) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772796951) (lf 891787498513547272) (lf 31339772796951) (lf 31339772796951)) (lf 8389369885) (lf 3342701)) (node (node (lf 46732801155093) (lf 7822320302841473335342) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309039) (lf 891790797048430606) (lf 4228309039) (lf 4228309039)) (lf 1639378441600868396) (lf 7379400274593406222360)) (node (node (lf 103914386186389) (lf 141296639705100) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259986953) (lf 84667898871834) (lf 57729259986953) (lf 57729259986953)) (lf 2105593) (lf 9150404799263056248856)) (node (node (lf 128105521160359) (lf 141298385125414) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618231379) (lf 127550597431346) (lf 50033618231379) (lf 50033618231379)) (lf 3162411) (lf 9150422815860589019164))) (node (node (node (lf 10335928460) (lf 7600896320263237877800) (lf 10335928460) (lf 10335928460)) (node (lf 8120639543) (lf 675616915422625804) (lf 8120639543) (lf 8120639543)) (lf 8523603999) (lf 3539321)) (node (node (lf 1252047977422454807) (lf 7896107285733515526202) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 516153) (lf 747678905359712276) (lf 516153) (lf 516153)) (lf 140753663295664) (lf 8043492068447412797464)) (node (node (lf 52231030431771) (lf 1157533965415399438) (lf 52231030431771) (lf 52231030431771)) (node (lf 8560262142083443753096) (lf 107757643005988) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3482023) (lf 7896134288639582126104)) (node (node (lf 7315365933) (lf 108862456348742) (lf 7315365933) (lf 7315365933)) (node (lf 14295802005) (lf 108859034009670) (lf 14295802005) (lf 14295802005)) (lf 3506491) (lf 6346436652957855711262))) (node (node (node (lf 112711552868493) (lf 9372026945722454507560) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 76973196328972) (lf 1531963) (lf 1531963)) (lf 1827025) (lf 7526956208386795044880)) (node (node (lf 84122774184073) (lf 9372081008709192351820) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450145) (lf 693636809342795798) (lf 1450145) (lf 1450145)) (lf 16711868599) (lf 8855193843688383250456)) (node (node (lf 270353) (lf 82472029798422) (lf 270353) (lf 270353)) (node (lf 120960239378628) (lf 91264431570982) (lf 120960239378628) (lf 120960239378628)) (lf 3457297) (lf 6641539521041959993372)) (node (node (lf 7449468943) (lf 141302814310504) (lf 7449468943) (lf 7449468943)) (lf 5973401625) (lf 3293511) (lf 6862999530218191224862)))) (node (node (node (node (lf 1409392645) (lf 7600977379558972555294) (lf 1409392645) (lf 1409392645)) (node (lf 16174686377) (lf 747672308289945608) (lf 16174686377) (lf 16174686377)) (lf 12765570287955624935450) (lf 3375457)) (node (node (lf 26939175854089) (lf 8855364991469339918380) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107357) (lf 7305658328797149446158) (lf 12685107357) (lf 12685107357)) (lf 136905372803241) (lf 7527055287578597376016)) (node (node (lf 14698143899) (lf 88519813513224) (lf 14698143899) (lf 14698143899)) (node (lf 179226167328839) (lf 84669777608730) (lf 179226167328839) (lf 179226167328839)) (lf 2072765) (lf 9297942723055982067736)) (node (node (lf 12215238823) (lf 10805133348) (lf 12215238823) (lf 12215238823)) (node (lf 5436465169) (lf 108856617779250) (lf 5436465169) (lf 5436465169)) (lf 3473695) (lf 9371720694350722990108))) (node (node (node (lf 9740205152083657170948) (lf 7600869298665473605672) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 30239992635415) (lf 1044909887320637448) (lf 30239992635415) (lf 30239992635415)) (lf 14832804045) (lf 3309935)) (node (node (lf 117110136316053) (lf 8855355985369596788782) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341855) (lf 78070829105166) (lf 8523341855) (lf 8523341855)) (lf 69826572574767) (lf 9371648634557661675544)) (node (node (lf 121506572181645) (lf 88520081883148) (lf 121506572181645) (lf 121506572181645)) (node (lf 119310502125765) (lf 91262820859940) (lf 119310502125765) (lf 119310502125765)) (lf 3195139) (lf 7896044216647034552344)) (node (node (lf 1044936279962468488) (lf 10805133362) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1522266157846528083) (lf 891820483862380612) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3326251) (lf 9371846795140289593372))) (node (node (node (lf 24740957921293) (lf 7600959370658021179432) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541145) (lf 882782497342259212) (lf 3825541145) (lf 3825541145)) (lf 14967038159) (lf 3391869)) (node (node (lf 118209782161559) (lf 9150566947541339553850) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 1044916484390141972) (lf 1564861) (lf 1564861)) (lf 16980582613) (lf 9371657641756916432920)) (node (node (lf 86441664369572614550798350) (lf 88520216379406) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1679437) (lf 108858899480612) (lf 1679437) (lf 1679437)) (lf 3178761) (lf 9298086838244058185752)) (node (node (lf 103365905588364) (lf 10805198922) (lf 103365905588364) (lf 103365905588364)) (node (lf 47834326425623) (lf 7382859850) (lf 47834326425623) (lf 47834326425623)) (lf 3440961) (lf 6862945487022662680606))) (node (node (node (lf 25840603766799) (lf 7600842279266732589100) (lf 25840603766799) (lf 25840603766799)) (node (lf 3959840795) (lf 76971317477388) (lf 3959840795) (lf 3959840795)) (lf 1810641) (lf 6862891436130552741904)) (node (node (lf 7969822190145161576596) (lf 9372026971011221946454) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1613893) (lf 82468338548758) (lf 1613893) (lf 1613893)) (lf 16644751542) (lf 6420241640352802766872)) (node (node (lf 1319057) (lf 88520753266710) (lf 1319057) (lf 1319057)) (node (lf 120960037978252) (lf 91266847490086) (lf 120960037978252) (lf 120960037978252)) (lf 3211543) (lf 7600770212876601507868)) (node (node (lf 855780697969049742) (lf 630578717978099720) (lf 855780697969049742) (lf 855780697969049742)) (lf 8120901657) (lf 3195211) (lf 8043600158137004769310)))) (node (node (node (node (lf 4630683653) (lf 8855419026968287068190) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 74771757154312) (lf 3959873587) (lf 3959873587)) (lf 6241869901) (lf 3490145)) (node (node (lf 82209907429036952849055752) (lf 9371900847131911159852) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 882783596854001678) (lf 16980091061) (lf 16980091061)) (lf 136355549880488) (lf 9371864802941729341456)) (node (node (lf 51129237069845) (lf 141296371875848) (lf 51129237069845) (lf 51129237069845)) (node (lf 14362984647) (lf 891797393312727066) (lf 14362984647) (lf 14362984647)) (lf 14093889002892771967038) (lf 7600869289869380583448)) (node (node (lf 22542605918217) (lf 141302814277668) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448525) (lf 108859033698354) (lf 14027448525) (lf 14027448525)) (lf 3309861) (lf 8043591149838238384156))) (node (node (node (lf 110512261243017) (lf 7379517376979811090472) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015642742935) (lf 74774173548552) (lf 105015642742935) (lf 105015642742935)) (lf 16980353181) (lf 3457393)) (node (node (lf 116560313385109) (lf 7379517383576880857140) (lf 116560313385109) (lf 116560313385109)) (node (lf 17114325179) (lf 78072708218894) (lf 17114325179) (lf 17114325179)) (lf 13503584177088541343790) (lf 6641539518842936737816)) (node (node (lf 8117414157133615939724) (lf 141296640294924) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128106595147913) (lf 107756703334436) (lf 128106595147913) (lf 128106595147913)) (lf 3260675) (lf 7896107267041817853976)) (node (node (lf 19998818348) (lf 141302814277682) (lf 19998818348) (lf 19998818348)) (node (lf 12544200349672429731860) (lf 1044942872669470788) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3506477) (lf 9371900838335818137628))) (node (node (node (lf 42334217805837) (lf 9298059825442386935848) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 747674507313201164) (lf 12416639145) (lf 12416639145)) (lf 17114587295) (lf 3506557)) (node (node (lf 963870386419859607) (lf 9371864833728054919240) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105535) (lf 882786896328556564) (lf 2105535) (lf 2105535)) (lf 16913465556) (lf 6715371531134182948888)) (node (node (lf 8191075032088930599054) (lf 141297176576020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 42336231399437) (lf 7382581284) (lf 42336231399437) (lf 42336231399437)) (lf 3244301) (lf 9150548914451132366872)) (node (node (lf 12617883788) (lf 10805411914) (lf 12617883788) (lf 12617883788)) (lf 122609976533143) (lf 3547567) (lf 8043537107742221467678))) (node (node (node (lf 1215997190170869775) (lf 7527109346167288709164) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 4094124085) (lf 7305577264003856629774) (lf 4094124085) (lf 4094124085)) (lf 2105561) (lf 9371648630159615164432)) (node (node (lf 32437673631771) (lf 9372063014101892137072) (lf 32437673631771) (lf 32437673631771)) (node (lf 1459212463588810756) (lf 882787995840184342) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1693423836756377656) (lf 9371720692151699734552)) (node (node (lf 1315075283132653572) (lf 88521021407258) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 44535523139599) (lf 891803993067012134) (lf 44535523139599) (lf 44535523139599)) (lf 3424537) (lf 8855148809891132719132)) (node (node (lf 3288719377) (lf 639585919380340744) (lf 3288719377) (lf 3288719377)) (lf 14564368585) (lf 3342667) (lf 7896044219945569435678)))) (node (node (node (node (lf 22541129293829) (lf 9372026940224896368670) (lf 22541129293829) (lf 22541129293829)) (node (lf 93089501971846011145191444) (lf 74774173073416) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8389369941) (lf 3342697)) (node (node (lf 7674638256168252833928) (lf 9372062976718496792620) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341815) (lf 1044913185855258638) (lf 4228341815) (lf 4228341815)) (lf 68727060930605) (lf 6198808653873847435288)) (node (node (lf 85837127663781805736280084) (lf 1157506477490077708) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 84669643505690) (lf 57729259987013) (lf 57729259987013)) (lf 1056889) (lf 7600878297068635340824)) (node (node (lf 57727112224777) (lf 91268122558502) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432137) (lf 7382581298) (lf 14027432137) (lf 14027432137)) (lf 3227943) (lf 7527109337371195686940))) (node (node (node (lf 109962438312073) (lf 8043600163634562908200) (lf 109962438312073) (lf 109962438312073)) (node (lf 1515577) (lf 666609714020384780) (lf 1515577) (lf 1515577)) (lf 6376087583) (lf 3408249)) (node (node (lf 30238650343447) (lf 9372026952319524274228) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 693635711978651668) (lf 12819226783) (lf 12819226783)) (lf 62129722499121) (lf 7526983234382605828120)) (node (node (lf 34636696870935) (lf 725164211931660302) (lf 34636696870935) (lf 34636696870935)) (node (lf 128107132035209) (lf 127550328553508) (lf 128107132035209) (lf 128107132035209)) (lf 3326211) (lf 9298059816646293913624)) (node (node (lf 7315267629) (lf 107762944720964) (lf 7315267629) (lf 7315267629)) (node (lf 119311307415701) (lf 108857154682950) (lf 119311307415701) (lf 119311307415701)) (lf 3391797) (lf 9371927859933582409756))) (node (node (node (lf 11611119757) (lf 9150512894450206359592) (lf 11611119757) (lf 11611119757)) (node (lf 12416622745) (lf 76970780409868) (lf 12416622745) (lf 12416622745)) (lf 729121) (lf 3506559)) (node (node (lf 48929945329673) (lf 9150666036628746534988) (lf 48929945329673) (lf 48929945329673)) (node (lf 2105533) (lf 1044916484390404116) (lf 2105533) (lf 2105533)) (lf 16913170612) (lf 7600815246673852039192)) (node (node (lf 1318945) (lf 88520618819604) (lf 1318945) (lf 1318945)) (node (lf 100344237589254090412032012) (lf 127550731649060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3293455) (lf 9372062965723380514840)) (node (node (lf 7449485359) (lf 7248429089) (lf 7449485359) (lf 7449485359)) (lf 1777753) (lf 3342661) (lf 7527046288075924013086))) (node (node (node (lf 11745239183) (lf 8855337969871575646252) (lf 11745239183) (lf 11745239183)) (node (lf 4094074925) (lf 666610817558544398) (lf 4094074925) (lf 4094074925)) (lf 9445732885817342951584) (lf 8043492064049366286352)) (node (node (lf 1270046982769180699) (lf 88521021857818) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 13691846853) (lf 1044917583902031894) (lf 13691846853) (lf 13691846853)) (lf 2089213) (lf 7379481339386699038744)) (node (node (lf 30239724216359) (lf 141298384551972) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556239) (lf 91266713534502) (lf 61028197556239) (lf 61028197556239)) (lf 3277083) (lf 6420223628153316507676)) (node (node (lf 3288670225) (lf 675614716399370248) (lf 3288670225) (lf 3288670225)) (lf 16711884953) (lf 3342675) (lf 9297996769550045495326))))) (node (node (node (node (node (lf 1409359877) (lf 8043681222930297585694) (lf 1409359877) (lf 1409359877)) (node (lf 11879686313) (lf 74771757039624) (lf 11879686313) (lf 11879686313)) (lf 52232909840411) (lf 3359067)) (node (node (lf 1187857) (lf 8855355984270085161004) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 78068681310222) (lf 8389107741) (lf 8389107741)) (lf 66527500509225) (lf 7895981161854204739600)) (node (node (lf 12550643867) (lf 1157532865501102088) (lf 12550643867) (lf 12550643867)) (node (lf 1468220762757857351) (lf 84667898560538) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1711438235534327868) (lf 8043564126041450856472)) (node (node (lf 100617059377319) (lf 107762944606244) (lf 100617059377319) (lf 100617059377319)) (node (lf 999913480378695822) (lf 1044942872669356082) (lf 999913480378695822) (lf 999913480378695822)) (lf 3490077) (lf 7527046286976412385308))) (node (node (node (lf 40134926016521) (lf 6715398561528040243240) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772698647) (lf 891787500392595464) (lf 31339772698647) (lf 31339772698647)) (lf 14832853205) (lf 3211631)) (node (node (lf 10182836931263069331460) (lf 7896107279136445759534) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4228309023) (lf 8560181040999756775438) (lf 4228309023) (lf 4228309023)) (lf 1639371844329504812) (lf 7526974227183351070744)) (node (node (lf 121506572230805) (lf 88520081686540) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259970569) (lf 1044919782925287450) (lf 57729259970569) (lf 57729259970569)) (lf 2105585) (lf 9371765728147973521432)) (node (node (lf 128104447402121) (lf 141298385141798) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839167571) (lf 127550731649074) (lf 5839167571) (lf 5839167571)) (lf 3195179) (lf 9297996768450533867548))) (node (node (node (lf 1155085) (lf 7822257249148155150376) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 693631311784656908) (lf 3825639465) (lf 3825639465)) (lf 14967070935) (lf 3187075)) (node (node (lf 1252047979033067543) (lf 8043699252721969889338) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1056829) (lf 747678907507195924) (lf 1056829) (lf 1056829)) (lf 1153054011328954544) (lf 8855148807692109463576)) (node (node (lf 34636696838159) (lf 88520216100878) (lf 34636696838159) (lf 34636696838159)) (node (lf 181424653697099) (lf 107759387836452) (lf 181424653697099) (lf 181424653697099)) (lf 3514795) (lf 8043708241229526974488)) (node (node (lf 7315234829) (lf 1157552660871446598) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 127550328815690) (lf 1761367) (lf 1761367)) (lf 3350935) (lf 6420223629252828135454))) (node (node (node (lf 112711552966797) (lf 9372062974519473537064) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124059) (lf 882782498282045452) (lf 4094124059) (lf 4094124059)) (lf 2105567) (lf 5829873768000938803216)) (node (node (lf 119307280507029) (lf 9298239990318203011150) (lf 119307280507029) (lf 119307280507029)) (node (lf 2105521) (lf 82466727821334) (lf 2105521) (lf 2105521)) (lf 17047683286) (lf 9150341748868272947224)) (node (node (lf 1319071) (lf 1044923634303172630) (lf 1319071) (lf 1319071)) (node (lf 990906280989720716) (lf 91264968441894) (lf 990906280989720716) (lf 990906280989720716)) (lf 3490065) (lf 6862900449926877265948)) (node (node (lf 61026049777679) (lf 141302814326888) (lf 61026049777679) (lf 61026049777679)) (lf 8120901717) (lf 3342663) (lf 7379508364282998194206)))) (node (node (node (node (lf 2483134469) (lf 8043699237328807100446) (lf 2483134469) (lf 2483134469)) (node (lf 32439284441139) (lf 747672310437429256) (lf 32439284441139) (lf 32439284441139)) (lf 122060556427418) (lf 3408225)) (node (node (lf 44531361898505) (lf 9298086849239174463532) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091067) (lf 747675608435441678) (lf 16980091067) (lf 16980091067)) (lf 132506789159081) (lf 8043618164838932889616)) (node (node (lf 981886983952629915) (lf 74775448403976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 118211393167559) (lf 747682203894595610) (lf 118211393167559) (lf 118211393167559)) (lf 2089087) (lf 9371729699350954491928)) (node (node (lf 1384489) (lf 17247584292) (lf 1384489) (lf 1384489)) (node (lf 5436448841) (lf 108857154650162) (lf 5436448841) (lf 5436448841)) (lf 3522847) (lf 7527055294175667142684))) (node (node (node (lf 92919001391241) (lf 7822230227550390878248) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638307581975) (lf 74774039117832) (lf 34638307581975) (lf 34638307581975)) (lf 14832803997) (lf 3342703)) (node (node (lf 117110136348821) (lf 8855364992568851546158) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325111) (lf 78072573935630) (lf 12819325111) (lf 12819325111)) (lf 62129856700463) (lf 6198817661073102192664)) (node (node (lf 121508719730837) (lf 88520081948684) (lf 121508719730837) (lf 121508719730837)) (node (lf 128106595147973) (lf 891803990382395428) (lf 128106595147973) (lf 128106595147973)) (lf 3219847) (lf 8043618169236979400728)) (node (node (lf 8560118009301034123400) (lf 17247584306) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1744981) (lf 891820485741428804) (lf 1744981) (lf 1744981)) (lf 3391789) (lf 7600977378459460927516))) (node (node (node (lf 42333143965709) (lf 7822320299542938452008) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639529) (lf 891789696731217932) (lf 8120639529) (lf 8120639529)) (lf 14967038111) (lf 3416479)) (node (node (lf 100066162573463) (lf 9298140900131284402234) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564857) (lf 81371108622356) (lf 1564857) (lf 1564857)) (lf 16980582581) (lf 6346436649659320827928)) (node (node (lf 86441664369572614550765582) (lf 141296774529038) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535388921925) (lf 5503533092) (lf 44535388921925) (lf 44535388921925)) (lf 3211529) (lf 9371873814539030609944)) (node (node (lf 12617908397) (lf 17247649866) (lf 12617908397) (lf 12617908397)) (node (lf 12617996333166656897046) (lf 127550597431378) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3473729) (lf 7379454321087469649950))) (node (node (node (lf 43432789811215) (lf 8855220876281263800364) (lf 43432789811215) (lf 43432789811215)) (node (lf 11584834534455804051482) (lf 76973062373388) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 2105565) (lf 7600761199080276983824)) (node (node (lf 7969822190145161576584) (lf 9372026973210245202010) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 82470620250134) (lf 46734412161093) (lf 46734412161093)) (lf 139654621479094) (lf 7379472332187444281368)) (node (node (lf 29140078370853) (lf 88521021095962) (lf 29140078370853) (lf 29140078370853)) (node (lf 990906280989720716) (lf 882796791933206566) (lf 990906280989720716) (lf 990906280989720716)) (lf 3227927) (lf 7822131141761518780444)) (node (node (lf 104465417232526) (lf 7231754255613330292744) (lf 104465417232526) (lf 104465417232526)) (lf 14564384981) (lf 3244363) (lf 7379535385880762466334)))) (node (node (node (node (lf 4630814725) (lf 9150566932148176764958) (lf 4630814725) (lf 4630814725)) (node (lf 1378133375436881971) (lf 74772294025224) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 8389369947) (lf 3514795)) (node (node (lf 79724190736521) (lf 9150666019036560490540) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 891790796242960398) (lf 12684992669) (lf 12684992669)) (lf 131957033337000) (lf 9372026932528314974224)) (node (node (lf 51129237069837) (lf 725157614727577612) (lf 51129237069837) (lf 51129237069837)) (node (lf 1646665) (lf 84667361804314) (lf 1646665) (lf 1646665)) (lf 2105473) (lf 7896017195049270280216)) (node (node (lf 57727112241189) (lf 17247862820) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448521) (lf 5503533106) (lf 14027448521) (lf 14027448521)) (lf 3326245) (lf 6863008536317934354460))) (node (node (node (lf 92369178460297) (lf 7600878305864728363048) (lf 92369178460297) (lf 92369178460297)) (node (lf 12819292327) (lf 639588116256112652) (lf 12819292327) (lf 12819292327)) (lf 1826911) (lf 3482023)) (node (node (lf 116560313417877) (lf 8043618184630142189620) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819292335) (lf 78072708431886) (lf 12819292335) (lf 12819292335)) (lf 1648386740299874350) (lf 6715326495137909162008)) (node (node (lf 8117414157133615890572) (lf 88520082178060) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128107132035269) (lf 108856349179940) (lf 128107132035269) (lf 128107132035269)) (lf 3285391) (lf 8043681219631762702360)) (node (node (lf 19998916652) (lf 10805411890) (lf 19998916652) (lf 19998916652)) (node (lf 12544200348022960848916) (lf 107759387951172) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3195187) (lf 8855419025868775440412))) (node (node (node (lf 9887797121270329483268) (lf 9371846801737359360040) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416639129) (lf 747674509460684812) (lf 12416639129) (lf 12416639129)) (lf 761945) (lf 3539325)) (node (node (lf 117659959279767) (lf 9150548940839411433544) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548473) (lf 891794095583313940) (lf 1548473) (lf 1548473)) (lf 16913465524) (lf 6862945483724127797272)) (node (node (lf 8191210140627843104918) (lf 88520618557460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 59928551710733) (lf 127550328815652) (lf 59928551710733) (lf 59928551710733)) (lf 3293453) (lf 9371909843336049639448)) (node (node (lf 103365905588364) (lf 17247879242) (lf 103365905588364) (lf 103365905588364)) (lf 14967038103) (lf 3178821) (lf 9150341752166807830558))) (node (node (node (lf 1216014783430656015) (lf 8043618180232095678508) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094124077) (lf 666610815679496206) (lf 4094124077) (lf 4094124077)) (lf 1777825) (lf 6346391609265000529936)) (node (node (lf 50029859676187) (lf 9372081028500401651824) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463857246212) (lf 891795195094941718) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 13872528070709319761976) (lf 6641611576436974796824)) (node (node (lf 1315079681179164676) (lf 141297579540506) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 52232104534087) (lf 91264968638502) (lf 52232104534087) (lf 52232104534087)) (lf 3490073) (lf 9150296715071022415900)) (node (node (lf 3288703017) (lf 639585921125171208) (lf 3288703017) (lf 3288703017)) (lf 14564368537) (lf 3391821) (lf 8043618172535514284062)))) (node (node (node (node (lf 40133315338245) (lf 9372080983420424912926) (lf 40133315338245) (lf 40133315338245)) (node (lf 11363464596172608667668) (lf 882780298721918984) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241820701) (lf 3178861)) (node (node (lf 1220629) (lf 9372080991117006307372) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 78072573739022) (lf 4228341807) (lf 4228341807)) (lf 62129722466349) (lf 6346382606463792283672)) (node (node (lf 85837127663781805736280076) (lf 1157507577001721868) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 84669777723418) (lf 40136939708425) (lf 40136939708425)) (lf 1056881) (lf 7822239225953552613400)) (node (node (lf 97318121824393) (lf 1157532867514368038) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432081) (lf 127550328815666) (lf 14027432081) (lf 14027432081)) (lf 3260711) (lf 7822257242551085383708))) (node (node (node (lf 1171597) (lf 9150404808059149271080) (lf 1171597) (lf 1171597)) (node (lf 3825655861) (lf 7231790286609372577804) (lf 3825655861) (lf 3825655861)) (lf 8523604055) (lf 3424633)) (node (node (lf 47830836387863) (lf 7379535399074901999670) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 81367216193556) (lf 17114325167) (lf 17114325167)) (lf 111225898279995991730552880) (lf 7600770210677578252312)) (node (node (lf 52228882915351) (lf 88520215789582) (lf 52228882915351) (lf 52228882915351)) (node (lf 8560262142083443769540) (lf 7248166948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 3350935) (lf 9371846792941266337816)) (node (node (lf 4094009381) (lf 1157552660737228868) (lf 4094009381) (lf 4094009381)) (node (lf 14564368533) (lf 1044943972181098566) (lf 14564368533) (lf 14564368533)) (lf 3424565) (lf 9372026939125384740892))) (node (node (node (lf 13758603405) (lf 7896161319033439420456) (lf 13758603405) (lf 13758603405)) (node (lf 12416524441) (lf 76971317280780) (lf 12416524441) (lf 12416524441)) (lf 106390194915959185433296928) (lf 3539327)) (node (node (lf 84628054252200188107210772) (lf 9372026965513663807564) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515697) (lf 81371108884500) (lf 1515697) (lf 1515697)) (lf 138555109834932) (lf 7822176175558769311768)) (node (node (lf 270367) (lf 141297177165844) (lf 270367) (lf 270367)) (node (lf 100344827939109294114897932) (lf 7382859812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3375377) (lf 6198817663272125448220)) (node (node (lf 3154436111) (lf 8657928274) (lf 3154436111) (lf 3154436111)) (lf 5973401685) (lf 3162439) (lf 7600833264370896437278))) (node (node (node (lf 113811198713999) (lf 9298059827641410191404) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074909) (lf 675618012786769934) (lf 4094074909) (lf 4094074909)) (lf 1908841) (lf 6420241635954756255760)) (node (node (lf 1270064574955225115) (lf 17247862817) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 14228717765) (lf 82470620512278) (lf 14228717765) (lf 14228717765)) (lf 16980336827) (lf 7527055291976643887128)) (node (node (lf 1324087980348211239) (lf 3355738145) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 61028197523471) (lf 91266847752230) (lf 61028197523471) (lf 61028197523471)) (lf 3375389) (lf 7379454319987958022172)) (node (node (lf 7583703057) (lf 693629112761401352) (lf 7583703057) (lf 7583703057)) (lf 1794139) (lf 3391829) (lf 9371783745845017919518))))) (node (node (node (node (node (lf 2483101701) (lf 9150485867354883948574) (lf 2483101701) (lf 2483101701)) (node (lf 16174686381) (lf 74772293910536) (lf 16174686381) (lf 16174686381)) (lf 50033349713947) (lf 3539291)) (node (node (lf 9346855575561) (lf 9150503889449974857772) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 78070828793870) (lf 12685107381) (lf 12685107381)) (lf 1621357445551554600) (lf 8043555114444149587984)) (node (node (lf 14698127515) (lf 1157533965012746248) (lf 14698127515) (lf 14698127515)) (node (lf 179225630408775) (lf 1044919782924910618) (lf 179225630408775) (lf 179225630408775)) (lf 14020102025498287898684) (lf 8855220865286147522584)) (node (node (lf 11678318759) (lf 141300398063652) (lf 11678318759) (lf 11678318759)) (node (lf 122059751022734) (lf 107759387836466) (lf 122059751022734) (lf 122059751022734)) (lf 3359007) (lf 7600833263271384809500))) (node (node (node (lf 9740061028098951421956) (lf 9150368779262130241576) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 34638307680295) (lf 74772294221832) (lf 34638307680295) (lf 34638307680295)) (lf 14832853197) (lf 3244399)) (node (node (lf 99516339658901) (lf 8043681231726390607918) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341879) (lf 891790798793261070) (lf 8523341879) (lf 8523341879)) (lf 1639378441399271468) (lf 7600761203478323494936)) (node (node (lf 121506572230797) (lf 76974471397388) (lf 121506572230797) (lf 121506572230797)) (node (lf 99135754527527676485861384) (lf 84669643767834) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 3162371) (lf 7379535382582227583000)) (node (node (lf 828759099802173576) (lf 107762944606258) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6107603027) (lf 7382859826) (lf 6107603027) (lf 6107603027)) (lf 3244331) (lf 9371783744745506291740))) (node (node (node (lf 15944059559941) (lf 7896044225443127574568) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825639449) (lf 693631313932140556) (lf 3825639449) (lf 3825639449)) (lf 14967070927) (lf 3219847)) (node (node (lf 1252047979033116695) (lf 8043735281518988918842) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 466993) (lf 81368826920980) (lf 466993) (lf 466993)) (lf 1153054011328954544) (lf 9150296712871999160344)) (node (node (lf 52228882882575) (lf 88520216166414) (lf 52228882882575) (lf 52228882882575)) (node (lf 181425459003467) (lf 107759522054180) (lf 181425459003467) (lf 181425459003467)) (lf 3547567) (lf 8855364980474223640600)) (node (node (lf 59926403915789) (lf 141300532609094) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587159) (lf 7248429130) (lf 48934106587159) (lf 48934106587159)) (lf 3375425) (lf 6641584558137745408030))) (node (node (node (lf 918828892453732493) (lf 9372080988917983051816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228341811) (lf 891789697536802828) (lf 4228341811) (lf 4228341811)) (lf 1826977) (lf 6346382602065745772560)) (node (node (lf 6789122479188201341064) (lf 9372081009808703979598) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2105505) (lf 82468875304982) (lf 2105505) (lf 2105505)) (lf 17047683254) (lf 9297915701458217795608)) (node (node (lf 1319069) (lf 1157552657650221078) (lf 1319069) (lf 1319069)) (node (lf 114362968211596) (lf 1044926379994791974) (lf 114362968211596) (lf 114362968211596)) (lf 3522833) (lf 7379409283991684235292)) (node (node (lf 97318524477583) (lf 17247879276) (lf 97318524477583) (lf 97318524477583)) (lf 5973385241) (lf 3539273) (lf 8043591150937750011934)))) (node (node (node (node (lf 4630618117) (lf 8043735266125826129950) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 882780298319118344) (lf 3691421747) (lf 3691421747)) (lf 1810525) (lf 3440993)) (node (node (lf 82209907429036952849072140) (lf 9371873825534146887724) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 747675608972312590) (lf 12685058221) (lf 12685058221)) (lf 136904835670185) (lf 7600977371862391160848)) (node (node (lf 1286173) (lf 1157552656710696968) (lf 1286173) (lf 1286173)) (node (lf 13826064583) (lf 747682206042079258) (lf 13826064583) (lf 13826064583)) (lf 1720445434923302974) (lf 6715425574329711493144)) (node (node (lf 26940786663461) (lf 10805198884) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416017) (lf 1044943972181000242) (lf 5436416017) (lf 5436416017)) (lf 3178789) (lf 7600842270470639566876))) (node (node (node (lf 110511187435657) (lf 7896017203845363302440) (lf 110511187435657) (lf 110511187435657)) (node (lf 11437260579666835947542) (lf 74774173335560) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16980353229) (lf 3375473)) (node (node (lf 98966516727957) (lf 9298086850338686091310) (lf 98966516727957) (lf 98966516727957)) (node (lf 12819325103) (lf 1044913185855520782) (lf 12819325103) (lf 12819325103)) (lf 69826438094895) (lf 6346391613663047041048)) (node (node (lf 8117288054694580748428) (lf 141296640081932) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 110514274869385) (lf 91264968343588) (lf 110514274869385) (lf 110514274869385)) (lf 3227907) (lf 7600959361861928157208)) (node (node (lf 1044936280432255112) (lf 5503336481) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 46734814781461) (lf 107757643055172) (lf 46734814781461) (lf 46734814781461)) (lf 3440941) (lf 8043699236229295472668))) (node (node (node (lf 42334217707533) (lf 7896107275837910876200) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639513) (lf 76971317166092) (lf 8120639513) (lf 8120639513)) (lf 17114587343) (lf 3441021)) (node (node (lf 117658348617879) (lf 9371927876426256826426) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564849) (lf 81371242840084) (lf 1564849) (lf 1564849)) (lf 16711852213) (lf 6420223625954293252120)) (node (node (lf 87421577519247) (lf 1157509776561881108) (lf 87421577519247) (lf 87421577519247)) (node (lf 59928820162635) (lf 127550328750116) (lf 59928820162635) (lf 59928820162635)) (lf 3326217) (lf 7896161310237346398232)) (node (node (lf 11812577420) (lf 127554154201162) (lf 11812577420) (lf 11812577420)) (node (lf 14564384967) (lf 127550731649106) (lf 14564384967) (lf 14564384967)) (lf 3506497) (lf 7527028273677414498334))) (node (node (node (lf 43433863553039) (lf 9297942734051098345516) (lf 43433863553039) (lf 43433863553039)) (node (lf 104466222637210) (lf 76973196591116) (lf 104466222637210) (lf 104466222637210)) (lf 1810593) (lf 7895909104260166680592)) (node (node (lf 7969822190145161560200) (lf 9372081016405773746266) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 42336097181701) (lf 82470754467862) (lf 42336097181701) (lf 42336097181701)) (lf 17047404726) (lf 7527046284777389129752)) (node (node (lf 24741763391493) (lf 84665751052314) (lf 24741763391493) (lf 24741763391493)) (node (lf 1695823) (lf 891803990651093030) (lf 1695823) (lf 1695823)) (lf 3277079) (lf 7895918118056491204636)) (node (node (lf 3288719405) (lf 630578720125583368) (lf 3288719405) (lf 3288719405)) (lf 14564384969) (lf 3260747) (lf 7527109338470707314718)))) (node (node (node (node (lf 1122313) (lf 9298140884738121613342) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1044909887320375304) (lf 1482805) (lf 1482805)) (lf 6241869853) (lf 3539297)) (node (node (lf 114908697043081) (lf 9372026947921477763116) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091037) (lf 78070292037646) (lf 16980091037) (lf 16980091037)) (lf 136355079848104) (lf 9372080975723843518480)) (node (node (lf 85835946946058649289785356) (lf 1157503178955145228) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 44535120453701) (lf 84667898675226) (lf 44535120453701) (lf 44535120453701)) (lf 1056895) (lf 6863008534118911098904)) (node (node (lf 57727112241161) (lf 17247879204) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 127550328750130) (lf 16174948559) (lf 16174948559)) (lf 3162407) (lf 8043600157037493141532))) (node (node (node (lf 109961364504713) (lf 7822239234749645635624) (lf 109961364504713) (lf 109961364504713)) (node (lf 12282290327) (lf 639588118403596300) (lf 12282290327) (lf 12282290327)) (lf 6376087639) (lf 3506545)) (node (node (lf 954862087519273109) (lf 7896107282434980642868) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292319) (lf 693635708891643924) (lf 12819292319) (lf 12819292319)) (lf 1974385) (lf 6862900447727854010392)) (node (node (lf 1302559) (lf 141296640311308) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 4966465572) (lf 128107668906181) (lf 128107668906181)) (lf 3293443) (lf 8855337958876459368472)) (node (node (lf 19998916654) (lf 17247862834) (lf 19998916654) (lf 19998916654)) (node (lf 12544200349672429617172) (lf 107759522168900) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3277107) (lf 9150566931048665137180))) (node (node (node (lf 9887797121271134789636) (lf 9371864816135868874792) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16711622839) (lf 882782497342373900) (lf 16711622839) (lf 16711622839)) (lf 1056861) (lf 3359103)) (node (node (lf 1253401) (lf 9372026963314640552008) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 81369363988500) (lf 1548465) (lf 1548465)) (lf 138555109834932) (lf 7379454317788934766616)) (node (node (lf 8191210140627843104910) (lf 1157532866306408468) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 59928551661581) (lf 7248429092) (lf 59928551661581) (lf 59928551661581)) (lf 3211535) (lf 9371927857734559154200)) (node (node (lf 1433647) (lf 127554154201170) (lf 1433647) (lf 1433647)) (lf 14430036119) (lf 3227973) (lf 6862963501421172195358))) (node (node (node (lf 1216014783430770703) (lf 8855274919476792344620) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094124061) (lf 8559955861018387841038) (lf 4094124061) (lf 4094124061)) (lf 2105553) (lf 6862900443329807499280)) (node (node (lf 50031738724379) (lf 9372081032898448162936) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747322053) (lf 82468875616278) (lf 117111747322053) (lf 117111747322053)) (lf 13872528070709319761976) (lf 6715398552731947221016)) (node (node (lf 1315079681447600132) (lf 88521021685786) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 61028197556295) (lf 91266847686694) (lf 61028197556295) (lf 61028197556295)) (lf 3522841) (lf 9297870667660967264284)) (node (node (lf 3288702993) (lf 666607514997129224) (lf 3288702993) (lf 3288702993)) (lf 16711885001) (lf 3457357) (lf 8855274911780210950174)))) (node (node (node (node (lf 40134925950981) (lf 7379472340983537303592) (lf 40134925950981) (lf 40134925950981)) (node (lf 103366442524820) (lf 882780299258789896) (lf 103366442524820) (lf 103366442524820)) (lf 8389369933) (lf 3244397)) (node (node (lf 29139004497941) (lf 7379508373079091216430) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341791) (lf 78072707956750) (lf 4228341791) (lf 4228341791)) (lf 68726792233005) (lf 6420169582758764707864)) (node (node (lf 85837127663781805736230924) (lf 725164211797442572) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535120453641) (lf 882790194863439898) (lf 44535120453641) (lf 44535120453641)) (lf 2105599) (lf 7896026202248525037592)) (node (node (lf 128104984289447) (lf 91270270304294) (lf 128104984289447) (lf 128104984289447)) (node (lf 16174948553) (lf 7248429106) (lf 16174948553) (lf 16174948553)) (lf 3309863) (lf 8043618171436002656284))) (node (node (node (lf 1269901) (lf 9371765736944066543656) (lf 1269901) (lf 1269901)) (node (lf 3825655849) (lf 666609716167868428) (lf 3825655849) (lf 3825655849)) (lf 6376054815) (lf 3449251)) (node (node (lf 47832447049751) (lf 8043618185729653817398) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 882786895388770324) (lf 17114325151) (lf 17114325151)) (lf 111225898279994892218925104) (lf 7822131139562495524888)) (node (node (lf 34636696870927) (lf 1157516373229092878) (lf 34636696870927) (lf 34636696870927)) (node (lf 7969930299079227113608) (lf 7382384676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3416479) (lf 7600977376260437671960)) (node (node (lf 3020201997) (lf 141300398391364) (lf 3020201997) (lf 3020201997)) (node (lf 14832804037) (lf 108858899578950) (lf 14832804037) (lf 14832804037)) (lf 3359031) (lf 9372062967922403770396))) (node (node (node (lf 13758734477) (lf 8043744278822639026216) (lf 13758734477) (lf 13758734477)) (node (lf 16711622825) (lf 1044912086343630860) (lf 16711622825) (lf 16711622825)) (lf 1827037) (lf 5756068777307456864272)) (node (node (lf 84628054252200188107210760) (lf 9298276018015710412876) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515681) (lf 81371243102228) (lf 1515681) (lf 1515681)) (lf 17114800343) (lf 7895963151853741735960)) (node (node (lf 270365) (lf 88520752775190) (lf 270365) (lf 270365)) (node (lf 114912724033677) (lf 882796790993535014) (lf 114912724033677) (lf 114912724033677)) (lf 3408145) (lf 6346391615862070296604)) (node (node (lf 7449468967) (lf 17247862866) (lf 7449468967) (lf 7449468967)) (lf 5973401673) (lf 3211591) (lf 8043555122140730982430))) (node (node (node (lf 13892837519) (lf 9371846803936382615596) (lf 13892837519) (lf 13892837519)) (node (lf 8389107765) (lf 675618014934253582) (lf 8389107765) (lf 8389107765)) (lf 66528037642313) (lf 6862963493724590800912)) (node (node (lf 1270064576834289691) (lf 1157502079175065608) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 14228750533) (lf 84665751076890) (lf 14228750533) (lf 14228750533)) (lf 139654889947322) (lf 7600842268271616311320)) (node (node (lf 161631296618535) (lf 10804936740) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912858267791) (lf 891820483057057842) (lf 114912858267791) (lf 114912858267791)) (lf 3391773) (lf 7600815248872875294748)) (node (node (lf 11879702697) (lf 693629114908885000) (lf 11879702697) (lf 11879702697)) (lf 51133398278219) (lf 3424597) (lf 7527172388865490616350))))))
set_option maxRecDepth 524288 in
private def p18906 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d0220fc41f093e16ce0e4835d0b6618542fc45b182c6022c00c813902fa005c00380030012001400d801d01e21d9c0a886b318c61a640b386b90d5a02e41748205041607fc35786c50fc209ec28e806f0d7a06c46338133081e10c421986bb0d92127c0e485070b6218d43284c6782ce04ac63341b18a3a09ec21a844f0d960aa42558c6f018215ac2968579036203ea637c23d18db0b2461b8c6b8b8e31a632c865698cf0e5423d8c6587e602ca631c005000e145428f85210a461b2c36486c704fe092410e85bb0a7e172416482a1054e03ec060857918c3191c2b54c5b8a2a147c29085230d961b2436382a90fff09fc1248c5c82a3005c0038009000a058c045801b00320074078813902fa1d9c05c806902ca05440a982b705760afc226845110121ffc367806f0db5202637d806f0e5d1ffe1678017035e123c276420d84e608f410682c918b6086a3ecc70d00de1d32353c6f700de1c6a34fc69f00de1a9a3b3c0b900d205a40738c4707b61184234847307ea0fe41fd81530f9a200440387670a36029c3f28249130a2d0420c841b0ffe202414b82e902660a6403287d904f6317610e82c918b716ec32685c89683146c1db85fd130f14fc31d84f2930b08140ff87d90fc209ec10e85bb0a7e17240f082c888af261c4c282e882fb04e407880b9003a006400d8069000a00240018007002e05f45a082cd18be043c62d86ad04b2115a62dc2df021e02e412d825d0f9a0fe40748c4f0169315e1f283b69683005c0038003001200140be8b411472043c0588c4f8786292a626c3c301612d0605c8927988e0fd41fc892385fa292a29ac5850a8a194c2824457815e28e2146c205051e248c49082e8851305a4623847305d105f6087813901e202e400c801b0116058c03480050006001c0be82cd05aa317c1378c5505121ab412c8253015e1acc35a820d15790a2613b823b04b6097412a87c70f92083414d8457043505f60be810f027203c405c801d0032006c045808d010a01a40028009000e005c29a8abd157e318c135828900ce249c62f8c4f0d721adc17b8287051a136a144c06918ca0a2229ac10f027203c405c801d0032006c04280690012001c00b8c5700ce317462680b107862ccc5a08b4304d6101c62d86b70a6a0abc03787e0989b0b4416780f10172311c23083f902a61f3463081a701ee313262ec10f01e2317c62e80f118be043c62383f507f202d463080f710a60a1c3f64c5781e201a462b8c6585960b3c0e64c5798be315c05786ad051e08140e64c5782d2311c23983f507f202d43e6828f040a0ba2144cc5f10a60a2462b4927859e0a6405c8c63027203c40b18c5b0d5e1ab435c86b705020ab415786b50fc2062c05c8c63158606b411181e308fa123449386c498c705a40734c61988e118423483f9081a201262fc16502a1313616780b9188e0fc41fc87ed055a313262ec0b10d7210ac1cd8bf498b70b44034815305620aec2308451188e3166394806f0df1214e137885302a2315e35b80ed0fd931563e5825d0d6d314e1bc830698a3161416485450b9d313e137885302a2039c35b485382ca05a435b46e78dce03b44294c4d89de062c15e81ec98970ab413747e18fc203b43584c49868a300c0da40ed82d20fe40764c4782d203b2622c3791755155e2ab86470bd5310e03b83c90bc131065ec85ea987f01dc61ec59b079318e42ac43c787920f1c22e4c3b860e177c29685eb068930e632c85c08a27145c2208512986f145c2894c358a32108c164811f0b9230ce326857e924f147425e861d859218cc31a85cc8a6b03fc2bd85350bde0d222ccc45d0c0a196430545838b4614a6322861c82fb05f400d81b983ba301c2d281b282fb006c00c813903ba05f411682250456043c0458163010a0014001800703720a042cc811f0afe160c29f85430b9216c416481c90a32147449380670696128430e85290b2e05fa2ccc1390032006c0ee817d045605fc2cc852d0bd6105c2108347000e2cda22bc5bb0b7a14fc2a085c90b020b2422b811e82fb05f4060859d0adf18a42b748e58a4a148428f88e70956239260dcc1b060d178e30485e29863302c1a44c2f985606da297c52f000130b60ee81b68a7b14f42d54c2b8b5214e600085378a7214da614c349184f300c0db4c258a7a1682611c5a10616308629e85e4983f191c2ab4c1d8a4a148c2488493062a0634183817f1837178c304859e983304dc06a45ed8c7217b260bc01502ed169e2d381730a6216422cac53d0b2930562c785a297db00045f681768ad319142b44c13865a1242608c1df0365303e0f281828b6b2f642da458f8c8a163a2a8c6450aa116de31485b6981b0d1c605c0010bda302631c852e980f2f640bf4c05802a05ca458c5f1069121be2928521116221ba5fccbf905e1300e2d485f18c1217c25f9c351068d2f8e290851f17c62fcc27f4c0186ee0d245ffc30b17fb2f842f54bfb868e0bd45fcc5e90bab19142ea4bf780260bd25fac2f706c522c62928521093a127c4584bf388da1194206486f90de12644364bf182ea2fbe0008bed8b1e19142934beb86a20bd25f4c18317b606da5f3c5230a4213525f2c5a9036d2f8e16d82d304dd2f8632385de97bf18e42d34bdd83be2f540c18bdb8b4a2f66323859897af0ddc1854bd583be06da5e9c1df13c9) (ReplayFast.packedGroup 6 0x6b60c581ac843702e40348c5f020202e4034816502b2114c2268449086a040c02d8019003602340b180050012000c159821b0d361ba437086df0a2e105c07d81190dba15fc29f860d08ba0f8426786e48437086c1e3445f82c61f6434f86a7022e0a9c1118c508437005c00c801d0172040c034816502b2114c228844d08c61184277821b04722022159c0190206005c0018009000a023400d805b05660f1a219c5170a361d6a1e3c0b900d205940ac8453089a13921dac5470c2d0ace05c806902ca0564229844d089210d40b182b30da21a6c37486e10dbe09f408b8517082e0ec62be857f0a9214fc302860d078e1022159c06902ca0564228844d08c6118422f82b318bd0d6e28b82c08473061411c42c18e321c441068726856702bc01f8a3d06d20bec10dc48f06260d02081c1650172006c045808d02c601a40028009000e005c159823b059a0b7412d825d04aa098462f815908c21124226845108a603a4160821b020602a41ad83b1041a20ec41c80fb106d0ec6423884901f621121adc831105a03ec417421b80360b0402d808b00d20014001800704360b160c481ea8583145c28d886485730f840a842298a8218f210dc16305720b0413e81170afe160429f85410b9216f4164821b045220fc154882485831dfc037877a8573208c037882a8567059405c8c4708c20fec1f88159056e0afc27640fb882203ea10ecc51022d05f62078429085a1b0c35f80fb886e0ec202dc1630116006c00c801d027205f402d8069017203c41668c5f043a1ab412f86c7000e001412c86b304a61ad428d820d01f615e4296856b01860f8411d82b302a1083614d820c8567006c00c801d027205f402d8069017203c41668c5f043a1ab412c86b30d320b7c16a827b04fe1abc364843318c5087616f82d5047603c405c80050012001c00b825b04ba09843ae87cd0f8e1f541fc80e901521f441f2815104f61f0c09587cf08322d020a8c51b043a261c2dd405b82fa04e4078801d0032006c0458163000a002400380170ece054434c816709ba0b2c02d8131085a10c4060c2ff157d016e06084dd05a60b3c16581390032005c0038003001200140b1808d0116006c00e80f102fa1d9c0a886990d721ab405686bf00b61abc15c86bb056616c4362839f091a131a159c2b9002e001c0018009003200740028163011a022c00d80f1027205f43b381510d32137416580c100b602b435f86bb08321abc162827505061adc07d86c9056615e4365852d0ad6030c21e83b109fa1b0a15cc1390032005c0038009000a058c045801b003a03c40be876702a21a6426e82cb0363059c2d9405b815a03c409582ff00b6292a095c1670862019409940c189ba0b2c09c8019002e001c0018009000a058c046808b00360074078817d0ece054434c81670d660304098840f085210b421884330d8604ac35f40c1802e001c0018009000a058c046808b0036006400e80f1027205f43b381510d7202e426e86b310a61f8403786bd05a60b3c165869902ce1ab406086af04f60ae436281b118ce04cc21684310d7e16c435d42b9891a06ba060c4dd059604e400c8017000e000c004800502c60234045801b003a03c40be876702a21a640b38c710d7e0304099840f085210c421986c302571aec3648c750a32141432786510a82150c2ff85f7076a101c1ad40c1827200640a88017000e00240028163011a022c00d801d01e205f43b38c710d7e1ae405c84dd10a61f8403786bd072a0b4c34c81670256019435d841918ea31dc13182b90d960b0428b8221018215ac296857901fa10e41d886c107de112c23d43b187ba0e8c22e83b118f318342fec64d0bf90ae61ca82d305320ae422786b508f608341fb851b0d8d31de14c86b701f60ab415985790d6a1b2c296823d0a2e15ac16480c30b9e0f7421e86138a8a184c22e4853855e214c35b4c758832137414c8151002e001c004800502c60234045801b00320074078813902fa1d9c16282730d6e03ec15985790d9614b42b580c307ba10f4639c45d0c16152432b850e98e3137416581390032005c0038009000a058c045801b003a03c40be876702a21a640b3842d18c7016c099485385320ad415e86b50d9616be28b820c89bb04e400c8017000e000c004800502c60234045801b003a03c40be876702a21a640b386ad09ba0a442d78131085a10c4219828d0d761b2435786358506107a2d7c1390032005c0038003001200140b1808d0116006c00e80f102fa1d9c0a8869909ba0a440b386ad00d202b435f828d0d5e115c174820b0d8a16bc2d886bb0b6710c402e81328b63106424e85b28b5f005c00c801d0172006c35686990522001c0018009015a0a3435780f104ea214a22bc5210a46149436486c70d8a106c14183e509360edc0e485ff0c7e16ba146c291040a0a3403282ff08ad137600b8007000600240028163011a022c00d8019003a03c409c817d0ece054435c86ad0d321acc63185b10c6a09c416b8295052e1abc364841f0d761374637c2f7157d18d60b3813105d210c421982050d761b24357827f083d16c609c8019002e001c0018009000a058c046808b00360074078817d0ece054435c86ad0d3216c413882d7052a0a5c09486af0d92107c35d8a4b05ee13760d7848f09b917e61ed83f707e61b1c35f82490836)) (q (ReplayFast.packedGroup 6 0x1d4c11e851b041a054439582710ad5109605f87230e3a146c07d84fd0e410ec63a182b307610a8e0ff80b9086a109415183c7056613b21e3c44b078d13b60b384ed0e3e1d4c28d820d0e560a2c157851305d113b605f872309da1444289c51f09d114460b382e9057a0abc39282230e2d117e214845e89db092428d827118b910960ff816705661c6c11e84ed02fa1d2428d820d0e520a2c1748521084a1d2a276c2bd055e1d342d78728886b1c4c15482c58e2a02fc38782b3856a0b12151c1ff02f907260358167017201a421386f5072a07241ed846108d211cc1fb83f30e121c041248b4108321bf4102c2b300ba0d920e4c39500d6051c0a2816300d20a8c384851b04920aa438180bf057e08140e485210e16109613f8c5c8393059c0e4847a840b10a4216870501f61c020e4c3e10492146c227870d04461be42d8820504161bac383827b0592171c2e485cb0a9214fc2a086570b5a18f461b81c9057312e427a42238492146c11142a9872a1442151c39500d6051c0a2816702c601a4291848f081e0d0c38180bf084a0afc38284e10e1a145c07d870109960a8c38540e7802e001c0048005011a022c00d8019003a040c0d680a702c601a435980e703ae07fc42982c50d6a0aa40be86c6855306b40b381030032022c0b18005000e146c124820d05521adc03b828b0ab20ba429885210ada1b24061827f05710b160ff818503d50aa6124851b02ce083435b828b05d2147c29085250d961b2436282a704fe12a410d851282fb123c0d740e78d66059c05c816300d2109c3f080e702fa11a41f783f707e617e436086c70d7e1b2428d80fb052e1b0c083813082fb1acc62d839502ce103c360817d05521b1c28d843485530e54247834309c2109436586c30a2e10e415480fb0d7e132c36482a384fe10540d5c50f0a0a195c32c864882fb103c36081ab0d8e146c0be839502ce0a8a0d5c48f031606aa073cc6501cd04ae09586ba81cf059c3598c5b01ce1b1c28d8395081e1b041628435886a05f423d44358492146c21a844f0d960aa427685b104461ada2d8c16705160ab417444ed8552092428d820504161abc362827b095631b2207c39502ce112c186847b067e10b41fdc43105fd0b16359816718b6039c363851b04920e5436083e1058a1afc5a080fb081e117c36142c5872a059c21682a388f6087622784e881cf0e541fb848f06860f0c05940a782ce02e40b180e7188e03b405380a907b61184234847107f60fc4151806b028a0b140ff85b3047213b410e823d0492230211cc2b50471087627685b1043a146c46a80bf118116ce14582af051116c645e80bf118513b645980bf116d0b160b188a3114a227c45482490a362d0407d8419114e2284206812105fa0d92151c0b9188e0fc41fd816701ce02a405380ed021e200c40087670fca201c09182490a36261407d8289100a0a6408487ed043b09cc62e41ad8206016c00e80190036022c0b18005000606b411d821d05461b5c3e6877d04b609840a288290b622142151c23b04b2097412f87110d721a8c2d98738843b06b416e82cd0476040c02d80190036022c0b18069000a000c27682a30d5a1a6c035814500da1b3c36d85bb043a09f43688251058916ee1ca82e105ba146c28e86e50dc6131624484c4854708ec034825b04aa098415182dd059a0b122bcc2d5059a09ba151c163054601ac0a288230ef616c441342a38eba1f1c3ea87c90f8a09f428d82a3043913b602d80050006001c2bc84ed156d16ce0a285b184fa146c10e45ab80de01b43584579835a097412c80ae8ad70abc174451188960c341c24287850e09ba22fc44708f506b600381ad00060014276845e884f109c26e428f840a0a3a276c03f14710a3e14784ec835b117c0d680090006001c288452d888a11ea288c0b1007e313a27ec447072a0e1a263c525098d109e037806d0fc1109622382b3084a109c17f44ed92a62544174435b857a0abc15a835a89bb1af403586fe88c71724164445f80b600140038ab7035a016c00480070162114e1e18b00889312e425843f58b56308418343b1817e1c6a167c1dd02fd0ace1ca82b308f50afe35a806b0ded0ac615a84e8835b005c05c805b0012000c00381ad007e249a0d6cc4707f20fd408bc2fd1601040e02d80b90032006c0468069000a000c0818117059a317c08081ac844709cc287821b98d60b220d6c0b900d20594166815908a61134224843502c606b434d86e90dc21b7c28b8417076204620d6c0b900d20594166815908a61134129825f09d1045e08181650172006400d806904360aec08b81ad0d9e01bc11186da835b045c0b280b900d206b4111c4510202054a093c5110cae152431784bd08fa06ba092c42d0862049c09282f9147906b600c810304360aec15b82bf003a202400b82cf09ce123c0d6411784360afc15b82b10532040c02d80190036022c0b180050006045c34d86e90daa088c369411784360afc15d82b705620b3c14c810300b6007400c808b02c601a4002800309ba045c2288462822f0afc15d82b705620a640b187d918b21a7c28b8277022e117c2c2826d0a8a170a26ec6a30e7a1c9c38c82238a2e09dc08b857d0afe152429f85c10b920b24111826c88c7005c1ca81ad070a123c18684ec878f0c341ec435b86b61cf2159c32b0709) (ReplayFast.packedGroup 6 0x237417282e11112126c4f1847f0902234c42b81af002e00c406085250a3e237434983910a42238c444849b11fa0a0c0fc8515008a024c2af853f0c96140a0d5c2c90b96150431e84f282a326cc26489d882630bc408281728257150c319412785ca0b6c0e64125920e241418d890e8247148c29084d2824317542ee411783fa0e4425f41098c9a192a083c21709a904162c981038c12176207dc5470aed03b6291851f09cd03a61e184d281cf0bdc26940c1926606fc4ca40a7800200ac0538526817f0d4c0df80870d01029e322854a81171684610830880b7146c1f0843708b90076169846502ad006e00e80190036022c046816300d200140048007002e040c0d6816700b608ec17080a701821ab436b8145028e01b436d85bb072a02fc36e811707b6118423483f70dca2d0420c82050db102fe1ca82e102ce10b41f9847b089e112c37486df017e1b4c12b82510dca1b4411186d5020a0b5462540c180d2030416e82cd03d9030612980a700d216ac15f84dd018201ac05f86fb05521c0a060c0a70b56137412982bf04be096417082d50476058c35c86b30d8e146c1068c5501821afc1f2815104f61abc07383ef0d8203ec5a086c30832042409540e7872a103c11e86c101f61b0a060c5ab09ba0e54129825f05c2059c21683f308f6103c10e40a785ba0b5411d81670172058c12d825d04aa0984060814700da039c414883310a202fc28d884f041a0fc442080e9015221341f2815104f6029c40f40e784c2095412e825b05c208ec0b380b907f203a405480e7072a08f407683c710c2217442f851b07ca104414640ed817e20ec41b883d08220f945a040e785ba0b5411d885b105620d442c851b07ca08340a8884304f6029c41040c184c2095412e825b05ba0b5411d816701721f343e387c90faa0fe428d80e9041a02a462a87d107ca054413d87c3014f15e409081ca80b706b4081805b0172007400c801b011602340b18069000a00240018007002e029c06086ad0dae01ac0a2814700da1b3c36d80e701da145429085230dce1b9408382990db9041e29286e3015a255c17b86d909322572076c0ed02461b7408b846108d20fbc36f80fb020e1b82091c29102ce10b405681230261039e05c86d101ce145429085230dce1ffc37240e78dae0e5407680e7022e11841c341178dba0e5411e81170dc203ec36f40ed8a3603b43724117872a059c225830d08f60fec19f40ed872a147437182030989039e05c80e7085a059c0768117024700fc09a41178242313a076c453156d039e36b8271052a0a5c36686e7083e1b6417b8c6f02462c02060c0b900d2311c076846108e21f3403683871095029e0d681670206016c05c801d0032006c045808d02c601a400280090006001c00b80a701ce1ae40358145028e01b437d872f03fe049c148811705d2030415a8719017e1ccc2388461079e0e2208bc5150a42148c39d8739022e02b414c8730822f149439b85210e760b4c14786ed09362572060c29103fe059c17482bd056a1cf438c80bf0e66112c08b8739024a1cc41f284350e6a08f41c982f9124603040908b00824b059c21680ad08f60e4c17d8abe822f059c2678117024a11ec1c9892302420302093c1ff02ce1c441ad812705d2145429085230e761ffc39c412785160a5c39d851904720b02073c017000e000c0048005011a022c00d8019003a040c0d680a702ce016c05c80e70522049c0d5846108d211cc1f783f707e607240ff82e9057a0ac20e4c06b02c61c0c38487010a3603ec0838704835701b40a381450172058c03481c903561454290852304860a8c1e387490e961d0414cc3e505310a8e15985230a25090e056891b007e253a0d5c1ff0522059c05c82e9057a0abc15a81ab08660a8c1e3874d0e361d2412182c50e820f9421a87450852111423d839b073e1cfc3a3841908ba182c306860f0a9214fc2a086570bea18f461b82b906b90a8e148816703fe0ba415e80b9055e0ad40d5843307620e5411e82c505461d4c3aa874f0ea20f9421a42a3817e1c7407d87208357133c27784cd078e1d2c3a687290e8214640d541c9828e01ac05c816300d2109c1548703058a1c041ee81c90a2a1484385829988360a3622e8c79076d07261ca823d0e0a03ec28c851b0e16133438441278522059c0b18069051a07fc159812708e60fbc1fb8298824f0acc09386bd078e072428981ff0522059c14cc2e9057a13a2093c2b30d6a07fc14c85150a3e149436586c508820a9c2548126853307fc148816705d20a6415e82af0d961adc220842508621b1c16286bf07ca0a8c21a86c3085214b221ac517082231ca218c517099e133435f86c9035709e420d81aa884b0a440b381ff05d20af415984ee8547110428b839b073e1aec36284190952117461b8c690c150a360b18069084e0a34230846907de0fdc1f986c10d8e1afc28d80fb0d86041e083840c851b0e5415486c105461b1c28d82c50d7e03ec361823d05a6115c14686ae858b0a44056821e85470e5429184cf047a133435f86c30d92146407d423d82ce117a0e4c39502ce148c24784ef099e0d0c22782ff086211ea073c017000e000c0048005011a022c00d8019003a040c0d680a70172058c03480e7028a051c03681c905460f6c23983ef07ee0fcc16283b1047207fc0b384250e3e))) (q (q (ReplayFast.packedGroup 6 0xf1e29284c081d705a4075415382ca054a0abc16502ad0ed6164845d076a1742136c2c904da30e42e343b18b8e0b2211ec2c90ba61742083c1c9020d03a611e80e887132ff41a4435d8a6600021adc01505e50c9e61f818285f318242ad42d5802a0bd2163c2d5058e2722173c5250a4222b424d88ae8573077415c42dd97c2169216ac37b06fa2702163c37913a90b1618584b1056a1782160cc1b0305049601b8124856b18e431342a383060a6600085370b3d0a5e1e5828b86160a0e00085df0c8e14aa138c6470c49097e4f38377138d093632383150bbe0c1a124c86d095221aa121c51f111e11dc23683690a4a2204445886b0956087a11dc1c51109088e49b81c513cd087e49b835513cd087625784ad00390836345868f00e219e20fcc13902ab01dc0a8c001181215620a6c15f0142092c07041358be218aa093c3930709048e28e84bc8233052420482710b19045e0b1804d0842047a045c08b0301042e2928523182504161f5839103fa058c23f802301260c9c2b385d30bcd03be30a8564811f07f41c8808e8113022406440df8a4614840734089811211f4290851f0486041414b803f008a02742368465041a097c02c87c1081a207434b80df11dd0226290851f024e0414044852311ee007423b8473067a236423f815081d3147c291847308ca0f6427240df803a0e440fe81630a42147c28a847708ca105c07a811912ea16142bf86150c9a18dc2af84bd011e0dec034838711cd022612180df008a148428f805d00b2022444e810b01de03a40e089928217090c292852308ee11b4248832d06c503be4f180e98a42147c29188f70486007423b846d05ca0b84240847f10ce23640d7832f06c5022600e85230a3e145417282e101d21efc3c5867303f20a0c24d816307220224325853f0abe18c40498117002e11f424081af0f0503a6121809d003a148c28f851508ee11b40af8423050a047c0748581093615041b1889b0bfe0bac1e18c57112503a62118223015a141a06fc5230a42032412180e9052d032617082db0569030619782fa815b194c055c6150b0900ce01987bb0f4e03e43bc403380661ff407a88ce81370bdc1b6408d8a8e1632044c5210a3e1f0428a850280b7187425f403381ee03cc40c402d865e00da00ec2430546147c292801d0f7a0b6c23682e7026a1484291802d058a135a016c51f0a4a00743de82db054611b41738135015a048a00ec2a308ee11b400e8369018100760af85210a3e149447a8423050a00cc00e811d05460b9416d805303a2225a00ec57f0a7e18ec28f8525003a1d6429188f307d6093c11d401d8066007405c85210a3e149447a82850846057c151851508ee11cc23682e705ca0b8416d80eb013a046c2c285450ca600b42834033803a02e4292851f08da119417382d301e2055440d80f5081a23b2017c285084614144c3864a805b07441b4821d0061007600e853f0c96148428f852511ea0a1421185150a09007628f852502be0a8c29188f308ee0b9c17285710c7600743ac83eb049e037c00b809b0d2a008443185150515007628f8525049222ec291852108e60b9c170801d01d602ac269401d8c760a8c28f85230a4a23cc28a847705ce0b9414c88eb07c2007434a809b005e00b4431824d09e9007628f85230a4a23cc14c88eb07c2092445d863b0c1a162429088f50846057c1518515043e00cc161824d10c603b400e80c901c6206c21f845d029a023404488fe8067147c292829911d618ec28f85230a4a23cc1f0823a803b0b9c170847301de005c28f85230a4a23cc1f0860d0abe148447a842302be145401988d7071e117402d8091087e23b4034881b0216007210fc5250a3e0b8416d82c703f6218c10f851f0a461494479851501c60a2e27b847d051509262b8851f0a4a148c47982c10eb209241f083e511d623a414c82a308e60b9c17080eb04860b161e182968493147c292852311e6092431d823b8a2a13ca017c02d005e08ea160c24902be0fac04f80dc857f18fc2b942b5843e2f9a158c5cb0591097e173803d04bd0a8e02285250a3e0b9c16d82d3007a00fc151801d0f7a206c15882b48573078c4d242b58a42147c29288f5050a108c0af85150a6a0472158c0f304de2342154c6590b7d0a8e02e82428533032c076429788ee11b41b242958c2a15d2147cbd313410a364e289d106ee279211ec23709cd088e142811e824b088c09289b9064626f211dc5250a3e08ec23f823c8477149428f823b11ad0a2e17282e1035d09ee2a1856284e3151c30342618cb2161a12dc5230a3e096a12fc03f0039096e1eb84e4848700c4093824284af038c0684243843a08e64ef84c9136d088e09283250445087629285210a3e087411c88f4847b1214431423b8902215211cc49d11390876292851f0439088e18e89c4843b126424f8896841b148c2908123015a1352083c5250a4611dc239833f092104161e181228063147c29288dd0a42238c018849b024e2222018c105031a00c429285230925041609189950a4614841d6820d137e00540838104841b26dc4ca851f040a22e410c83c312b9081617082db0786087a0e5c33905f5041617a810502e907262928523034a124a060c51f0a42238c29288dd05ca0b6c0ea8889093603020d6c5470acd00c6093851f0a46238429088e30a4a) (ReplayFast.packedGroup 6 0x42c04781070ac1042e1f5824f08ee11b411c803106d20114044851f0ce60a14211811d0b02041e114844481d311dc236823900620da4022801d0112126c28f878b01cf0a14211811d00cb02ac329844080c311dc236823900620d8c1758369008a0074044849b0a46148428f806500c21bcc344810501ce21fa02ec47708da08e4018836900ba03c423680890bf2147c232840d01d2101c3dd8757049e0fac01740e9819211dc236823900620d8c085801d13b212e44f040318bea00c2064c0c900822f8a064c0e90bf211dc23283850192041c0bc82e505a607ac29285210572307445688af138e126c2e241078bf2171c163894c819303a40bc82e505a607ac23b8465070a03242fc89e3051a0a3c173818481d311dc23283830192041c07489a0830b27944f182e505a625240f681e30c51041e2fc8107030907261bb8c3a830b268c292852309220c54249818d05ca0b844bd81a703820ce430b899c8267001c262410785b60b940e681c90a4a148c24985f9020e097c0f7860506ee07044838185026507be08385f904be149429181c90926063448989970382001c2b541078a4a148c0e485f905b60b940e68493031a1484083891313ce265c0e08007111622340b984990c21041e2fc85250a46124418a81c9020e265448889c7000e0a0a083c10705d607242918525092606340f785e10b220d3c4838989038213a21a7c5250a4618bc24841ef8a42147c5ef85ed068a0d241aa834f07fa07bc13184fe83df06dc0da81ef07c2070431a462f862a0c1a314c5250a4222bc2e2c547093222b215cc5c50571189e1e182fc8c4b150430fc00717dd187646680f30f71186e07a87da8c2f0d44098461588ee119417282d3070e07b40994611868a183e2f885928c1b148c29088df0936221a305c01505e11826114840e8c0f184c32084448c0b26341bb89888c072f8418345ff884e12922fac01d0932022219ec1b70a9a01da121c1e30a8d088e17282db03a2090c17381c503c624da065c2e505b607441bd82230d0201bc43440c9847203240e089910992260a064c5230a42134c23e847708e6032c064833c8197032c2fa852505ca0b6c43d85f781da07422fac0cb0a420b9416d85f5039a21f22fac2e505b612642fa81cd10f117d6291852109a611dc236836301930f0c06440ed81da00fc2fa40e98a46147c07442b985722532282c3d70621049628283fa8197147c29184e509ce17dc23e847308ca0f6406585f5008200fc23b846d05ca0da404c831505f604922fac5210a3e11b423282db0be917e64e684c9135917de18a851f0a46139c290847708da119416d830f070e01042fac40d189613fa2f3cc270689177e0ca817e8bbb0bc42ea85a28263005409845d9984a186a2a3c5470689174e09c80768ba306540c045cf83ca05fa2e6c47705ca00fc04c45cb916216a22e4c2990301171e1bd8377128517160f181df127d170616e81b28267149428f8132895308dc0c54249895222aa099c133049221c2099c21d0a4a147c44584ab111d04860908306825f04bc09982910165020604085c08b87080c1ed45c18576055a2dfc32b05f90a0e14183068b7b0c5424a45bb86ee0d122d9c377051516c64b3896505d116be13c85ad888215d60848462856b0ad42f68bdf06f6078c2ba81b28b5730ac0da45a1884a14ba2ccc92f125a0ba22c6cc2b0365161e1aa835114ad161600085d517d5081e10383da8aff1664204457b831a08840c04579872e0c3a27ac0130a5a13d22bbc1c500a9151e2a385f28aeb0d1424e84b08ae714f4316456d8a5e15542f684bc8ad72fbc0b94185800e061426244af86f212bc183456780262af208cc43b023115961d685638a5a0bd225ec3150979157e19682fa8ab7163c2a0455996da077455045558a5a0bc22a9c39707b5153e25c84868a9b0be42d4454b86720bf22a4cbf90689151e29e81b28a8b0ca41874543865a0c3a2a0c19309d114fe0f181b2860b0ddc182453b800e14e229bc1dd030514d619683108a670bf417d83ed085611ea298c0e3007514b62ea80008a57002c29c4527838205da289c1dd036514460c681888a1f0de45ff83448a0f036400280c5818a15bc1ae4505821211021b0c36105fd140e002853889fb021c02a44f7838213b225ec4bd061d13d61a883af17ed13ce0c6817289db066c274c00702e51376260817289af10d42d444c5831606240eb818d0b4e06ca261c1b3098306340eb8186897f038c05844a18a0212dc25044bd86de0d12257c345090b0c54238c34b05f511861f28be10611117e1aa834488bb0de4185445787860bfa08cc15d023100be28c802e88a7057c61a414d87ce0532227c51b09e904760af811c8237057c08d411f82be047a223c5170a1d111628d84f28127058c04940e182c2038206ec16101b9110628c850487e317141f8443f8b8a153a21ac6090aa910ce31f8602886318fc2ff442d8cb21812214c6290af5109e31c861e884b18e42a944218c8e153220fc61708b91066308845c881f183c22e43fb8c1a11721fbc60b08b90b262e782c887e7173416440018a4e00021f8c53b00010f962958000829305740a4414b82ba052a048c1630121049e2238126811f058c04743e1843a239204cc16b013104be0b3812e8267059c099415982ca05621edc5250985)) (q (ReplayFast.packedGroup 6 0x201440a805f022e047c11e81fb03fa1f4c13a8812823f059412384cf0fcd045e0b2865509960aa202fc16502ce0a6c15087eb09c200ca017c16502fa03cc0b5867b04ee0dac0ad8167005e1f4c01081fb0496017c01980ab102614741c8811705361fac27088150902047c1148092823f05940b382d905c6011402581d500c1045e12581fb00420b2410380ef03ed017e1b5824b02d60594079867b03f6008413b815b08f20b8c28b82a1040e0b2408880ef01260e4408f402f82ca05f4079816b0cf60dac0ad8167035600bc1618241049e091c3f588150fce0d9c409839109c200cc2718811087a111c32d8613099a0e0a017c17d01e605940b3805f05360a843f5803309f6205c0b284e1005e2052055c47905c60f6a02fc17d01e605ac0b2867b08f20b8c02f81fd023d017e0be80f302ca017c3f3836b02d619ec0ad81ab04ee0ac415f82c901de008c055823d0c02195416384d1101e107400c405f82b605f407981ab04ee0ac415f836b013e017c07040198142038408b83b700321552163c17d04ee03cc0b283830553110440b427588f20b8c24684c68047008c1c780e103ef044404941ab82ca147428d881306ce205202fc16502fa03cc23c82e300be147408fc3db1025017e0be816501e60dac0b5867b0046201404f827702b6059c23c846f047a0b2430080ab022e017c08f8bf5101d047e23c846f083a047c022836d05d60eda0bec36b05be05ac0b2815b02ce0b8c0b487710ce20a7c0d587b903ee13342658793016e1ec4139824701460f9c47c82070f020d9c3da81fd05620afc0708017004605f43d44207804207ec16380e083ef059c0b28771053e0dac23c82e30f6e093c1f581f7098e1ed410382750f12096e16c82e30399081e0b3816b0ce207f41f5824f0a36056c11e864304b507de0b387b70a360b640b28771053e05ac338815b08f20b8c23e844f07b6190c3da81fd047a09d40e68788835705940b38771053e0dac13c82a90f6e093c1f5851902ce05ac338815b08f206ac23e844f0c8608f40fb81fd0f12081c3da41ab8a32059c0b5867102b611e417184c703561ed2154c50109fe09e428c816502ce1dc414f816b0ce20dac0ad847905c613843cb80bb04820f6c3da81fd04d60ec4117c2a9045d0f36207843307990f860ad8606878f05ac0b2867703fa1fda1dfc16502ce1fe407a87a2813b05940b3809c873305940b381690d4203d435b413b850a093c1f581fd073206b407d823d027e04ec1cfc08f022203720d5c1fd03550e663218444870703cc211881686d705940b381690d8603cc354436788f20b8c24584c6813b02743fd436392e6247c1aa897685ef06fc0b9422385ee088a1a7c1e309610d0e1dc83bf019105661bd81e502b10bde188839506250ba6197831085cf0dec61840b5875a02d2172c32d09290b8626489aa85b713244d442d389f21352163c2bf05610ae614284408453113c1148560851f0eb410b80b6851b13e424b428988420f9212ac255031101f61cc807c84a30964128818883a70ccc18741cf839e0b5c0e9425f86f20a2a091c1fd0722048a12dc24f088908161028579098d05161018145040a0c3a124c233031508e61cb83c684470d0c188421f843e088c1bd837d1715088e5cd83791725087e54f8a9506ee2a5a03ec20100fa026210ec4b9094908161cf84c683df0dac2358366834710fc2ed418586f605661a4855700ed051e0c9817f0ab6165a0a2c3970406131a085c5e30c31041e1cf83c6820b0d441a240ed84561722074c45508b2116c15085ac81cf0fbc1fc80d081bf07142bb84d70365032e0d182310311006e00d85328193006c23d40a980360ba204ec0f50f4902262c7817280cb08dc0c4401b8036096c064405d87ae0c4a00dcbe3003608e42fc847708da119417282db05a600fc0208369123a07440ac85cd12720d5402e401b84721494291852105ca0b6c00d8065011223c424e85f71131022611c80650036149429182e505b6126424f81cd1129019623b846d00ca0d8c291852101120bf410284d4811311dc236806501be0d8a032c01b0472149429182e505b6236c0e6860c80bf1ebc40680f31189006e00d80ed17c601042e6805f05ca0b6c0e8823908ee1194169838703da019448b894d038a1852032c47708da0da411c85f90196088a02fc2e505b6074423b846d06d208e42fc846505a60d5448b838703da088c02f821e80c7186c3c240618ebe1f7c07b87d680bf08744378525043a092202ec1c50fb61a04018c06d00d6151a00ec095006d006e05c846505a6007400d815908ee11b411c8031007a0da200ec47708da08e4018836306d2011400e80890936032428f847305ca0b8416d82d3051203ac197809d05fa02a402e82850846019408f405d80be1e2a00dc47708da08e40188369008a022428f805d00c2006c07386aa8037018402e847708da08e40188369008a0074044849b0a3e14540b0824f07d603a40838145028e006c0318285084604740558c33059212ec1fd40638f16018c339401b828e17e41f5816108ee11b411c803106c60bac1b480450bea022400e851f0a2a07f41c8810500da0d142f9810b083209ec049801b07e1042e211841b0f560bdc3d94107808a039c3bc40e980c201741f5824f08ee11b411c803106d2011400e80e900c6) (q (ReplayFast.packedGroup 6 0x144a0eac1c10a25074600882190a4d073611585d0835f2f8409d41ad89922c620d5c1c1034709ac0da4109846e04220bec2310315058e59d81971655042e183810b0a9d056e2648a94826300dc01a8315031a04c207ac0f5094905362648a848297132459a401d812a00720a1c31d060d016e2038c30803b007402d8038828317fc2eb412186360484023413d97de13da015c3af002a066c06c832500be068c015413b87960c2a08fc1df0b190476296805e822f0f2c184411586a215b2089c1c117d904260e084c481f705dc25380f5884e1642079c31b050503be18e855481d7069404b833b007103a615e84e681bb0ab406e40e1831607fc0d740dd855e062a06dc407068d035e0ef85de81a7035c05940bb86660c4205bc407181902ae1a88a9c805f0f9c017402182c60082019c3930065028e00682f68143000c27e409d88460ae2030c1c50365017e004832505e5016e12e80ea808f0c6c3054033872a0bea017c0a101c20edc2fe8570804307f41c8805a8033059c0108165021a006403089768043096c0198045004200640b28167021a00bc0b580670cfe1a1c333834b053e10ec20b8277023a15f4130842d0296102c01189788067008400c816502ce04344bb816b05b211e423782e3123e07440e2836906c61a02010c01902ca059c086805f02ca059c086801912ee018400c816502ce0434017847908de00844b98369006200ca010c01902ca059c086802f12ee0b641718169013a247c0e887850dde220c4398047082e10ec14f827712e623ec0ad8031029616242c58261186609ec08d809f071600841fb81b301b6168c048852903fa129204fcc0b0689027601e893b006225ca04dc4f90921023e27c8492805f05940b3810d003225dc02f802f00c307044b6405f82d6059c16c82e306960d8c0e68066805f25e40178972806700f449d402f804624ec01e816505b211e423782e306d207443ed402386f6090a010c1d702d605941b7808300de24ea00cc02302ce008400c80f902d6059407b866501561dcc1c881fd0a3a05a434c815b005e1ddc20a82790882194c30983e707c60fac3b6876f0eea133c26f87630066091c074402f8046059c010801901f205ac0b280f70cca02ac3b9839103fa14740b4869902b600bc26684d10eea1db412783eb082213ec309803305420994164402f88de0b6401181670042006407c816b02ca03dc33280ab0ee607f428e81690d32056c23c82e305a21d8c139824709f600cc15082c9047a03bc32e8c3709561d840f68069011e01141b481d10ed2013c030401982d6059423c82e3005e19dc00c839107b61fda00cc021073200641df83eb049e026c0b28167005e1d9420b815b0c0e008e01084050806272a00cc09b02ca00bc010816700be008c00c843708721fcc26f80328137059401781670a2e146401984fb0ff5008e0b2802f02ce1d94010839907ce0f8c1f487f10fe61fb426f803300460f1c04d84cf09c6132c3f187e9013a09fc04f8247054e114a04dc16502d619dc0b3876508f211bc022804d01361fba011c47905c6008a02fc16502d619dc23c82e307220e3c3fb87ed004712242634019804205940b3802f0eca105c0b586770732056c23c82e30c260fec20f8653186617f40d680fb00321fdc263836709121f2c3f681fb0496008a00cc02102ca059c0178765082e05ac33b839903fa05940b5867702ce1d9415c87fb099613343f887e3048e09f40118018805f00841cc816b02ca056c0b3816901ea10ec335802f0066145c05587a1072202ec02f83bf099613343ce8791016e10441f380a307f625642fe84070765017e237802f02d6059c01080f50cd602ac3d0839102ca00cc28b843b073211e412783eb01ba03cc23f879901a6059c01080f50156017c3d040f382b6273c22784010c110376278816b02ce19ac3d0839102b611e4237847d0922113c320861301a7104c208879b17ea1e7205dc4ff005f059c01080f508f20b8c01783db0f4100be01080f502ce00bc1df805f082a13ec3d2405f80420e641f5824f02d6059c07a866b0722147421d83e0805f0b440b380f507320b7c0b282d905c605a427084df0f2a034c05d896912d612e427c85b0804300bc23c82e300420f6c464402182d200bc396802111960fac127805f02ce1e7c0b5868d02ca1fd40ad82d905c604ec30e80f301ba0a040e6887481e705943fa8167055613ec01940dd81e60e440fe83b50592044c08a80ef052a023c09c80dc81e707f40a18141027a0b240778295073d008602f802f02d21cb40b3816b0d1a05943fa811f0042092c1208247109222fc45a836709c223240198391088605a439681670f3e05943fa815b099e1334463861d083a0f9c092405f805e05943fa81670a2e146401984fb0c390086017817d023e017c0b4872d02ce1e7c0b5868d02ca1fd40ad82c908c60a540848117109200840a680f3118d045e017817d023e017c0b5868d06ce045c1c888c882fb05943fa816705560a9401984e1117d047e0b3802f0f3e05943fa827d050a22d4266861c822f05a439681670f3e05943fa815b0592118c14a810901e6231c20e83e701420ed409e80dc81e7132c30e84230881017e0b5868d03f607f44248367119100be0b5816502b60dac0be80f304ee19ec017845908aa0f9c1f483eb101e) (ReplayFast.packedGroup 6 0x54007892102d6059c19f40458106011416f816b02ce0b6417182d104b6019c49589190b3213d44984083808a05ac0b3816904b6019c49580b1075a05ac0b380670b0a24c2022c04506a60d5c4e94045808a05ac0b2811107e214bc2f98bdf008225cc1a2836f12ee0a04041406380c61242025c16702d2012c352427792b613244aa41118222096c2978bdf0002154413b89d3038a06cc2bb806b092109de12d83f10be60d141a3836f07fa083400c81d704c630ba088c1111289012e0b581690dde012c331411187e217cc1a383fd129600640e2847a80c705ac0b2816700c61da4025867880c705ac0b2816700a6013c3324045808a096c08884550be605940b3827706a611942038063037e263a13bc16702d2274c4c58277051e0aaa088c25b02ce11b44ac89d302220d5c0e2878488db11542f980f105b20b4423283fd08d901160b58167008a096c033892b0a5e2f7c0db81d707e217cc0b5816700ce059424d891501060dbc0828930893702fc07f8407125901161318045003112460b5816502ce1f6c3af804d0ce912360388c2e881b05ac0b3868f1102012c3d643bd837e06ca159c36f013d09be25c888482a3054403a40bf806202fc4af4131899226ea05fc4c912c1028626489c281170d2c05b404588ce11bc078840c806b0dec21d4031811600c401a83bd124900d6018801905b20b4401a804104dd00d6018801904c600d40228901127a000c0df85aa808b00d405f80310032098c045897f120606fc0da85a9086a12640504035817e011412d808b08ce05ac0b2847902d2033401680cf006a0e141e282b3128226a4246850e817f022c4d5404588de11e4022836504b6022c0b589ab134e25fc4a080bf06a606fc09842eb8cde1a140298690841b05ac0b28167091a0834175886900961e32175c06b00de202a093c3fd068e0d241b7848c80ab124461640318836022c17589a71356096c045897f007e249400681bf09320ff404583470bd2154402a804107fa0d1c2f9853d036617a42a8816b02ca05a44a080a10062240c03787db005a049c3ee449986aa26d2175c08b083600fc49282eb02d611e4237825b13560d941a98041128225fc0df80bf026304c4481433f84b6019a045c4c9067e242c0b28169019a033c1108237078a0f5c4cf89c302d605a401a8037031a0c54045433f899205940b38169019a033c1108237078a0f5c271899f067e1264626895a893313240028498867f270c00b847508f20cfc4dd831d011606340cb849713ad126620d841f0082251a246c16b02ca123424c849b00a619d4038867c893705ac0b281670cd201c4332449982ca059c027806d009a1d7a246c495009a123224ac16b02ce1a0c029866c8927078c2e0449197b614da246c16502ce1e3c035876a8917251c264894088370b4423382d908de106a244c46708de00fc24442e185c2272a244c40d077912062e581b288ff2fbc276447b84c616aa20dc26f083511de4c784c912fd11ce48584c912050b6e16d89c288db09bc00c43bd85b20b4400c803f04dd0eee0ef83770a8d04c60b5816902610ade07283bd016107fe1dd83c1019106260c4818b057602a20c4c18903fe062a0f3c19d03ce061a0a9ca8d15220ddc54540d1856e03440a941018202055a07ec40701f911ae1978626872f0e5c2e1446586a60d1a198c3310af2124220ec13700ed00be20e802e804314740104095812a00e2231c1a50311116e5f7854088b3074c199841480fb074c19981a500f910ce219843997c22f64183843902fd07a611a81e90315115600783f088a713e4269405b86ee016a09dc40706ee04ea227c1bf023d11161bd805a887f301c1f2443b880e0d2203ec18700fa00e221cc18d0b7910ce25b84b088630a64607441f853214da20dc40d00311066004853881eb03d40b9441783be0eca1f3c5db0be60f9a1aec139018f031c1ae40ff827203fc1ae40fb842e03ea20ac4f90136125c1058552818f15bc063440b89922d8a046c08d0cb9100e27c84d884ef003c13b43fb83be05fa1fcc4c9167d0fbe2648b3687d70ccc1d0c1a5030e125401c83a10b850f6e24b808f06620f6a1f4c4f909c90f9e1a884bd05e10f8e135822b17b907e61bd81f88547077c11582a287c3132458943cf832a0e621e3c00f149d0efe29c81e317c90ede09c826b06790ed61d88206876707040d94261837e0d4c08185930b5209820fcc1e303f10ec61a8810287030f441c08312873f0dec5e043998532173a1cac5930207040c2f884bd0c150e3e28684b28717132459e438989922e2a1c1c1c103f90db60e0836b83c6163207fc42901fd0d9e1358bd486c7078c0db43098456303a17bc1c1002a0004297858f17be07f2164c3cf06210b1e0cb817e8587101c5f94117868e2ff408b42bf86f2016a15ec1950ad504ee1c4813a82c313245d740a582be058405242a183820a8215cc43107650ac62f985ba855f13245a640478206011a156c1c503690aae00681bf17d90aa600681bf054314e414dcbed0b520a5610881b48503075c030427d846e131213bc3570ac509d61ab855484c3130c051424f98860c1a125c37d03ca07e2121c0150acd0906008821902e908f613585aa81f7140407d413d800e04f2114c21917d9081e0e085930b5207f62618c0483f707040fbc5390b52))))) (q (q (q (ReplayFast.packedGroup 6 0xecc2d281a984e210ca01dc1a900750a661a581ca8077033412b844d00750a465ed85d084b32c94593819504b1094e0c9825284b32ca4111c1df07f62f6c1d9421586a6040a101c4c91619032e27c853501d20cc406583d1033e009c016821481d3150c0c3839705c9009e111802701d2062a047c187011e13e410183da84a70a641fd40b381c60f0c17f84bf01660a440d8418989f2062424b825304b2139c27d82d28413189c1e18337066a0bfc229842f005213ec1ea83e880b30cbc104403780b200da19fc37d03ca01120d4c037035214c2104c0370a620cfc0d4c20904a606a219fc257019a0f4c01d433d9646132458a407f87ae0174054807f00cd0cae0c385c3011d0ca611b84628647004c079431384ce2c1217dc37703be0bea188c4c915450c360e081bf14c10bee1918c1b058d0bd61d98c1509ed03561eb80d4832f12e40cb4235846a29b40df8b56846b071411a42f1838206e20cbc2c70bb2065a170c1c105c10bae2dd8bfd17ad0b6e007835705b505061ab814085c700541e3414182820bc2170c19b00a50b7e2648b8685b717740304275801e09d2166c2cd001a000c50142cd9496001c4f642bb802a00245034197832e121a157c00705750aae10c82aa83fb06fc2ca853d03f903ee20180fb08a504061a884a6815f142c26a4079855e2cda01dc0e3006e00ec104807903520b3412c8101015d060610781808233104c08c42d183ca0c2461e85d28597064c1fd40a386a60e5405142c98442306215dc1bf08b50ae60ee843e854f153403a429f800e00344f5425d86560b2212ac25d04a908e60f183b6820f041c11c830e853b0dec01a8135826a1122149c1bf05790a2626e83b2821f0704087428586f6043a0bac61f02e904460e781ef0972161c442407380e60fcc1b9811084f3035c5ed841681370d445f582f1075a0c5404d40a987ae017403380e308a202a2019c23701a9006e174832f0066006c1874033806615120bac19b000e05d2086c15d021903be00480ee81930054064411b854e046a099c1c102650476004811c842b13e42698293080507c61358214828b05140c3417f83ba0de40bf8c41068905de00a835103822fec5f583ff0bae176c5ef84270b2a06d40d984a7180a05dc14e81f104f21104122857484ef13245af426789922bfa131c26b185d037e1ab80de84b713245ac424986f20a0a11ac1c1149d0286142809d08460282119c4c9171101b6208806c84631324588409b88a6128404d42018a0a08dc032848f0401088e11a8231004d083618e8377050508061eb84ea83ff0fec0f5cbdb1821018e1968062838f14e4103403781c600da087c1e30a7e15cc22440b58aa2175402b82f5021e02d20d3cb3309922d0a0c4c4f90136125c10581a682bf0ca4014406386220c3c031801a819b038c06640fd82be057407e416b878202ca096c12d004d05a6115826b17d1059e4f984c913e105962f185f1095d01ee0d2807a818304dc1e280d48037112c00d40998176152c06081d307da10ac2258063005101ee0c38339039600e41ce807b00b202620abc5350a860cb4225815682c714fc1be83f482af0bec17e83930031039e07382228293092411982bb019904be09780b0824f3114550411b887a111a088c27b0125043628c829f0b5d03d616582d703d90266100809881b303645a581c5149903660e081bf14d1034600681c706aa12e407a40cf86ee077c61440c98012003c4f440c39402132450340bf82c6064c0cd8b66811b099c221826b0292023422340bd8382151a056c1bf001a1632054c0d102ad0286056811a810713245b4407189922caa036c43707460f7415c840e80d71324530406781c6033a031c393066a0bea029c5a70369013e17d835f0035013619980388097077419e4045984605fa00cc01903fd00c600c8188805b00641a1401b8032006a014c0190191009e054801989120064237847906d10066027848b0032044405f8027125224b41e5825f1255009e00c804f006211d4233847904b60e14031804d00da0f6405f8063005202f40b5816705d5006620d811102ca059c180801907fa043413180a1004e00b4617825b00c6044405f83f10be614e42d481d700d601c41068029017a13240b2816708360c0400c83fd021a098c0da89ab008a05ac0b3834500a619bc18682fa805b04440b2816708360c0400c83fd021a098c61781e31269009e4968027014100a60b581690096020c0334027860200641fe816502ce106c086826302d201140b5802d022202fc4858087051230bc0eb81dd133e061c0c680270052036418a862712b50286245804f8082106a026c167081a1254027804d0f0d006600c80c31352006405080c3878a0c4c2338479083601041c340198836010400c8277008a05a40b38c4c80330b6c2458169008a05ac01680c304c6122400c40c3822202fc1f28c6108e6036406182e107e217cc24683488033044405f8169008a05ac01683e508420fc42f9825b05c60b4400c847301b2141c11082df139624b4093808703d6144401342df899226ac4928499068d0b661bc8344851f0f2c2d9411189120442140c3c30a9504c62f885ba822311dc0068925099224b2022c04508de11e424483648107014c330406782d6059c0b4804b0d3a013c32f4045808a04c44d34045808a) (ReplayFast.packedGroup 6 0x14c008801500ee02a404b837903ba09ac04981b70bce101420085a50b520d2c5ec80670396177c56d409780a600d401b8015002201dc04b81dd04d606dc2d28bd90bbe0a042358bbc815303c456b826b00aa08ac0598af680ef03c40bc8baf0ab22b4c135816900aa06dc57982210b4a02a40668c1f024e107201bc03500a6001c50a8053006a00dc5ca81dd01261014200828700ce010e2cf85a900860b3a033c3790bc60be42f8845d18a6174c03b82d9078a0e341ef813702ba0f340338962808705bc0d9403780a600d406a8007142a03c40bc8097006e010c5e08099179e05dc5e84043800e02ec0f2837b0182174c1e48c1f0b3616942e7816f0a7d00de021803700b22e32060caf501322bec13c8afc812f004456a809915b6065404b40bb9776289c5e48099178a09e45e3403580a600d405d840701270de40ee80928177132405d403783960ce401b40bb80a600d40038a1301762e6c1be833f061605bc24940bb97360f2c1e281dd00220df45638aeb00ce095c09b8221064d024e240834902de17ac5ec82ce811713245c0403580a6001c00880150116024c01a823301ca04bc0604093800e004400a813f071203e405d408b800e00540ac80350126022a0acc007002200540bc813f03120e2209fc0f117022ec45d48a1d15a20f8c0548af0825f065417882b681f30bc40ca833a806b132401a40c195c211ac51840bb800e004456c846b1451024e2038007002a07740ea81c10b5212042f8836f01b60d2c04981d30abe2882049cbad03962892045cbb9146602645e14035880e001c006803503ca0dec0ac85eb027204fc60f8bd904e201d42e78c0f09620e440c8818f012608bc2ae40538116014c54c852f17be06ac558405380a6022c05d837903ba30c40aa80f9185d02ee09780bb1791022e029808b054a13240278a9e8117014c11182bf01820f9460f837d03ca092c1e78431051601dc0458af88447014c15f80bb018313245cd40bb8a7218ac1f2837d03ca10c4145843904420f1425b838f09dd022e11080c080a702ec04582ab1546088c5578195153209ac02981c11561088e55881c1153209ac312805313e601360c6804c8177022c05d415b83ba167c2d4826681770774131828e812f2b741118ade809b074c05d804d0896025c1c3412f825e2f12045c32f01160b4c29c85930b5207040d5825902e5022e197834102b6022c0cf8407186202dc29c836f06a2167c0e982ca86832ab40e085390b52068c54b433b89922e5a197c33b065d022e045855e867714e42d481d507e217cc01a81dd04c62e9a19bc4c917310cbe29c85a903aa2e641b38bca85a7132454e42cb93ea0b2c55a42b789922e9a155c0f1008502be0578b9a854b132454b428f83f62e7a0fbca93141e0cbc5c341bd83ee0df40e0802183be07dc0aa83f105720f941e78431037a0a943168191183e0d3c0108074835f06bc572415583ba0552143c0111591099e2ef83b3174509660ca8a9a84630c3452f80d714c5067e2648a9282ef06541784133972207040fb8a9481ef03dc02b412f832a0ae2072c4c91725035600a8b82815f001c0c98398809f0ddc61883a90515011e05784c9015e0cf4023831302ee013c0728b21164a2c9c0e08b2906ee0a145418129157600f406a41298786189c17f8315069630ea072c07b13fe001c593853b03820a6a027cb27009e2c9409e801b13fd013e29a832d02ae0f440278abb01ab0aac52340af867a011c18980af02ee2c5c5718b1b0382039458983cb02522c6458d8b1d050a0bac540835501a904a603d89fd000e0a3c58e40e59636032c58c813d003627f206ac03d148902be0238177067a020425481d7046e0c4c05784c916422c9c59483b302660ddc2d289ff04e201ec2248b24815f020411b8b1b038204cc13e89fd002201ec0478ab8810312a411b805d01aa1144040408f8c4e0f0c05982ff07360d0423480e5056e04bc09481b0808f09640238230804f023c27c819f015e009a023c267050e09640bb833d066e132458d804716310b160fe85f308c90a1e133825907c20cf42648015022a2c6a133c26704b32c7c0bb8b0504b22c9419e828716422c9c023c351008e081a143cb05076a2c9a12cc33d01f62c9a06ec0dd050d04861bb812084070cec195417784b205dc101425982ee2c3a0d6c4c9161d05de12c82d3067a05dc0d682c509920d7a0bbc17704b20b4c00d81ad04ce13244fe813d16350b161628b06803b0bf41dc801c858b2c0c5848b0b0972077c1bb84b1058a18ac1d488b084b30b4c12c8b0486bf2c6c13c8b1c82170ddc08542d386be05dc19e8267031213245898b1b05a62c721afc35f02ed062604c832d03110d7e19e8b0506be2ca459382d316410d7e04c89ff16522c9c0c98222852b0fc415841eb8382165429e8295182d05de0f5817704610d0e1d2846082ef0d0c0f58267067a06b40ca84c912e225bc58d835102ee07041d38c050c1e0d1a1a1c1eb04ce0cf419bc4c901f62c6a198c1df06ee06a20f5c331163e07ac5824335832a06020f5cb25162e065400a81818a722fc42cf818081af07ac06b432f838207741974331867a2c7c582833116422c9c1a881c107762ca2198cb27165211640ef89ff03820cbe1d98c150a8103ee0e0801506a2159407d42e583821892169c1df06ee)) (q (ReplayFast.packedGroup 6 0x50202cc0c90599015600780b4809700241064049804214bc5ef8b3f03be00f45248061167900ee1f885db074a0bca01bc47d004205e401d8b591672017404c8a8706f600dc5738049149e0b8c005800316862b0402c8a06809300fc023826b00aa012c1eb82c8806f0dec0f28021061200dc2cf804705f217c403a8049012502660108179007a010452782e3008e002c0018b4307c62b04503805915cd017601d802116722d640ef82a315ce0f5c02e850506de0c5406a8b430132152206ac02105d22d5c0cb8a0680930124060c03f149d00ee0108b4900762d0c18d8b590132072205ecc3b01330d445ab403b80422d2459c8b5906ee008417d8a07013200ec54381650b3e16a46078213185900ee23e802102f200f40208a4f008e002c1f1836715822b9c2d2824d007502660ef837700420a8c131804700820354543408f86fe1512022c005140100d61fd85d90a9d008601a811f00422f140108119023e00d40088adb002a2ecc0038a2b08d60f0c3138bbd05fe0c541a581c9179d008608c800d023e008405d80210082011c0ca8119000e004400680150182047c01a802102f20264097815b017a023c50f8af302ba011411085d10b6a07c2022c257078a01145db415d82e2083c14881a2811f00f40478a4282b700f452189ef00b22992097c22b039a166c2ce8bdf0b6e068c0b881f0823304bc0608119008d056613c8b9e823f1324060c0350042030401e800d04610306010811f05260af40e080c0823f008401a811e82ab00f452f411f807a297c0df811f1749051e09e8a1a827f01040234137807a2962099c5e30be20ddc2dd8485060d01160ef8377008904be0208020824f132451340358042010401a412586ae2f1a07bc03d14b9030601e8a60817700f45354099807a28fa01ac099006a00840038011001a02ec06080ed807a27ba060c54b007a0f0c51f40bd807a299a05dc00d002a02be01e8a648133026405d8035008e008405e81cb007a0d2c1f88539000217cc2d48551015e0a541a380c114dd02be53580af172903060df80f7036902660238021006a02ec04c80bd817a14e42d480c0817b14e42cf85a907f60d9c0c98a148133026401e8a67037e047c5e0404d8b76072417585eb062a0f145ec804c817700d402380bb02322e0a05dc047006a02ec05e811901da2e7a08cc5390b7216a41318181034605ec0b681f081db0fc42f985390c4216a41a881ab0382044c0828555068e26c44d7810104fe0dd41b8831908020492060cba103562f4205ecb950a7216a40d58bc6817702f402380bb006a03045c1826303be2eda060c035008e14e41f885a907ce2f441b38b9e817b02ec01a8bab006a03ec5df40bb8176011c29c85a906ce06ac5e540bb972a00d62648034815f06fc0d14035804200d40068011015e02ec01e829e8177152c01e83c3147502be01a80150042003401e8a56806b011c05783f10be600d405d80db01520d2c0e58a1b05ca2e9a01ac03501772e6c29c85a9082e2e6201ac3f10be602a401a8b88815f011c01080af0042011c05d80bd007a030453182af143503062038253141e02dc4f540bd804202ec22c8b7f01f62e4205dcb9b007a113c52d40af8176101c05780bd04a630c45c9836f0a8502f60318a10815f02640e5803d17260d2c52c80db037e02ba05dcb8b0132284c1298b9a816f06fc23280af9806304201ac407006a02dc1768342808700f452d403587e230c42fd85db07560c0c1ad4021806a011c01f8043015e003401084c9146d010e0578035008e02ec06080bd007e00340218a6a817b030405d80af006a011c01f8007001a299c00d89ee808707740b2804281770304057800d002a00d4023803f14c902be01080bd017603b405e802109922aac1f284c9015d03b607680bd01760082076c119017a00840608aa301320cb44f98505032603b453f4119804202f407c8021017a02cc05d84c901f62ac208bc3530ad903e62648aa081cb08a453a40d5883e089c61881550232027a060c4c9004102f601081dd185e084c20f404d8a6215ec12b4021806a011c010800d009a00fc51a404d806a011c010804d001a02f401f800d0182297c0ca830d0371030614f81dd001a072c04c834b14b205fc1bc816f0a8d02f601f8a5a809b003400a803f14ad0086010804d153a2a6c13c8a9e809b008429c815a804301340608301043e008454f8a9d03be070405e814706960d444f881cb152500860fd8021174d030602680c1153e2a5454e81df03820ecc2d485a30b1e15044f8809907622a4a060c04d02f204cc0c4845903ee0ae407d81931431013654b804d037a2e6a026c04d152d014e0ef8182809b2e6c5c581e5015a0ae4029804d14b502ee19a84c9155d02ce2648aaa815f0cc455940a986ee10ea04bc19f1541024e1bd834480ef064c0c04053815e284a01bc37b05a100d602980150022001c01a803715562a8453a89f308d62a8c033c12906ee2aca01bc4c9006a014c00389f1006a014c0088015006e03c45498a71152e101c059862707860c5417f8a7d0696045a01bc03500a6004400a80371526019c2358aa5154e09e4554406794ee29e413c8a7a806f2a4c04c83390c4e29ca01ac03500a6001c0088015006e019c4fc8a1f03ba09ac0b481b713f616945ec85df041228aa033c037006a) (q (ReplayFast.packedGroup 6 0x2d34503801d150e077c1bb81650142167c2d4862b059e0d8c25a801f011a093a00ec1df003a098c09f401d8006028a002c4c916ae2d341bb800500f62d5425c8077150e0ddc094801c80ef0ddc0b2862b069d00761bb8ac10176293c03d8b5500ee04cc00e862b062a1124260810a81770d54005809e80ef12a40eb8077014700f45274005940e04a4560800501430a0c242809e810309ac2038c2880fb096c59f40778a5616a4030407382ba095411b80e100c9009e28283d7046e039a011c4c90013009c03980770a860dbc0118a070012293c001809f06aa2d5a03bc0270046281c0048a4f00060fc43118b55149e2d5c11a8355043a2d62039c0270012293c5a183530046281c001856c801300fc00440278046009c039800700ee008c01380730a7616a40038b7b038206d41088bec804f0024013803f046a01b6003853b053500be03e8074804f00240118027145a0ed40e08075143e131421a80cb04ba08dc51781071456057425c828513e6023c1c0802d00520d844f781cf06aa0344378889100ae06640174027801a00fc4f740098046011c013806d140e2cbc040800904c6077c5ac40098012018c5a14081806e2cba036c027008e008c1358073000e01dc5bd806d01f6018c5b6407380422832036c00716f60b845bc4027808e009c036826b00c609740408b5716b2041c5aa8ae709720354543808f070200b4014850906c2136c0e7823501ba21da036c027008e01b4039807f034614ec2d4407f838208d401e8ab080e7001c29d807502b62f42036c023145a06ac0e080630b4628bc5158529050a08744f9835501d9009e0118027140e2d0c004811516ad009e03983b504c2008c15d804704d628b44ed89dd14da020457e853b0b26098c2b681d7069a061c0be818b031a08845f88241042e009c01e807f156203fc08e806d06b901ce0118a1f000e05a45da401780aa01cc59b802100aa01cc00b833d007e296c59b8b9516c62e64050801b170102860df800d03fa081c1ab85db0c4610d4253805705aa0ebc05040738036005c02a8047014601cc06b803f00422922051c01b002e011c0208017008e00fc02a80bb16be266c4cc8a891656294c0df80a306a6040c2c985a9182e0ef40da824503b20784139826c817700fc05d8b3314ae2a4c006805d170d02ee05d80d7801e045a05dca49076a298205bc1bf001a0daa02ac01b00a902560108b4c80ab132400b8023067a2ebc5a68bc9007e01540208aaa80ab29ac0df853f0b46163c60b821704322b5c09280548047006c2648095004602dc1718021006e293c0e98353056502de00b80af807e011a04ac0230042069a011c095015e02dc264803f14aa0d4c5be8b7b038a008c0208a8e816f025400b81ac815f02542648b6c812b132400b8047012a00fc1f580af149e2d541a98b5916ae041c11a81ef039e09ba057c017008e025401f83b504c229b204ac017008e2d0c1f58bb717662ed40e0828500822a8202ec3f10a7200042f985a90aa201ba00bc01b012a005c0578b6300ba047c59b40af812a005c59b8095002e2e0400a8539040e2e6204ac4c900bb006c00b8baf1792025418a8333002e2d345e28bc70972017204ac017172a2f245d78505061e2bdc1b78415178e041c11c8bc509722aac01e823514d6073c0f783571109017600a81c106da017405d8aaa80fb17c422f40178036005a01bc03700422d52039c0211665005e22c8073015e005c024cb3f00422daa00bc01700e6025403e80af007a101c0248155167602dc5b3404981ae2cac524800f0091035e083830d01ae04445b440af80e6005c04a807d007a101c0f38205015e2cfc1628a62815f01cc00b803d080e05bc0e781ef015e2cf45248351097208ea057c3b5061a29841a980a302da120c442407d80e62ce400b80af00fa00845b240af80e62e8459c8095173a02bc0ac8b64815f0ed45cf4099826a10ea04ac073166602540108b5e812b005c04c807d8666069404a807c8133005c0f3807316662e245c28205170e070425c803d0b0e073c0f7888480e71324039801702e200f422c809905c6045204ccb7b006e2f32039c01700e600f41718235034616a429e83e716ae0854536407f96aa0ed45e6407387d62d0c5d98bb5176e12e40d581c10b4614a42528355015d005e078801702ee02640bf818109922a144c0897d16562cf41a882c309ea15b42f585f3157a003c60f8bd90a7a01fc28981dd0a6e2b940e181bb0ba608b4112813900e50606597803708b22d520bfc021002a05fc264811516d105fe00a8021022a2dea04cc0f1010205fc0c084c9080e2a14572813901322cfa0c0cae716722a1c06a8b5882ff05dc0bf8407099200540c084c9076a2a720c0c3f105ce0f9c5d3417f82ee00540788081022a2f4457e81f9156105de0d3802102ee05ee13b817082ef0fac0bd84c9170a2a4c5c38177171105ee5508bb5176e0fac5d9817786f6043a07fcafd01fe2ac20b8cb6d00422d0a0b6c00f02d905be5d183b5167505b61a98bf908c905a629d807482bb0954623415b84d60efa0a0cb4700122822097c04513ee001c55e40458022011208cca85002a2a4a06ac37b04710326064801500122802064cb33000e283a05ac1e305e902660f1818480df117c1aa806100de15da03ac1c10b2616a4144405d801e) (ReplayFast.packedGroup 6 0x2e0200cc01300520064013cb9f17060ed45ca4019802600a400b80c9004e14e41f8859300ea176c00c8ba314322bb402f8175064a066c01583ad042e029c0698acc8053018c00d8013005228545cf8ba1016a2e72014c01b002600cc0208a19174e001c2228047007e00a2020c1c10082285c5d2800706d501060e08285028d00ce5cc8b9b142607040f180070a7e0bd42d18b970b1e13cc0744029802e0a7c18685390b2601d40b98ba303362862009c029002600a41888029099200cc028807b008101462648029144601445df404197560bdc5df40338052132401984c900522eea019cbbd17822efc019810e805300a42648009155500a6020805509920024014804d00ca071c5e3406b86a60d445284069949601bc5a2404180361324004804d144e2f24003800902b6011c01f80b714d500ce1cf8aa2805f13244ff40278402009a00ccb87141e13dc5c2400b801600bc00c8bc700122e7a00cc02f0032002c014804d002e0ed40198a2680532ebc0048b8280170104017800b00520cdc130803d00d5010600c82df001700a40178019002e002c0208115002e13240198a128083010400c802f002e002c014807500d214ec5074069804600ba020c019011500a61c583ef00520d4400c802f002e002c2b64029834e00660178019008200a40048017173e2854028c00702d100a60208019005e2f1c00b8a27005204f45e24041803201340174019803200f42648029005e005c020829f061a01445d1847f14310146017801700a2297c09e89ea80a301dc09f40419732284c09e8b968053032c0174019899200bc047803d039e0264028838103d2097400b8b3f166e2cf45248b3b005201cc00e84b9038a0d5400c83c10082221416b8068813300bc043c15700ff007459f4019803205ac0588251025901a60d880b080870054021404b8022001c4fc4043800e287a017c0430096021c021804b005e2f045dd806917562efc0e0835101f607ac5de8623043901a65dd803d01b2299c5df800d06aa01d429d8a23008201ec0238bbd0356160c10e402f8086012c034807f005e2f4417b8bb6805f00bc1bb803d14ca0204536402f801a00bc03e8bd0805f0ddc0178bb503fa0d4c158407f978e0bdc5d740698086012c034807f009600f4050809914da29bc1bb8041008e09ac0d18c490b460d2c2c781d108ae28fa04cc099009502865358099801a08f409f408d921224341fb408797422e345ca8b9f06ee03dc017c00d005d010e2648079008601040238087172201dc09b4087807a021c5d38a6300ef00341aa807700e9021e186840706ee04ec05484810be2075c04384a915d9021e2548075001a2902040c1050be2081a03ec53900e901e60028b3480872cdc5cc8b9b1716010c0e0800d098a088411b8aeb07960a5c0898539018e02b406284ad0b5218840ed8247094a128c1568359021901de2f880da80cb00540038a1c80b30d440774053803a2d62026c0451671012e0028b4880671064103402d834a080c146401d8096005c016804d025e2a145008b3903c62cdc222837b15fe00740194051828a082c102402d809a2ce455e812f166e00b459983af167a1614599402d80962cdc5008abd011e018c59d8b3d00a200b45244051897207141aa84a50a061882026c04b00771324022402d870200b401d404b800a00c2022c009169900ee17e85bf06c20e040af4031966a004e2648b48801700f402c400580fa00ec002800b00262d0c5a6837715ce2ce40188b2f03be08ac15180530582167c177813080632d341bb803105c601145aa831b017901160d280eb065500c6079828316aa0c541d040138016001403c81a709922b941e582eb06a22cf2005c00500162d0c01d8b3900622c145a6837700262cbc02581df06ce013413185a505de180a009cb4d160a09ac0028b43002608dc254832904ae075c5aa83c5036e0c6c16e830480272c145a18ac1002612a40eb8262806300140058b4300762d340228b2f009600c4026404b965e077c1bb8ac100260c8c1f281a916a901160058b4d00760014022837716862b04009832916aa0c6c2a4803186a60302005c3ef001600c402380a9080e17ac2f785f317b209c4214853d01fa13240434031800a00ec1f7800b034e13245958031009a0d4c019c03f149100c6121804e80170fbc1bb803b09520ca40eb800b008e02040288b3a8017002c25480650076068411b83ef008a010407a803100660f14264824304be2a12022c0e3046e12a4032819d029203340a781ec807700140228b4716b20504504831d00761182022c0790016012c061401f89920322005c1a7000b01f400f8005008a2ce403b800b008e02a420385eb0bde17cc5ec8271085214f407e808786ee260459581df019e014c1fd8c11180212d41328269047e07d410d811a80ef0ddc03b800b008e02a40d785ea80ef01ec1bb800b008e2cec25481d700a3026459e400b807e0ddc52480510016013a022c0051672007c0028377008a01460948abc808b0114027401f800a2cda00ec003010e0542002c00509922d34597837703be0074573822b00a60b042cf83150be211c41a2401d89922d341bb8005165e007400f803f0082293c543837702ca02842d4800b0a262b04028804c803f077c5a6804704d600dc14c85e6803b02e42648005165e)))) (q (q (ReplayFast.packedGroup 5 0xca017c0ab0241006e015801a803300ac00c8096804f2e240e0810f004e058c5c28085062a069401c402b8032000c015802f17062e7c5ca8379010100be0158003005e14e42c985a907062e641bc8c310752097a017c02b000600645c08b8706f200ba015c0030032001c264853907e217cc015804105ee2f1a020c24905b20c5418d835107422f32015c07517690066001801900562a7454c8301043e070413e8033852e29f2015c019000e000c180821f00f60fc42f285f3095e00a65cb8b99021e2e6a00cc0190037132403e8ab08033000c00c83f10be6179425740198166001c00184c900f6004e5e28bc717920df408740078026001c0b380130032006c01f829e803700a400d80128053000c014837900261324094804a805300a4009c01300562a64019802b00262a7c02780028067004c0158a96805f070413e829715d100ae0018013006601040158379009e0a5c0178ba6808328540278a1a80572e7c0158ba08067004c0018b99142600ac5cd402f82122bba009c033005e000c020801309922a84264805915610106019802f000613245598377156204a40e080e4806702cc017c003003200cc26480f1005e0de404f8c3108260fc42f2825f049210dc1ef838d081210b4046814300da07045da402f86f2027c1a5852f08ae00bc56f82b515b900be1bc809f1862104c00085690a72164c10c81d1014a2f4451689dd005d00ce2648539179216a40f183b3178d00be1f28be117ae092421b8321063e15fa00cc003003200bc064812f000e0f0c31382ff062a0d2c50981c9143500be0238019000600bc54b8a9900b62a7a017c003003201f45cc82bf173d00ae0e0853f02c6009c2d180250111009e1be81e3054e14fa00cc019000e00ac013801280570064003802e804f0064001801b000e00a41bc802704d607040d58c490b520d2c2f882ff08760f0c0254029800e049a013c4c9145900660138019004e14bc5ef81ab09922ac2013c003008e14e42d481ab02b6009c15f8bd0804f056c2648bc880371324021401989922a0a009c4c913e5000e0098019166a000c599801701922cf459b83510ada2cda001c01900262cd4043801900262cf400c801316762cd459b801b14022ce4542800314922cfc0f1803f053a0c4a001c00300b900660098019004e2e4417b8b7e804f004c00c8a95004e2e4403d8a11000e07041b58b92804f00640098b910032004c5c58b8f152a07041428b928033004c00c8a9d004e2a4c1da8a96804f2a7400d89f1019604f454d4019802600a400c802707d603240158033170e2e9c1308445015e2982019c3eb019201f2015cb99038e) (ReplayFast.packedGroup 4 0x9604a8b74803b0074598401b8992001a004c00916e900662648b70800f00840128b330036001c59f803d1492003c00b8a0100322cf2012c01300fd007e01e80068037008403c401983be071416d80df004a07fa009c021003200c401d815702f2189c2358315167a2cec0098035167d0066010800480172cbc001c00b0005001e0038a87029a001e0028007009a2d22003c00300e200140a58007003a0fe2003c003002e006400d801f07de111402385390a5e16a421285ed012600fc003401b96a62d1c0a08a0903ba14e41f8859f0c42176c1638b5b01362d7200cc01708ae189c1a5832d07f2006c04985eb17b200642e7401b8c4e0cb400b81e50c4e0c545028b4f032e2d4200cc4c9002702fc500400780d601a2001c003000a000c00c8011000e004c08c8a7106022a5c10f81288027001c00c801501f2001c00c80110006004c264806714e9004e059800780320054009801b000e000c5c08379004e2e1a00dc00700260064008800300360de4094807b15962b3c0878acc8037001c03d801300060c0410f80288027000c00380190026005400d837909922ed45db802d021e2eca00dc01502c1004e0038019000601ec00884c900260de40948add15be043c56d40198056006c54c8019000e000c1808a9f152e087c0178a9b0652)) (q (ReplayFast.packedGroup 3 0xc04006400996ca00240064011801a00a407d8016801b00a40068b65004600340088b6505422dea008c019002a00445b6802715890036264802b161a00345298019005e00540088b5f1586009e01e8027025100be02d8b6a805700ac006c019001a132402780488033000c00c802100362d22007c275013a1944095827b06ae03bc0078317063600bc2d08576805f30ac0e2806103e6024429c853f0c42048c252402d800e2caa015c03f14a5009e0138152804b05e401240238552295200bc0170046282c09e8b66804b00dc012401980322d82014c40b16e9009e0138b6f06f62dca013c37d06f22dda002c0051659) (q (ReplayFast.packedGroup 2 0xc0048001800a001c00084c9004900160058003099200b2000c00100060034009815700090036001801d0036014a000c003005a0004264800a8003006c5a18b4d003e293c1a982e3000e011400c84550002188c2a8823516ae0404007805680130024041800d002205ea006c029001a00640318016801b) (ReplayFast.packedGroup 0 0xc01080008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18906 : (runProg 6 (evenMask 217) (s18906,get4 s18906 0) p18906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h69 h82 h85 h89 h105 h114 h115 h118 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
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
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u119 := (R u125 (R u117 (R u113 Z2718 113) 117) 125)
  have u101 := (R u125 (R u117 (R u113 Z2724 113) 117) 125)
  have good : Claims4 f s18906 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5270,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1235 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2304,Z3715⟩,⟨⟨Z346,Z5473,Z346,Z346⟩,⟨(R u32 Z1533 32),(R Z7071 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2646,Z4804⟩,⟨⟨(R u69 Z646 69),Z5958,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1765,(R Z7401 u82 82),Z1765,Z1765⟩,Z3158,Z4972⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6359 u82 82) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2021,(R (R Z7689 u89 89) u101 101),Z2021,Z2021⟩,Z3454,Z5083⟩⟩,⟨⟨⟨Z158,Z5319,Z158,Z158⟩,⟨Z1360,(R Z6844 u119 119),Z1360,Z1360⟩,(R u48 Z2363 48),Z3816⟩,⟨⟨Z472,Z5542,Z472,Z472⟩,⟨(R u32 Z1576 32),(R Z7130 u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2755 u50 50) u53 53),Z4910⟩,⟨⟨Z702,(R Z6046 u82 82),Z702,Z702⟩,⟨Z1827,(R Z7454 u105 105),Z1827,Z1827⟩,(R u112 (R u96 Z3306 96) 112),Z4997⟩,⟨⟨Z1023,Z6428,Z1023,Z1023⟩,⟨(R u112 Z2076 112),(R (R (R Z7714 u89 89) u105 105) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3506,Z5144⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5363,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1419 32),(R Z6921 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2409 48),Z3863⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5669,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1624,(R (R Z7208 u82 82) u105 105),Z1624,Z1624⟩,(R (R Z2887 u118 118) u119 119),Z4931⟩,⟨⟨Z739,(R Z6126 u89 89),Z739,Z739⟩,⟨Z1869,(R (R Z7523 u82 82) u101 101),Z1869,Z1869⟩,Z3333,Z5029⟩,⟨⟨(R u21 Z1102 21),(R Z6572 u101 101),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2180,(R (R Z7778 u105 105) u119 119),Z2180,Z2180⟩,Z3589,Z5192⟩⟩,⟨⟨⟨Z288,Z5405,Z288,Z288⟩,⟨(R u96 Z1458 96),(R (R Z6987 u89 89) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2473 112),Z4736⟩,⟨⟨Z591,Z5815,Z591,Z591⟩,⟨(R u96 Z1654 96),(R Z7279 u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u123 Z3032 123),Z4947⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6266 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1968,(R Z7579 u89 89),Z1968,Z1968⟩,Z3394,Z5059⟩,⟨⟨(R u21 Z1162 21),(R (R Z6640 u105 105) u119 119),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u48 Z2248 48),Z3645,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5275,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1244 96),(R (R Z6802 u82 82) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2318 u61 61),Z3756⟩,⟨⟨Z357,Z5480,Z357,Z357⟩,⟨(R u96 Z1547 96),(R Z7096 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2671,Z4812⟩,⟨⟨Z654,(R Z6001 u105 105),Z654,Z654⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7406 u82 82) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u125 (R u122 Z3190 122) 125),Z4976⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6368 u82 82),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z2028 u119 119),(R (R Z7693 u89 89) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3462,Z5097⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5342,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1372,(R (R Z6858 u101 101) u118 118),Z1372,Z1372⟩,(R u112 Z2378 112),Z3823⟩,⟨⟨Z498,Z5548,Z498,Z498⟩,⟨(R u32 Z1581 32),(R Z7141 u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2795,Z4916⟩,⟨⟨Z714,Z6066,Z714,Z714⟩,⟨Z1845,(R (R Z7470 u105 105) u119 119),Z1845,Z1845⟩,Z3318,Z5004⟩,⟨⟨(R Z1037 u82 82),(R Z6498 u89 89),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u57 Z2095 57),(R Z7733 u101 101),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3524,Z5152⟩⟩,⟨⟨⟨Z260,Z5368,Z260,Z260⟩,⟨(R u32 Z1426 32),(R (R Z6948 u82 82) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2431 112),Z3873⟩,⟨⟨Z544,Z5743,Z544,Z544⟩,⟨(R u32 Z1642 32),(R (R Z7241 u89 89) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u57 (R u49 Z2913 49) 57),Z4935⟩,⟨⟨Z747,Z6148,Z747,Z747⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7532 u82 82) u105 105),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3341,Z5033⟩,⟨⟨Z1121,(R Z6588 u119 119),Z1121,Z1121⟩,⟨Z2202,(R (R (R Z7799 u101 101) u105 105) u119 119),Z2202,Z2202⟩,Z3615,Z5196⟩⟩,⟨⟨⟨Z300,Z5422,Z300,Z300⟩,⟨(R u21 Z1480 21),(R Z7004 u118 118),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2477 112),Z4754⟩,⟨⟨Z613,Z5849,Z613,Z613⟩,⟨(R u96 Z1658 96),(R Z7343 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u123 (R Z3048 u121 121) 123),Z4951⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6274 u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z7583 u89 89) u118 118),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3412,Z5064⟩,⟨⟨Z1191,(R Z6717 u82 82),Z1191,Z1191⟩,(R u48 Z2260 48),Z3661,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5298,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1261 57),(R Z6830 u89 89),(R u57 Z1261 57),(R u57 Z1261 57)⟩,(R u48 Z2349 48),Z3761⟩,⟨⟨Z378,Z5490,Z378,Z378⟩,⟨(R u96 Z1557 96),(R Z7103 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2675 u114 114) u115 115),Z4870⟩,⟨⟨Z676,(R Z6012 u118 118),Z676,Z676⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7434 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z3235 u61 61),Z4981⟩,⟨⟨Z991,(R (R Z6376 u82 82) u105 105),Z991,Z991⟩,⟨(R u48 Z2050 48),(R (R Z7700 u89 89) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3491,Z5116⟩⟩,⟨⟨⟨Z186,Z5347,Z186,Z186⟩,⟨(R u123 Z1395 123),(R Z6870 u119 119),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2389 112),Z3827⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5582,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1601 96),(R (R Z7153 u105 105) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2810 u51 51) u53 53),Z4923⟩,⟨⟨Z720,(R Z6082 u118 118),Z720,Z720⟩,⟨Z1850,(R (R Z7497 u82 82) u119 119),Z1850,Z1850⟩,Z3322,Z5014⟩,⟨⟨(R u21 Z1044 21),(R (R Z6507 u89 89) u105 105),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2158,(R (R Z7744 u101 101) u119 119),Z2158,Z2158⟩,Z3531,Z5173⟩⟩,⟨⟨⟨Z266,Z5379,Z266,Z266⟩,⟨(R u96 Z1440 96),(R (R Z6954 u82 82) u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2436 112),Z3877⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5749,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1646 96),(R Z7249 u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u122 Z2991 122),Z4939⟩,⟨⟨Z771,(R Z6178 u82 82),Z771,Z771⟩,⟨Z1930,(R (R (R Z7541 u82 82) u101 101) u118 118),Z1930,Z1930⟩,Z3372,Z5042⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6608 u101 101),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u123 Z2232 123),(R (R (R Z7823 u105 105) u118 118) u119 119),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3619,Z5201⟩⟩,⟨⟨⟨Z320,Z5430,Z320,Z320⟩,⟨Z1519,(R Z7042 u89 89),Z1519,Z1519⟩,(R u112 Z2481 112),Z4763⟩,⟨⟨Z618,Z5869,Z618,Z618⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7354 u101 101),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z3052,Z4962⟩,⟨⟨Z900,(R Z6307 u89 89),Z900,Z900⟩,⟨Z1978,(R Z7598 u105 105),Z1978,Z1978⟩,Z3433,Z5068⟩,⟨⟨(R u32 Z1206 32),(R Z6737 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2275 112),Z3668,Z5261⟩⟩⟩,⟨⟨⟨⟨Z152,Z5306,Z152,Z152⟩,⟨Z1315,(R (R Z6834 u89 89) u118 118),Z1315,Z1315⟩,(R u48 Z2359 48),Z3799⟩,⟨⟨Z403,Z5506,Z403,Z403⟩,⟨Z1572,(R (R Z7121 u89 89) u105 105),Z1572,Z1572⟩,Z2748,Z4904⟩,⟨⟨Z693,Z6034,Z693,Z693⟩,⟨Z1820,(R Z7438 u89 89),Z1820,Z1820⟩,(R u48 (R u32 Z3280 32) 48),Z4992⟩,⟨⟨Z1004,(R Z6405 u89 89),Z1004,Z1004⟩,⟨(R u112 Z2065 112),(R (R (R Z7707 u89 89) u101 101) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3500,Z5138⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5357,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1407 u89 89),(R Z6903 u82 82),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2404 48),Z3854⟩,⟨⟨Z512,Z5624,Z512,Z512⟩,⟨(R u96 Z1605 96),(R Z7191 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2841,Z4927⟩,⟨⟨Z735,Z6108,Z735,Z735⟩,⟨Z1860,(R (R (R Z7515 u82 82) u89 89) u105 105),Z1860,Z1860⟩,Z3326,Z5018⟩,⟨⟨Z1095,Z6536,Z1095,Z1095⟩,⟨(R u122 Z2176 122),(R (R Z7759 u118 118) u119 119),(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3560,Z5185⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5390,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u96 Z1450 96),(R Z6983 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2466 48),Z3881⟩,⟨⟨Z567,Z5788,Z567,Z567⟩,⟨(R u96 Z1650 96),(R (R Z7267 u101 101) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4943⟩,⟨⟨Z775,(R Z6202 u101 101),Z775,Z775⟩,⟨Z1944,(R (R (R Z7548 u82 82) u105 105) u119 119),Z1944,Z1944⟩,Z3385,Z5053⟩,⟨⟨(R u21 Z1151 21),(R Z6632 u105 105),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2237 u105 105),Z3639,Z5212⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5464,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u32 Z1523 32),(R Z7048 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2485 112),Z4775⟩,⟨⟨Z634,Z5887,Z634,Z634⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7371 u101 101),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u123 (R u122 Z3080 122) 123),Z4968⟩,⟨⟨Z936,(R Z6334 u119 119),Z936,Z936⟩,⟨Z1990,(R Z7612 u105 105),Z1990,Z1990⟩,Z3443,Z5072⟩,⟨⟨(R u32 Z1216 32),(R Z6757 u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2286 112),Z3677,Z5265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5271,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1236 96),(R Z6796 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2308,Z3719⟩,⟨⟨(R Z351 u67 67),Z5476,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1534 32),(R Z7075 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2647,Z4805⟩,⟨⟨Z647,(R Z5986 u89 89),Z647,Z647⟩,⟨Z1770,(R Z7402 u82 82),Z1770,Z1770⟩,(R (R Z3180 u58 58) u61 61),Z4973⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6360 u82 82) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z7690 u89 89) u105 105),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,Z3455,Z5087⟩⟩,⟨⟨⟨Z159,Z5327,Z159,Z159⟩,⟨Z1363,(R Z6849 u105 105),Z1363,Z1363⟩,(R u48 Z2364 48),Z3817⟩,⟨⟨Z475,Z5544,Z475,Z475⟩,⟨(R u32 Z1577 32),(R Z7138 u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2756 u50 50) u53 53),Z4911⟩,⟨⟨Z703,(R Z6048 u82 82),Z703,Z703⟩,⟨Z1828,(R (R Z7461 u101 101) u105 105),Z1828,Z1828⟩,(R u112 (R u96 Z3309 96) 112),Z4999⟩,⟨⟨Z1024,(R Z6432 u118 118),Z1024,Z1024⟩,⟨Z2084,(R (R Z7718 u89 89) u118 118),Z2084,Z2084⟩,Z3517,Z5145⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),Z5365,(R (R (R u69 Z244 69) u85 85) u101 101),(R (R (R u69 Z244 69) u85 85) u101 101)⟩,⟨(R u32 Z1420 32),(R Z6925 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2411 48),Z3864⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5711,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),(R Z7216 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2890 u118 118) u119 119),Z4932⟩,⟨⟨Z740,Z6136,Z740,Z740⟩,⟨Z1870,(R (R Z7524 u82 82) u105 105),Z1870,Z1870⟩,Z3335,Z5030⟩,⟨⟨(R u21 Z1104 21),(R Z6574 u105 105),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u122 Z2182 122),(R (R Z7787 u118 118) u119 119),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3595,Z5193⟩⟩,⟨⟨⟨Z289,Z5414,Z289,Z289⟩,⟨Z1466,(R (R Z6988 u89 89) u119 119),Z1466,Z1466⟩,(R u112 Z2474 112),Z4742⟩,⟨⟨Z593,Z5816,Z593,Z593⟩,⟨(R u96 Z1655 96),(R Z7296 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u123 Z3035 123),Z4948⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6267 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z7580 u89 89) u101 101),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3395,Z5060⟩,⟨⟨(R u21 Z1164 21),(R Z6656 u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2249 48),Z3649,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5277,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1245 96),(R Z6807 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2319 u61 61),Z3758⟩,⟨⟨Z359,Z5484,Z359,Z359⟩,⟨(R u96 Z1548 96),Z7098,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2672,Z4817⟩,⟨⟨(R u69 Z659 69),(R Z6002 u105 105),(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7407 u82 82) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u125 (R u122 Z3191 122) 125),Z4977⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6370 u82 82) u101 101),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2039 48),(R (R Z7697 u89 89) u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3464,Z5101⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5344,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1374,(R Z6863 u105 105),Z1374,Z1374⟩,(R u112 Z2385 112),Z3824⟩,⟨⟨Z501,Z5555,Z501,Z501⟩,⟨(R u32 Z1582 32),(R (R Z7145 u101 101) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2796,Z4920⟩,⟨⟨Z715,(R Z6070 u101 101),Z715,Z715⟩,⟨Z1846,(R (R Z7490 u82 82) u89 89),Z1846,Z1846⟩,Z3319,Z5006⟩,⟨⟨(R Z1039 u82 82),(R (R Z6502 u89 89) u101 101),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7734 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3525,Z5156⟩⟩,⟨⟨⟨Z261,Z5374,Z261,Z261⟩,⟨(R u32 Z1430 32),(R Z6949 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2432 112),Z3874⟩,⟨⟨Z548,Z5744,Z548,Z548⟩,⟨(R u96 Z1643 96),(R Z7242 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u122 Z2984 122),Z4936⟩,⟨⟨Z748,(R Z6150 u118 118),Z748,Z748⟩,⟨Z1924,(R (R Z7534 u82 82) u118 118),Z1924,Z1924⟩,Z3351,Z5034⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6602 u101 101) u105 105),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2204,(R (R (R Z7808 u101 101) u118 118) u119 119),Z2204,Z2204⟩,Z3616,Z5197⟩⟩,⟨⟨⟨Z308,Z5423,Z308,Z308⟩,⟨(R u21 Z1483 21),(R (R Z7009 u101 101) u105 105),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2478 112),Z4757⟩,⟨⟨Z614,Z5859,Z614,Z614⟩,⟨Z1712,(R (R Z7345 u89 89) u101 101),Z1712,Z1712⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123),Z4952⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6278 u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1975 u101 101) u118 118),(R (R Z7584 u89 89) u119 119),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,Z3424,Z5065⟩,⟨⟨(R Z1195 u85 85),(R Z6720 u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2261 48),Z3663,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5303,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1267 57),(R (R Z6831 u89 89) u101 101),(R u57 Z1267 57),(R u57 Z1267 57)⟩,(R u48 Z2350 48),Z3762⟩,⟨⟨Z379,Z5493,Z379,Z379⟩,⟨(R u96 Z1558 96),(R Z7118 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2676 u114 114) u115 115),Z4875⟩,⟨⟨Z678,(R Z6016 u119 119),Z678,Z678⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7435 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z3236 u59 59),Z4983⟩,⟨⟨Z992,(R Z6380 u82 82),Z992,Z992⟩,⟨(R u112 Z2058 112),(R (R Z7701 u89 89) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3495,Z5122⟩⟩,⟨⟨⟨Z187,Z5353,Z187,Z187⟩,⟨Z1403,(R (R Z6874 u118 118) u119 119),Z1403,Z1403⟩,(R u112 Z2390 112),Z3829⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5588,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1602 96),(R (R Z7154 u105 105) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2812 u51 51),Z4924⟩,⟨⟨Z721,(R Z6084 u118 118),Z721,Z721⟩,⟨Z1854,(R (R Z7512 u82 82) u89 89),Z1854,Z1854⟩,Z3323,Z5015⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z6512 u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2159 u58 58),(R Z7748 u105 105),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3533,Z5177⟩⟩,⟨⟨⟨Z267,Z5380,Z267,Z267⟩,⟨(R u96 Z1444 96),(R Z6960 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2437 112),Z3878⟩,⟨⟨(R Z563 u67 67),Z5760,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1647 96),(R Z7250 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4940⟩,⟨⟨Z772,(R Z6180 u82 82),Z772,Z772⟩,⟨Z1931,(R (R (R Z7542 u82 82) u101 101) u119 119),Z1931,Z1931⟩,Z3375,Z5044⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z6610 u101 101) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2233,Z3620,Z5203⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5455,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1520 32),Z7044,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2482 112),Z4767⟩,⟨⟨Z621,Z5870,Z621,Z621⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7355 u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z3075 u58 58) u59 59),Z4965⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6318 u101 101),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1981,(R Z7601 u119 119),Z1981,Z1981⟩,Z3434,Z5069⟩,⟨⟨(R u32 Z1209 32),(R Z6741 u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2279 112),Z3670,Z5262⟩⟩⟩,⟨⟨⟨⟨Z153,Z5309,Z153,Z153⟩,⟨Z1328,(R (R Z6835 u89 89) u119 119),Z1328,Z1328⟩,(R u48 Z2360 48),Z3800⟩,⟨⟨Z405,Z5507,Z405,Z405⟩,⟨(R u32 Z1573 32),(R Z7122 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2749,Z4905⟩,⟨⟨Z694,Z6036,Z694,Z694⟩,⟨Z1821,(R (R Z7439 u89 89) u118 118),Z1821,Z1821⟩,(R u48 (R u32 Z3283 32) 48),Z4994⟩,⟨⟨Z1005,(R Z6407 u89 89),Z1005,Z1005⟩,⟨(R u112 Z2067 112),(R (R (R Z7708 u89 89) u101 101) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3501,Z5139⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5358,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1413,(R Z6906 u89 89),Z1413,Z1413⟩,(R u48 Z2405 48),Z3859⟩,⟨⟨Z518,Z5649,Z518,Z518⟩,⟨(R u96 Z1606 96),(R Z7195 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2856,Z4928⟩,⟨⟨Z736,Z6110,Z736,Z736⟩,⟨Z1863,(R (R Z7516 u82 82) u89 89),Z1863,Z1863⟩,Z3327,Z5019⟩,⟨⟨(R u21 Z1099 21),(R Z6542 u105 105),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2177,(R (R Z7769 u101 101) u105 105),Z2177,Z2177⟩,Z3564,Z5186⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5394,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u96 Z1451 96),(R (R Z6984 u89 89) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2467 48),Z3885⟩,⟨⟨Z580,Z5811,Z580,Z580⟩,⟨(R u96 Z1651 96),(R Z7272 u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4944⟩,⟨⟨Z777,(R Z6206 u105 105),Z777,Z777⟩,⟨Z1946,(R (R Z7553 u82 82) u119 119),Z1946,Z1946⟩,Z3388,Z5055⟩,⟨⟨(R u21 Z1152 21),(R (R Z6633 u105 105) u118 118),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2242,Z3641,Z5213⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5469,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u32 Z1530 32),(R Z7049 u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2487 112),Z4779⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5895,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7377 u105 105),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R u125 (R u117 Z3133 117) 125),Z4969⟩,⟨⟨Z941,(R Z6352 u82 82),Z941,Z941⟩,⟨Z1993,(R (R Z7613 u105 105) u118 118),Z1993,Z1993⟩,Z3446,Z5074⟩,⟨⟨(R u32 Z1218 32),(R Z6772 u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2287 112),Z3706,Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5272,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1238 96),(R (R Z6798 u82 82) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2310,Z3733⟩,⟨⟨Z353,Z5477,Z353,Z353⟩,⟨(R u32 Z1535 32),(R (R Z7084 u82 82) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2648,Z4807⟩,⟨⟨(R u69 Z652 69),Z5992,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7404 u82 82) u105 105),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R (R Z3181 u58 58) u61 61),Z4974⟩,⟨⟨Z967,(R Z6362 u82 82),Z967,Z967⟩,⟨(R Z2025 u101 101),(R Z7691 u89 89),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3456,Z5093⟩⟩,⟨⟨⟨Z160,Z5328,Z160,Z160⟩,⟨Z1368,(R Z6852 u119 119),Z1368,Z1368⟩,(R u112 Z2375 112),Z3820⟩,⟨⟨(R Z480 u9 9),Z5545,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1578 32),Z7139,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2757 u50 50) u53 53),Z4912⟩,⟨⟨Z704,(R Z6058 u89 89),Z704,Z704⟩,⟨Z1834,(R Z7468 u105 105),Z1834,Z1834⟩,(R u112 (R u96 Z3310 96) 112),Z5001⟩,⟨⟨Z1025,(R Z6436 u119 119),Z1025,Z1025⟩,⟨(R u57 Z2086 57),(R (R Z7719 u89 89) u119 119),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3519,Z5146⟩⟩,⟨⟨⟨Z247,Z5366,Z247,Z247⟩,⟨(R u32 Z1424 32),(R Z6935 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2428 112),Z3866⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5720,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1635 32),(R Z7220 u105 105),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R Z2891 u119 119),Z4933⟩,⟨⟨Z741,(R Z6138 u101 101),Z741,Z741⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7526 u82 82) u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3337,Z5031⟩,⟨⟨(R u21 Z1105 21),Z6580,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2189,(R (R Z7797 u101 101) u105 105),Z2189,Z2189⟩,Z3613,Z5194⟩⟩,⟨⟨⟨Z293,Z5416,Z293,Z293⟩,⟨(R u21 Z1474 21),(R Z6994 u105 105),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u112 Z2475 112),Z4751⟩,⟨⟨Z595,Z5833,Z595,Z595⟩,⟨(R u96 Z1656 96),(R (R Z7309 u82 82) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z4949⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6270,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1972 u101 101),(R (R Z7581 u89 89) u105 105),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z3397,Z5062⟩,⟨⟨Z1167,(R Z6660 u119 119),Z1167,Z1167⟩,(R u48 Z2254 48),Z3651,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5280,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1255,(R Z6811 u105 105),Z1255,Z1255⟩,(R (R Z2343 u101 101) u105 105),Z3759⟩,⟨⟨Z360,Z5486,Z360,Z360⟩,⟨(R u96 Z1549 96),(R Z7099 u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2673,Z4854⟩,⟨⟨(R Z667 u73 73),(R Z6003 u105 105),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1796,(R Z7412 u89 89),Z1796,Z1796⟩,Z3211,Z4978⟩,⟨⟨Z989,(R (R Z6372 u82 82) u101 101),Z989,Z989⟩,⟨(R u48 Z2041 48),(R (R Z7698 u89 89) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3467,Z5106⟩⟩,⟨⟨⟨Z184,Z5345,Z184,Z184⟩,⟨Z1377,(R (R Z6864 u105 105) u118 118),Z1377,Z1377⟩,(R u112 Z2387 112),Z3825⟩,⟨⟨Z504,Z5562,Z504,Z504⟩,⟨(R u96 Z1599 96),(R (R Z7147 u101 101) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2797,Z4921⟩,⟨⟨Z716,(R Z6074 u105 105),Z716,Z716⟩,⟨Z1847,(R Z7492 u82 82),Z1847,Z1847⟩,Z3320,Z5007⟩,⟨⟨Z1040,(R (R Z6504 u89 89) u101 101),Z1040,Z1040⟩,⟨Z2136,(R Z7737 u119 119),Z2136,Z2136⟩,Z3528,Z5157⟩⟩,⟨⟨⟨Z262,Z5375,Z262,Z262⟩,⟨(R u32 Z1431 32),(R Z6950 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2434 112),Z3875⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5745,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),(R (R Z7243 u89 89) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u122 Z2985 122),Z4937⟩,⟨⟨Z749,(R Z6156 u119 119),Z749,Z749⟩,⟨Z1925,(R (R (R Z7539 u82 82) u101 101) u105 105),Z1925,Z1925⟩,Z3352,Z5035⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z6604 u101 101) u105 105),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z2212 u59 59),(R (R Z7818 u105 105) u118 118),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3617,Z5198⟩⟩,⟨⟨⟨Z309,Z5427,Z309,Z309⟩,⟨(R Z1489 u61 61),(R (R Z7017 u105 105) u118 118),(R Z1489 u61 61),(R Z1489 u61 61)⟩,(R u112 Z2479 112),Z4760⟩,⟨⟨Z616,Z5865,Z616,Z616⟩,⟨Z1723,(R (R Z7348 u89 89) u118 118),Z1723,Z1723⟩,(R u123 (R Z3050 u115 115) 123),Z4956⟩,⟨⟨Z894,(R Z6294 u82 82),Z894,Z894⟩,⟨(R Z1976 u118 118),(R Z7590 u105 105),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3425,Z5066⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6721,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u112 Z2269 112),Z3665,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5304,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6832 u89 89) u105 105),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2351 48),Z3763⟩,⟨⟨Z380,Z5503,Z380,Z380⟩,⟨(R u96 Z1559 96),(R Z7119 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2677 u114 114) u115 115),Z4900⟩,⟨⟨Z680,Z6030,Z680,Z680⟩,⟨Z1818,(R (R Z7436 u89 89) u101 101),Z1818,Z1818⟩,Z3264,Z4985⟩,⟨⟨Z993,(R (R Z6384 u82 82) u118 118),Z993,Z993⟩,⟨(R u112 Z2061 112),(R (R (R Z7705 u89 89) u101 101) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3496,Z5127⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5355,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u123 Z1404 123),(R Z6890 u89 89),(R u123 Z1404 123),(R u123 Z1404 123)⟩,Z2401,Z3830⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5603,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1603 96),(R (R Z7163 u118 118) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2813 u51 51) u53 53),Z4925⟩,⟨⟨Z723,(R Z6086 u119 119),Z723,Z723⟩,⟨Z1856,(R (R Z7513 u82 82) u89 89),Z1856,Z1856⟩,Z3324,Z5016⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z6514 u89 89) u118 118),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2161 u58 58),(R (R Z7749 u105 105) u118 118),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3555,Z5183⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5381,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1445 96),(R Z6964 u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2461 48),Z3879⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5776,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),(R Z7258 u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4941⟩,⟨⟨Z773,(R Z6190 u89 89),Z773,Z773⟩,⟨Z1934,(R (R Z7546 u82 82) u105 105),Z1934,Z1934⟩,Z3378,Z5046⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z6616 u101 101) u119 119),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R u123 Z2234 123),Z3632,Z5205⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5459,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1521 32),(R Z7046 u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2483 112),Z4769⟩,⟨⟨Z622,Z5871,Z622,Z622⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7363 u105 105),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R Z3077 u59 59),Z4966⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6320 u101 101),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1988,(R (R Z7605 u101 101) u105 105),Z1988,Z1988⟩,Z3437,Z5070⟩,⟨⟨(R u32 Z1212 32),(R Z6743 u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2281 112),Z3672,Z5263⟩⟩⟩,⟨⟨⟨⟨Z154,Z5312,Z154,Z154⟩,⟨(R Z1333 u58 58),(R Z6840 u101 101),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u48 Z2361 48),Z3810⟩,⟨⟨Z459,Z5508,Z459,Z459⟩,⟨(R u32 Z1574 32),(R (R Z7123 u89 89) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2750,Z4906⟩,⟨⟨Z695,Z6040,Z695,Z695⟩,⟨Z1822,(R (R Z7440 u89 89) u119 119),Z1822,Z1822⟩,(R u48 (R u32 Z3284 32) 48),Z4995⟩,⟨⟨Z1021,Z6412,Z1021,Z1021⟩,⟨(R u112 Z2071 112),(R (R Z7712 u89 89) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3503,Z5141⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5360,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u32 Z1414 32),Z6907,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2407 48),Z3860⟩,⟨⟨Z519,Z5653,Z519,Z519⟩,⟨(R u96 Z1607 96),(R (R Z7204 u82 82) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2865,Z4929⟩,⟨⟨Z737,(R Z6114 u82 82),Z737,Z737⟩,⟨Z1865,(R (R (R Z7517 u82 82) u89 89) u118 118),Z1865,Z1865⟩,Z3328,Z5020⟩,⟨⟨(R u21 Z1100 21),Z6548,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u122 Z2178 122),(R Z7776 u105 105),(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3566,Z5189⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5397,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u96 Z1456 96),(R (R Z6985 u89 89) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2471 48),Z3886⟩,⟨⟨Z588,Z5813,Z588,Z588⟩,⟨(R u96 Z1652 96),(R (R Z7273 u105 105) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u122 (R Z2998 u114 114) 122),Z4945⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6216 u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1950,(R (R (R Z7557 u82 82) u118 118) u119 119),Z1950,Z1950⟩,Z3392,Z5057⟩,⟨⟨(R u21 Z1160 21),(R (R Z6635 u105 105) u118 118),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2243 48),Z3642,Z5214⟩⟩,⟨⟨⟨Z336,Z5471,Z336,Z336⟩,⟨(R u32 Z1531 32),(R Z7057 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2628,Z4799⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z5934 u118 118),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7378 u105 105) u118 118),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u125 Z3141 125),Z4970⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6357 u82 82) u89 89),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1996,(R (R Z7614 u105 105) u119 119),Z1996,Z1996⟩,Z3451,Z5078⟩,⟨⟨(R u32 Z1221 32),(R Z6782 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2295,Z3708,Z5267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5274,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1242 96),(R (R Z6799 u82 82) u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2313,Z3741⟩,⟨⟨Z354,Z5478,Z354,Z354⟩,⟨(R u96 Z1546 96),(R (R Z7088 u82 82) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2651 u50 50) u51 51),Z4808⟩,⟨⟨(R u69 Z653 69),Z5996,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7405 u82 82),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z3184 u58 58),Z4975⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6364 u82 82),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z7692 u89 89) u118 118),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,Z3460,Z5094⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5337,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1371,(R (R Z6856 u101 101) u105 105),Z1371,Z1371⟩,(R u112 Z2376 112),Z3821⟩,⟨⟨Z497,Z5546,Z497,Z497⟩,⟨(R u32 Z1579 32),(R Z7140 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2759 u50 50) u53 53),Z4913⟩,⟨⟨Z706,(R Z6059 u89 89),Z706,Z706⟩,⟨Z1844,(R (R Z7469 u105 105) u118 118),Z1844,Z1844⟩,Z3317,Z5002⟩,⟨⟨(R Z1036 u82 82),(R Z6494 u89 89),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u57 Z2089 57),(R (R (R Z7723 u89 89) u118 118) u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3521,Z5147⟩⟩,⟨⟨⟨Z258,Z5367,Z258,Z258⟩,⟨(R u32 Z1425 32),(R Z6939 u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2429 112),Z3868⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5733,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1636 32),(R (R Z7240 u89 89) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2892 u118 118),Z4934⟩,⟨⟨Z742,(R Z6142 u105 105),Z742,Z742⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7527 u82 82) u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3339,Z5032⟩,⟨⟨Z1114,(R Z6584 u118 118),Z1114,Z1114⟩,⟨Z2193,(R (R (R Z7798 u101 101) u105 105) u118 118),Z2193,Z2193⟩,Z3614,Z5195⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5417,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u21 Z1477 21),(R Z7002 u105 105),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u112 Z2476 112),Z4753⟩,⟨⟨Z612,Z5837,Z612,Z612⟩,⟨(R u96 Z1657 96),(R (R Z7313 u82 82) u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123),Z4950⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6272,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z7582 u89 89),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,Z3399,Z5063⟩,⟨⟨Z1180,(R (R Z6676 u118 118) u119 119),Z1180,Z1180⟩,(R u48 Z2255 48),Z3660,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5293,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1258 57),(R Z6829 u89 89),(R u57 Z1258 57),(R u57 Z1258 57)⟩,Z2348,Z3760⟩,⟨⟨Z377,Z5487,Z377,Z377⟩,⟨(R u96 Z1556 96),(R Z7100 u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2674,Z4868⟩,⟨⟨Z671,Z6008,Z671,Z671⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7416 u105 105),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R Z3234 u59 59) u61 61),Z4979⟩,⟨⟨Z990,(R (R Z6374 u82 82) u105 105),Z990,Z990⟩,⟨(R u48 Z2048 48),(R Z7699 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3488,Z5107⟩⟩,⟨⟨⟨Z185,Z5346,Z185,Z185⟩,⟨(R Z1383 u59 59),(R (R Z6865 u105 105) u119 119),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u112 Z2388 112),Z3826⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5564,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1600 96),(R Z7152 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2807,Z4922⟩,⟨⟨Z719,(R Z6076 u105 105),Z719,Z719⟩,⟨Z1848,(R (R Z7494 u82 82) u105 105),Z1848,Z1848⟩,Z3321,Z5013⟩,⟨⟨(R Z1041 u82 82),(R (R Z6505 u89 89) u105 105),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2145,(R (R Z7741 u101 101) u105 105),Z2145,Z2145⟩,Z3530,Z5160⟩⟩,⟨⟨⟨Z263,Z5376,Z263,Z263⟩,⟨(R u32 Z1432 32),(R (R Z6952 u82 82) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2435 112),Z3876⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5746,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),(R (R Z7244 u89 89) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u122 Z2988 122),Z4938⟩,⟨⟨Z761,Z6176,Z761,Z761⟩,⟨Z1927,(R (R Z7540 u82 82) u101 101),Z1927,Z1927⟩,Z3359,Z5036⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z6606 u101 101),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u123 Z2223 123),(R (R Z7819 u105 105) u119 119),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3618,Z5199⟩⟩,⟨⟨⟨Z310,Z5429,Z310,Z310⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7018 u105 105) u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2480 112),Z4762⟩,⟨⟨Z617,Z5868,Z617,Z617⟩,⟨Z1725,(R (R Z7349 u89 89) u119 119),Z1725,Z1725⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123),Z4957⟩,⟨⟨Z895,(R Z6305 u89 89),Z895,Z895⟩,⟨Z1977,(R Z7597 u101 101),Z1977,Z1977⟩,Z3427,Z5067⟩,⟨⟨(R u32 Z1203 32),(R Z6724 u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2273 112),Z3666,Z5259⟩⟩⟩,⟨⟨⟨⟨Z141,Z5305,Z141,Z141⟩,⟨Z1307,(R Z6833 u89 89),Z1307,Z1307⟩,(R u48 Z2352 48),Z3764⟩,⟨⟨Z392,Z5505,Z392,Z392⟩,⟨(R u96 Z1561 96),(R (R Z7120 u89 89) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2678 u114 114) u115 115),Z4903⟩,⟨⟨Z692,Z6032,Z692,Z692⟩,⟨Z1819,(R (R Z7437 u89 89) u105 105),Z1819,Z1819⟩,(R u48 (R u32 Z3274 32) 48),Z4991⟩,⟨⟨Z999,(R (R Z6388 u82 82) u119 119),Z999,Z999⟩,⟨(R u112 Z2064 112),(R (R Z7706 u89 89) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3498,Z5133⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5356,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u123 Z1406 123),(R Z6894 u105 105),(R u123 Z1406 123),(R u123 Z1406 123)⟩,(R u48 Z2402 48),Z3831⟩,⟨⟨(R Z511 u66 66),Z5611,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1604 96),(R Z7188 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2840,Z4926⟩,⟨⟨Z724,(R Z6088 u119 119),Z724,Z724⟩,⟨Z1858,(R (R (R Z7514 u82 82) u89 89) u101 101),Z1858,Z1858⟩,Z3325,Z5017⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z6516 u89 89) u118 118),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2162 u58 58),(R (R Z7750 u105 105) u119 119),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3559,Z5184⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5389,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1446 96),(R Z6982 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2463 48),Z3880⟩,⟨⟨Z565,Z5785,Z565,Z565⟩,⟨(R u96 Z1649 96),(R (R Z7265 u101 101) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u122 (R Z2995 u121 121) 122),Z4942⟩,⟨⟨Z774,Z6196,Z774,Z774⟩,⟨Z1943,(R (R (R Z7547 u82 82) u105 105) u118 118),Z1943,Z1943⟩,Z3384,Z5050⟩,⟨⟨Z1148,(R Z6630 u105 105),Z1148,Z1148⟩,(R u123 Z2235 123),Z3635,Z5211⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5460,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1522 32),Z7047,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2484 112),Z4773⟩,⟨⟨Z628,Z5872,Z628,Z628⟩,⟨Z1749,(R (R Z7370 u101 101) u105 105),Z1749,Z1749⟩,(R Z3078 u58 58),Z4967⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6330 u118 118),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1989,(R (R Z7608 u101 101) u119 119),Z1989,Z1989⟩,Z3439,Z5071⟩,⟨⟨(R u32 Z1215 32),(R Z6753 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2285 112),Z3675,Z5264⟩⟩⟩,⟨⟨⟨⟨Z157,Z5317,Z157,Z157⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z6841 u105 105),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u48 Z2362 48),Z3813⟩,⟨⟨Z471,Z5511,Z471,Z471⟩,⟨(R u32 Z1575 32),(R (R Z7124 u89 89) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2754,Z4907⟩,⟨⟨Z697,Z6042,Z697,Z697⟩,⟨Z1825,(R Z7446 u105 105),Z1825,Z1825⟩,(R u112 (R u96 Z3300 96) 112),Z4996⟩,⟨⟨Z1022,(R Z6422 u105 105),Z1022,Z1022⟩,⟨(R u112 Z2073 112),(R (R (R Z7713 u89 89) u105 105) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3505,Z5143⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5362,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1418 32),(R Z6910 u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2408 48),Z3861⟩,⟨⟨Z531,Z5658,Z531,Z531⟩,⟨(R u96 Z1608 96),(R Z7205 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2866,Z4930⟩,⟨⟨Z738,Z6120,Z738,Z738⟩,⟨Z1866,(R (R (R Z7518 u82 82) u89 89) u119 119),Z1866,Z1866⟩,Z3331,Z5021⟩,⟨⟨(R u21 Z1101 21),(R Z6552 u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u122 Z2179 122),(R (R Z7777 u105 105) u118 118),(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3572,Z5191⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5403,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u96 Z1457 96),(R Z6986 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2472 112),Z4733⟩,⟨⟨Z590,Z5814,Z590,Z590⟩,⟨(R u96 Z1653 96),(R (R Z7274 u105 105) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u123 Z3031 123),Z4946⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6250 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1963,(R Z7578 u89 89),Z1963,Z1963⟩,Z3393,Z5058⟩,⟨⟨(R u21 Z1161 21),(R (R Z6636 u105 105) u118 118),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2247 48),Z3644,Z5217⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5472,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u32 Z1532 32),(R Z7061 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2645,Z4802⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5956,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7400 u82 82) u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u125 (R Z3154 u121 121) 125),Z4971⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6358 u82 82) u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2010,(R Z7688 u89 89),Z2010,Z2010⟩,Z3452,Z5080⟩,⟨⟨(R u96 Z1232 96),(R Z6786 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2300,Z3710,Z5268⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18906 ok18906)
