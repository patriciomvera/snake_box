import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s33343 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 101716168335497) (lf 7822131141761518780444) (lf 101716168335497) (lf 101716168335497)) (node (lf 99740291233317385788735498) (lf 1157515273583230988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727597867093) (lf 9224281840953506480140) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918820095555379332) (lf 783705504496336912) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686383) (lf 7527109338470707314718) (lf 16174686383) (lf 16174686383)) (node (lf 118211795902611) (lf 1157540563022135318) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445854496202495295672) (lf 747687700647411732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100615582834835) (lf 918828887084204067) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639541) (lf 9371909855430677545006) (lf 8120639541) (lf 8120639541)) (node (lf 6107586635) (lf 17248878696) (lf 6107586635) (lf 6107586635)) (node (lf 3252619) (lf 9224281846451064619030) (lf 3252619) (lf 3252619))) (node (node (lf 87971601760398) (lf 5829873768000938803216) (lf 87971601760398) (lf 87971601760398)) (node (lf 516153) (lf 9371909873022863589454) (lf 516153) (lf 516153)) (node (lf 1982694) (lf 9002920909869565952008) (lf 1982694) (lf 1982694)) (node (lf 3260711) (lf 7748542346939895201862) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 1425580) (lf 8043591149838238384156) (lf 1425580) (lf 1425580)) (node (lf 14832738507) (lf 141296773791758) (lf 14832738507) (lf 14832738507)) (node (lf 1135043461982863540) (lf 9224479999337111142412) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 96217938927759) (lf 918817891968114712) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308986003) (lf 8043744273325080887326) (lf 16308986003) (lf 16308986003)) (node (lf 134705007206611) (lf 1157552658589745188) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144052860663513274) (lf 1098987168514752532) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 48929945329673) (lf 1135002771931029550) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414197357364871227) (lf 8043618185729653817398) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 8389369947) (lf 1126035157578367094) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 9224119724561060380708) (lf 3326217) (lf 3326217))) (node (node (lf 29140078370853) (lf 7895963147455695224848) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515681) (lf 9150666044325327929434) (lf 1515681) (lf 1515681)) (node (lf 136904835915945) (lf 9076897037348888281096) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391797) (lf 9003074066341757288518) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906349229) (lf 8043735265026314502172) (lf 15906349229) (lf 15906349229)) (node (lf 100948774286038799349235726) (lf 1157560353694859278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140204444672231) (lf 91268994875406) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 44531361882121) (lf 918820090991370268) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443220149) (lf 9371864816135868874792) (lf 16443220149) (lf 16443220149)) (node (lf 119311441649815) (lf 945864784204152902) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245757) (lf 15838576660) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389983) (lf 1080976068271767619) (lf 6107389983) (lf 6107389983)) (node (lf 4094009373) (lf 9371909859828724056118) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 9076437670186895654920) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 9224317882944665042980) (lf 3277077) (lf 3277077))) (node (node (lf 1324087979945549858) (lf 6862891440528599253016) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 179225630400578) (lf 134151224172660) (lf 179225630400578) (lf 179225630400578)) (node (lf 68726792233005) (lf 7305586270103599759372) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 9076843030437243453514) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 6862963501421172195358) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 1318932) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 127552879132686) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 837756396002107422) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292327) (lf 7600878309163263246382) (lf 12819292327) (lf 12819292327)) (node (lf 12691900403601495457816) (lf 1157540566511796298) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 140754603163838) (lf 7748380190965030502422) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 120957017759884) (lf 1117010363385823267) (lf 120957017759884) (lf 120957017759884)) (node (lf 4228309039) (lf 9371927876426256826426) (lf 4228309039) (lf 4228309039)) (node (lf 1056849) (lf 90169080578056) (lf 1056849) (lf 1056849)) (node (lf 3293467) (lf 9224281855247157641254) (lf 3293467) (lf 3293467))) (node (node (lf 31338833174565) (lf 9371765728147973521432) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564253833) (lf 1044923633363648520) (lf 14564253833) (lf 14564253833)) (node (lf 132507057856721) (lf 91268860657676) (lf 132507057856721) (lf 132507057856721)) (node (lf 3162451) (lf 134154512400466) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 9150296715071022415900) (lf 101716168319113) (lf 101716168319113)) (node (lf 14631403723) (lf 945844441829752844) (lf 14631403723) (lf 14631403723)) (node (lf 1675407239156768852) (lf 9002956940865608237068) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7527046286980976582788) (lf 954842291477438480) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879653521) (lf 8043618172535514284062) (lf 11879653521) (lf 11879653521)) (node (lf 1089988771796639890) (lf 10805755926) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827377979451) (lf 1125990074983677972) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782161559) (lf 1080958476085649452) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 9372026949020989390894) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 1157562558757945448) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 127553416003606) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 7600761199080276983824) (lf 1318945) (lf 1318945)) (node (lf 1056825) (lf 9372062995410194464846) (lf 1056825) (lf 1056825)) (node (lf 16577781959) (lf 8707809033486695284744) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 9002920943954426413126) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 9371765730346996776988) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 738678859104550926) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135043461982617780) (lf 1107963581577723918) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 113811198697607) (lf 981868287690825752) (lf 113811198697607) (lf 113811198697607)) (node (lf 133053390684306) (lf 9298140884738121613342) (lf 133053390684306) (lf 133053390684306)) (node (lf 1098999269854716114) (lf 1098968479837356068) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2072701) (lf 1044946171204288532) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 1135006070465789987) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564859) (lf 7822347328837284118582) (lf 1564859) (lf 1564859)) (node (lf 8389369933) (lf 7453115184498247565320) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 8707755005684329529380) (lf 3293453) (lf 3293453))) (node (node (lf 1315079681447600162) (lf 9150404794865009737744) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 2105505) (lf 9372063002007264231514) (lf 2105505) (lf 2105505)) (node (lf 16175145129) (lf 7305550241306580729868) (lf 16175145129) (lf 16175145129)) (node (lf 3424567) (lf 135253218738246) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342520453) (lf 3473785) (lf 11342520453) (lf 11342520453)) (node (lf 103915460010125) (lf 8855419025868775440412) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 90170758299668) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775308983) (lf 8560181040999756775438) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82209907429036952849072136) (lf 963856087936163868) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 9298140890235679752232) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1062958374515998790) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 1126034055449444372) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10404369013426501156874) (lf 1144026463994478627) (lf 10404369013426501156874) (lf 10404369013426501156874)) (node (lf 12685107373) (lf 9372026953419035902006) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 891787497707831304) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 135250937036836) (lf 3277079) (lf 3277079))) (node (node (lf 127005338443943) (lf 6641539518842936737816) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503843527) (lf 725157614459142152) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091565) (lf 82472767504396) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260743) (lf 134153975529546) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719401) (lf 7895990176750040891422) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 141303753916436) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 9224434964440348983310) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1243039678521868309) (lf 963857187447529502) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16577388711) (lf 8043618181331607306286) (lf 16577388711) (lf 16577388711)) (node (lf 14564384921) (lf 1107996569813041226) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 7748524306153106620438) (lf 1056893) (lf 1056893))) (node (node (lf 1302559) (lf 1135026961187029027) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 9371873843126332932172) (lf 8523341871) (lf 8523341871)) (node (lf 2105565) (lf 9002758780282980319240) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 9076743931454231822374) (lf 3490077) (lf 3490077))) (node (node (lf 57727112241161) (lf 8043744270026546003992) (lf 57727112241161) (lf 57727112241161)) (node (lf 1908953) (lf 17248092168) (lf 1908953) (lf 1908953)) (node (lf 9445818463007429755056) (lf 7748524300655548481548) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3293523) (lf 129757942218856) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1122437) (lf 3342691) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 8043537106642709839900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710733) (lf 1157554856002420748) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641320629) (lf 9076842996352382992396) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 43432789811215) (lf 1134986279256350736) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282405011) (lf 9371783745845017919518) (lf 12282405011) (lf 12282405011)) (node (lf 64327403610195) (lf 1157560354231730198) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827243499579) (lf 1044926379994693652) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7895918115861830975622) (lf 819750794189783086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 7896026217641687826484) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820241098) (lf 1126029660020228204) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3449251) (lf 135249997512726) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 6715326490739862650896) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 9298140914424935563348) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 8707809067571555745862) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 8043618171436002656284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906611405) (lf 891801246435426318) (lf 15906611405) (lf 15906611405)) (node (lf 66528440148023) (lf 9076473702282449567758) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837190414786694) (lf 1143997876692082712) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 64324987297813) (lf 7600842277067709333544) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 1157552658723962918) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329235005) (lf 1107996566926999572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 972878685320454280) (lf 1116992771199516707) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548349) (lf 9298086854736732602422) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 9002641686692668473352) (lf 14832853197) (lf 14832853197)) (node (lf 3375377) (lf 7748542328248197529636) (lf 3375377) (lf 3375377))) (node (node (lf 99517413499013) (lf 7896134284241535614992) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 9372081032898448162936) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 78074720927756) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 9224480031222948347974) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11342651529) (lf 3219847) (lf 11342651529) (lf 11342651529)) (node (lf 34637770711055) (lf 9372026939125384740892) (lf 34637770711055) (lf 34637770711055)) (node (lf 114363102445710) (lf 141300532297748) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204310323383) (lf 8560199055398266290190) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7674566190327676371080) (lf 1116978477548462108) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 8043618180232095678508) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270018969750) (lf 1157559257941311558) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089087) (lf 7748371183765775745046) (lf 2089087) (lf 2089087))) (node (node (lf 1946329101) (lf 1117005965339246659) (lf 1946329101) (lf 1946329101)) (node (lf 12685058205) (lf 8043708259921224646714) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 7305586267904576503816) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 7748524314949199642662) (lf 3408153) (lf 3408153))) (node (node (lf 127005875364007) (lf 6715371531134182948888) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503777927) (lf 725162012505718792) (lf 15503777927) (lf 15503777927)) (node (lf 138554573168812) (lf 7453223273088327909388) (lf 138554573168812) (lf 138554573168812)) (node (lf 3244363) (lf 9224480033421971603530) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9887797121270329483274) (lf 684626312694005776) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288702993) (lf 7896017198347805163550) (lf 3288702993) (lf 3288702993)) (node (lf 1974481) (lf 738672810918182934) (lf 1974481) (lf 1974481)) (node (lf 136905775554777) (lf 9224480000436622770190) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 30238650343447) (lf 1134993975837745182) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 8043708253324154880046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040025) (lf 14094180434) (lf 2040025) (lf 2040025)) (node (lf 2105597) (lf 9076689879462610255894) (lf 2105597) (lf 2105597))) (node (node (lf 4228112399) (lf 1135039055815114819) (lf 4228112399) (lf 4228112399)) (node (lf 12819325087) (lf 9298140910026889052236) (lf 12819325087) (lf 12819325087)) (node (lf 1777825) (lf 108860778528776) (lf 1777825) (lf 1777825)) (node (lf 3178789) (lf 9224416963235979001894) (lf 3178789) (lf 3178789))) (node (node (lf 89464347790445215167578120) (lf 9298275989428408090648) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1663051) (lf 1157562552315494408) (lf 1663051) (lf 1663051)) (node (lf 2007283) (lf 9002902897670079692812) (lf 2007283) (lf 2007283)) (node (lf 3539285) (lf 135255500439656) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034107016) (lf 9297933718055750565916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249124504285802504204) (lf 1107974028415385612) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104933028021) (lf 9224434963340837355532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9961593105864873598986) (lf 711652306357305368) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16308936851) (lf 9150512888952648220702) (lf 16308936851) (lf 16308936851)) (node (lf 12544308438262711230484) (lf 747687706754334756) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139105067229371) (lf 909835981346619412) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 7896026205551422750854) (lf 963865983540813870) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622825) (lf 8043744285419708792884) (lf 16711622825) (lf 16711622825)) (node (lf 137453652033738) (lf 16778535034) (lf 137453652033738) (lf 137453652033738)) (node (lf 3383707) (lf 8560036937906308562980) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 8855148803294062952464) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 9371927891819419615318) (lf 1548465) (lf 1548465)) (node (lf 197920146923560) (lf 9076861008551869251592) (lf 197920146923560) (lf 197920146923560)) (node (lf 3408175) (lf 127556637229126) (lf 3408175) (lf 3408175)))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992677) (lf 9371783744745506291740) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 1062938032275816462) (lf 1695823) (lf 1695823)) (node (lf 1684415537855774774) (lf 90169483231246) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 9346855575561) (lf 774704902311346204) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 8043600163634562908200) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1157559255793827878) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672121417788) (lf 1098993765584617492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144203) (lf 1135009369000722467) (lf 6107144203) (lf 6107144203)) (node (lf 8389107771) (lf 8043744286519220420662) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 6051171642093026263048) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 9076707901557701165092) (lf 3490065) (lf 3490065))) (node (node (lf 98967590576260) (lf 9298122862643030704144) (lf 98967590576260) (lf 98967590576260)) (node (lf 14295867525) (lf 141302814277665) (lf 14295867525) (lf 14295867525)) (node (lf 68726792478765) (lf 1044912086343385100) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440961) (lf 9076743951245441122378) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033271307) (lf 3391869) (lf 5033271307) (lf 5033271307)) (node (lf 11879702695) (lf 6862945487022662680606) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 141301337702420) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957968363702) (lf 9224281842053018107918) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237139) (lf 1144000075715338268) (lf 1237139) (lf 1237139)) (node (lf 12416639143) (lf 9298140892434703007788) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 1157562556476244038) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893308837950) (lf 9002749780780306956310) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 6241361933) (lf 1135023662652096547) (lf 6241361933) (lf 6241361933)) (node (lf 16980091037) (lf 9371909862027747311674) (lf 16980091037) (lf 16980091037)) (node (lf 761945) (lf 6125057697579801018376) (lf 761945) (lf 761945)) (node (lf 3522841) (lf 7748542329347709157414) (lf 3522841) (lf 3522841))) (node (node (lf 1035923583082487942) (lf 7896017195049270280216) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712327) (lf 1157516372826439688) (lf 1712327) (lf 1712327)) (node (lf 13577380161132188991536) (lf 7453232280287582666764) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3440973) (lf 9076843034835289964626) (lf 3440973) (lf 3440973)))) (node (node (node (lf 112711552868493) (lf 711647910458277904) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 8043600158137004769310) (lf 7583703057) (lf 7583703057)) (node (lf 1522263958689046594) (lf 891801246972297238) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445854497302812360920) (lf 909809593067159572) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1252030385236410391) (lf 981877083783626787) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825655833) (lf 9371873826633658515502) (lf 3825655833) (lf 3825655833)) (node (lf 6376087635) (lf 1126015366369067090) (lf 6376087635) (lf 6376087635)) (node (lf 3187075) (lf 8707773012386257649686) (lf 3187075) (lf 3187075))) (node (node (lf 52228882882575) (lf 1144052852273938467) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325175) (lf 8043744299713359953998) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 7748542312855034740744) (lf 876611) (lf 876611)) (node (lf 3309861) (lf 135251071254566) (lf 3309861) (lf 3309861))) (node (node (lf 101716168335525) (lf 6641539521041959993372) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081278475) (lf 141296639574028) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315731) (lf 8707773006888699510796) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 9224480052113669275756) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 141841429446666) (lf 3514795) (lf 141841429446666) (lf 141841429446666)) (node (lf 128105521160359) (lf 7895918118056491204636) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416455883) (lf 747686058225090572) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867061) (lf 8560235083095773691916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828891648401540) (lf 810727102260609040) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686313) (lf 7600896314765679738910) (lf 11879686313) (lf 11879686313)) (node (lf 120410819158163) (lf 1044923634303172630) (lf 120410819158163) (lf 120410819158163)) (node (lf 2056315) (lf 1044925280483049492) (lf 2056315) (lf 2056315))) (node (node (lf 118207768879251) (lf 918828887084392492) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 9150566940944269787182) (lf 3825541145) (lf 3825541145)) (node (lf 8255135827) (lf 1157559260223012968) (lf 8255135827) (lf 8255135827)) (node (lf 3260675) (lf 8560235088593331830806) (lf 3260675) (lf 3260675))) (node (node (lf 104464343359638) (lf 6420169578360718196752) (lf 104464343359638) (lf 104464343359638)) (node (lf 516145) (lf 9150566958536455831630) (lf 516145) (lf 516145)) (node (lf 16577798375) (lf 9076707886164538376200) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 8560199086184591867974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 1523884) (lf 6863008536317934354460) (lf 1523884) (lf 1523884)) (node (lf 15906480331) (lf 725162012908371982) (lf 15906480331) (lf 15906480331)) (node (lf 9298276040563618382004) (lf 738668406630416398) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113811198713999) (lf 927825091357073432) (lf 113811198713999) (lf 113811198713999)) (node (lf 102266796671122) (lf 8855401012569777553438) (lf 102266796671122) (lf 102266796671122)) (node (lf 16443416787) (lf 1157554857613033508) (lf 16443416787) (lf 16443416787)) (node (lf 1144052860663316666) (lf 1107994367903711252) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 84626873552489231146975240) (lf 1144009971319988270) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548475) (lf 9297996782744185028662) (lf 1548475) (lf 1548475)) (node (lf 6241869853) (lf 1157562559697469558) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 7453376408669798318116) (lf 3178765) (lf 3178765))) (node (node (lf 10773132750418941878306) (lf 9150341744470226436112) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105529) (lf 9298239996915272777818) (lf 2105529) (lf 2105529)) (node (lf 15638257833) (lf 9224470989938833129480) (lf 15638257833) (lf 15638257833)) (node (lf 3424565) (lf 9076861042636729712710) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9731907717) (lf 3408249) (lf 9731907717) (lf 9731907717)) (node (lf 15906218125) (lf 8043744272225569259548) (lf 15906218125) (lf 15906218125)) (node (lf 114912858300615) (lf 1125988427059118094) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204444672215) (lf 9224119712466432475150) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44533509398537) (lf 927827290380328988) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443154597) (lf 7896134297435675148328) (lf 16443154597) (lf 16443154597)) (node (lf 135804116164807) (lf 1044943976006484038) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067049149) (lf 1099008059235991572) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389963) (lf 1117004865827602499) (lf 6107389963) (lf 6107389963)) (node (lf 8389107757) (lf 8855419040162426601526) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 9224011622776840503304) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 127554355527716) (lf 3293461) (lf 3293461))) (node (node (lf 1324087980348203042) (lf 7895909108658213191704) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 179226167271490) (lf 137449759055994) (lf 179226167271490) (lf 179226167271490)) (node (lf 13429734148749316948012) (lf 7453160222693544607756) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3162439) (lf 9224416983027188301898) (lf 3162439) (lf 3162439)))) (node (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780697969049742) (lf 8043555122140730982430) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448525) (lf 2105364) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393785) (lf 9224416950041839468558) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 46732801155093) (lf 837756396606275614) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292311) (lf 7896026214343152943150) (lf 12819292311) (lf 12819292311)) (node (lf 14564384981) (lf 1044946175029739594) (lf 14564384981) (lf 14564384981)) (node (lf 140754603131070) (lf 91269531746326) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 120958896832669) (lf 1080983764853276707) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228309023) (lf 9298239979323086733370) (lf 4228309023) (lf 4228309023)) (node (lf 106390194915959185433296928) (lf 9076536749378697986056) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391773) (lf 8707809049979369701414) (lf 3391773) (lf 3391773))) (node (node (lf 22542605918217) (lf 8043618169236979400728) (lf 22542605918217) (lf 22542605918217)) (node (lf 15637995657) (lf 1157552656710696968) (lf 15637995657) (lf 15637995657)) (node (lf 1153054011597586640) (lf 9076545758776975998988) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3195219) (lf 135254024044626) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 9798992004) (lf 3228003) (lf 9798992004) (lf 9798992004)) (node (lf 128105521160357) (lf 9297870667660967264284) (lf 128105521160357) (lf 128105521160357)) (node (lf 14631420107) (lf 1157540562351046668) (lf 14631420107) (lf 14631420107)) (node (lf 1675407239156768820) (lf 9076743917160580661260) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1171471) (lf 981863889644052496) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 8855274911780210950174) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970819895442) (lf 17248206870) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 68727731871803) (lf 891803990382395412) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118209782210711) (lf 1135001672419213347) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 9298276001523035996206) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 17248911468) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326211) (lf 129752439291926) (lf 3326211) (lf 3326211))) (node (node (lf 270367) (lf 8043483056850111528976) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 9372081009808703979598) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577781927) (lf 115457848393736) (lf 16577781927) (lf 16577781927)) (node (lf 3457321) (lf 9076707920249398837318) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 11068316686594672459788) (lf 7527109337371195686940) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886871693) (lf 738668412871671822) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 6051207674188580175886) (lf 2023543) (lf 2023543))) (node (node (lf 113811198828687) (lf 1116976278525206552) (lf 113811198828687) (lf 113811198828687)) (node (lf 133053390700690) (lf 9371927861033094037534) (lf 133053390700690) (lf 133053390700690)) (node (lf 1761367) (lf 891803996489564198) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 1062960569982205972) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972865490711134344) (lf 1135006070465912884) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16845889723) (lf 7896134305132256542774) (lf 16845889723) (lf 16845889723)) (node (lf 6241755165) (lf 7748263089678137262088) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 108862657576996) (lf 3326221) (lf 3326221))) (node (node (lf 99517413531813) (lf 9371765723749927010320) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 9372081016405773746266) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712016041) (lf 7453124193896525578252) (lf 16712016041) (lf 16712016041)) (node (lf 3473719) (lf 137452242026566) (lf 3473719) (lf 3473719)))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 9150566931048665137180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114363102478534) (lf 91270269943828) (lf 114363102478534) (lf 114363102478534)) (node (lf 140204310421719) (lf 108861181181966) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 82209907429036952849055752) (lf 981870486713819164) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339772698647) (lf 9372026945722454507560) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068102) (lf 13288874054) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445872513900345000124) (lf 6125057705276382412822) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1270064576834273290) (lf 1144026463994478659) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 12685107357) (lf 9372062982216054931510) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 1044909887320129544) (lf 6376054863) (lf 6376054863)) (node (lf 3293463) (lf 137449960325156) (lf 3293463) (lf 3293463))) (node (node (lf 127005875314855) (lf 6862900447727854010392) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 1157503178686709768) (lf 13893165191) (lf 13893165191)) (node (lf 132507057627309) (lf 9076473701182937939980) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293511) (lf 135253487173706) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719377) (lf 9297942726354516951070) (lf 3288719377) (lf 3288719377)) (node (lf 1712333) (lf 137449758998548) (lf 1712333) (lf 1712333)) (node (lf 113643749955258445145505848) (lf 134149948997646) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243039680132481045) (lf 981871586225446942) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16577388695) (lf 9371864819434403758126) (lf 16577388695) (lf 16577388695)) (node (lf 1777877) (lf 1126010968322555978) (lf 1777877) (lf 1777877)) (node (lf 1056889) (lf 8560181045397803286550) (lf 1056889) (lf 1056889))) (node (node (lf 2080563215) (lf 1144034160575987747) (lf 2080563215) (lf 2080563215)) (node (lf 8523341855) (lf 9371900864724097204300) (lf 8523341855) (lf 8523341855)) (node (lf 1810593) (lf 9224119709167897591816) (lf 1810593) (lf 1810593)) (node (lf 3359007) (lf 9224317884044176670758) (lf 3359007) (lf 3359007))) (node (node (lf 57727112224777) (lf 8855401009271242670104) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777801) (lf 1157559253780561928) (lf 1777801) (lf 1777801)) (node (lf 16577896691) (lf 8560181039900245147660) (lf 16577896691) (lf 16577896691)) (node (lf 3342675) (lf 9003074085033454960744) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 8560081976655523119240) (lf 9371702679952213475356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124504285802504266) (lf 10805673996) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104664576213) (lf 129751768203276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43433863553039) (lf 1134986279256612880) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308953269) (lf 8043699237328807100446) (lf 16308953269) (lf 16308953269)) (node (lf 64327135158293) (lf 1125988427595989014) (lf 64327135158293) (lf 64327135158293)) (node (lf 13946297033705294348346) (lf 11140382740) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 7896026205551489900690) (lf 918829986596020270) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 9371765743541136310324) (lf 12416622745) (lf 12416622745)) (node (lf 120960977617098) (lf 17248977012) (lf 120960977617098) (lf 120960977617098)) (node (lf 3482023) (lf 137449020801046) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 6862900443329807499280) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 9372026969911710318676) (lf 1564833) (lf 1564833)) (node (lf 66528037642281) (lf 9003056017858387312648) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 115462009143366) (lf 3457325) (lf 3457325)))) (node (node (node (lf 145137145610249) (lf 3309941) (lf 145137145610249) (lf 145137145610249)) (node (lf 11879686309) (lf 8855274910680699322396) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 909815644944941070) (lf 14832738445) (lf 14832738445)) (node (lf 69826975031351) (lf 6125057700878335901710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 927837191354318991) (lf 711654505380560924) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11363464596172608667668) (lf 7895990182247599030312) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 47834326425623) (lf 1157554857747251238) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658419804) (lf 1126010965704917012) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2080612363) (lf 954865381221548067) (lf 2080612363) (lf 2080612363)) (node (lf 4094124085) (lf 9371873831031705026614) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 9076428662987640897544) (lf 16980353243) (lf 16980353243)) (node (lf 3408145) (lf 8560199067492894195748) (lf 3408145) (lf 3408145))) (node (node (lf 98967590600869) (lf 9150512881256066826256) (lf 98967590600869) (lf 98967590600869)) (node (lf 1745101) (lf 141296371245064) (lf 1745101) (lf 1745101)) (node (lf 8255266891) (lf 9076437672385918910476) (lf 8255266891) (lf 8255266891)) (node (lf 3350935) (lf 8560235117180634153034) (lf 3350935) (lf 3350935)))) (node (node (node (lf 6198790635083801870468) (lf 3244411) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11142112670088899641358) (lf 9372062967922403770396) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 113813011087502) (lf 111061479538708) (lf 113813011087502) (lf 113813011087502)) (node (lf 140204310192311) (lf 8707773007988211138574) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850316) (lf 1134992876326117404) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437260579666835849238) (lf 8043699245025388494892) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1108003719927611542) (lf 1107994370789785670) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093889002893577470014) (lf 8560027923010472411158) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 4093878293) (lf 1135020364117164099) (lf 4093878293) (lf 4093878293)) (node (lf 16980091061) (lf 8043735281518988918842) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 7453160220494521352200) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 108862791794726) (lf 3424537) (lf 3424537))) (node (node (lf 127005875298439) (lf 7895963151853741735960) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023109831) (lf 1157507576733286408) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957301805228) (lf 8560027917512914272268) (lf 131957301805228) (lf 131957301805228)) (node (lf 3293515) (lf 8707908153360427843666) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9887797121271134789642) (lf 702640709056036880) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7583703085) (lf 8043591150937750011934) (lf 7583703085) (lf 7583703085)) (node (lf 1712273) (lf 1157515274254319638) (lf 1712273) (lf 1712273)) (node (lf 136905775554745) (lf 738672804676943892) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 47830836387863) (lf 1134993975838007326) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 8855364992568851546158) (lf 1515577) (lf 1515577)) (node (lf 1777817) (lf 17248698450) (lf 1777817) (lf 1777817)) (node (lf 2105593) (lf 9224263832052555104278) (lf 2105593) (lf 2105593))) (node (node (lf 6375596047) (lf 1135043453861691427) (lf 6375596047) (lf 6375596047)) (node (lf 17114325179) (lf 9372026965513663807564) (lf 17114325179) (lf 17114325179)) (node (lf 2105553) (lf 9002902895471056437256) (lf 2105553) (lf 2105553)) (node (lf 3195173) (lf 129753513033766) (lf 3195173) (lf 3195173))) (node (node (lf 89464347826477860678582280) (lf 9372080980121890029592) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033081294923) (lf 725157614727577612) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846348531) (lf 9076689873965052117004) (lf 16846348531) (lf 16846348531)) (node (lf 3293529) (lf 137454523727976) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 12550791341) (lf 6862972507520915324956) (lf 12550791341) (lf 12550791341)) (node (lf 14027432139) (lf 1125988426924900364) (lf 14027432139) (lf 14027432139)) (node (lf 136905641074869) (lf 137448349712396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87420906365063) (lf 756688304778575896) (lf 87420906365063) (lf 87420906365063)) (node (lf 12550856851) (lf 9371873817837565493278) (lf 12550856851) (lf 12550856851)) (node (lf 14564368595) (lf 891802896977936420) (lf 14564368595) (lf 14564368595)) (node (lf 139105067032763) (lf 945864778902454292) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1253401) (lf 981880382318559267) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9298140896832749518900) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 17249026170) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 9150296708473952649232) (lf 303139) (lf 303139)) (node (lf 1548449) (lf 9372026971011221946454) (lf 1548449) (lf 1548449)) (node (lf 16175145191) (lf 134149546344456) (lf 16175145191) (lf 16175145191)) (node (lf 3440943) (lf 9003056051943247773766) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9731907719) (lf 3277175) (lf 9731907719) (lf 9731907719)) (node (lf 11611185293) (lf 8043699236229295472668) (lf 11611185293) (lf 11611185293)) (node (lf 44535523139655) (lf 1157554856136638478) (lf 44535523139655) (lf 44535523139655)) (node (lf 140204444672243) (lf 9002749776382260445198) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 26939175854093) (lf 810733699330375708) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622757) (lf 9371765736944066543656) (lf 12416622757) (lf 12416622757)) (node (lf 119311441748167) (lf 1107976778603741222) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 1108000964973576212) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389981) (lf 1144016568389681187) (lf 6107389981) (lf 6107389981)) (node (lf 4094074925) (lf 8855401025763917086774) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 7305550239107557474312) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 9224281854147646013476) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 9372026932528314974224) (lf 1368103) (lf 1368103)) (node (lf 14228750468) (lf 141303082745889) (lf 14228750468) (lf 14228750468)) (node (lf 68727060930637) (lf 1098955282677137420) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 9224317903835385970762) (lf 3473729) (lf 3473729)))) (node (node (node (lf 122891) (lf 3416479) (lf 122891) (lf 122891)) (node (lf 11879702671) (lf 7895963155152276619294) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 141302814277652) (lf 5436465169) (lf 5436465169)) (node (lf 9372063017957968232630) (lf 8560235084195285319694) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14161207443) (lf 756691601501478942) (lf 14161207443) (lf 14161207443)) (node (lf 12416639127) (lf 9372026947921477763116) (lf 12416639127) (lf 12416639127)) (node (lf 8120901717) (lf 945866977925742625) (lf 8120901717) (lf 8120901717)) (node (lf 140204578889919) (lf 9076536757075279380502) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 51131384569877) (lf 1135023662652096579) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228341815) (lf 8855419042361449857082) (lf 4228341815) (lf 4228341815)) (node (lf 761937) (lf 7305649318299359805448) (lf 761937) (lf 761937)) (node (lf 3195163) (lf 111061815083046) (lf 3195163) (lf 3195163))) (node (node (lf 1035927981128999046) (lf 7896026202248525037592) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1777863) (lf 891801246032773128) (lf 1777863) (lf 1777863)) (node (lf 13577380161132188794928) (lf 7748380185467472363532) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3457357) (lf 9224416987425234813010) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112711552835717) (lf 756683906732064784) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702701) (lf 8855256897381701435422) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157712302146) (lf 1157533965952270358) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302812360888) (lf 945838390622994452) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1252047977422454807) (lf 1116985074618007587) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639543) (lf 9371900848231422787630) (lf 8120639543) (lf 8120639543)) (node (lf 6376087627) (lf 1157562557281550418) (lf 6376087627) (lf 6376087627)) (node (lf 3195139) (lf 111060741341206) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431767) (lf 1144052852273938499) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819226783) (lf 8855401038958056620110) (lf 12819226783) (lf 12819226783)) (node (lf 876579) (lf 8560199052099731406856) (lf 876579) (lf 876579)) (node (lf 3326245) (lf 137450094542886) (lf 3326245) (lf 3326245))) (node (node (lf 92919941079177) (lf 6715326497336932417564) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385855918146) (lf 725162012774154252) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2056435) (lf 111060070252556) (lf 2056435) (lf 2056435)) (node (lf 3408225) (lf 135256305746036) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 8043492070646436053020) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860593524939) (lf 891801246301208588) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528305913909) (lf 8707809035685718540300) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918828892453732493) (lf 918813493921603600) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686289) (lf 7822257243650597011486) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970954121427) (lf 1157552657650221078) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827377979499) (lf 11006148628) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 118208171548823) (lf 981879282806915107) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639529) (lf 9371927869829187059758) (lf 8120639529) (lf 8120639529)) (node (lf 8255135819) (lf 1108013062487457896) (lf 8255135819) (lf 8255135819)) (node (lf 3285391) (lf 115458787917846) (lf 3285391) (lf 3285391))) (node (node (lf 104464343359630) (lf 6641530507245635469328) (lf 104464343359630) (lf 104464343359630)) (node (lf 499769) (lf 9371927887421373104206) (lf 499769) (lf 499769)) (node (lf 15638257863) (lf 9224281838754483224584) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 8707773038774536716358) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 1523886) (lf 7896026204447548293148) (lf 1523886) (lf 1523886)) (node (lf 13758980237) (lf 1157507577135939598) (lf 13758980237) (lf 13758980237)) (node (lf 1117027414004367540) (lf 945833992576466958) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 96217938911367) (lf 954846689523949592) (lf 96217938911367) (lf 96217938911367)) (node (lf 133053390700724) (lf 8855419026968287068190) (lf 133053390700724) (lf 133053390700724)) (node (lf 16443449557) (lf 11006910500) (lf 16443449557) (lf 16443449557)) (node (lf 1135045111048782010) (lf 1126008766681628692) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 84628054252200188107210772) (lf 981883680853491747) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845873339) (lf 7896125297933001785398) (lf 16845873339) (lf 16845873339)) (node (lf 8389369941) (lf 6051162634893771505672) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 7748524313849688014884) (lf 3244301) (lf 3244301))) (node (node (lf 1315075283132653602) (lf 7895990169053459496976) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1450145) (lf 9372026973210245202010) (lf 1450145) (lf 1450145)) (node (lf 16712081641) (lf 9224479997138087886856) (lf 16712081641) (lf 16712081641)) (node (lf 3359031) (lf 9224434995226674561094) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92919001325701) (lf 3424633) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390243469) (lf 9298122869240100470812) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 88520752545812) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204444672183) (lf 7453376396575170412558) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 82208726765350394861289480) (lf 954848888546943004) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134702591025317) (lf 8043708250025619996712) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1157552660871446598) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 16509747220) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1270046982769180682) (lf 1135019264605519907) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 8389107741) (lf 9150566945342316298294) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 738665108095533064) (lf 6376087631) (lf 6376087631)) (node (lf 3326229) (lf 129753378816036) (lf 3326229) (lf 3326229))) (node (node (lf 100617059377319) (lf 8043483061248158040088) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757849154) (lf 725156514947497992) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13429788191944845393964) (lf 7748308127873434304524) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3211591) (lf 129755928952906) (lf 3211591) (lf 3211591)))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450033) (lf 6862972508620426952734) (lf 1450033) (lf 1450033)) (node (lf 1712335) (lf 141303619682324) (lf 1712335) (lf 1712335)) (node (lf 66528306077785) (lf 129751902421006) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46732801187861) (lf 927828389891694622) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577454263) (lf 9150404811357684154414) (lf 16577454263) (lf 16577454263)) (node (lf 1777879) (lf 13557309514) (lf 1777879) (lf 1777879)) (node (lf 2105473) (lf 9076545764274534137878) (lf 2105473) (lf 2105473))) (node (node (lf 990895282853224588) (lf 1117012562409111587) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341879) (lf 9372026955618059157562) (lf 8523341879) (lf 8523341879)) (node (lf 1810649) (lf 7748380183268449107976) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 115459861659686) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241189) (lf 9371864807339775852568) (lf 57727112241189) (lf 57727112241189)) (node (lf 1908945) (lf 1157554855733985288) (lf 1908945) (lf 1908945)) (node (lf 1153054011597390000) (lf 9224119711366920847372) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3227987) (lf 137453047332946) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 128104447385737) (lf 9371657643955939688476) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 1044923633632083980) (lf 1679437) (lf 1679437)) (node (lf 1675405039931916340) (lf 9224317869750525509644) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 43431850270731) (lf 1080943082922860560) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686353) (lf 9150422816960100646942) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954113170) (lf 1157559254720086038) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69827243630683) (lf 909818389160312852) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 118209782145159) (lf 1135001672419401772) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639129) (lf 9372062977818008420398) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 1157559260491448428) (lf 138003542139083) (lf 138003542139083)) (node (lf 3350935) (lf 9224434968838395494422) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 9371648630159615164432) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 9150548947436481200212) (lf 1564861) (lf 1564861)) (node (lf 15503777959) (lf 9002956938666584981512) (lf 15503777959) (lf 15503777959)) (node (lf 3506473) (lf 9224281872839343685702) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532865974057410596) (lf 7822257242551085383708) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 15906513101) (lf 747686058359308302) (lf 15906513101) (lf 15906513101)) (node (lf 69827109511255) (lf 7453160223793056235534) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 783713206245908614) (lf 1134990677302861848) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1482805) (lf 9372026940224896368670) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 1157540564095877158) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732084797) (lf 13556596756) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 972878685320454294) (lf 963870381587218467) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16845889723) (lf 8855364996966898057270) (lf 16845889723) (lf 16845889723)) (node (lf 8389369885) (lf 8707493781512778776584) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 9002902910864219226148) (lf 3211535) (lf 3211535))) (node (node (lf 95119098552453) (lf 8043618164838932889616) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 9372063014101892137072) (lf 581699) (lf 581699)) (node (lf 1117024664621465768) (lf 7748272099076415275020) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359035) (lf 9076897071433748742214) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10268844169) (lf 3539321) (lf 10268844169) (lf 10268844169)) (node (lf 1433647) (lf 9298140883638609985564) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 141298384551956) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 135805995245751) (lf 9076689875064563744782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 79724190736521) (lf 981870486714081308) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 9372080988917983051816) (lf 65424767508519) (lf 65424767508519)) (node (lf 972895731106496662) (lf 17248600134) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445872513899808129212) (lf 7305649325995941199894) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1270064576834289674) (lf 963883575726948387) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 16980091067) (lf 9372080996614564446262) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 9126969352) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 9224471005331995918372) (lf 3326231) (lf 3326231))) (node (node (lf 127004935774343) (lf 8043492068447412797464) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503909063) (lf 88519813005320) (lf 15503909063) (lf 15503909063)) (node (lf 139104127393965) (lf 6125057699778824273932) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342663) (lf 137452510462026) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887652997286160605194) (lf 3506559) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583703087) (lf 6715425577628246376478) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 141304022384660) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955257345633878072) (lf 135249460641806) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1243039680132513813) (lf 1116979577059827742) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 105015642742935) (lf 7822347324439237607470) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1157552661676752978) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 8707754997987748134934) (lf 1056881) (lf 1056881))) (node (node (lf 4228112407) (lf 1117024657037197379) (lf 4228112407) (lf 4228112407)) (node (lf 12819325111) (lf 9371909871923351961676) (lf 12819325111) (lf 12819325111)) (node (lf 1777873) (lf 7453376393276635529224) (lf 1777873) (lf 1777873)) (node (lf 3408159) (lf 8707908129171172032550) (lf 3408159) (lf 3408159))) (node (node (lf 89462576903014139050622984) (lf 9298140881439586730008) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1908873) (lf 1157560353292206088) (lf 1908873) (lf 1908873)) (node (lf 16846332147) (lf 8707754992490189996044) (lf 16846332147) (lf 16846332147)) (node (lf 3391829) (lf 9224435013918372233320) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1155205) (lf 3260777) (lf 1155205) (lf 1155205)) (node (lf 8560118005452542083208) (lf 6862963500321660567580) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249052440094493458444) (lf 17248124940) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104664576181) (lf 9003074034455920082956) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43433863667727) (lf 702645107102547992) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550840467) (lf 9371864810638310735902) (lf 12550840467) (lf 12550840467)) (node (lf 12544200349672429731860) (lf 747687700647411745) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13946306040904549089338) (lf 1107976775717404692) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 7896026202252887867526) (lf 927837185984806947) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622837) (lf 8043618184630142189620) (lf 16711622837) (lf 16711622837)) (node (lf 137453719216338) (lf 16510099574) (lf 137453719216338) (lf 137453719216338)) (node (lf 3514795) (lf 7453232293481722200100) (lf 3514795) (lf 3514795))) (node (node (lf 1319069) (lf 7895918111459421437968) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 9372081013107238862932) (lf 2105535) (lf 2105535)) (node (lf 1621361844068098088) (lf 9224416946743304585224) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506477) (lf 9002956972751445442630) (lf 3506477) (lf 3506477)))) (node (node (node (lf 145138219352073) (lf 3162487) (lf 145138219352073) (lf 145138219352073)) (node (lf 11879686285) (lf 9150422815860589019164) (lf 11879686285) (lf 11879686285)) (node (lf 15906480269) (lf 945844441963970574) (lf 15906480269) (lf 15906480269)) (node (lf 1684415537923154006) (lf 7748371179367729233934) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 927837191354310790) (lf 711654507528044572) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11363716799950966136868) (lf 7600878305864728363048) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426781003799) (lf 11141390374) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658419772) (lf 1044950569250865172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959676957) (lf 981886979388424227) (lf 3959676957) (lf 3959676957)) (node (lf 4094124077) (lf 7896161326730020814902) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 9224002615577585745928) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 111061680865316) (lf 3440913) (lf 3440913))) (node (node (lf 94569275629700) (lf 9371873810140984098832) (lf 94569275629700) (lf 94569275629700)) (node (lf 1679493) (lf 88520082333708) (lf 1679493) (lf 1679493)) (node (lf 1941613) (lf 747674506507747340) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 115462277578826) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006739467) (lf 3277179) (lf 1006739467) (lf 1006739467)) (node (lf 1360121175547961382) (lf 9372080982320913285148) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1712209) (lf 141300800765972) (lf 1712209) (lf 1712209)) (node (lf 135805189939383) (lf 111060204470286) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7674638256168252850312) (lf 1134992876326379548) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437512784544570728486) (lf 9371864818334892130348) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973401685) (lf 1157560357452955718) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 8707601875600417259542) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6241361941) (lf 981901273039798307) (lf 6241361941) (lf 6241361941)) (node (lf 12684992669) (lf 8043744288718243676218) (lf 12684992669) (lf 12684992669)) (node (lf 778329) (lf 82472499068936) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 9076689888258703278118) (lf 3473689) (lf 3473689))) (node (node (lf 819750800968704134) (lf 7600842268271616311320) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 127008023044231) (lf 738678858701897736) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399170220) (lf 90169349013516) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342667) (lf 127557442535506) (lf 3342667) (lf 3342667)))) (node (node (node (lf 95117487743109) (lf 702640711203520528) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288670225) (lf 6863008537417445982238) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 747686058896179222) (lf 16174948497) (lf 16174948497)) (node (lf 136905775456441) (lf 747680004065902612) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447000599) (lf 1144001175226703902) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 9150512897748741242926) (lf 3825655861) (lf 3825655861)) (node (lf 16711884953) (lf 1108000967859552338) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 7748542320551616135190) (lf 2105585) (lf 2105585))) (node (node (lf 6375858207) (lf 1135043453861691459) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 9372062994310682837068) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 9076689871766028861448) (lf 1712289) (lf 1712289)) (node (lf 3227941) (lf 9224434977634488516646) (lf 3227941) (lf 3227941))) (node (node (lf 89464347826477860678565896) (lf 6198817663272125448220) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 58829979623499) (lf 1157503178955145228) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577880275) (lf 9224263826554996965388) (lf 16577880275) (lf 16577880275)) (node (lf 3490139) (lf 135255768875116) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 12483674284) (lf 8043564128240474112028) (lf 12483674284) (lf 12483674284)) (node (lf 130306155323595) (lf 1157562552583929868) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664330421) (lf 9076897039547911536652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96216999387271) (lf 783709902542848024) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308986039) (lf 7896161313535881281566) (lf 16308986039) (lf 16308986039)) (node (lf 134704738771155) (lf 909817295487451172) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204578660539) (lf 1062958370958917652) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 13745439023113) (lf 1080959575597277230) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 9372026952319524274228) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 1157560360539963508) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 9002758795676143108132) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 9297870661063897497616) (lf 319523) (lf 319523)) (node (lf 2105533) (lf 9298276023513268551766) (lf 2105533) (lf 2105533)) (node (lf 132506789404841) (lf 135249057988616) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457327) (lf 9224416980828165046342) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92919001325703) (lf 3309943) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218149) (lf 9371864809538799108124) (lf 15906218149) (lf 15906218149)) (node (lf 44535523106831) (lf 17248141326) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905775538391) (lf 9224110705267177717774) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 26939175854089) (lf 819740897712562204) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443187381) (lf 8043618178033072422952) (lf 16443187381) (lf 16443187381)) (node (lf 135804250415315) (lf 1157562554328760358) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245805) (lf 15570108436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959676939) (lf 981896874993221667) (lf 3959676939) (lf 3959676939)) (node (lf 4094074909) (lf 9150548930943806783542) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 8559928836122088685576) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 115459727441956) (lf 3178773) (lf 3178773))) (node (node (lf 30239724216359) (lf 9372080975723843518480) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 2105377) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 6051207673089068548108) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 127556905664586) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033287691) (lf 3441021) (lf 5033287691) (lf 5033287691)) (node (lf 12819226791) (lf 8043537107742221467678) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 129753177489428) (lf 7583965261) (lf 7583965261)) (node (lf 9372063017957162926262) (lf 115458251046926) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1728659) (lf 783713199668355102) (lf 1728659) (lf 1728659)) (node (lf 16577405111) (lf 9372080991117006307372) (lf 16577405111) (lf 16577405111)) (node (lf 5973385241) (lf 945866983227408458) (lf 5973385241) (lf 5973385241)) (node (lf 140754603163894) (lf 9224110709665224228886) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 85837127663781805736230924) (lf 1144030862041055267) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 9150566947541339553850) (lf 4228341791) (lf 4228341791)) (node (lf 1056857) (lf 7453223270889304653832) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 9002920926362240368678) (lf 3244315) (lf 3244315))) (node (node (lf 1035927981531652230) (lf 8855256894083166552088) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1908935) (lf 1157533965012746248) (lf 1908935) (lf 1908935)) (node (lf 13577380161131920359472) (lf 8560036924712169029644) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3490125) (lf 129756465823826) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112711552966797) (lf 774698305241579536) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702697) (lf 9150404802561591132190) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846519874) (lf 909815645481811990) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445854497302812229816) (lf 10066509844) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252047979033067543) (lf 1116985074618228776) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825639465) (lf 8855401021365870575662) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 1157554862176436328) (lf 8255168603) (lf 8255168603)) (node (lf 3219847) (lf 9002920917566147346454) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614550765582) (lf 5756068777307456864272) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 9150548944137946316878) (lf 17114325167) (lf 17114325167)) (node (lf 194620672196642) (lf 8707773004689676255240) (lf 194620672196642) (lf 194620672196642)) (node (lf 3162407) (lf 9224471006431507546150) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402149) (lf 6862900449926877265948) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 1157507577001721868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990867) (lf 9002920912068589207564) (lf 1990867) (lf 1990867)) (node (lf 3440993) (lf 137455329034356) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 128104984289445) (lf 8855148809891132719132) (lf 128104984289445) (lf 128104984289445)) (node (lf 13826097355) (lf 909815644810723340) (lf 13826097355) (lf 13826097355)) (node (lf 68727329169461) (lf 115458116829196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828892453707908) (lf 927820693310300176) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686381) (lf 7896044219945569435678) (lf 16174686381) (lf 16174686381)) (node (lf 981902380739747986) (lf 1157554856673509398) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827377979483) (lf 1107975676205760532) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100615582834823) (lf 1080958476085461027) (lf 100615582834823) (lf 100615582834823)) (node (lf 8120639513) (lf 9150666020136072118318) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961290) (lf 1157560359734657128) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 9002956946363166375958) (lf 3293443) (lf 3293443))) (node (node (lf 855771900802154638) (lf 6862891436130552741904) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 499761) (lf 9372026966613175435342) (lf 499761) (lf 499761)) (node (lf 15638257831) (lf 8560235080896750436360) (lf 15638257831) (lf 15638257831)) (node (lf 3375401) (lf 111063962566726) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 8043600157037493141532) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 738668406630522894) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135041812513849524) (lf 1044913185855012878) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 113810124955783) (lf 981868287690563608) (lf 113810124955783) (lf 113810124955783)) (node (lf 133053122248850) (lf 9150566932148176764958) (lf 133053122248850) (lf 133053122248850)) (node (lf 16443482325) (lf 17248321572) (lf 16443482325) (lf 16443482325)) (node (lf 1144052310303523002) (lf 945866977925742612) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 84628054252200188107210760) (lf 1116991671687872547) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845873339) (lf 9371864823832450269238) (lf 16845873339) (lf 16845873339)) (node (lf 6241820701) (lf 7305541231908302716936) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 8560181053094384680996) (lf 3260685) (lf 3260685))) (node (node (lf 1315079681179164706) (lf 7896026197850478526480) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105521) (lf 9298276025712291807322) (lf 2105521) (lf 2105521)) (node (lf 136905372803241) (lf 6051171644292049518604) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408183) (lf 134153707094086) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10268778629) (lf 3449251) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577765) (lf 9371909845535072895004) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 141297310679060) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775440055) (lf 7748524301755060109326) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 82209907429036952849072140) (lf 963856087935901724) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098981675520925860) (lf 9371873823335123632168) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164759) (lf 1062958370958917665) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131228) (lf 16778215444) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1270064574955225098) (lf 1135019264605519939) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 12685107381) (lf 9298140897932261146678) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 747672307484491784) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 134151425392676) (lf 3211543) (lf 3211543))) (node (node (lf 96218610196615) (lf 6198817661073102192664) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430101703) (lf 1157502079175065608) (lf 14430101703) (lf 14430101703)) (node (lf 139104396091597) (lf 8559964867118130970636) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227975) (lf 9076861044835752968266) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719405) (lf 7600842271570151194654) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 135250735710228) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950943288) (lf 9076861011850404134926) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1243022086335823893) (lf 954849988058570782) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12282290327) (lf 7600896323561772761134) (lf 12282290327) (lf 12282290327)) (node (lf 16711885015) (lf 17248632906) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 7453376400973216923670) (lf 1056895) (lf 1056895))) (node (node (lf 990895282853224588) (lf 1117012562409111619) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228243487) (lf 9298276008120105762874) (lf 4228243487) (lf 4228243487)) (node (lf 1810641) (lf 91268592222216) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 9002956955159259398182) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174537) (lf 7896161310237346398232) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712265) (lf 10805641224) (lf 1712265) (lf 1712265)) (node (lf 1153054011328954544) (lf 7453376395475658784780) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3277139) (lf 9076897078030818508882) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 6862945485923151052828) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 51132458688525) (lf 1062938032141598732) (lf 51132458688525) (lf 51132458688525)) (node (lf 1675407238955171892) (lf 9003056020057410568204) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 25840603766799) (lf 1116971880478695440) (lf 25840603766799) (lf 25840603766799)) (node (lf 12550856885) (lf 9297996769550045495326) (lf 12550856885) (lf 12550856885)) (node (lf 1744981) (lf 1107974029086474262) (lf 1744981) (lf 1744981)) (node (lf 69827243630651) (lf 945847186716147732) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 6715326495144419672198) (lf 810743594935025710) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 9372080992216517935150) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855819) (lf 1108015261510713452) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 134150485868566) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 6641539514444890226704) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 9150566961834990714964) (lf 1564857) (lf 1564857)) (node (lf 1108013067185733798) (lf 9224317867551502254088) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3522857) (lf 8560235114981610897478) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 11068532865974057410572) (lf 7896044218846057807900) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027432077) (lf 747675612126429198) (lf 14027432077) (lf 14027432077)) (node (lf 69827109511223) (lf 82472901722126) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927828394321764486) (lf 1134990677303123992) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33538661720085) (lf 9372080983420424912926) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641470487) (lf 1044926383820439590) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727329366109) (lf 1098989367538040852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7969822190145161576584) (lf 981884780365135907) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2056379) (lf 9150512902146787754038) (lf 2056379) (lf 2056379)) (node (lf 14832853205) (lf 76974940848136) (lf 14832853205) (lf 14832853205)) (node (lf 3244303) (lf 9224263839749136498724) (lf 3244303) (lf 3244303))) (node (node (lf 99517145063557) (lf 9371864802941729341456) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 9372081028500401651824) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 8559928838321111941132) (lf 8255283307) (lf 8255283307)) (node (lf 3391803) (lf 9224471024023693590598) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342585993) (lf 3187075) (lf 11342585993) (lf 11342585993)) (node (lf 26941189316623) (lf 9371927859933582409756) (lf 26941189316623) (lf 26941189316623)) (node (lf 114363102478478) (lf 108862456250388) (lf 114363102478478) (lf 114363102478478)) (node (lf 140204310323415) (lf 7748542316153569624078) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6493974569610265067656) (lf 1116978477548199964) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 65425170161703) (lf 9371765739143089799212) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108004270019068054) (lf 1098987171535028294) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445872510601273245884) (lf 7453223278585886048278) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1286173) (lf 981897974504865827) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 8043699252721969889338) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1107960283042840584) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 9224480012531250675748) (lf 3375385) (lf 3375385))) (node (node (lf 100617059360903) (lf 8855148807692109463576) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 141296371138568) (lf 14430036103) (lf 14430036103)) (node (lf 138554573168844) (lf 7305649320498383061004) (lf 138554573168844) (lf 138554573168844)) (node (lf 3195211) (lf 9076897073632771997770) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9887797112474236461066) (lf 3539327) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288703017) (lf 6862999530218191224862) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 738678859641421846) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554793) (lf 137448483930126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 1116979577060089886) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7896134300734210031662) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 1157554860700041298) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 108861718052886) (lf 2105599) (lf 2105599))) (node (node (lf 6375596055) (lf 1135039055815114787) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 8855419052257054507084) (lf 12819325103) (lf 12819325103)) (node (lf 2105561) (lf 8707754990291166740488) (lf 2105561) (lf 2105561)) (node (lf 3490079) (lf 127554489745446) (lf 3490079) (lf 3490079))) (node (node (lf 89464347826477860678582308) (lf 9372026936926361485336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1044953874766020744) (lf 1125988426656464904) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16443662547) (lf 108861046964236) (lf 16443662547) (lf 16443662547)) (node (lf 3424597) (lf 134155988795496) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 8043555121041219354652) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114947084) (lf 1157559254048997388) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104933028053) (lf 9076861010750892507148) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9961593105863934074890) (lf 702645109250031640) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16308986037) (lf 7896134291938117009438) (lf 16308986037) (lf 16308986037)) (node (lf 102762974726248130400632852) (lf 747687708901818404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204713140467) (lf 1125991174495322132) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 7896026205551489900678) (lf 963865983540641827) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416524441) (lf 9371864822732938641460) (lf 12416524441) (lf 12416524441)) (node (lf 137453719216330) (lf 17248993398) (lf 137453719216330) (lf 137453719216330)) (node (lf 3547567) (lf 7748380198661611896868) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 8043492064049366286352) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 9298140915524447191126) (lf 1548473) (lf 1548473)) (node (lf 197919610052648) (lf 129751499767816) (lf 197919610052648) (lf 197919610052648)) (node (lf 3359023) (lf 9224317901636362715206) (lf 3359023) (lf 3359023)))) (node (node (node (lf 145138219417609) (lf 3211639) (lf 145138219417609) (lf 145138219417609)) (node (lf 15906250925) (lf 9297996768450533867548) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898132620) (lf 1157552657113350158) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1684412239320891446) (lf 8707601871202370748430) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1187857) (lf 756690503801831452) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136852) (lf 7896026211044618059816) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 65427317907479) (lf 17248337958) (lf 65427317907479) (lf 65427317907479)) (node (lf 114852675792889672658288700) (lf 14093533204) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107160605) (lf 981886979388497978) (lf 6107160605) (lf 6107160605)) (node (lf 4094124061) (lf 9371900852629469298742) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 5534662808028219293704) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 9002920925262728740900) (lf 3457297) (lf 3457297))) (node (node (lf 98967322140804) (lf 8043744265628499492880) (lf 98967322140804) (lf 98967322140804)) (node (lf 1745029) (lf 10805583892) (lf 1745029) (lf 1745029)) (node (lf 68727060930667) (lf 909804095509004300) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 9002956974950468698186) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106507) (lf 3375485) (lf 106507) (lf 106507)) (node (lf 1360121175547961358) (lf 6715371534432717832222) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465229) (lf 115459526115348) (lf 5436465229) (lf 5436465229)) (node (lf 9372063017957968363734) (lf 9076707889463073259534) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7674638256168252833928) (lf 1144000075715076124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503480342) (lf 9298122878036193493036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901719) (lf 1126008769299300422) (lf 8120901719) (lf 8120901719)) (node (lf 14093889002893577273406) (lf 90170020102166) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 4093878285) (lf 1117009263874179139) (lf 4093878285) (lf 4093878285)) (node (lf 16980091053) (lf 9298122885732774887482) (lf 16980091053) (lf 16980091053)) (node (lf 778321) (lf 9076473698983914684424) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 9224263840848648126502) (lf 3490073) (lf 3490073))) (node (node (lf 1035927981531660455) (lf 6715425574329711493144) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1035945575865442438) (lf 747686057956655112) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 138554371571884) (lf 9076536751577721241612) (lf 138554371571884) (lf 138554371571884)) (node (lf 3391821) (lf 9003056058540317540434) (lf 3391821) (lf 3391821)))) (node (node (node (lf 95118293082253) (lf 711647908310794256) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703081) (lf 7896026205547059920926) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 1157516373765963798) (lf 1728595) (lf 1728595)) (node (lf 136905641238713) (lf 891795194289242132) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 47832447049751) (lf 783718698635870248) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655849) (lf 9298086850338686091310) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 1157560358258262098) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8560199059796312801302) (lf 3162371) (lf 3162371))) (node (node (lf 34636696838159) (lf 1144050653250650147) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292319) (lf 9372081008709192351820) (lf 12819292319) (lf 12819292319)) (node (lf 1153042465383121056) (lf 9224263824355973709832) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3260709) (lf 134151559610406) (lf 3260709) (lf 3260709))) (node (node (lf 97318121824421) (lf 6346391615862070296604) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979639883) (lf 88520081440780) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023667) (lf 7748542315054057996300) (lf 2023667) (lf 2023667)) (node (lf 3318163) (lf 137454792163436) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 12483674284) (lf 6862999529118679597084) (lf 12483674284) (lf 12483674284)) (node (lf 114912724082829) (lf 88520215658510) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135043461982863572) (lf 9224470992137856385036) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 113809185431687) (lf 810731500307120152) (lf 113809185431687) (lf 113809185431687)) (node (lf 16308953235) (lf 8043735266125826129950) (lf 16308953235) (lf 16308953235)) (node (lf 14832804051) (lf 1044925284308811812) (lf 14832804051) (lf 14832804051)) (node (lf 1144052860663513306) (lf 13288128532) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 31337759285257) (lf 1116988373153112110) (lf 31337759285257) (lf 31337759285257)) (node (lf 8254906427) (lf 9372080995515052818484) (lf 8254906427) (lf 8254906427)) (node (lf 6241869901) (lf 1157562559563251828) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 9076545771971115532324) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 9371657637358869921808) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 9372081014206750490710) (lf 1515697) (lf 1515697)) (node (lf 16712016103) (lf 137448081276936) (lf 16712016103) (lf 16712016103)) (node (lf 3506479) (lf 129755660517446) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11342520455) (lf 3342711) (lf 11342520455) (lf 11342520455)) (node (lf 12684992653) (lf 8043708243428550230044) (lf 12684992653) (lf 12684992653)) (node (lf 43435743043599) (lf 1107974028549603342) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775538359) (lf 7453232281387094294542) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 26939175837705) (lf 837755297094647836) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685058213) (lf 9297996775047603634216) (lf 12685058213) (lf 12685058213)) (node (lf 119311441748119) (lf 909835987185123398) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245789) (lf 1126027458379579412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107160587) (lf 1080976068271767587) (lf 6107160587) (lf 6107160587)) (node (lf 8389107765) (lf 9298122883533751631926) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 78074452492296) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 9076743930354720194596) (lf 3227925) (lf 3227925))) (node (node (lf 1324083581899038754) (lf 5829873772398985314328) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1468220762757849154) (lf 141303619682337) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129722466349) (lf 6124994649384040972300) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522881) (lf 9003056054142271029322) (lf 3522881) (lf 3522881)))) (node (node (node (lf 614411) (lf 3473789) (lf 614411) (lf 614411)) (node (lf 11745419407) (lf 9150341752166807830558) (lf 11745419407) (lf 11745419407)) (node (lf 5436448785) (lf 141303082745876) (lf 5436448785) (lf 5436448785)) (node (lf 9372058511608756486326) (lf 8707908115977032499214) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29139004497941) (lf 819741997224189982) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 7600869301964008489006) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 945866981079924810) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118619838) (lf 7453232285785140805654) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 103364831715468) (lf 981902372551442467) (lf 103364831715468) (lf 103364831715468)) (node (lf 8523341883) (lf 9298140900131284402234) (lf 8523341883) (lf 8523341883)) (node (lf 729121) (lf 7748371176069194350600) (lf 729121) (lf 729121)) (node (lf 3277083) (lf 9076707902657212792870) (lf 3277083) (lf 3277083))) (node (node (lf 1384489) (lf 9150404799263056248856) (lf 1384489) (lf 1384489)) (node (lf 1630345) (lf 945844441561317384) (lf 1630345) (lf 1630345)) (node (lf 111225898279994892218925104) (lf 8707610877302113878028) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3490127) (lf 9003074072938827055186) (lf 3490127) (lf 3490127)))) (node (node (node (lf 774704907479523460) (lf 783705503086960656) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702673) (lf 9371765731446508404766) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 945844442500841494) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302006923448) (lf 1107967979624251412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1252047979033116695) (lf 1134999473396146216) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825639449) (lf 9150548926545760272430) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694859) (lf 15570575464) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227907) (lf 9076707893861119770646) (lf 3227907) (lf 3227907))) (node (node (lf 855771900802154638) (lf 5829855753602429288464) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325151) (lf 9298122896727891165262) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 111059801817096) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 9224480013630762303526) (lf 3211559) (lf 3211559))) (node (node (lf 128104984289447) (lf 7526983236581629083676) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291233316286277107722) (lf 738678858970333196) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2007157) (lf 9076707888363561631756) (lf 2007157) (lf 2007157)) (node (lf 3473761) (lf 137455463252086) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p33343 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f41d9817b0e662b3c0329079a21a28a2399c6ef0dea2d243798b4b0b262aec88a86f1074e0e741259079035618a20bdc6f10dde2d343798b4b166e180488a86f516920e9c1ce8c11182e16f43148acf0356092a03ec6ef0dea2d2423086f31696137c0c786f1169a018406587330e6a1cdc38787110e261e443a987bb0ffe049c0bd8a2900fa2b3c2de8343045d05ee07786f10dde2d3437283a9072a14b41a28563071605ec0c18a7ea25f44a4899912ea2531bbc3798b4b0ade0ea41d19128a25f1bbc3798b4b166e136c3788b4d0c021bd45a491310b762c9c2de8acf222a1b941d3839d0cda2114388873522722f8c88f8beb135609e4314861f225e15fc12581ab0b5944e637786f316962cdc26d86f1169a1804372866d10921c4c3c588450e221cd437a8b49226216ec59385bd159e44541d3839d226a44bc12583ed033e340c0fa862903562aea897c06100f226ac0c8912ea26344548985137860a0c1c55d805113c144d613b82791576013c4d55133a22a1bbc37a8b490de22d341d98b270b7644c65f283ed19f944be23080ca99c31414670512d84f211842ef512b867e1aea86ad0d5145144a61828307157627840288130a24f0d14296866d0d76210c892c85b10b1448e88f89ab0062448609889e0a23f15cc1d483a700f2035a88ec5ef2081446e88c8b12a22b1bd437891150b9e10d41d990798de21bbc5a686f316962cdc3009078a23306ac16347598e2e1d6288bc6f30de20e9c1d185810c4216340d58210a22b1bd437885cf0de60ecc889c5f10c3d4446634866118b52cce599855114fd443e2b783a9074604b400d8130a0f3305c377910d20f228a2886c56907520e740b3507982a2319281bc3af00ba0ff23f3c5f1206d1c0e00187e7103e1c0a38dc84f0e351e163c290790785442e26283d6a2130ac40d451078dea1bc42e751058dde15da881c5a70d01440614181ab21c943fe14181ab041d286687f8339066a286287fca15068628da87ec6eb09ae150c2b150fb89ae1bac17d83610c620e2c33590db0f7143e61ca8184a1ef0d4487ac19502c5437e1ba81c521bd43ce27584a8a1e3119487590e10aee100c877c4eb077517a637a84710bd143b637a85e8a1d714bc29883baa1d3100c22650e78f6e0e2a870c46521c215da872c20f0432161c0ee50d1a1a20e2a871c1ab043143861ed844c8cbb0f2c005465b8cb615fc32e50df85e217dc15450dd8e2e201286dc7111089436642d8790a1970d6c86550d7832a14fc86ac07d02c9200642d87ec8fbb1c5440085628f2b0d0c118c5290b8208c420c879510061f72869c7931052217a868c7b510cb219c432474790a21d1a79dcf410a023cea865c33305ea0e2c86582b2a19f216c3d050cd842e00ac1f750cb8f42216c3db50c989e219fa863c8390eb90cae19582e10bf60aaa862c5ab0d01430e141834f035630066008bff075543060cb90af0ade0eaa85fc5ab0c3d42f60ae82b90eca1e8e42387a2a17717cc2c050b98b0e160285bc34f05060eaa0bfc19302fd42d629e86cea167064c0cb89c6a163065c279812ea15f065c09750ad83260dc40bf47e58df21f92257c24d215512b625784ad0ac51eb643387aca1570cbc11250a98b0a3d0a853c3f308291b6637386d8a14b1ba4296838b02ba1edc851c85b0ec5428637685dd213f0e2c41388290f7542763f288539072214a84dc23b00fd42662f885f71c39425e2fb85809033213c40c5095a0a606fa849c8090af942463c0908f903e1d22846c56901ba1452845c01b20dd422628187d0a10f0e9c1ce8017002a092a842c57307520e9c03c80d2a0e741cc1e050838fee1f2a840c019015d41fe81e877ca0fb1bfc3ae470d8e1a1e1283dc785078a41e638687cca0ef0ec43bd507582d6053404c875b0e5b214439650738f961fdc3c150718e06000a837c01100151f461d887d0901b036c00547d189621dee1e2847d0e0b1f1442887e28df320e43e846f78dee000a311c70d0ef511ee0f283b10de61bc42be8807101a1be438287710fce069c23d82ad091e188a836d04d20d717ec2c0504d8de21bbc2bf904ca0d31bd43789050a0cf005421283baa0cb0ec423d506380ae407a82bc6f50de2415a811c003204606a239ec84f0e79418602b81510295417e00d800a8fd31fdc3f4505ba0b615f282ec57d08f6416e4069059903e1f9a82bc23d0ba141561318224a0a715f43bf88511011414621185cea09f1bc437785f9209b0cbc350504b83ca0702824c0150015411e0718c64a08b00fc10b504382a203b2820c4a30c3d40fe406857ca07b213c3b84723909e1c8a37fc8390dfd40ee01d80d4a073160c68b4b0d8c662c325c4c631171140de37986f10586188281ad01108011f4e3fb87d2a0670094005470187fe1f4438090318dfe000a808d0110fa140be37986ef0986195a816c0dd055540ae023813092231bcc3778911124618bc48f47098afa203c383c7090e0e000a814c0d9204f008400550258006408e3b8884f0ded408602f82290822407e0a88072a03b0064005501b878a40663e286fd0df71bec00150179012405642887c4a027339c2808cf2a0231c04807c80b0af9403637986f115be2bd43018af6a017195c17584cca01321443bf5007833a070a802c28f0c41400e2c58658a0030e9c1d181c50421) (ReplayFast.packedGroup 6 0x1bbc5ba86f116ee1bd45b986e50ade0ea41d18061001a44845f28bb3026216f44f28ad509be0c1c03a866d135e213413c846101961c5e38b873a8eff00543bf4b378be216023bfc02f074e083437791070de22ddc37a8b730ae615a41d4839d0496035c56a877f135d1bf61069107074e0e7437e824b002a2fc4005820d0de61bbc5ba86f516e62cdc560859319420ea41ca90171962078c5f1801b0032343280bc6f30dde2dd437a8b73166e2b042c983a9072a009c0118d0d990a060c61b8cd182d62a5265cc03117c52fc600386f30dde2dd437a8b73166e2b042c9820d220e1bf41ce83a7049615a41d4839501b2208c62d8163190a060c4f28081023a2a545f88be2966f083437e83a707462cdc10c4bf1819a05ac61b4b37a20e0e741d3820d049600342b483a9009e2cce0b180808dfb083488386ef0de62dd43788b770dea2dcc1d383a315aa16f467e8593158208640278049135e2cdc51e80832219083610680130dfa06d411d820c877f0efc80b857c92971c3c3d082b48dfb1bbc4a5804f0dfa26ba4a5c20d0026441c37786f316ea1bc45bb86f516e615cc2b7856907520e9c1d1894b0bfe180c3008b1716d606ac56a85bd17ca04c42548c5f13ca037408e80830016321c01080d4929708340098061033e1bcc3778b750de22ddc2b783a90746252451e80870a5a0d140d58b170602252c06f91129297063485e4949875215a41ce81628dfb02dc1068013166508360cf86f30dde2dd43788b770dea2dcc2b7856907520e8c1ce820d0b262b0437e89af129206444a581ab162e0cfc0b38a3d17e204c44f280df18c52fc6180802f00a2279426f80df02520ae48678750977f15cc2b783a7074600fc866494b8dde1bcc5ba86f516e608342c98ac10dfa26bc88386f116ee15a41d4839d15aa1dfe2de8c1100ca1dfa4a4c6ef0de62dd437a8b73041a164c56086fd135e441c3788b770ad20ea41ce8603162e06ac0d78ad5166e1dfa37ec57307520e9c02780d6841b1bbc2b483a9073a1bf4106877f82ce28f237ec77f22521bbc88386f316ea1bc45bb85730ade15a41d483a707462b0437e860116d612a41f680d7026226bc4f2803117ca413c3558bf08dfb1bcc3778b7515820c140cf86fc8eff1bbc0cf86f316ea15a41d4839d0bfe059c51e820d15820c1437ec6ef075215bc1d186fd135e1dfc01791228eff1bd43778b7308c209dc37281f50f121c4441285dc8dfb1bd43778b7304ee1bcc5ba86e50ae60ea41d380d7005e01340fa89e50f16137c38988490cd9083637786fd162e44a488386f116ee1bd45b9857307520e9c0d581af041a2b5406b8b37135d1bf688386f30dde2dd43788b770c061bf43f38d0c8dfb1f9c37786f516e61bc45bb85b7055a44a44a4894b002e15f40db85a310121bf43e2877f0de61bbc5ba86f116ee180c5df833f225225244a586f516e615cc1d483a70b5a077c10681fd01ae32e44d781bf038209e487d83c307ba3342894d1070dde1bc45bb8cfd0fce340c355906d1a11201e403857ca24700c488951218de61bbc5ba86f116ee0e8c1ce85ff0c060b1c58b511b8ec6216c3a84b6995d6024c5b451158e26209a889c13113c941e61d1839d169717fc1634b49804603525a0c3a7073a002c0d8800d04952cde0a782270b7a01940448c10964f17c43104b138afe0a9a567c0171577004410c4a29833e0b1a4d5c7170f1d208e2b783a9074604b4887873381b2002a20cc12d02f70364845407da22a1bbc3798b4b0dea2d243788b4d0e662c9c2dd807d166e1804514407d8ae601f4017856f13560fbc2c886ef0dea2d243998b2708ba1bc45a685bb0a521bcc5a586e507460e740bd806108321f5c3ed870f0e26208c42f85df070e09cc13b86bb159e2aec2ff8603223526ae1db91150dde1bd45a486f1169a1ccc59385bb17761174294807d005e1bcc5a586e5074e0e8c1ee8b4119fa164c55d8219042e16340ee817b00c2106458987d70e1e1fec2b189ab166708ec04149ab8dde15cc1d483a701aa028c0508b3282f71bbc3998b2700fa00bc2b983a9074e035c0bd89aa96831bbc37a8b490de22d343998b270b7601f4017911507520e9c1d1839d072a009401483cf030e43046438b4114fe03cc4f0473387661bbc37a8b490e662aec03e802f0de22d342b783a9074641e42de9123159d4356014800aa0f31bc43778b4d0de62d2c59b8601222a28a65f58d0c8e6701f401791150dde15bc2b483a907460e7439983b3166e317c09889e101c2058c5144beb8de61bc48894b1380fa00bc37786f3169615bc1d483a309be4482399c6ef0dea2d243788b4d0b7a2b3c894807d005e1bcc5a586e50ade15a41d483a3073a0ecc59b860109b6149439985910cda210c38787ed093204c44f080e121a91cce37886ef169a0ecc59b86f31696180437a8b4900fa00bc2de8acf074e0e8c10c81ab0c52344a03ed1150dde1bcc5a586f516921bc45a683a7074644bc2c88593157601f45f282190b7a16ec5678b2703560ecc58986290c062faa03ec6ef0dea2d243798b4b225e164c55d86f1169a1b9489a8051009e27844d5818f08c201f459385bb02f6018406587390e2a20ac2ed417b8dde1bd45a486f1169a16ec88a8c1100ce41e203ec6ef0dea2d243798b4b225e164c55d804f135601444f09137226a)) (q (ReplayFast.packedGroup 6 0x18ac03e866b10861c3c3b1816314a214b409a8add16ca037c1478b1c814f15cc1d483a7207502960f9803f03e6041c37786f513762dcc4f7856907520e8c1ce8bbf0b221c5404580210046029c5c3845b0aae2c240528aad018a09c456d90ff163a1c4606f8cb8818b1bbc37986f5175a2dcc4f7830709be063c03086e507460e5406387350e261c441b180c48aaf1bbc37986f5175a2dcc4f7830709be063c03086e507460e5413580c70e6a1c4c3888361018b211403e866b0c560bc2053c7150046022c0f98bbf0b221bbc37a8b7313de26ec08386f3175a0c1c26f818f00c21bc45d786e5014e02a45568b0906ce09ac38980c7018a155c22f811d007205f41d9876b17261c6430088410cd91c4e37786f30dea2eb418384df031e1bc45d786e507461cd439b87110e2621143dd866d0716180c1a18b1d21fe2b6a38ac6ef0dea2dcc4f789bb0e2a15cc22881f30dde1bd44dd8b870f222c24599c09318791e461d38395038e098a38ac009000a1bd437783a9072a00a40128187155a0f3c5cd865d01e62e1c0488c2483e71bbc37a89bb001200145b989ef031e0184565803104ea1c540f987110e6a032c062845b01162e1c32e8b7483e709d401886ef0de61bd45d6830709be063c37285730ade1d4c3c48845024e03bc3c883ef0b2207cc33581bb0c56317a3c8c009000a1bd437783a9072a19740128b871796061c0488aac8e2b1bbc37a89bb159609d45b989ef006200143798bad060e137c0c780610de22ebc372856907520e7400c801b003e007438a80cb0e6a1c443a98845024e317c31586690c022e4c1d98b328e2b1bbc37a857308b611445c341078dde1bd44dd81070f22117c22d8039170e0014004865d0ae6109422541078dde1bcc37a8bad16e627bc18384df031e1b941d383a304d609d41388b0915962b6c0e3810702522f3c3ab801b003e1c54623884b0476317c108862b0b2219aa3c8c6ef0dea26ec00286f3175a2dcc4f7830709be01843788baf074e0e8c659802f00622b2c5df85911a1a083c0838adb01061e443008cd187662e4a3c8c6f10dde1bd45d78343033e1bcc5d68b7313de0c1c26f80610dca19b4421870f0f2208aa083c02f07460e9c37786f500622b2c686820f033e2efc2c886f3175a0c1c26f86f1175e1b9466890ff163a180c08382b89a1b1bd437783a9072a008c01381c71842061c584808f1559334637886ef0dea2ebc2b483a9073a0d1465cc16314a132ce0c78129019632c63a988470e69328e2b9856f07dd317e37a86ef0ade0e8c1ca84d105e230ee5cd80f500f92f962828ba496eb1bbc37a8573074e0ea406a89bb08b6117c5c38039089b10942264b73a21e2db406c8b7300151e9643387a496e715bc1d483a3001a04c25b6c3a9074615bc0964b6b860e19a40948b6990962d264018756962f008c0054aeb821242ba56ec34502b92b56301912a95830e9c1d190e2952b164c65c4a3d8efe1fe24f2c563135f1d4c42387fc906f1c4c39b477f90ce1daa37ec12922360572106c851106d00f637a86f10dde00f41068bae8d6318c45cd42b78de61bc43778bb10c622e7a106c5bf15b900f637a86ef0b76170456d4039807a0adc2ff8bf100c21bf42c8820d0de61bbc5ba86f516e61b942b983a707461dfc88789e5031e137c33688450e221cd43588039135e09e423080cb018e00bc045820f0056071c2288b688d631dfc37e82b70dea1bc41d386f307460e542d6857f0b0e160c31086b105e20a3c01090548d630e7415b86f30dfa1bc437a85ad0afe1bbc5b98ac104ee2dd42c885ff007a1b943bf910f13ca137c33688450e221ee40c7800916ee1ac42de8ad50ad20ea403e82ab04362bac0b18361147a0d141c5477f8dfa0adc37786f50de21dfc3798b750ade0ea41ca800b162e16b42bf85850b061884148882301b2037403e89e50306133454a8b6d01e218c46484b178efe083437786f516e61bc45bb86b10b7a2b5400586fd056e0e741d38bf10de615cc2b483a9074617c43108163052202041f680d5041e097c880403d8dde1dfc3798b75060a0c0417d8ac1162e01f401e87a18522002a15bc2b7041a1bbc3788b770efe1bcc5ba856f0ad20e8c1ce82c7104612a458b89e516d6180c82342b7841a1bbc3788b77073a1dfc37e85910de62dd4372856907520e8c06e800b221e0b1c4f28b1709be0c1c15b816301be28f201cc57307520e9c1d180391692083a15bc603067e0adc083c66d0f42216c421403d8de61bbc5ba856f07460c1c17d89e500fa00f408390ae8d631bf41f686b09777037400546b18d621dfc399910717ca1bbc1d383a3073a0e5464390c113ca047462f46b199662eec01380230d612eee8838be5041a328c37783a7074632c2358c6fd0b221bd43778b730ae60e9c1d480d5135e09e437284610bbe209c38987ff0f7620943888845220e30ec5dd86f316ea1bc45bb83a3073a0e5464390c1030e279454a84df060e05e40bb866d0ac61ac41c54cb3a20e1bbc1d48395003600646438c3b030e3342658c20f1966078c5604bf18dde443451e91070dea2dcc3788b77073a0e9c106824b15aa16f45d9cc1102a2317a3bfc20d220e1bbc3788b770dea2dcc2b483a9074e0e743bf8bb304962b542de8c1117ca059c51e8065008626ba5d9c77f0dfa164410691070de6) (ReplayFast.packedGroup 6 0x1bbc3798bb1009a27cc26f83df005e1c640c685ff00761b942b78c5b19da19b4070884510962e54423880307661ff43ab8b77024e117429580ef095a13345cf404d87be00bc38c818d0bfe1bc437786f3176200ec372804d00a226f4566827908c2164c6768cc50eda341c33385eb108a187c42383b30e6a2ddc03380ca8edb1bc4377856f0c5612c42658b9e8ed31bcc37882ad164d1d46070816314a91c3e32d80468d6317ac326c5830b010ade2d1858083e714b456e81f30d7502fe262811080731bd437880bf0071011e37886ef056e011c5cf44d7831e0c1c26f812516d219b20f9c8610203200c3b4404781ea324201ec6f30de20e9c1d184d70fce17c42c0858d0b0a188430f8211052a002c01e83b9008d00f60f98101007a0ee45f841018ad20e741d4816500761bcc3778bb3020233f226bc5f109ad026e04d8a4f14720504506409b81362a4409b8b6089af1bcc37882230c3e1f9c1d980468833163413142318892102a0f9c6f50de21742082c593060a040e84f85de8203294c2c98a12813704ec09a8aaa808f0e9c1ce804680771bd4377856907520e7404d803b02ce294205fc5d5007a304205ec3a7073a06ac023d107049500ee01d80ef0dea1bbc1d4839503062ab402381371749011e02380bf017a002a023c6ef0dea0e5401d80ef0752060c5568135008e2d9205fc6ef0dea0e5401d80ef0752060c556813516ca05b40808b93002202fa080c6ef0dea0e5407783a903062ab42b78569074604b44f780f3173611fc1978514817f1bbc37986f5175a0ea41d1803b01de15bc09689ef060e15cc1d3809b01ae26ec3788baf068a0634372810302021c3c5fc8bcf0f6e02fc1c5404781de1bd4377856f07520e8c14d807d025a011a05ec6ef0dea0e5401d80ef0752060c556803b02d6026c05e8bf502a2308205ec0ef0dea1bbc1d383a3073a0e5400c8025004643044f78ca301e603c462f8b9b00fa160c3268580808f03c44f7403b8de21bbc37a8baf068a14b43798bad0dca0e8c1ce80470e1e216401d80bd0b6a2b5435d8b4b163902f605e80470e1e026c37a86ef020a2ff40f9908b020633420f9c09b01b22ff2082c1050dde1bd404d839d074e00ec1258adb0ae60ea40328229137631cc0bd80d6820b1bbc37a803b008e1c3c42c86f1175e0d1429686f3175a1b9456a86bb20f22c7205ec03b01361bd437783a7073a00e4883824b15b600f40358c10807702f4023870f0fda1bc437786f5175e14b43798bad0ade0ea41d1803b07662e4c30084db0932038420c89ee8077011c38780bd020a00e4007809b0ade15a40f985ff0952037401d905f17f900ee37a86ef00ce26ec01d800a83e702f41f680470e1e041401c802f10b21bc437786f5175e0d14296818d0de62eb437285690d6e1aec3418231082207cc4f784df02a22dac315876b18aa128c1c1c515081108c604d87e7182d041600786f10dde1bd45d786f3175a2e4c30084db020a1fb42968498820b1bd437780e1104627ba05ec6f50dde011c3878103017a2e4a081c6ef0dea1fb43788baf0a5a1bcc5d6860109b61264080c6f50dde15bc1d483a301c204c44f740bd8dde1bd42b983a70752026c06b89bb008e1c3c3eb86f1175e14b42b483b30072019c22f841520da0fc460e851717c9011e37886ef0dea2ebc1a2818d01361bcc5d6857307520e9c3a88843017a2c7402389ef09be0c1c0938125005e038406b8b93137600c45658101033e06ac56d806504e20ecc01c845f0461040637283a707460e7416382190bfe164433640478ade0ea41d18131008e208a05ec7b70eda1d4437886ef0dea2ebc1a2818d01361bcc5d686e50ae60ea41d38301014a27bc080855509ae2e6c5b6810502122ab403e8363071605f404580d3137602f437a86ef0ade0e8c1c1827501762b2c0be8051155a041485740bd8dde1bd43798bad0202135c5cd85550ea202944f783010f6e1db43788baf068a063404d86e517fa04140848aad00fa0d8c1c5817d04ea02f45658051178d040637786f30dea2eb418086f1175e180c37288430cd21d4405289ef0ade0ea41d18131025a011c358810302022e6c388c63100f91ac6887800a83e71bbc37a803900ce01344dd40a58602063426f80df0249026e37886ef0dea2ebc3798bad00c22dcc4f7818f09be0c1c0528b1d013625240f940c5831e14b406f8adc81371bd43778b7313de1c4455680f3173603bc00a80c5013615bc3b18bbb099d029637786f5002a026c5b989ef018a1d8c00580d901ba0a4405286b100f91e2e5dd84a88ed7444463247638de61bbc2c582e90bee19623a9c8290f151bf60c786fc8d631bbc37986f5175a15bc64884cf0d611c6637986f122391c561c581270f721c4e42387528e23026c824855787520e5406c818283e7294429680df15ba446c09241078f720e2a062c09b002a1ccc37786f516e627bc645809b002a002c3788baf0de62eb42b483a9073a029458e8603018a1c4463240c596e6322c37786f513de026c00a800b014a1bcc37886210dea1bbc2b783a3072a17ac2f782f1099e30ea052c6f50dde0ea41ca829100fa060c0788aac81370294053802119161bbc37a80a516e627bc053809b155a009400c80231946164401086f3175a0c1c26f818f00c21bc45d786e50ad20ea41ce8c5f01e2))) (q (q (ReplayFast.packedGroup 6 0xbc33389bd13e6064423080c9060e1cdc41487550ea204a20bccc5b0dde1bc40c38b95007a340c02480390ae615bc249817919da005c06e800b00320fba0c3c0390de21bbc0c3844d02f2316c00b800b003200848878be3190a04744f9444d807a15bc2b480dd0951061e0248039011600f437886ef0de62ec401d85730ade15a42c98acd07de0ecc1db803f009e00bc3338b77001626f422e819101921cec3e08805095212042418b9f1756147c87e40a584be0892024c6ef0de21bcc5d8803b030e164c56683df0092005c01e83a90ade15a41ce844d01ba208c25480a502c627cc5ca80e114a911361ef8039004a012420ac0170015061e01c802507be012400b8be30de21bbc1d4856f0746316c09889f3023a1ccc64240498de21bbc3798bb100760e9c1d18219159a164c0bc403980920f7401c80490de21bbc3798bb100760e9c1d181790b262b341ef821882f300f46818ca10de21bbc1d1839d0ead05de18281f48073012437886ef075215cc1d38039137a0f7c06a403980920f7c01c40898bfa1624817403980921bc437783a90ade0e8c09889f30072004c0448bcf00622b341ee80a5807a1bc437786f317620e9c1d1876b0ec6085a044c6f10dde0ea41d1856f026227cc05b80490de62ec401d894907ba022425b40398dde1bc41d483a30ade04c44f9819f0ad20e740b3817714aa038406f8b95163e00e403383b316ed00e637886ef07460e545e38031159a0ecc86180388093105401e86f10dde0ea42b9856f0ad20e9c1d1839d009203544de80a502f204c40b389f314aa05dc070878b172905e605286ef0de215cc1d383a9009203544de856f074604c44f98017089a05de5fc8bcf017230820adc4250101029637886ef129215cc1d383a9009203544de856f074604c44f98015014a00c4566808918c502965f480498de21bbc3798bb100760ea42b4839d005e02942c98acd0cce0144027804913e626f40c7830709be118427c80cb19661ce439d873710061f0441487bd100a1d54093815b02c6022601e86f10dde0e8c1ce8a5501c2037c5ca8b1f07660b1c0d5808882b71bc43778395075203bc0c38aaf0dca15a41ce8bf502ce05dc0bc8a550716056c2b144f98dde1bc401d86f3176202942c98acd009e26f43b481fb09f11da6030803b0dde1bc43798bb1014a164c566805113e616441d383a30422113401e86f10dde1bcc5d887630ed5113601e86f10dde0ea42b483a3073a059c1638a5501be2c7a052c3ed0cce00ec37886ef0dca0ea42b983a7014a1774230845908ba26f45c58b77089a034a052c03d1a06199c01786f10dde1bcc5d883a3073a209c41688290f821e3c05289f300a22b3418281f5033e1d5e62d82c705622c7a052c75510922ee466286f10dde1bcc5d886e50ade0c1c26f866b024e18ac25c80ef0149199e01d86f10dde09dc13c8acd009e26f227cc573074e0e5422884f8882b199c37786f1014e26f41d38395082a009c27cc2630de21bbc5c58b33161d105637886ef1716029c4de83a9072a061c55780911879011e4018738807b1bc437786f3176200ec37285ff007a1644023910f13e60c1c26f866d108a211c41284f9014e26f413c84148ccf15cc1e5845089f313e403086f10dde1bcc5d885ff008e443c4f98307007a164437284df0cda211442388250e6a063c01d808b09f626f404e809f161e2e2c13684590bb913ee13c8461018d13e601d86ef0de2011c05e89bd04f21b943798bb10bfe443c4f98307007a164426f866d108a211c412841588c2177205ec3a90ae60e9c06b801901a5011e01e83ed008d02962688b9e808f1bc437786f317620ea41d1856f026227cc26f83070bfe00f42c886e50cda212c4018757031e011c0778127108a211c3fe884310b61f5c2b98569074e0e7438c84f907662ddc20a816701ae29544de80a50062019c58f8acd017a00e220ac03b08ba1bc437786e5075215a41ce806102c629542958563082a0fc428984fb175513e637886ef0dca17fc01e859107520e8c2b7813113e61bcc5d8804701de135c2b4839d0ea22e52023c047076e2faa023c03d008e161459b40478de21bbc37983a9074615bc09889f3007a1c6426685f10c4212b402387a1169912b637986ef0b06195a01ec3a90ad20e740b1803c809b147c853403d8de21bbc3798bb100760ea42b983a7007a443c4f9804d095a035c5df89bd096f2a54566404d8de21bbc0268a54895b1bbc378803d221e27cc0028a55075215cc2b783a707de12b401280d5010100f638c86ef0de21da458f8a55031a17fc3798bb100761b941d485730ade15a41d1804d02620fbc4f9803d060e137c0308015095a2ddc043845d0a562b04566859319da19b4421884510b6211c3eb87fd082a158c1f884f90a262eaa256c7190de61bc43778569076610945ca861f01c217b462c8c6d18aa144427f8baa809b1bc437786f3176201341828307159a01444f9404d87be00bc38c85ff0de21bbc3798bb100761b942b7804d13e6137c2568593159a013c4de827908c2199c334862b09962e7c25b8b7707662e540708c590eda314225bc18d0a56019c065873b0e6e1f0441488050eaa158c25b81268ccf00ec23082790de21bbc3798bb109be0634422884b108e200c39a8757019604a403380e116ee0ecc5ca44ad8de2) (ReplayFast.packedGroup 6 0x94005857f079a0ee42444aad8ad2145251cc8271472010c2bf83cd091928e60218a390816112461e4a9d8a06338251cc0431a3632dc6738cf30b6613fc23dc19d19e6161468085890afe1fd43f3847b194d283637a86f3168a2d0c2c98ab890b315a428b47fd8ffa1fb4378807d0ffa1a245a34827808630f4846823101ba03648468589104e21624f9c6f50de200ec5d1868916b521662b784cf1a36345c8098c8b19e612d442c48278b12037484685850afe1bcc37882950c421fd62b7856909521bcc68b90131a02318c6798d13092619845c74043a09a010a283c5070daa1fd4401886c9013005c0da409d84361742021cc3d0086160c04e80dd104d1dc63e187c5109e21443b88809034615f465385af20ae342a4ded0691a1616bc2be409d999a010c04e89bc8e070eb465b8cf32026339c0ce847d00be1c0a4dec583104d1ede1d6907b200d1bfe37886ef16fe2e043438b78813b15a428a80430de61bbc2b780d9099a196c164829b044a093404e840b08721bfc65e89f302c91bfe1d69073200d059637886ef10b21fb45ac868716ad02762b784cd0ad2145468d809d02c733cc2598c8a808733340218d16813b404c42c40438086027465b80d914720eb40b1824d07861f2c3fb87830f6e401a0b1c09d01b2155c8468009008615cc11080b5015a112c2048079199a15bc2658164813b33340218d1b013a26f468b40a9858e0a9a04ec0a90ad21bd437883a9073a283410d85d10dfe4124002809d02c601fa37fc5730ad210dc37f4a0d8afe1bd437986f107460e741ca822305560aa417880210016421c0d885cf07722832054cccd008615a428a82211a3602a4205843914a302f468b49bd8ad214542058439017b422467940a98ade132c2bf83a90ae60e8c1ca844b1a2e02a4010801905e2060c51c82a7016643fc05e8077223e294465b87b785a2322a054c3a90ae60e9c0059049137a02c2021c57f0ad203743db848d0086145c6668a9d004202a4203842502c92a760059049155a2acc0b2c3a3072a0bc42b4839d0752059465b8d1719162a746318c1505a205445124ab380160ed408880ab080d010e2bf80dd0f6e12340218ab31999010e110800b0086441c8434ab3875a15fc06e87b7091a15a41128517063a088427b848907460e741ca802105e20a9c1d98719080e0b1c21c823b07821f14428875b155f318c8308c148f6f33342b784d109562abc65b80dd0042412400586f50de22acc10d85d1076a2b2c20386ff8ad2145c37a86f11a16339c3c787b70dfd2b2e126819d075a0084005843901560f143e587f70f06070c1648ac1955a043a559c0dd001615fc37a86f10442421c2e780430772122a021c5690a2e100c0214aaf81ba12ac2bf8225055609341648cb70f0b0eb40ce87850385010e11084070162010c88f48598de21bbc42c8b54955b0ea42b783a320552a7668b84b91915294603e86f50de61bc43728b3f16562b8c59e8b3b14ee28945928ab708b20da4136818b068a16ec0824a3994a228e254acb2b14ab18bc5be4a538ade15a425486f31a0233346798c631a26294424986611719279e2b7856909520ea41d1812d0996335467b8c691922347424984b3153a2cd407889e694a312c425c8c809427002c2bf83a707460a9c0ea81af1425293e1738118947b008c005857f07520e9c1d18395016a02c40c182e7054e07540d7804121c928e667b84b31921284e00890e4941b187c16349f398ee12cc65649ef8dea1bcc57f8ab30b262bf24dec04301ad26ee1d6901a935f416c23e497ba0a607024bcc00f0079252659d8ab70b262cf23b5c6f30dde1dac4a4862f0c5a2b8a4a4c6ef0de61dac03e8631160121665cb868917312046408857c908b003c00548278ae615bc1f78825803241ba3fec6f100fa2c843438b228fdb1a4434580388f6f30542088d0a8f432b443448ad88f1f141468d472f833a425237fcb7116de16f4569409982d6026400186ff0e5d1e2e0c680e1060604a2309c6130b011db614280d28ed72b945868afe8ed311d414680d48eaf0d64366475188c643a239dc46b0a6215da2eec6ed0bb91ce623980d28c3b187429c86ca8e6f1bc418a86190cf9059e0ca81668e670464089801b062604c2387c5f70ccf037424644f9868a1ae225bc5f30c9912b627284650aed120e1cf838f0831120601080ac889b158c51e817c830f06341a0806502b905e6001907d028904be18384df0ac626bc092404989d204b201ec01b0e6500e601c803d0de21bbc3798bb1075215bc2b483a3073a004400a801702ce0b1c0988a55163e27cc06f8c650c0a0edc5ca403982f2002c37786f107520e8c01c80210ade006409789f3004601241ee897912f61bd43798395030e0b2417885830bee16b425681df09561134240829118ee04745ec448198f604745ee444d989a3144148c7850381061e37786f107520e8c01c80210ade006409789f300920f743798b4d0e1e1bcc377856f099a13442fe85830cb105e60bc8049007a1bc437786f317620ea42b783a318ca0fb409889f3089a2e543028b1f052203642ab8b4d188e03c4557417980921bc437783a90ade0e8c1f6813113e611345ca80e112922952024c03901161bc437786f3176200ec1d485730ade15a41ce8049030e2e5426d81790b262b341f7804f00a2)) (q (ReplayFast.packedGroup 6 0x1c4431689b1021a1f12388ca9b011e26d237fca99011e26ca022c04301160e541d38263044215cc228904d0ad218ac3318517080e42141d490f9017a03740b1857f0ade0e8c15390ff0dfe134400d803d008a043a37fc4d70de61bbc51e8a551701198e021808b072a0e9c1318221017a03740b1857f0ade0e8c24684d10cc6043400581ad0022083a331c3a90086022c1ca83a704c643e411080bd01ba058c2bf83a3054e43fc00d8ac10079026602d809889af1bcc37784d7171201f226bc62d0c662cba23dc5730086022c22886f315ea02f42bf86f10dca0e8c1ca862b0eb6198c23d82f10dfe2bbc077828f021218844bc900d15be275423f84d701c62bb237fc6f10dde2be457b8ae708f61a2465e87b719b1058e0b180bd01ba16342c385730ade0fbc00e906e82c7010c04583a7072a098c0b1463794fa02444d441c38cc218da0b1c1630386162468b41c3817a413c0e18163207202f406e85730086022c22883a921f2269438786ff14ce05ac642470f817a1c64021882720d20ea404590f90de2346c6458d131a1605ac3558a6a838732dc0b19039017a0894021904f033a0c742b481c30b1e333468d82eb0caa0eb402d8c8b0e1e05ac27b8517029a1d7441c880b1379070e02180bd01ba0884113857f0de61bbc15382ad0b1e196c25584c7191605ac66683ad017a413c68d819d07861f2440f87490ee206f407f416382c6070c3e7862b07460e5417880bd098a00a42bf80dd0e211f3e1e6876a8f8b1fd400541c3996e02f4827804302c618ac112808b0afe1bcc37885730ad20e8c1ca80dd14a6164422881c305e20a3c31089790a2e101c3e2810d0f970ed400547c5817a15fc1d984888eb7198c57041c38ed612ac48885730086022c22880bd209e06742bf86f30de21bbc5de8ccd1a360f0c3e287cb10a21fdc3e78783152a070c0df840b059e0b3423f861f1a26198c21e875b0c5e00e43008afa8eb71bd437986f1160e2c2c13b8ab08cc71bcc3778af90c5e2bd20b1ccb70752010c045822521f202f406e904d0de6058c2c2857308a21644315831d044215fc378856f177a333468d83ad14d212ac26883c30f8a21443ad87cf152a101c205908509ee11fc30f8d130cc60434005807b155d198e12782510dea1bcc37889a30cc62ab40498095087a26744cc8ab18d5a4282556c6f10dde2ab4598860116512ab60de862f158d2a5602d8ccd075a346c4138ce70f1e16cc2004a698086022c05e80dd209a15cc228857f0ad21234244851714bf0ecc2034163996e02f406e8a530c5615fc1d1839502c60bc401484c50e23002c1db848882c7088405e80dd0752010c04590f9079241342bf86f30ad20f3424681630a2e101c84289a30c5a1c420b1c3a90086022c87c80bd01ba41342bf8569091a058c203851694a718ac2c7483b903e20ea0d4c19b0351215640f88549347268c0de8a7d011e26a24d1ca5f011e268a3fad069210d1bfe37a86f315622bd42c98af288f71bcc3778af90c5a2bd205ec0bd07a202f423d85891a2e33cc25a8c8b0dfe010c045858d072a0e9c1318225095616142bf86f30de20ea406c8a5321f2102c08c90050fe91bfe1e480bc88f71bfc21c847a94a74134556447b817a33cc2c68cb70ad2413468d85150816140c67385b308f51bfe021808b017a16341ca83a704c608842c485850afe0e8c37f8211222e415c1e686f30de2345c6808d131a1619845ce86ab141b41b468d46ff817a16141e483cd0dea1bcc5618b7b16fa164c68041638086022c1108163210a1bfc4d8ca97011e26c24f3ca95170126564f38d168dff024c04a8994817b413405e858b0ae6010c04584510ad2145420588270ad214542b784cb0de61bbc37f8a0d153a2e0c5c28a398c5a345a37fc6ff1a35252637a86f31291283666c8a391a4527be1d383a30422085c007905e934b15cc2b7908b07dd25e62b980430116114437886ef0816209c57c8af715e240343438d1e82c7022c1d48573074e2bbc53480911a0226944f7804f01a902f6021808b072a0e9c05e82630ae611442c1856f0ad2413428a840b104e058c32a84cd12f228345594163808602f42b9808b08a215a4826851508161bcc377865b14a60bac0b18ccc904f209c6664ab38ad2145437a86f315e62bd45788ab1153a164c6844a0d8ad2145465b8573011611446668d012026339c506843f037a2b12529c6f30dde196c17583a9011643e48098c8b02d62a8205ec0bd1a2d1bfe2b485150dfd25e61d383a3042225e410b4a3d934e023c53b40bd8086022c1d3839504c602f251cc4b119f5284e2b9808b08a2346c6668ce713ce10fc37f49e7999a12c467940bd8ad242ac28a8043011615cc2288d1b199a102c05e8827887e339a1dcc3ad0781010e61e89e701ba010c2c683a90ae60e9c1ce839504be008c110800b104e112c1dc8403220e284c1738183015a005c03a824a942715fc1d182a703aa2d0488043b98ae6010c2c6825f104e112c4f380dd0046002c2bf848b077210224f3cc3d0086162c2bf86f30de2097c011822513ce284c14786211a2e284c173858b0b1a15bc265858714a5279e11280430b1616342b784cb0b0e15fc37986f105360a542ab80d90c42294c4f34827804628f42ab80b4808741b4021882714722ab42b48c3d0a2e11242038043187a) (ReplayFast.packedGroup 6 0x14bc28b4b25844a101c0558b1c96470a042f24b1f8056077258ec37b03092c3e05a80af161b09fc06b4b0b990a320c1d54b098e561f52583c4e902612c0635b8affa24a439a57ec4b508f12bee16881c095f3060c05a4af7869e09ec1d54add8d4e1a842998adc8f67302c60483aa8f631ecc3d8460b8cc2182a57ac2870bc92bc62c38af094d312d45344af389620f0a578c1fd03b12bbe86886d695db0c4410b4ae785860a9a572c2c5036d2b8e81281a495c31a841bc86e295bf1a9c34f834d0d9d2b761a986ce95b70c3c33e4ad981ba0aa256ac4ab07852b4e0f481c0959b128c1dd4acb89ee12ac5584ac79566122a562c4e509a12b062858576903320644034abba07a299a55cc4a309122ace00383ba956317e42464aaf8b0e080c16f81da955b119c2f247e58fca419254ad083078529de249847894d70eec247906494d30b4407f4a6783c6069252ac2d1200d294e41d882894a31034527c48f0775284e273867c93df13dc23e49e793321b5a4eac6610c19263e4c7857c937b047407e908f20e126d616281f9036d26ce34b8580886710cc1dd4071817201c24d8c43f137526a60f581a4934f12ac21c83d6934b1fa43bc49a386ae1b3a4cec0b920621c94038499b8bf6036417382aa93331f744364995802e0eea4c8c3b10005263e3f4847890b7005c0dc48518bda16021fec41107f9213e2fd80d90555211e280847c907310fc1e248318bb620be88a87f2905318e423e86d109ee1a9a082c277020904be0c7812e83e706340f9481f8dd2449a40dc30b21bd204e0c690a48f1713743c544f98dd213e2407c18d15b9200e37991028fef0c4485b47df8de64312336c6eb0cd919ae375866a82bb06340ae46d58dce1b5236bc6e70dad1b4e37386d28cd31bac33446b58dd21ad20d2c19b03490f0e1d683c2834f066c0d341a38336068a065c1910195031e0c880c68bb31bb42ec45df8dda177a094c18f025104960c781248247063c0914127831e049a35bc6e90d6d1aee37486ba8d671ba435946b98dd21ae21fec3af07f90ffe1d783fe87f70ebc1fd4401875e10022edc6ed0bb51ece40187de8edf200c3b740038f66000a3a6c7b30e991d163d987448e571ecc39547218f661c82270c7f709c11d863fb87608e971fdc3a547438fee1d0a394c7f70e511c7e3fb871e8fb720a43ed479d90521e723c9c8290f251fbe42387ee8f53211c3d447d790b61f5a3d7c85b0f5d201640f88308ebf207c3af4741903e1d023ffc83910351c9641c87248ff72144409471d90a21c723fcc84f105d15f6407857c8ac720142b147f38ffe158a3dec7fb0ac51eee3fc856289c31fcc270438b8f7a0e2a385c7bb0715000e38580028a0f1ba42a386870a42141a23cc3b108f111f61d8847c8193064406441c1833a07020dfc19d037d0f161d683c482fb062c0be461d8de218724bcc6f321911d5e37887568edb06643b6473983321ce20adc01502b501260cb804889f7064427d49118dda44b2433c19b22112116014910a904f0c4487f480b8026426a3fac6f12169035e0cc80d681a3066406840cf8332033a06ac19901a9034e0cc80d282c306540b0415f832a057a0c1c1930305179e37a85e68bcb1bd42f245e38dea178a098c197026104ae0cb812a825b065c09646cf8de21b3a340c6f30d011b8e37786e28cff1bcc33f467d8de619f233dc6f30cf519e637986788303064c0c0418583260612370c6ef0dc11b7e37786de8dbb1bbc36e46cd8de21b32365c6f10d951b2637886c88d8f1bc4363476983321da23e7c53521ed1f161aa90d68f730e2c3dc8789908e1e223dfc38b0ac643743df47b58f6a0e2a3e0c38b0f821efa3cbc02507ad1dee06680828ee30674825470f875a12c4387475d849a0892180c3ad060106be4338796808b06bc8368044875340543b94045808a3332180c19d052101160228573060211442b487490ad214442b784cb1a2e284c61e4301860215a41d487498a2a102a1d4c43914a2346a180c03f0ae6112c18085a30e220ea41ca87488eb7089c111474985ce060a388c25f004602d2387c4ff0ef5011601f86f30dde15bc022470380220fba26bc4d70de61bbc4f346ff804e293a331c2430445168e12f802303b911ee01f85808783097c0118581053a0772180c9950e05073601f9096835f00fc0b1c5fd0b0102f680c83c0808b17dc8058658808729dc04889a6807f15fc1d18163017a037401f81cd0016072c15381af074e161c55d403f817a03740b183a7074600fc2c28211042e007c422403f860240e4021808b072a0e9c131803f008a413405e80dd02c627bc387430182c618ac2d1858e807f010c0458395074e098c110830120720e9c05e80dd02c60e8c01f4301808a4134021808b072a0e9c131862b08f616442c740458752010c0458395074e098c11290f9044215cc22881630dea1bcc37886ef07460e740228827196e024c04a840704a2093c5de8ccd210a435c21e899d130226644cf899b068a0c0481c82110fce06ac6898603131d0c06315862f0b1e26442c8828f21420c044c740458086022c1ca83a704c6088405e80dd02c60e8c0228d170b0600fe1088217035a00fc00540458752010c0458395074e098c87c8221209a15cc22880bd01ba1bcc3778569074618ac3318517080e421402282f10dfe)))) (q (q (q (ReplayFast.packedGroup 6 0x66c0ce8c971892298c0118027003a30a46378bd5153b05ac08e889894c7002c0cd8c49033a325c1d08193032a0e6c1d28393032e001451e8c2914c231bc0b588b31132054408e8c01001a2f52530c193032e2d5a52bc1fb00a528f60cc8193147128ee0cc819302d602e443b4a3984be02b2506c4b320ed1df60f181bf15761df24fbc5fd09110a461d6829093db17442e983530a7a1b2a4e3c4670502179a4e1c5d108db11b42f3457b8af615e437d49a189c60e9a4bdc007000a405438e9009078600dc0e084ab02360b2408a49738bf60aa242cc3710305208e2d9850508011ff61d790348fef0b0c15247e786aa43d23efcadb0c7e191c2c0479189ce19fa2afc5590aba157c344835f16011dae06d84c70bea12223b1c3190fbd1d2686c822e8e7708941108349050a092a396c423080d1c661ab85cd0d991bce27284f302291bc62f882c10549045e27a812c8227044c00481168ddf143c204465d84420dbc11145e38a6214dc2454577810e020414280d4807300e457b457380722b022b4c0390e7512b601c84ac88f700e487843cf80721fda1d5c03921c10e9e01c8576872b00e41d540458bce178c1408043846e088201fc039044207640ee823706160eaa01cd06d007100ee21c84068073010c23d83a7072a00e4022803b04c608842b485fd0a2a15cc11282a10cba102a01dc47b0bfa010c022856908921d2201cc045005600ec01c800b007e421c111403f808a00ac23d8039001600fc14e83cf03b500e63b18b0308f60a84377876300721bca0b2cb61155100e601c8477000e11ec68d86f10ad217c48468823053e0a6487981650ffa18cc63485030e311bbe3b186f3159211ec68d86ab0be2036484682a1160634743778c8c8e332e4458d80e313d91bd609b8a368de711ec2fe8cf28ddf12d40b2463780aa1c1a2b9c03b210d15be30790650a231fa441944d7934a419207cd08f01f1010e0218a0c87f7154c1b587be879f0f7455f43a3940603c44e1439d94762a4c09a8b4e814f27dc531813b14c1010e42c804280fb06744bd40438076342c03e8719008502260f481be80fb1aac02280431a0211dc67385b30d060ebc37986f10ad202243308973207e2014304848f01ba17f439640438076342c021801500f9010e2b486830a222a746798ce70b661bc4021819b12d2329c35587e71a25010e022804319ce0ebc01f903f201e0e8c82c86f9091e11f425583d708720fec20683ba80fb15a4341851119ce00ec2b98437153a01f4685803b0ae615a421b8ce70b661bd437880a708220e741d189690b76258a1d1c3af20b90e762478beb182e124c5fc40a78b6624f42ab8059182901f62d983af00760e9c1d1839d072a33bc3d9805908220ffc49e901080870114021802b196d010e01f86f50de6010c2d68045005200941e583cf014e1e443778d1707460e540dd86ef05e205fc26b876b191630f4168807d14790a460ce84b905a20a42021c0450376339c2b9856f074e0e8c1ca8029003e0094857817f01aa085c1e583cf0dde0bc40218637184a2f2c62081e905a2252652b8ab701e6274231bc3a3072a06ec37782f10c6e25244d081e917da0b445e949a194b62b0c04889a08c6f0e8c1ca81bb05e215bc85783af00761bcc31b89c7190e2f4c64885b103d218c447d49c785a203dc07a8bed03d2271a31bc6f50de601f45968ab50b262cba03ec07d0de628e431b404387460e540dd86ef05e205fc37983a7073a30dc5858d0709ae0b4403e80430c5a18da377c03f0de61bbc2fb865696c32d7c09a8a4c96b31314246472d8a2e122a04bc72d012d2d5e173810e8ef700343bd4b358056076a47dc8fb16692d3618e84f70d252d2e1268220968f05a412680b4968b009c0ec49af896a26ba5a1c05b20e92cfe5438a7501ea272a548c68715212cce21284068113345c0448cf2877f18b41df4b058476004c0da4acf86d61b5a4eec00f13b91c6638c8d12959300ec68548199032171255fc3a707462b3a4f9c1e5037d27760fd81b4807700ec42cc3dd0089073615881a6807734040e6803a8fdb10e43db478f83ca069483f81be807700ec5064557875e1c021dac2c9013b0ab4153403b8076011404e8557076a441a2abc9dd0015027601d86f50de20274834868310b2415c2c8803b0cc644342ab8b050fda40043fe8d1719ce18bc3c78b328fdb1bd437986f113e61fb43438b6316ce164c55f49f38de227cc599859315921a2455e4b338de61bc45d3868916b92c16377809a960715bc06e80d9099d27be4f7840a8c6b198431a4a7b88922cc24eec3a7072a00940158262933b016c383403b807611ea372c24304411ab600381b10551176689287bc859f13fc23e42cd93ba03cc53d407180aa01c20dec055133900ee01d906919cd00ee5de80450b6a00fc37986ef0dca15a41f883af16660b2458f8cb70bee17ec2f88d171a36344c16685b30bfa144467984ff059e06f401d8039160a2ea413686ad0cc21f0441685d8837b0b343178365033a1bd437986f10dca2c0c5d38ba1037a09b435687c1105a2cd42ec4b33967e1bd437885d1044e011482b83dd1a0232dc6538b33034a2d063b9900903812cfe022803f163e0a741124b35a1261fec2cc4b33807e07940f581df196e2cac5f44b318856101a595c01d03b12ca6187867e964f) (ReplayFast.packedGroup 6 0x1aac1df8b51078e33224ccc1890f8220b40cb89e3033226b42b883a108c22ff43df859109be19fc5ae44d583262a242a9836b032e278c0cc89ad0dce15c41d0818906060be418382ff157a2c845ae8b151a062d6c23085ab0cfe32f4315864916a61b645aa84d51331340e2ba83a50b4e43b2680c193032a1a44344816499fb064c0ca86870deb1bd45474cfb884a0054599840917a611ea67bc30905e133ce65687cd077133be27583a699db0df4131858b0dc5339e13d824a99c314d487a4c01980239ca3f3c5350fcd3366191822299ab431c0a34cd1862613bc0984ccd84be076226dc4db0c0219a2662c10b030532f618a861b0d0132e614280d6996f016c00144a5894a129c1d34cb188461022656c19d0005329e23283d69947066c43382b10afa16e43074ca18bd61602648c5f30d4d323e2048463081532362f686bd0d49322e2988436990f1fec3b94c8588ce179a641c2c30be2189a640c26104b60e52219c015086531ee30f83150c4d31de154830905552b0e1b681b9158606da639c4630bf2178c2fc8ab11342122a3bbc7410eed31be006901c98db419484e869298d317b435e8c6597361a82631c2dd18bf0af41524b99871a0cb45ce8b9898b70ec482e4b3b84520692551c2c3036d27ae0c9819716762a8c07889ea98b3098c8554c5589560442628c10f022600a42654c4d804202ba625c05700b62fca624c4b10966323a623c583212d31060cc8193210130ee61d8c40988b06640cb801100a5310602b8c12987b06640c98025089202ba61dcc3b033206540ad4c3b80be339205fc193032e036c05f4c378cde188240cc6ab10313096389810698470d1435b4c218ae2162c2c684d0983b17c415343258bf60c943504c17861a076a5d1c46917453056188830903b524fe1048395047224fa608c50308f9302e29a81668c2316b427883150c2217dc33e4c0980a611cc3b64c0182d6388a5fec27908c217725fcc30709be049c65880c897eb13942654bf1811e0d9c0be4bed861609f40e2821697d70c1c3344be9803604625f1c0dd0bfa2f8c1558be586e206125f1c37703092f76281906497b30a640dc42498a6a1452122c24504920e5230ec3530c392f4e224840697a30a045ba4bcf84f60e525e5c58b21752f1e2738678977f1c6c01a4bbd804e0bb40ee4bb9896611e25d9c47301a92ec62a090f4975f076c1ba830900711ce600e800f0e720c4c0db49158476088a39cc73900a5239636486cf0a661b8c35348dd86fe0612443c5330d9921fe43f88e511ba21da43fc91510fe02544434915811e237448a4bad8d9a189a5b9c25904362dca5d5c223044a08e41198b8984ba0e525b9c1fd0442088c5b981b304ba0c245c4465d847619725d4c23d0ba52e9e5ce86e08cbb0884111865d16ed2e962c18044928b14f44a24ba384fe028c0694ba18d121a444b44b9f8d3a1b7a5cec37d06e6089251dc37514752e6e1be86e297331a8c5cbc6a70bda1b3a5cac0171701251638c89450d992e4e1bc86de971f2e3c2034b9189ca0e9a5c7c01707761024275852f08ca0e9a5c6c407081615a41eb4b8b847a175a46ec093012223725bfc65d04c52dde009823b160a2ddc5bf81b897130d1c1ca4b878bb21ada5c2c0051703088c11081b503722dec1a38b8096ff0d1c5bf4b83844608845c0c36f16ff09f41ca4b7d8a7e059a5bdc1b9062206d2288c51113a92de60078209036d2dde11d8013160a0c440dc4b7588e2179a485c00f03f62dd2448c6ab1216234c032889096eb06d41a781b696e707f42c381b5000a076a4bbc02b07ad25be11c8222928b0d34111493f8372241e1a382229203241c49f89010b7a2512483c9070b7e16ec4854907920e17044b7496189ce1a02496c9310c5e18b4496493192622584319897696e30c5c0874b6f803a08040ea4b1f8b1a2c7a5b6c11d006d2dae2d5821896d3072c1108b6714ae0a141ca493b8b0e214246bc8d7026a24ea5b3c225069208825b2c35504452d8e0cd819d00620c0c3dcc7b903d92d5e23a828d165f034c37285e48ad313942b44b2d965218fc2c04b1b864e088a581c8f10d1223d2580c2430cc6021457bc34b21e92b2621083db074d2b062c6802b15812b0e1858a6295830764185822506da2ad655a8224957f11942274abb84ba089255ac22114c70a0c1a483948e8b41943a287ea94af075451dc36d044928e61198220912b008c51c44158ae206640c98195032e066c0ce8415000e002406e80d91476312c64b8c751016300c0a88895116603cc0b588c7185a13341e380ae94770e840cc8193032a0e6c1d28393032e066c51e8a5714c628ec6248c2902d622cc44c815101c230044738a9d87660202531cc6f10e62f4252bca3d033206540cd8a5718de3114611880b156a2fea52bca3d0326065c0cd8a3b18922a7461448738332065c00e8a56882b298c0ca8199101621cc20a4a3b832a06644058197147a28ec52bc00f14ad21ce0cc8193032a065c0ce8abb1896300c0a8889510e622cc55f8c75023a05ac5eb801918592afe0028021007a30b405c8bd6957706640ca8023004e007451d8c23188a2fec5e88ab582a202e44394a3b832a065c51d8bf31792307c0a8811d112928ee0c9819502d622cc51d8bc502a22f3251dc193032e05ac44c8a3b023a2fda531c193032e)) (q (ReplayFast.packedGroup 6 0x288a0bac1770aea0e940ba82b88393154c5674175832e05dc4f181c916ba137c1838849032a28c40cc89ad03262a241d08189073615ac1d2827908c204bc5b086cd0d9e17b40ba8159067a0d040a98157162a2b44659802f00622af40d58827217208620bac19713c606644d68193151206541b5817102da0d9c1b1809b17f22ba459086d3005e00c45f68abc82b305d423082790f7e0e2c0aa8159008e2d2427d816b024905d613c8174825f09e426f8307068a04bc0bac17502e605bc1c5804716922732097c3450a5a118413c84df060e1efc2b1817102da1c5c27d8151025d07264248177032e278c0ca8199135a064c54484d50ae221b40e4830305f20bfc55e8b21162a340c3228b5b013611842a98763032e278c0ca8a3103262a240c485ff0c3618645a98b610a4e13745c3484982ee15d41d286ed057317945ad41c982ee28a443681c9032e278c0ca8a31033226b40c98a8909aa15c41d08189073615ac1d2838b21ce041c0238b49224a1e244248abd00621e2c5a982b90d9e1a045b085910b4a14b427c81f516b6067c23085bd01962b44030824a909305dc514886d039206644d684d51a0621242308b5a9453064c544819506d60d8c04d8645164121b60ca81771462064c544839b0ad60cf41a28b1517fa2d82424c19713c606545188193151215c40c4838b21ce2d24892876305722d4c29384dd01c21efc0b78124857317fc30b8b610a5a1ada0e4c199135a09d413c8abd1a062d6a0bbc4d50332064c0c481950db2072409a8337132e05dc2aa855d0ab2137426c84df153e2a8455382b90c86026c35787350f8209d413c8a5d10922a9239ac57103260c0c17f8a5d14e6186c3b146af8ae20e840c9886f10c61b54315867d0bfe185c52646438726190c37142b9832606541ad835f14f2191404d41778326072409a8199132e0cdc36c83a1031206541cd82b914ba00c413a830310da026c3358aa50dda118426d835b14f2191455385930d5e32cc06580df0e6a29cc86d87890cda05dc2ff8a288d5f0c0c13a8031032606541cd83a500c201940a880a70252092c3aa819f0ea605da26dc30304ea00c41c586af008e136a436c6d9060606640c98135132e09d40188337031215d41d286e706be1abc1c58151008e032c2308b6a8573064c0e481350332265c36c84d5031206541cd856b0572292c1c082f9060e0bfc53c8aa714e6340c55284610c8a026c56d862b0c922a842a686d510da1f743d08bfd8c321b3a56dc193026a06644cb83370ae20e8439b867f15b61e8455485910bfe1adc42f911517f919161c986450dc5292e0e4813503260654525835b06be29e404d8c25984a34261c98bb6984b0e6c2b583930d9a1b3c371865110a12ede3718d070dc1292e0e481350332064c4cb8575074a292c13c8b6b8bca2a92526c6b71551292e0e4813503120ae419b87b50f5a292a24cc0e10931292e0e4833709aa0c82424c575074a16a487647a38252136e0a880ca8573064c37686eb154a340c55341c98db20e840cc8193031206541cd856b074a28144c5835d09b6293436785ff0392186430b8a2114820ccc17f80e309ba2edc3578a111a06292413c81070e261e8c09482b9005e067c5b546af806209d46128128839315ac1cd819509b6293436686cf0bda17fc0c98a0506ba06644c586d90aea0e94525830709be34248768a4904f2118468986af066a0ccc50b8a210b02072450880310b2619b442482c3106e092c03080ca83930e841d281ab0422072411246af832a06644c5827909be0c1c37585ff03120e4c3e0884d0d5d344e0ca84db149a15ac1cd8b97972e1b32686c5ed0d4d34262b5839b0d9a1b3c2f686a70da70e4c35886e289b7064c0ca8a0506ba1b6419c86d314960c1c26f84db0d5217ec3524d078be61a92357cbeb0c561b8a26dc6e9032a06644c58193140a13540c48575074a0e4c68884db0dbe026c2a986af0b2243b4524827915dd1abe0c98195140a154c3748199131606243358a4904f211843e087bf109a1abc336466b8aea0e942f244db8dd206540cc898b031215d431584db0b2219ac42687c104e209e450b8af51491136e31584d51a221ba40ca81991316064c0c48575074a43b452482790b761f041ce884d09b621a61d98a408da70ce437486a903260654502835d0332262c36c84d50ae20e840c48575074a341c351809b1a1243b433f8681149218ac2ff82790da621a443791250f821adc17f85251442342e30d8a409a1313540ca819913160fb45f780310b562842683c6a90ae20e841c98d070dbe19f42f686a49a0f1aa40c98195140a1b6426a81970c7619143218a27022603c43528c9289ab0e4c34186e109a92d560cc8193132609e45454a3583260654546813714691bd60c981950de927060c98195032e270409b89ca939b13ec0a881249333292c09a8aa68f4304d42968aa88db3064c0ca8197139a04d44e244d58ad60e6c34186cd0332064c0ca85750136340467e89ad09aa09c413c87a115ea2d6a26ac195146215ac1cd86830d9a2d7c296834503262a242a9836b0dce06242ba83a509aa0e2c3e0886f109a1b64315899916b643b42c88b550b4a2d725aac195146215ac1cd86830d9a2d7c296868503262a242a9819713c606644d689370dce10540c4862d09be2d543ee866d08b6) (ReplayFast.packedGroup 6 0x15c41d08156818f17fc0cc89ad018a2b44138844f16b615c41d08b4f018e21240abc5a50d01031e0cc89ad08be0314568806504e217fc1d0839b0c062c54163819f0f2903162ff8199135a15c41d0839b02ba0594062827504f22af45ad88031092180c88c8b14818b05740b2852d033226b40c98a8902ea16d42ba844f16b6172c5a7845f00ce031441b87db018e105c045809102ad03160cc89ad02ea05740b2844f16b6172c5a78067032e278c1d0839b0ece03143c68b14889f1ba40cc89ad032e278c0c98a8902ea16d42b883a1031204bc23088490d0228a42c88911105620b40238a370ec62af20aec133033226b40cb89e302ea17242e68b5b169e019c295844f0ece057441780df162920be0ba83a107361e32227c199135a118413c81750b6a44542ed415787e2113c5a8413383262a240998199135a065c4f1817507420e6c2b583a5070a0e1c1a08157067a054c1a28ad1162a2d7c2e48b5b126e00bc018882f157a17fc0d586cb043217ec15b4937833226b4230819713c605d42da8571019632cc02384dd09be20ac5a988490bbe164465e482f95a22c540cc89ad032e278c49b841507420e940178031157a1c1c0d587790432068c15b86151951176635d845f0bb1040e13c846102051fc62e38cfc8d6b118441789108d67117c03387bd0fae105a060c193032a05d464686b5092e04dc4e6809b0a8e1b9c0cc89930a4627042ff81890c2e18645428a6f09ba038417f80c0892f1ad44e08175191a17fc2da8199032606240ca898713fa27342a4809b0dce1acc30b8619145a287c28e84dd05fe038c060cc6b0a0a140c62984970bba1fc44008bf70eb21ef406081288d67064c0ca89fd06d615240cc89870ae20e8437a8cfd0a421acc42b885f10ca445436a862b0cfe16444888a758b4a28ca35ac175191a17fc2da8571074206640c98195027605044c089cd01361a442a3835f14ea282c19c86b510ae217c43291150daa18ac33f859112222a3e2d28a0694eb064c0cb8195137e185c30c8a0113f229360718c6a9493064c0ca8a49026a2a92525c193032a284409a8a5c9447288c5174a3780620c0c06581570f8128be2b883a10b4a19fa511c575074a19bc2f349cd87261b7c3208ca0909321245ae4165832606540b2499986be1b52436c23d043d21260c98195133121060c98195164229d409b8a2290631fe430748198326065c00280070221204e2c58580901f1a9435185f30dc51e3611e82c68da70e4c1d290548d6f17d4261848c8d1709e423088308cd303748168581091a0b9c61045dd885610222d6c3930dc1157e33785ac89ab16bc40c42b985721a2c3448aaa85732a445444177849a00940564175832606540ba8177028204ec0cb89bf07260ae42ee86e30c9e19440898a0313f603d464442b989aa0e6c2b5855f0d9e19a415c466b8c7a1602334c56b07361b3c68445b7832a064c0cb89bf09b2137c50186431411157e2db819502ea05dc0a08199032604ec4c0866b140e118413c86ed032e26fc26a81890bfe19a4505852106721adc43087dd09ba136426f8a011406282430d864313f2026c17f855e8cd30e6c2b588510d9916de0ba8177028206540c9813b0726150c2a38a030f1a026a0bbc199032615d41d28177132616dc23085e5151516de2db85dd89aa0e6c2b58b97057116de0ba89c10bba28d426f83070da6064c0ca817713fa04e429188e309aa10540c4839b0aea15ac1d28393101e1f7442588610bca1b8c545862b0cd217fc36786f509f216dc38447a38eb21c5c3d1480f82ea064c0bb8543150e0e4c3c6c6e30c9e192c2c045dd8da6064c0bb8175032a203c2ee878d0a86151c543864301351b4e0c98177032a0e6c2ba856b074a1bb437386e91516026c54790ed0da61b3a2eec19302ee06544fe8175138215c41d084dd09b22a145438643013621045aa88490bba19fc3408cbd0c92185c5378a750dea0cfc06f82ff06ca204a2eec84116aa064c545880f0332264c2c885ab14b200c4065804710561772424c1930332264c0ca89fd00ce0ecc54048418aea0e94420480f832606644c98575074a1184424478d82ea064c0ca817713fa148c0c48575074a1f743de88610f1a428c400880f10932a2c420c5a521d9203e0ba8193032a05dc4fe85230332264c4e084d50ae20e841cd856b04f221042ff86cf0d021bd42c884f90b7616f454080a7101e0ecc542480f832606644c9819513fa0e6c1d280e10c0e203c53780610496067c0d58a5900620c0c0fa4841832606544fe839b0ad6308c54786cf0c2e126624c8a8482ef05dc2b5839b172e05dc26a82b98d4634620bbc19502ea04dc2ba83a502ee1794519417782ea04dc0ca8177143606644c3854913820e6c2b583930dc61b84424862b0be628d426f886d0a4228dc36785ff05722fac3278651108228bc511877f01ee2fc20bbc17702ea152409b89c1032a0e6c2b583a507261b8c370862b0be6212451a84df10da148451b86cf0bfe0ae45f5864f19da19444208a2f0116288c3bf80f702f921b60ba89c109be0c1c0cc8195026e261c23086ed0a9206241cd856b0fba212c33485ff0d9e1a92424c195026e27040c981970c8a190c511811301e2322215cc195073615ac290851d146e28b430986ce82ef06540ba813703260dac1b1809b184a))) (q (q (ReplayFast.packedGroup 6 0x574045816b011e28740c38159070a0cd41998a171442049442484df025e049c0178031142206ac10c82c70be20ada097c175032a0214063815d0116064c50281991316023c50e8187146205641998a21024a212419a8a170b92292404d813d02e604bc1ae85b50e9e1d5443291150712177c2c98a4a82b3064c0ca8085018e05740458a050332262c0478a1d030e026c373813d02e605ac518835d032e27142b883a1031205941c5884902b21ed408388650e261b54093862b09ba19f430b8a408717137c1838714830f0e941c98ced13661b820b2c13d032a02140c98a050332262c0ae808f143a05cc04580c714620d740cb89c503120e940188a1102ca212437583070f6a21940c3838901361a5c6768580871306541d283930daa18bc51381c504c504f60ca808503262814518813d119a10541c4415d832a02145188193140a04f4466841502ba0e2634185ad01361a3c384415d832a02145188193140a04f40cb89c50332262c466841502ba00bc0188a110e0e1de41c483350666285c0d28a21104e06ac0528c288713065c0ca8085138a031c0cc898b02ba00c4508816510920c1c3758a3103262814017835d0ae20e840c48575074a1ed4432818703e61a5c15b83ef042e0bfe2c6858083e717ec3534187832a02145188193140a0d742d6809b0aa61b5a0b2c197032a02144e281750ae21d8c64686190c2e28845268a4082bb031c0978195010a28c40c98a0506ba06644c581750ae20e840c480c9008e05740b288490cfa056439b8c8d14422f0c199838a82cb06540cc8085131604bc06480471462064c502835d032e27142b883a103120e4c375830717f20e2c07780f101e60ccc5138a4314420bc426782930cd105760ca8199010a262c09780c90e6221940238a31032628141ae8197138a18ac0ae884917f203c4079816f144e290c36a8653013505760638195010a28c40c98a0506ba06240ac816507160ccc51081250c7605720b2c19503261b9c5e1809b0d2e0576320858082b3065c0ca8085138a0be417f8a271442191409240c7832a02140c98165018e14a429288690739031e0b281590d060e4c0c9819502ca02140638a3082b306540428a3106721ba40978193140a0d740cb89c502ea16d42b883a103121ae442b886110c621943e082f9060e0bfc51388491442191404d85530daa1f7431584dd1a1619f2097c195010a28c40c98a0506ba065c4e28199131605d42da8189074a15842ad845f08c2116c1ce8a49147e172c2e38165143204bc35c88630f820c0c1838a111092169c642412f832606541c98683018f1a24062c6e1013502160628135025e02140638193032a0d7c04d835b14f204ce1c986e10dc6194485d40858332064c0628135132e05d40ca86ed0dd2292455485c70b922a4c0428067176904be0cc8193018a04d44cb8175032a0e4c1388279014e29242e48bb70332064c0628135132e09e45248175032a09c405385cb1526019c2e481650d460ae43318c1a818f064c0628135066e1b640c48195073615ac06385550ab2136426e84df15422a7c42486430e6a026c3e086af0d06340430b86ca818f064c06281350db205d42da8195018e0be418382ff14f221245398645013604940b287a11a0213e4430885710ca04bc2a68aa10c9228bc56d8a48825f06640c980c5026a265c0c487dd08c21b54524862b145d04962b8839b0ad61cdc30c8c910d95031e0cc8193018a04d44cb83370db2062438590e7222a031c26d80c5026a064c52e81750b6a15d41d285db149204062d485e6818f06640c980c5026a265c19b81750b6a065422f8461073a29242e580a700ca1d22062c1750332064c0c481950aea0e940cb8a8913c626b409980c5018e040442486eb09be04bc64685ad01360dac0ac812516b504be0cb89e30202212426f86eb018e04cc0cc89ad03262a240c48195073615ac0ae8b5b025e09e4230815916be0dac0b8816d06ce0d8c365809b17f22ba44208697005e00c455e82b717d905760c98a89032a15d41d2839302ba0dac04d85e70dc212dc371415d832e278c080884909be031c0628133033226b40ba81890aea0e94092c12502af16442f341258dd616d440f866d16be21342e487c104e22b42080c0c7018a04cc0cc89ad02ea16d42b883a1031228a40808bc10d02164408185a516b5040651480c7018a04cc0cc89ad032e278c0c98a8902ea16d40c48195191a16b404d86e714462d6c13c81590f82156426e886316a61aec30b8b5e818f03140998199135a065c4f18193151205d42da8189032a0e2417c830705fe21044248b150c8a026c2a980c70c32186c0b28b530a5a137407086bb03e6218403280670fba2b441ce84610b962d6a063c19713c60c1c42482f9108215c43ef40c5832e278c2b885ff018a0be418388410fbe2122062c39b0ad617fc0638b5f0d96065c4f18571072603140708b53095203742fc902d1562160435386550dc503160cc89ad018a2b441388133032e278c0c481250aba156426f818710920404514838a824b064c0ca81250a56149c1ce83b316a504960cc89ad032e278c0628ad100ca09c42ff813303262a242b88189030e1bf43b2810100621c4c55e81250ec605b442486eb0715031e0ab88490c022d4c1d980c682af17fc0cc89ad018a2b44138844f16b6) (ReplayFast.packedGroup 6 0x6640c9898108be11844ff85c7140d030e0428193032a05d40628c8d018604dc2d6809b0a8e238c0cc89930a4617fc06089c109be1bac2da84150312031c22f86b30fba141428083f307ea212c67c8a8317d617bc1df85810792335a063c085018604dc0c9819502ea031464685ad0136151c09c85230bfe03044e0830709be1bac2da8575074a2a0406380c90b8e1bd40ab881e8193064c0cc899303122a2c5aa84610205031e0c98a8111c606644c984df082a00c438380c910860ecc4008498818702140ca8125010a064c0ca89fd082a06644c389c1018e04fc45f8707006205d40628c8d0b5a026c1b585490bfe030418384df0dd616d40c480c30192212c42687dd0f82117c2308a2b1466172c2e38a188193205c18384df0dd60624336868b0b2d030e0ca8199130e02144e080c70062283c0c989fd02ea031464685ad01360dac2a480c109be1bac0c4827904d6030c5198a1b0f7616a43d28100818f064c0ca8175018a32342d6809b010a27f42a48199130e17fc06089c1060e137c37585b50312031c0938a3301920e1c1388a150b96172451585d90de903260ca8189138206644c3819313fa15240938a3306d6032422f80cb0fe228aa093c27908c20322063c19502ea0214290851f0dea28ac2e68222818b021406280c7026e0654092c51f145614741d98a2c818b06640ca8085018e04dc4c380c51466152406089c109be1bac0ba85b503121a2a080c0850182270418383a1074a00bc10b8bed0376210407882d2818b02140638137032a03140808a0e818b05d40428137025e06640ca89870a9203044e0830709be1bac0c981890726049422f8a2b0b8e1bd409386830d0e0312093c137032a06644c3818913821524097812508be28ac2e386f50b96286401882750b6a032c35c816d10ba1c4c093412f832a148428f86f50b8e28aa092c03104ea032609785630e2e0322065c199032a261c2da81890ab6117c51585cb0b8e286437a87c110c61ae2063c08502ea06640c98195132627f4063809b028604f422f846115022a2c2e585c7014e1a8c03284351835031e0c980cb14b206644c980c1010a05d41c980c708be11845408a8b0dc61b842e38d06818f27040c98199132600c413a819513fa148c18384df0dd616d40c4839b0ad60e4c3d18863105a158c27e84f90dea1b2c34b81231516031c2c085830dc5048e2c989108197064c0cc899302ea06542ba83a501962d5413880a70b962a0422f81430246179a065c085032606544fe85230332264c06089c1060e137c37581750b6a0624065809b0a8e049409e814308be118422d8a8115162a0c2e585c7138e029c37a8a6506821ae41b48afe828702140c98195013604f42a389fd0a4603044e084df0dd605d42da8189073615ac3ee886109f21bd40f986ca827b0e6c2b586830d9633f2092c1930332264c0c485910b520492081c7a30ac5032e0428193032a27f42918199132603044e0830709be1bac0ba85b50312032c08185910246049635a8a8a82470e4c2ce86e321761b82081c193032a27f40cc89930aea0e9408185e71515040e1d08189074a0e4c23085630f461b8c370802f0be6204c10b40cb832602141c98543150e1b8c370864b0c9e26cc35240c78aea0e942f340c1810a15c40c980c7026e04ec54680cb0ec6032c04280c7026e064c09d8a8d0aea0e940608b550b4e179a060c5ff018e021409d813703262a3406086f5068a148c0ba85b50d76217c88a885710ca065464685ad013633f42a380cb0332264c2b883a102060e0436a862b0cfe16442d381230bbe2a2a081c5ff018e021409d813703262a3406086f5068a148c0ba85b50d76218c0ca8c8d0b5a026c37380cb03121f0408183651081040e2b883a10b5619fc3238b2c819702140638137032604ec5468197139606644c9852302ea16d40ca8a590062032c2ff8c8d0b5a030404d86f519fa0d1435d885d0e261e2c542861b14de037c63540cb810a031c09d8197032604dc4e58199132600c413a8a8d02ea16d42b883a1032a19f434085830246040c065806500ce029c54085cd0b021bd431d863f0c7a17cc15c8b3f0226324a081c1930332264c1d085710d02048c2c88275008e20ac2ef810282471184081c5a51515031e04281750b6a15c41d08199032a049424b868102b2031c4e089870206048c2308a74824706640ca8987141e00c413a813d0191040e0cc8195130e283c01882750606064c4fe83a10ae21a042c885b503120e6c0b581710b4a28cc3768911020620ac4168b491356048c0fa819f055e0b1c50f413d833206544c38a0f04ea0e842b886810b22011c41585df14e9031e1d08571010a125c3408591018e18ac0c98195028204f44fa8a8f0326065c0ca8085028226fc0cc8981006209d418188b5028605d42da841503121bb42308911104220ac4168865008e26ac06581f520e240c43a0872502ba16dc04d8691133105765a483030fba04a428f851d208606840394159810a04942b884970ec504f60428193032a151c2a1809b0c86280a092c193032a28d40a08a08818f02142b883a1092e19f2042c085018e06545188199131609e40928a48825f05ac0b989e5024d04960ca8199131609d450881018aea0e9408040c7832606540428a05032e27140cc898b14620e841cd83a5018e)) (q (ReplayFast.packedGroup 6 0x1e3e3b3878f2155264e3b390ab1ca21e3e113824d0f1d263e0b588e6930f1d7c0a64977889230f45c6493f896a147249bc40b1222101a09fc13f08f92446201856903e9241e08e81e9006d23f606e8ea68c2f017c30b486381ba218a47dc49320c92396208902116120ffa3f9c1e515c50fe625983ad0afa420c3f4874908fa0fe438447db8fb61fca2cac6ed0dd61652471c3ad087e0262434c3ad20321c52432c0d91e05218e06c8ed08e631cc4058482f82d620ba430c0dd01b2371242fc1510926231242ec0d91da5215e1148866909b057c425c34b16c9212614390ec9087124c5dc48418506092a41bc50f081520be25c80fe905b1e0c803482b83c6208e5a081a6903f016c3844803893a1212400c3ad13391fde0f287790f0615660d2855913e515ee21c857a8fe3077418581d88fbf29543eed09114d11f061d68cb68f77036478447a3855a069a3d0c7cd0fd615822e3c4b30b8e1c523cacf450b5e3d2a2a3c1eb0a8d1c161ab86cc8b8f1c1423e446188c2171a3c6c9a50399169e25983ad0b4d1e2e274812a8ecf0cbc11147658966140483b47638ace112a37ec6fd00a51a7634e81cc8eaf16bc7ee47558b5e3e7a3a7c2e90b451d2625983c48af712cc2bd4739827203b239bc0dd1e791cd6294832f21560e1c6404731815e0dec0c1471981b23b5a38bc8e515c11c5625983c28a5b14b4855471388ca1142380c32907291bf6279812c8deb1594266407f80fe020c29f90f48db30ca4155837504491b5620586bb880e14c428a46b9862a1a0235ac195033201fa357c34702e119a61a8834f0cd21aba359c8050c1d1abe1cc8351069e035403f469d8e3e1de234cc2e903ad1a5e1a7890687f7062c1fd46918d561a4a347c30902e11a2e1ba80388cdb1f341e14669810e11bc03f442986da0e5220fc41f0851194e34d86528ccf0d345d84653869a1b2a325cc8f074d0b7e01382df16e2076a322cb1114da03cc4eb46418c8229c407889d88c8739343308e488c8303dc07a89c88c7f0dec0bf463d84fe035231dc37d0dc1184606e86108c2f14041ff461185d20a9a2ffc2e70245177e0cd88110c46078c53385590e5d176602f845e8b97037415345c98a1a10222e3c779034d16de2158b3108a2159c2348b008b5b14bc29b84088b4f16943f588468b4b017c0014597865e198a2bdc4f720ed158e84187e90ac30f142afc43913dd1576197815c8ab7078c53381bf0ab3089c5a545558a1e1bbc639840a8a9b140402f87008a931f541ff4547834e18142cc454388be2042296c24d13e514ae29585b30b5e394a295ce590b6239a2294c23f163510a621483a68a4f1454042452591fa23ea1fdc6e707f5148e007893e8a4306645b4451d8762263a092c30b024913f62bf861089f301744d844df83222d8a082c6eb0209136e0fd873889330dbc5bb449787b22b22230c19b0e0d117e1d68cac88b701542bd444f84ba295a20bcac1163d0fd612c8a38809b115c02643f38b06157a1dfc023199908562fe8666842708541cf8212873b001c5ec438b847a2e121c4c0db16b10e1e2f88c62870b0364530438180be208a1bbc5f10fed0c1e29684f88197036406542b986e6026a15bc37719890abe2768cbc817f00a405f41f58b1a25da0f9c37f0dbd06862788762830f03744fb41178636045a0bac373173d05ce29e871882e317f48164165804e2aba0aec5fd15b105662a0875682af13dc255848c828708f40d981b9000e003c1108bed054d04f60ed81dd03f207dc5c4413b86460afc152413786ae04ce29c86cc825f0d1c163412786463202092c57f06ea09f4178839501b20c8c15483cf0445048e06c82a68207124c62d410189720f0a065c5f705d60a9a064c5f10c49031e29986ca818b0d3434c86ca81870a2c2ce8c848183106c053c465080d026e34e86e0810b064c0ca8393018e026c5db8193032a031c04d80850186050409d80c1014e150c50180c5136616b2062c3930c9e1b8a060c6830b59029e04280c3027605040c98195014e031c04d835b026627ea053c193032a030404280c30276065c0a089bf09be1bac0ba80c90196029c19a80c50a3e14744ff83b31401031643185b5032606240ca85630d72031450540cb832a06640c989810312032c2b1845f08c227fc2e58a068197064c0ca81008193030404280c30276064c0cb8195028226fc183819913021bac0ba81890196029c06481018a42147c50585cd13fd03260ca8193010a030c0a0818901821bac09d81991302065c4df83070196029c063809b09be05d42da83a1074a0e4c0648a0b018a1fcc88a85c9140e09e435a81230f7e16444fa83330dc21b8c4fc8697035616042c5821081970cd413887c08193030404280c30276064c0cb8195028226fc18384df0332260437581750b6a062419c86b90f82218413c82710fba281c053845f0b9627fa063c0c1010a030c09d8193032e06540a089bf060e137c0cc89810dd605d42da81890d22151c1af80c71416148419c86b910c2218c3ee87c108be118413889ff140e172c05340c781860d7c04285470d22030409d8193032e06540a089bf060e06644c086eb02ea0624063851f13fe171c2e68a07014e09e419a8aee818f05d404280c302760504062835f0a8e1a440608193032e06544df84df0dd606244f340c5832a) (q (ReplayFast.packedGroup 6 0x67416982d501e218ac453831b12ca18bc4e2896a832305642a086e502cd042648d819d045a01ac445828d11d6023c12981af0322011c8558415126a04d4465825505ae25a437483390f6a0bcc084839484ab0d5410f4109923608b414688eb033a01ac445808f04a624d409a88cb0f361ea40d7819121560e34084892f04aa24d416b89690dd20ce43da82fb05f20c164b28117114d0b5e0ac85410cc6059a084c935123608b4035888b051a23ac04790ab033606741bc82e112d638cc721886d026a04245d0428d97ca089212ac92f033a03bc06c82d305ae0aac17d82f90c5617c44b288a709ea19f2116c36906ce25ac46e88ea80d7246c0ce806b04a907c60238475165d01ae85581af1042011c110806b01aa034c00686e500f201dc11f803d127a232c5ab8963035e208420a86ed08ba176c2dd89690d92060447581f10e0204d449a41f1831a0bcc15e87b5067a2492035c56708aa11bc23a893d12c6176c2da85bb0e0a25a2023c26507320cd4023888b051a0a1414488f90a9e241448d819b033a062c1b382550f3201ac86c80610dca08ac3b38343068225a4084c159119501ae4b186ed120a066c3cc81af21b2042446583410f6a08ac11682fd060a01ac2da85bd124a259449e89690c321fd2084c9050336059c29f854112d224041a1822c808f0cd448d839904ca067408488f905060a2c4828963151623ac047836704a61e7c02384fb00c2019403488cb16fa24f2084c391021205fc1cf81090efe077c19a891b04ca066c0ce88eb011e0d9c129879b0f121dbc7198d3903e207b45958591060a162c4bc89648eff00c43bf88a68edf0cd448d819d04ca23ac047836704a606bc0c88399046624141fa8c2f0ede24bc17b8a8d0f691dbe48283351236067413288eb011e0d9c12981af032230bc3b7828f124a0cec17e87b48edf0cd410e410983be0cd448d839904ca066c0ce817d0ede38cc1198905151623ac61781088edf0cd448d808f0a9f2a2c475417d804e0b9c0ea4109951a03bc0c8819d011e0d9c12983030f3e06bc453876f0f6a05f417b854f125e04244af4335872209ec19a896b0ece1b822a9c15f11950cd61c8827b04fe222c13e88f90502258c376818511d60dac482855301de1ee445380f109be24bc19d8335151e24923dcc27b04fe222c13e88f90502258c3768191120a0e7c1cc8265151a1dfc3dc8305022e25923dcc19b033a1ee23bfc02f2161154e2a9836b11160644482839904ca066c0ce8a8d1522249417e87b50e161dfc3a9879302fa07b405c822a95230e64482826511160dac18188a7151a0e7c54888cb21ea057c2b2807f001a04c2548c36b0322066c032822b21b2439c17b8135125e2a3e1478934951b0d0c1a0878792d22ec4465430383360674018830309be07b419d83350f0e249449a87a5051e0b4c4974a8b87220612544cac305512a1e2f780090912001452e4a858bde122a541c37505020e522bbc4f10cf1027e0408469013e15da540c029098204c40874a758ba6173c1ab85390d9529ce2f784a3091129c6204848b091a14dc537c4e30c95268629789a094db323c8824a6586120c3c3104a618ad21084256840a94bb0eec2b4848a94b3140c43545238d5620c2250c5f909411486102852283a7074c2904873803a21ca4d5c57f1355295e1d687068b4b0ebc2d2412583a20492526c3ad19e5137e13a84de89b70e7c26d4a4b8ad226524c8c19d132118462fa8610949317bc55c4385804e0e12520c83319451d9621f8764947f015c6d44a3d8e8203a23a7c58b0e9d270600989c0946f11c457a49bf805626fa51ac7470fc611f2062c23d0446174c2e88427018928ce22486d48f2f11243cb4977804a25da518c5eb186d28b606c8ee68eef1ddc821490b8d52089c2eb4873921621cc0fd89dd046628b2517c25f215528b62278394945712c423c465d8cba3c7a0fec58703f928a62f5866f0c3d1a462d78690944f140c7c64a238b663e1a510c4b118211566804903d0ab123164628706943f067450ec19b1e35286e1bb8aa306ea0c2c17842e585ca0dda50cc28901a9231625a88c4942f0dfc37148c58e961fa44624a1598d20892507c6bd0c4d282e08e80fc94133cc42d98f40940f017c02d8e4e8fcb3f142d98ff68c2f14043f28616940b10240428427074d280e2d98eac9403001c11e8b8093ff14047b049fd9e2616cc77d49fb8b1242ea4fcc0d91e2127de06c8ee0930f036477f48e78e1a188c2ac48c5827e29a2437c05b02d627d4838486b80b605ac4c390708cbb32ec32e8de28daf036476f425781b239d20b7c4b514d229541688c110c7205b40b5816f03821b5c134886b0f3a095a3acc75910dd09264738933028204d44aa8249118927d684780fe93df015c70049e58bd627924f3c05700b636c24f2c66f0c49278e06c8e7893b316bc7e649d7847606e24e6c50507fd272e31281370c41272660a839483fb2bc40fe81b7175e06d24e3cc15007127161b986e29383197411d86b4937f28f412f84169367189c30f89b1862a1e42293c56b0a4d207e0ce881e935b06747b249ab80120a7c1ce82390279219606e8864934b0374782457381ba3bd2075c11d01d512861d38573094212124cec5b11eb5111e22383a6829f02dc0a780808ab307942ac499980ae37ea4cbc0571b55) (ReplayFast.packedGroup 6 0x45c47c82f703da07bc16982d5005e1644077862b216219ec453896501e2082209dc1f311d5045e0208415057e0aec64081ab044101de134826711f206ac4824047925e010404584150276011c194806b022e229c0af879b00ee246c640821b062e06ca03bc415033a094c03b82650729057e08b88a7125e011c035832f124a0bd40ce87a905aa18ac0af831b04aa2594104c8eb0c5e07ce0f9896a82bf24bc023806b033a249417a87a905a603bc08b88a7065204ec20a8395046606cc10290b0822f24bc023806b0652249417a813b0082022c20a819d031e045c6408395123609941198253120a06cc0d7833b05161ed43768962822f24bc023806b124a0bd4020808b0336012c3d587a70f3a433c03b891b043624140d9833b06320acc15a896501be180c465866712d101de1cf819d04a609a4136826b11f2258c445820b08ea179a035c32f06520d94370896a80970ca40ce825505a623ac0778182808f04ec492892f008210540ce82a5054608b42fb8007044a24540db8c8104c2057c18b831904e6232c453896512d6037c3178e948083012c03b8041057e04ea020c077125e012c020806b008e10540ce8209126a0ddc1ad827705760e541bd837d11d625ac0c586e7022e229c17c80f1051a0b4a08bc6e7031624bc49a835b033a045c4b282fb0c5e0b54146c7a50f6a04d419c8786822f045c27a80d90cfa09e62fb82aa84ef01dc4978209126a0d6c0258377008210540cd8925054a0a8c17a85fb1402036448a86c902be25a446586e9031a432c11580df06090826025806b008e1054194821b072a0aec0d981f9062e229c023841506520e54025806b04360aec0d98209124a24140ce8499019e222c0af88cb00ca037c6da4107800e0a9a03bc04b00d6011c20a837504e20e5415d830b00ee07c449a4077808e01ac1ba8415009609c41ca830f12ca1bac16d807711d60d740834271864625ba09dc323047204ec1ce82a2845b105415289ab0545041e475818b00d60dd40258041008e10541ca82f305760c3c185892512ca08ac4b4810703e3086c0d9410791d624d448a8135119615040b3407786ea05fa025c1f10336067403b8e330096011c20a88eb020e38ac06c82e7004e08b40878323072a0b7c18981ad8afe048a083c077033623ac615819d1c66309c025804100d6011c20a816d035a0e5417982d9125e03c4453831b06260c5c4b2892511f2041c199833b126a086c48241078336067438590e7020e1d4c86787a903de0ad433082d48457066c19f86031296439a0d6c8eb064624d409a884b119501de0258047082a06b403b82d9072a1a5c023804b082a06b403b82d9072a01ac0e288f905d20b9c020892505fa05fc19189350662066c475818b06ba08ac87387af026a0c84465868306b21b7c5d0896a845705ac6384077809601040358047082a066c49781f111d60d8c03b832304360e5448282f304aa1eac3d387530f26433c1388925067608ac159806102a2154a138c2f306c6066c0ce8313062a0c44453896511f203c437581ed03de0c0c017859311161da44b14077835a07c4475892f009601040238415033605c4116800901b209c41ca807703b615fc2c6858b054a134c18a895f12ca03dc3188eda84e324bc138896b04e609d634b82a484e717dc2fd86de84e30cc44758363031606743738271124a0bd408387a902d60b4a138c93504e223aa116c935125e105415582a30afe17dc2fd86df12d608b41ca827186a204d4465423f8d2e0e52116c19b06260c5460a88a712ca009c00e862f1ac63b6c08e8e8683e32c7403541ad809601ac0238262821303640bf40d58d2e0a8a05dc5410d95012e035819b033a0e34194837b06ea09741be893511d638cc4b5816b026a3b2c465884f05ae2e84790404180d6011c0cd819d0082222c13c827112c6241402580d506f609744758e33017602446e6894f04862ab206ac041111609d447c806b04e2241410d804b00ee24d40238415033606741e7839506aa08fc46580d50546071471980bb1b99035606c817f011f04d4475407783360e3c1cb831706220c2c4538925054603640bf88eb1802037c07188cb12aa14ec87a404b80d60104445827511f2011c025838f03f2098a025c041111609c4482823d04ea23e40d5823900d6086c49a827912c6011c20a819d072a2a0c5d5837b06fa0a944758b23155a25ac2fd8567129e1b340488ba11c8501060358047082a0674047896304e609dc48288f9008208e40d581ad0476249406980cf0ace012c01e820903f6229c0c0839502ce23ac1ba88cb125e037c0788e74808301ac10d8047082a066c02081c504ba05c41e7892505460a9406c85f102fe23ac600807700960804453839501be0d544654077819e035403b85670ada232c25480e512a90106023819b033a0104067820f104e01dc18b89251196229c06f8e808083066c0ce8e3300d6010401e8ecb02d618fc475408f808e11d4069808f0cc61792047c769008e11d4069800d007a01ac20a819b033a0c8c194821b215a0e5448288eb04de23e4025830b04020824453892f01e23b2a035c91b00d609b4135896303e2222a035c91b045a011c20a819b033a01ac445828d11d6023c129879b0f121ea4084832306520e541798255125e0c2c18688f9114e00c40f6425585e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec203841b19dd02ee228875108ce24042ea80ba83db13442b68451008210542b4840683af0b642b285670a5e14c422884070a3217f406e84890142134418a9002827b105409e841703ad04f603583290646105406c82e7004e043c0be83170279075e0f681f100d60ca41918415099a13442fe82e90c22162c32c81d7062a0f3c5c141ed80d60cbc020819b0aca15b428b8451080e088471c81ed10fd07c620a81f108ca0ace20b845083e309ac12a819b03ea07c414fced71e9212e47954273882a2e5209eca63170504ee1948323082a0fd41ca82d906520c8c20a83f5072a07e415d813b0afe0a9c00381b682770ca41918415027a001409d8297170a06dc10d81f9156904ee20a8323027a002419482a7057604ea135c5f705d2162c32f425581b21bfa0f8c19b11d2253448b80951c7107b603c876c8363124c124413582e233dc0ae408f80721d9a035c19d00820894047806b143902ee0cd8f4480d7089412e8259082a09541ca82d904ee05c402080bb00d6023c0cd826b05560a8c2bf85f70bf609cc18a8c1505be07c40f680c704d200ac600828d09a606c46708134836305c40cd81b084d7089412e8259082a09541ca82d904ee05c402080bb00d6023c0cd800901b209ac34181f1018e0a7c60a87cf062a162c2c686e309a609a4600828d026a06c60d884930c0224c479f429f85b209dc0cd82a50afe09cc0ed826906320c5c600828d047e24a445680e312b10a3671d816b1db109de2f88c5e84d703640048007044a097412c841504aa0e5416c8171008202ec035808f033607b42fd8767054a30541e787cf06260c542c5858d0dc6134c56e86631812033c1328c010336235c13588bd119e231c07b862f1db5099647088f51166236c44c887706be1b9c19b84de84ab089402080bb00d6023c12a81710de2099406a80d903da17ec13a41ed833638f47a08f4d1dba07c40f68e8884cb1bc413242558d2e0952136c16b1dad04d609a88d284d705446de815102d6369a134cb0311c10956112825d05d21b8c12a832504cf0d5c66c425582ba089402082e905ce0b2405d806b011e066c12a82a90be2099471e8f411e9e3b740b584b5146a03fa132c2230482066c1328f470d563d12132c22306aa0d5c46988f1026b04d449c4255844a074414f858084a7066c47888d312b224a40728c00847f06c4116c6070c02249a0f8c52f0a2906c6499868912b9063e15d82d90459023e0f8808f01ba001c104408f83e2023c1518375044608cc0c7881b03dd023e0478171044606c4104d0eb0a29023e15d8415011d07c620a85fb03e225cc15582bb011f0dd404741f18bf61054500896f0ece08cc0f882bb05862b741be839483e3001c2fd8415054a0dd41ca830b036d07b6249898e80d70894020841504be07c4104823f00d625bc64081ed0bf608ae11582a483db25bc36880d901ba001c28c8915181606dc1858319054a17dc51984d3125a07b2035c06b044908fe104822503e2097c0cd819d047e17ec1528f1b045717ec06c800704c2097c20a896f1402320411582dd0e2d08fe02082250176098412f8a1f12de245460586e111ae23d2115c38714350826112825f041107c612f81f10413287c20a896f057632020f9c2db0626043a0f8c25b04c2097c0f8818f143d07c6151825f1036287c0f7c017036d07b6269819b033a19747728e951ed23d540a884b3118d02ee112837b0176096c0d7806b031e060a0d7c0d9030506462988406831f10544b78395057605fe16d82a2817708941bd810902fe02ec08bc41505ce009c12c82ab054615fc60a823e817708941bd804b84c609ec11140478aca1342020c0bb044a010402580bb12de011c20a825f04c2320415d830f06162594111823d036e249449a819d000e1ab44b985f104e61b244b589691742180c7be40bb8096011c0208117017504ee1fa8394822f0ca4191841505ba045a091c183015902ee19483230096010420a80bb022f320451c839481770cbc05d891b022e0da41b3813a822f011c18588f90176246c134830d114e063c18789650dd60bcc1478925065e0c8c020808b033a094c11581af12d21ed40c8833d119502ee023830b051e07c4025c04b143d023e01c82228097010412f82250082097c011804705ce0b64170874f082a066c19183951dae3d2402582b7015a0a240e983be8097066c10a895f096a3cf2023c041082a066c49780470096023c85580a101761d3c58f85a300ee15fc112822102460ca453184d30dbe0c5c4af896b114e18cc07a8eda8177011c50f40a18bfa172a047c047008201ae0cd819d04be3c6a025c047125e01040cd819d022e097c64a8c99009624d40b8835b1e2e023c188806b11f1023e08b8041082a1a5c640406b83360674020825f19320ab418982bd114e3c7474084930ade419419c87e109be1cf444580ed0142023a025c041082a0c8c197806b024e086c17982bd0622241447c804b04de1e943da8343068225a405d88ca82bf0ca41124117808e010408b8311082a08941948ab4822f24bc48d83610116066c0ce88f904d20bdc129879b0f121ea40f682d300ee057c189811682bf03bc017819b033a42c408bce81023a229a03bc02303a9011e4978041011610540cd819d008e0afc15d82c31902246c855836100ee094c3cd87890f52) (ReplayFast.packedGroup 6 0x140038b1303b50ace14480d6853b138c29c83a685230d4c365428d835e060c0c2826980420452132c01b021d094e1298a271f01094e28085051f2d09262808146847f08ec10e4205846608140da422f8be20b0c544416786a2059a083c30d020d08b60f4829084570c24214420987621c1a0e7c4930e8a410a0d8c3090ece1a2c855419d991a14bc289419b89260734433904301da183c1378343045e434c183418f85de009c0ed413d8be20aa209dc5850b01041e2748aea811f1904322407b8a5e0e9a020c415008201ec2fd832f0276023c05290ab190204f4083818f057608ac4b9410782761054047807b215632043b385fb008213dc19786a50d4e10245cd853d0b9a0e1c367408f827601ec02084f7065e17ec3538415020e023c152837904462f3c112408f80f642ac083807b008213dc19785fb0d4e10541be808e820f041c03d838f073e31620c7c19b033a3c542808f16827b01ec197868f0ab9041e09d807b0bf6010427b832f0d4e1054083825d04b20e5416c82ab054a00246768c14827701ec2fd804109ee0cbc13386a4820f42ac03d40d39e7614142818f3080f701ec0838041033602ee7a585051e6901ee05d804109ee1024647827300f615fc069825f014a2d9c110813b112a060c173813d0bfd04ee20a8079050a32e41ca80d585b22dba069c04109ee102c05d807b0b1a323c228407b80f602ec139810901a6061412a40d38176042406a80d282130f0405240d5817609cc37040d3817609cc20a804109ee102c647813b01aa0e5416c807b04d6060c10a810708a200ac0ed831901a5035605d804109ee0424204832301aa2d9c0e787ca827709641594117853a1602069c19b01a5042602084f7191e105408b81090b5a33ba08bc2a10b010426004804109ee01ec10a80bb04e610240838415044a088c05282590f8a05cc4e381090dc2094c135818f191e13c420f8a0504960e5c59b867c80f702ec139804109ee1024083841500d601ec0f9800901b206bc09d8117044a088c05287c502e6271c3708253031e139c26785f705d20a920c7c19b0c52063c7a08f4d03623a220c7c629033609a411f828c8277162c2c684d2822f010427b840b017601ec14d8c8f0b460f1c228407b817609cc02084f70812105409d82090afe17dc03d829d022e105c0ee802709a5045e02084f7017609cc104857f00f60a742d18185064617dc36f8415081204ec083819b04b20e540d684cf09ce034e08b85031da23cfc0698e34822f066c7a78edd1c7a034e0b5818e80f702ec139804109ee102c10485f70dbe17c42bf8415081204ec0358c8f020e066c1128223014a096408b87c502e6061422884cf0056139c274800b00f6034c4e382a310360994129828d045a0922139c3291575082620a804109ee102409d80bb056a09cc18a830906260aac10486e1027a400c0c28c51099d09ce05d82b504e6105402084f7081204ec1ca8259082e089455a828f02fa082426642b584e6105402084f7081204ec15385ff05b20ba4269839504b2105a139c3230d2e0aa2104c4e909ce105402084f7081204ec05d82a705561a5c19486e1200604f40c281f109a6105c2c6802b04b2272209ec25f027a01da0f8c027021d063e46f88ed0c5e23d209dc5fd027502ee083804109ee10540cd819d1e4214142818f1501763c5a09dc1f30bc629ba083c2b705760b4c09d85f10c420c64187810715c904ee13982b702760ad40f882bb072e010427b819d0476059c0f7830b0142082420483b3014206740c78f6b1bca217c74b418f8a0626b209dc13b031d0ad602084f7056a010427b819d0412108420442d3856e0aec1cb82d50d921b2c11e82d303f206ca16ac2b705760e5c2f882d50d9a0b4c4da82d9020d0b562f882bb047a050c10581ec85a7010427b819d0a7a14e420481f304110ade02084f7082a0674139823304720e54194815f190209741ba81710412102c2048c8f08a2105424b42b5893e07ca104c2091ed614147ac42098a0627fa0f9c5fd01ba122a0f8c04109ee10540ce8f7d0a0614147b38f5d017717f406e8a7080d716b4537404181760104035832f03e207cc1048b271329082605d806b082a010419781f103e62e3a101c467164507ce29884030a2d07c60358329064610540f8839500820cbc0e980bb0576028418581b7002e02ea0f8c1f100d602ec1fa823300820cbc191819d04fa0a0413f81ed018e17440f98c0b1ef63dcc7bb88911bc107ce009807e83e328e405d41ed858606ca0ebc0dd0ed6131c17580cb17d2334408941d38d76146205dc19d033602ec78d413d865210541888127156902ee0358329082a02ec42c818505ce097c03b85a30afe08841e785fe817704f403583290646105405d825f112a075c16c81d3072a0a241df41d7827a02ec44a871108d2097c035832f06520c8c020841500ee0a241ca822116de0c4465c80a100ea082209ec06b0572010205dc06b065e0ca4191831d008210540cd813d049a086c12c839505b206b405d84830056076c60a820301422dd428c8515126e244429984391202175471b8b431da902ee03583290646105409e8259072a02ec0d6c2d901b2009c16f81f3035902ee03583290646105409e8259072a0b6410d832f0082075c28a85170bfa03740508315057a031c80181ed0912)) (q (ReplayFast.packedGroup 6 0x6c17885fb065e0aac61d8009015e10e41a8426f8bf60cbc15541e787420e4c00d82f103ce0996197817083cf006c62485e518fd06260c48be683470ec42e54189803631e40cc8193112a32ac19790ab010a093461d81890a1e33041d8831b0f0606fc52a81e919a612dc6614189810a30ec2b585130bb605c416486e882ab06640c98575060d054e2d887e4823f40f40e640bf80ae0c6a037c32f0da5014e38d8368803703641c28193032e006c0d180bf00520444255805300de312c61a8c2d13221fac3578c1109ee310c086c32f010901be0a981a280a7006c0458c4b032e064c06c81a30052044425580bf00a6315c35784f70a0602141978c6a80a7006c0458c4b0326065c06c81a30052043c1648111095602fc1c283a107360e941c980530f66300c10486af0f06401c281824d2156306a029c0530326065c06c8029021e044431880bf033206542b580b902a221d44c0897d06d2047c09083c70e361c8c4c4803500da01bc22b826f081a101c289808513162714147851f131a19ec19d83fa8037014c00d80d9070a06640ca880b02aa32ac64d81e30312079c00a800b004230c402d8265033206544058c9b01b2002c35a810d044e0284156815b0bb6153a132c199032a206454e818683cf0e1465580d90ae2064c0cb8cc10996314408882c900420704618878303af016c104418981b2064c0cb82eb03ae18c42fb81130556330401084ab065e30c466b805b0311055606c80292091014e00d8155002a014a0aac1550347006c665415581b2064c0cb80bf00520444255815318960f7c0aa41898a061aba0aacbdf0d5e13dc281833f0109054e0c9819701b200a40878111017e0d0c1e98c3d022e197204ac0d921a9014e06c800b007a00a45ed401b80a6064c0cb801b0592044c255870080a7064c0cb80d900360b2408780210df615c4628800504ca2f241c28c2d022612ac1e187c3207a02841568199032a1c2440586b5034630a200dc385196a006c1d680d90326065c02984ab1032044c0888021012a30ec1bc9009200e070412681df03c630a40db828f04490256029801b0df60c043e683b918c210f42a58197032606640c483930a3a1e0c80381c1049a093c12880950126079c855864512fe1b7c0aa815309b2267c37387be8603016c22f405380360c040f183c30f9a180c1d68199032a1c04614880b189632b200dc6ff0df60ef4336870701b20e140c9819700362f245eb802118aa180a00dc0d9070a064c0cb801b022212ac029800d196a1c263018c4b0ccd014e0cb819301b2006c08884ab070a40740298c2c8cdb03642b88193032e132c3368bde8e0f03640c981970e0212ac40c8111030e006c5e6838517ae016c1d68707178a0c6c0a88783149a401c049824d0c891c1e0cc819515391c061e184fb0f99180e06c8193032e008430182c9021d1bfe37d86ff0962345237fc197032603642b883bd0df611dc265811100423144164838507861f243e6905910761c3437f85fb065e42ac414824d200e32ea37dc19303ae036437d87cd0c62008438084fb18691c160f181a68e03064c0cb82eb022612ac06c85f705560cbc37d87c920b21f3431880210dfd068e11381a28dff304427d8c428df7064c175819715aa044a01dc03b0f6d1be61d686ed8dda06fa37bcc4f02a2301219ec6f7067a32ba37bc1e303d2327a376c31b0f051bae10487828347078c0d146af87621aba374c31b1059180e01081990326120430180ae8d7740541aa46af8cfa11f2356d061218e0d9a34cc4ab0ccf0eb43334691863a1a42347c1e308c11a2e2d784288cfb000c3f5467b8332065405c81511309014e0cc819700a6077c180466d80360442333c0030cd919762b585130109152600185488c63064c0cb86308c8b06640c98195130602544c045e5896612e467a44018bca1002320c4b906a118de4ef89db0c5a2782319c43f187d18c6175810e8c53070c41d83608c3310fc6724603849a1fb22f2c6f906cd178e1d883af19b9176e1d683af197d175618d87788083010431b42098082082205ec0410179172e02088c48a8701042a145a7808224fa2d2c041135d15f6020886e8aaf01043f943f980820fe22a9c041196d153e02090228a9b0104471451d8082200227dc0410f8113e6020886889eb010452b44ef8082153226fc0410b49135602085a682070104081445580821352214c0410e11107e02084f8882b010462d43c180821ff21dfc0410a390e760208556870f01044de437980821bea1b4c0410ded0d9e020903086cb01048384363808220421b0c041207d0d7e020880686b701048074359808215f21aac0412125000e02080028133010404c4351808226ea0bcc04102f10d0e0cc819318990d06020886a867f0cbc5f7433d83d607a464b41bd808206f219ac04114b10cce09a83318b12425a18dc0410e0d0c1e22580ae860b13dc18e8084860702b4059802508950bf62fb82a685f70a0c10b42f989e206841ee86b903dd0bde2f88ae680930c5c024412b89de04aa15ac1f905760ad40db42f58ace0fba0e5c57f03960a9a179c3ff0df21cfa064c2c301910bbe17486af0c210b7e2c5869885af17f406e82d70c220abc1618961030d0b5e33f879109da122216ac80510290b4e0ed827d03b909ae2fb900304d60ade27386b8856b) (ReplayFast.packedGroup 6 0x225458c80df183d018e03781950332056c0398c1900c6319c0a8805701ee334c1d6814506ce431c2b8801b09a20e840c98393112a0bc410a817109ee0c740a5406380de06540cc815b00e6306407b8cd3013634842b8801b09a215ac28a8cf509b2102c281806280e706540cc815b00e6045c0378571003603dc2688307032606540cb86f7112e22d407988c8822f03dc0ca819902b601cc60280570636045c04d8cd702aa1a2c6644155813601bc2b8801b01ee13442b584231962292428a41178ef203dc04d807319ae0e6c2b586cb199e19b466484230bae089c5c58c9b10ce313a039c307097230ec1a88439075a0c6c0ca819902b6026c20584070e5a13dc2068117013615ac1cd86cd06ce1c9418d806f0ae2006c07b84d1032a05546358d1102a201cc52285b906b1055604d856b07361b3418d81550cda31720aac39300de026c36f8571003603dc268819502a21ab452386891489045e60d866d181d040600187a0813706240ca81990202056c04d80f7060e064c0aa816b052e0a8408b86f71169045e08081950332056c04d8297022e0a8618384b90ccd0a5e0ca81990202056c04d806f01ee334c1d6814482ab0c1c0ca81990202056c04d806f01ee30c461f83ad0972000c1a88439106e1e8461a410181ee176c0aa80150cba103421a8189020230cc61c805f0b6210a2080c0f70bb601bc2a987d5020233a46698d0f087e16c481b410181ee176c02d85530faa1f340378571003613440808cbf199216c427783ff198213dc10a410182020c1a0a2cc19187e319c0a88144842f0c1c2f28666841f17e4242415581ee176c03783071876062408b8379202a04041dc863319d1045e33d80f7822e160407b80170bf617f429383dd052e0a84005802b0c31045e08b83df00de006c2b883a10aea0e941c9858d0b0a0bc410b85e7041e05c42678154841f03dc00b83a107be16341d28585042e06dc14a85750bce0e4c037801b05e2045c00583d502ab0b340aa4117859203dc08b858d163e083c10d885b052e1602107c17120d6149a08bc06f066504362fe813a81ef0f7c037801b0ae20e841d2810d099e045c10783fd067a03dc1834117821a0f7c1d083a50b1a00ac1ee821903b60fec08b852687fb006c2b884cf07be0e841d2839305e2083c1fe833d87ba0cf45f08bd503ca2f5a1fec3070326065c4a440f787fa03dc07a90b287fb0c1c0c9819713a603c452d42cd8ae20e8433f82cd167a2adc2c98cfe859b15c41d0867f07261b8c0c982cd14fe29f43168d14859b15c41d0867f060e065c07983fd0c6e27442c98d0482ab0c1c0c9819702aa0b344f54333860e32d41688d1482ab0c1c0c9819713d603dc07a89ce821b043406e85fd00de15c41d0839b0ad604ec33f8155058e29cc25185810916187c1e985170e5a221a0aac5fd00de006c1d0839301420bfc178410d821a01bc1d0839b02aa2144163855c82ab15c41d085fd027619fc00d839b0726163419982f10d36028482082c681370624625406f81362f2c037409ba12e026c293858902a90c0e35d874882ab15ac28a8199032a195402f80570d3205540ad86e71809055618e85e306060554603821b08791b9e18384b3033206540ad840b183610e428190768d330e840cc819507360e941c98cdd02b61eca32acccb075a0d9482c8cf1060e12cc6088d188c330e841d28017001641140f7409b8bee0e840cc8195073615d406e809b03e6085424784a30956130c84b85830caa0a9c15682c71016005c34c901d08a2312c665840b075a0d441b286190e822fcc8218c1e8d3315c42ba83ee83cf162c84b409b8bee204c2fb809b0b0216240f3409b8ad6145c373819907be004406e901d032a056c61d85f70ae20e841cd8575074a0e4c623826308a2332c11282210e5a0a3c12582c30d021a6404d46e787be00442b5851701ba40742fb8575054e160432a845114be061a2f1c5e3066a017c61943038332064c2ba830281370e4c155809b0cb51b4e08e83650d6b1d04073467b98621bdc0a24063860e12cc0cc819508061abc5218063136d19b62d78358828b0c1c1b2875f028919760cc819501010c162598350828b05ac0a283050b95191661985051885152627f8548866b0c1c19a8cdd0c6233e219ac30706820cd42808cea8c6314141a04603896a1aba2e5c16b19aa0d9a200c4390801144e25986ae89b315ac1c1443d800a1ad220cc15110e90ff64ef80f316790fee0c483a5072642ac20c906a870b08f40da406f80de06260c48c4120d60f240cc819303120064056824d188210e444a8c4503be32d40df878321060ee46654307803632220c4c189060e0cee2c2906a860f06640c98895196a06640c9889517ce06240128c3d015a02bc21c8307067630f4012856b065e021428980dd20910d0e18d87f686770cf4126834319c60cec606434386861e3c5ff434386861e3c64e4343849a0cee0df8783075e016418d4307874a0e8410b824d033206544058307067632d219fc23d10110cee1268cff0332065440581e9037e1e0c38f87d316da0cec6728c1300b216c41fe433b802e06d411e8c5c860f006c1d0839b074a0e4c63a8c7d16162fec1d781e900b21bb20c4c1890be6079a180c0570ccd079e2b885750c9a0fba0c4c1890332064c44a81e70332064c44a83a10726))) (q (q (ReplayFast.packedGroup 6 0x118e29884628ca714cc32940f181b203c2434c7791481150e1d6854288e719bc2f5861f06a62792027c473009e286242fcbd103b1213e00b83bb0c3a175a08ac0d9004e0b9c08a4807802e201a23cc3b108f1212e2738144907f11cc068479980121e645874549876216bc20880590a911e2613f8b7e88eb11d43c4483788fe43ca414c37d06de1a823fac36f007115d614190e28ae315c43fa85748f831f043b385ed0d7a187c18a8828905b0a1c2f34829869e08dc08b832d0d4208941be8038904314c40a245a58762169240dcef11dfe10fc718450d8a1a110c0a247bf952a1eaa3d9c43d03310ae606e82eb01e2131c157c2b9055d157630882e90b161eca157c0a10bfa08540c387bf0cbe160c157426589a2159428b41b184ca06c42ae4819857a0b0408b4815884643ba246c5f50919204e2b7890b09af135c433409b80be026a14bc663052e1b92408c0c1074a0eea405c019019a048a3c8c2c90f21201e1c285511751201623982b283b300ac2c681d88d7f1af435f8436817b0eb405e480184461a8c29e89a28ffb0eb421447f583c607ac74847ef9cee1fbc73f47f3830a044a3f7c4b11cf515c66a585711a8916e63f785b91acd1fbe0f181e51b211fb67f78ebd09263f523f3c4e508d628a429e81448fb3005c0fe47cf81b6009c2fe82e70f660a9a3e5c0590ad11f1620d81448f872ccc833846507491f062f68a0e8f7f05c415c865a8f730ec41af430387620c0a3dbc0a10f671e940b847af89462a123d5c3ad06b1044622181108f530e94222872c8f4f0bdc59480c88cb319641b9c3730dc11e9616981dd182a19523cfc48b0f3b127c0a2470b8e1627522b7c493056215ba356c0570d59020604087e701051a6e4ca846b086d164e2f7869b0b251e6e2bf86248f33119423980ae84931114203418d831a062c12444ad8b6612b23c9c0212091028e23480a28f230ab460e41c3838603fc3a6883e8f1311bc2e9401b81ba006a277c05509dd0ad616c82b483230aec01c40ab963a145428c80ab03211d462fd87508f0f001c0028589098612342448ca70eff14bc20b422b868e08aa231c46302891dbe13e839f07220cca3b4c3b106f11d5e1f281448cfb0db40dc81b706160c1a23cc67d08f11d4e280906500be0ec433e4751865e1d261548527055518f600b81b503be2db2051c0a30c791d162ee8b310856005423283bb09d643ac0a245278612089429382228e7f16cc282839c8e6b0364171832905451bfe37f81be8c17163459a40cf8512033a16ac6610c160b542cc4733963a0462240c4810bb602d2342c60b0d0a18d238dcc870b311c5e3ab8fe48c1b1834385c7f906bd1c263838eff098a3e2a383c4c3098e3b9a381c285019d1bfe04980348313329c0c4406b842a01ac0f946fb8546056c11146f785ce2c7a376c3af08221152374c27f17650dfe1bf81828dcf0c2c08b463389ca0f1c319426784ce1b2236fc5ef158d1aee02f80571b6d1a6624f8699078e10243b146999566121a345c70307751a261a681168037006c17b467b869216a619681168aa30a2c2d48b74889b1544226465d88d6051203cc46f00f119561a3836f022d192e2c38b368943005c015858d03b22cd40f781b506ea12820c9c72d032632c2322c49b028918de1e5863388ca0fba30cc4070bcb064c20445e3875a1aec57940fd85a212e407e447b894611ea2edc4690565173e2788465028916e67b781eb1e35164e23f86268aeb3a040f48e828ae307946a3456b886a0eea2b4c3af085115563f787d88a4f0dd401c45218b1a329c0a244ef82a2172a26cc3fd0015133e2f784a3094912b627f83c0894b1294244422f80b610a200dc01b045d129600d8a5c8943006c4e3429d80360a72035c01b00d5126600d8a6c892f006c325447b80362a1a0d8c01b036101ee00d807a888f006c4d0422b803608aa21ec01b14c1105e00d8cee8803006c4d541fd803607f21fec01b14010fee00d893687ab006c25043cf8036111a1d5c01b0aa90e9e00d8734824b006c09243a5803612921d1c01b19f5049e00d8126848b006c12243a1803614821cdc01b17550e2e00d838a872b006c6404393803615a219ec01b14950cd600d8b728667006c55a430d80362e0a183c01b14c50b3600d8b908543006c5c2429780361262147c01b172909e600d8496848f006c5c642178036105a0ccc01b171d00fe00d803e8073006c01c4197803612b20cac01b0e65064e00d847a8313006c882415b80360f3a0aac01b0755051600d83a6822f006c1ca41118836101a080c01b08460f741ed83d919620e9c29985cf0bae0a1c5ba40f788921cb2079ca69168e2952078c2eb04f101e603c8cb881bf091c14581b4813714041ce4085822201ce186813080df0eb40804063875e100200dc307003615c42b5806f01ee134404d80630a2e08540398cd3197e094c660805f0c0501ce2b5809b00c6145c0378571003603dc2688085042a0c1c2f2831d0bb60cd4039806301ee176c2b5809b0a2e01bc2b8801b09a20e4c0428215063a0cd418385e5074206640c98195032e191444a82f101be0e8c51240df80c603dc2b5809b0a2e01bc2b8801b09a2085409c821680e70e4c04d856b00c6145c042806f0ae2006c07b84d1060e0e840cc8193032a065c4f48aa1148603c459c82f1051e) (ReplayFast.packedGroup 6 0x30e2648bf50992030c0a0c0db1589030e1d683ab075e132417c804d1f0a1b442558175091e138c23f849f028a11c40a08a17018511c61d683af1f163e24217847107ca3e0c33c86610c6a250c4b688350b761fe43044141875a0ebc74c84c91bce05840a888cd0282271445f417587560eb41d785f91d320be47c4804d1f0a132424584a50a1605d419e80151e46379c0b082290562054445d88b90a1b0d3c24a40c3875a0ebc7c58f8909c6127c0a283e501863e0a270c1511169030e33c80c28993193c85d42f983620be224acce704490be617c8457875a0ec47c944478e62035c586839115f1110e1d783b108163ed2218c58510a1104e21087c485f30f3442842b3880e143420440c38cc223ba030c4070812110c43f404d89ca0134216843102890136061810109ca16d41ef8745009a0f741ec8061098a130c0a282b30bde1b144d942b38a361e2c1d783b10aee04847578eb11d5219844a8894312ae22ac22b84dd0826155424a41218aee1e2c1dd8015132a0ebc03482b302420ebc0f58fbf1dee0ac408e88a51156227c300892d115d0ace1d78d831b0235ec330895711560384468853503e501a61d780691aba360c6c082b31af501a61d7806902433cdc7998ecf1e72198408e88aa80d30ebc09080691dfa3bdc159c71b039901a61d7811d16da228444d871d05661dcc43881a5039a01a46fe4121875e0eb43848fcf0d3a2db2030c0c302022302026c0c309ca0f643ce83a505f2018406183d9088e0f741e6874502020ebc1d884ab1f6e1324026866b178d01361d783b107ba3ecc1ef8d7919be336c030848f12ce25444a1851f0a8a115c02687d70f7a0a5c79881eb0b32205c27081211d4d132606183dd075e0ec40808fb307be35e466f8cdb07b2111c3a284e50cca19847dc84c91dea051428d8ea70256047445188a11152115c3ed42f981860f641ee83cd07be040427283af076222dc17c8145093e14ec7538df71af23ecc7db89330cc23ee426490bb1dea04ac427811d1972225c49788a09267054446848b781860f641ee83df0202139445b48c1875e0ec47da48b7891e0ebc1d88145093e37dc7988d791d4e3ecc7db81eb05621ddc0e64745878e030a033c11d10e101963a2806500ce240a3a2c8c100d222e2061c3af075a0ec44998f810846139420387b309961d1474d884d1bd205442fb84e51266132c1d683b11e4a0ebc7c084230b0219342c58f8f1ea2079445b80c30426414400883e7053a0eea499c8b109ca108c499893590fe101434c81449267108c0534931875a3e1a38dc6610e3522c61d683af1f0d1a1e4578687116124be0338870925b0d4c1dd8995000e0b1c2fe81f30612194c155492997a614c41184511896a0ac4249851114ed249e11e885a9043128c3e045698b6215a21a3c2ab068e0a9a213c82108151076213841d02891b0639587ea83ef07dc0fc81168953108c40a8cb1077643ac3d484a8874317b4360862084230c2c5f6827d06ea0e841084925819603c415d8329022d1f1e3e38714923703643a8491781ba0eaa456c4b110711f962d88dfa8c0f054c4ec87e48c0b181c30289f08073096c1308039115924461c683910652092c10f490b84b22416191811692030ab416480a091f316cc1b148f5888623d209ac2a9055604d4184838d058d19162848645030d0ea61d483c291eb107420348f18646010c08b488b875e222a476c05d087e02f2475c4b111d31eac3f48c1091c712c424984788e1f10fc38748df89621e8246ec16b096603fa42ec5b31fe50276164809d034d1e963bc87830ab517562ea8a668e6f1e94153468986de1a222e6c3570b9a339a369c30b0622028230bcb33088a236a266c4e5099915be1c8856e8b3f15d415343018182236c39b861711ba123c47184930b3e0c046e9805709f22172180c6170e6e237424788e30926167c2c1858707da1b4c259871506021f246eb8dcd1a4a423c1688a0a8da7185c39b88dd091e238c249859f0b063d24258830111bd167e1d88f271b9e3cb42cf83ed00ae05443cd8d5b055a1b4c06c8ecc91c7001c46e848f077610840608e8311c30fa40a248dd8e6e185c79588dd1e86160c7a448dd896223746ea48df81b236f246ec05708f1236e83384178b5a105a46bc49d097a121230bc3dd1e85014e029803689af16c428084d68adf0a2409144d789ae15bc2e0861691a7124c3a948cf80be38fa465c5b30851231e2d78ff28687017c1d78342918b1aac281856e917b0c5c60b46c38ece0cbc15282d905d22b8408b86c3134522ce21085c88fb715143ed804c845f0ec411748ad8caa088a3c6c78d11f5229e02f85689133140447d4139856207343bc87430fd2124c47d80ed027208221c3c3af00be0e1a44ac25d022d202e00480cd10160dc40564891875e017c18d488b80ba0c6a443c71110b2029243fc509028921de310862709da2ca23d2c7a5055509fe0148a81023101fe13d827f00fd14a611285290729148629784eb0a4121be154867d05f9120601084808b97016c2e5419d833a1f022dcc19f0b711cfe02f873e8c630ebc318426b85d209aa427c84f10b5135e24984d6831b017c0c6486b80be2732290c02b0a410b5e15a82d68aeb0c442ba46df89461b7a26cc38b09b1037e00b80de82a70fc40a94205801e08123c3c5f50f0d)) (q (ReplayFast.packedGroup 6 0x3d947038e5d017207a443d40cf9192236431688d081230e4c0488421032e102a048c091075a0ebc1d98393076207cc7c0409187660e4c0f983c70726110a024c0490122033c09b840300d504de04880cf026e0124272819710fe1a620a0c4e30f3904de23280ce8257244419940cf89ca033a071c39104fa0cca067c049019e106c21340e19f563e7c3558fa6819f101c02440c38b762422049c4bb08260f1c088887f0809024602480910f66024c1fd83dd07be084a049c3c7012301243d98049075a0ec40ef8f25009a3e4404886f50186000428a8409081a10946f48b3b04521de439483aa8123012402683b1075a024404980e11f22033c1d683b11e4a3d440ef800107620eb48148015002237a474d8b3b045205443b9877920121ca43b081bf203e093420682250902102418e816909ee0522070c091009213042248413080d024e0488049009a033c30b825f0125033e3d98048812708845b388408123115c02483a30762381c024804d01861304209855101220f7c1d88fdd019e01a444285bf0b7621f44498283026e0d5c4ca824a81230ec41ef80cf111a01a672e80b91b1501462fe805080cf0374028c7490da60c8c19483070619013e139811680931394033804f0ace23040b6804900a2009403483c7088d0146460804f093e159c034806703be01341d783ad1f0a35b477384d10a16379c0288f2316761dcc38e83af075a0242028c3af075a01347c280c31f1a005c4ca81a107de1aac3f38f88809f024c1d78069075a2304033804f059a3b9c6b6804d1f0a030c7c680510916005423884c881270ebc03483ad00ce013c1668ee71ada01347c281df1bce1a6c7918b3b0ee61c74048cb6d1d31013e03480671182030c02684a3009e0ebc1d6812b1dcd01a602488c1018601341d783ad098a036c0108f8d1f0a01a4251849f1f121b1c74c86ab2092379c0b0809280d3012401088c101b601a42b39049075e0eb402688c1098a3e140618f8d00a202447c486c70d5622bc4ad8e9901c2038c46a81671255024646080db0186145c3d74069875a019c1d788c1098a35b40618f8d098e036c024804d0a16051403480171d3202447c485ef01ca1ebc29990be81230ebc1d68f8503be379c7918b3b0eea1ffc3b9871d045215e435582b10b8a103401a80910506092c1ab82f8812301942a0890c80d30084406406789ca0f9c460879d07be0ebc1d6850d1bce01347c280c31f1a004446081df00ce3c8c59d82290ef21ca421783af00020eb4566840d203e3a62033c8c1067a07ca028c31709d2014409840498122230425d8049009f0f643ce4049918201241c981f28093019c04883dd118212ec1ec814501ca15dc02783df098a077c1d78995009201a475640e58bde26cc29e85330dbd024603388c103be0ebc1d68f8b0122039400883ed1f0605640a08f89178e1984028895711560b540718e98828317bc0a084a482b30ebc1d6804d1f0a030c7c686a90d563e242f789b281cb02441d783ad009e379c722804d1f0a030c7c68067118235b406780b901ca224c3558f890bde189c30f85ab1361039644480c3009a0ebc1d6815910ea3a6407280e1110621c41888b0681230ebc1d6804f1bce39140268f8501863e3403388c10946127c7c486c70d5602446b680cf0172224a048c3af075a01347c280c31f1a23042518f890d56127c36383af075a3e247c583ed0aee141a033c8c1018601341d783ad0986131c25e870700ce128c24f81750255019e1d783ad009e2304261804d1f0a030c7c6806700220244217cf890d56068217cc34f125506861d783ad1bce0eec74c846b086e14f429f809382a22352048c3af075a130c6f38e450e0e131c0268acd08d610dc74c853f030205ac2704067875e0eb402788c10986379c7228707098e35b406780b900ce3a62027c8c1018601341d783ad085e130c26384bd0e0e3e347c28e450a3e3e24355851b0256142c2b386c712b60f94319804f0342254c4498091012618fc490412b875a0ebc6b68f851f1a3e24355849f02561b1c17c8e988a37230425e851a8a3f0054566816d0cb9146e1f3850a8a0f141c7c144c9894607ca217c42f09921436460816d09ca05d2264c8c1075e0eb42868d6c885f2304264842f0a1b12ec1ec850b82da0512217c02f1182030c02683af075a3e347c28f8b1f06005427283ef0ace10bc5668bc71f121b1c35585078cc225d2264c8c102da0fa43ab448b8d8e3e2474c86ab05f30474457416d893e10ca033c04900cd030e1d883af02da3ed406184c30bf20be4285848b0a7a14e4563448b8d4a271434f40918916024444786011125122e477860111e511fe18a8a1285f3030c25d82cd87b205120b6c0c31166044416640c3818611fc2fc82f90a1605b434f853d0ddd05b617c847f0bf2142c2b280c3075e0ec41d68e99093e122c00380db08660eec77384d11bce14f429f862b02a21a8c46c88cd11aa2164283816d11690be623f85f901860be40268adf08fe143c458447f85f201341d883ad1f223e5423f8015002e37a474d8f250452215c15887790ec2132428d84f702c2054483088bb11720c74286451b875a0ec41d78f81087a102223fc47f09930ebc1d683b111663e0223fc04d05f2030c23f85fb15bd11fe17c883708e30e4c1dd43aba03e3a6a0bac3e70289) (q (ReplayFast.packedGroup 6 0x4656437980020de21b4c00106d10d9e000836686cb00041b2436380020d8a1b0c00106c10d7e000835e86b700041ad435980020d621aac00106a9000e0008002837b00040de4099800202620bcc00102f1052e263814a876f03741d643b18e3e00da1d7c4b10d5d0eb62518a730f5e039428b43938f0629521b5c0010d1d0d3600083630c46078c04e8306824300042ef4107820e04821a4c7a301410c6e000831a868b0b4403e433d83ca01f2183c1e300f90be658e810e85a717dc1748736859b000422a86ab081a293c30742b9896a0b44505909115f50ace01c8224855f049c11ac32911e101f6000807c840700040f1835506be402481e81c10f221c120aac215055e05c20a5c2b9042905260fd801d13ba1fd40ea414188f62eea096c0010c19048623d817514920f6c23183d6820f130c25d84a301ca0b32082c23d0ecd03ce25187af14e6189c2c985330a2d0346050867d02b9033e00088ca818700042d883608123269c357407b8bf210dc251849b09322b7a039ce611f7a10fc7cc406980021cba030c56d0259012625a8009202a1d1c80483c5087203ca018c429000300c41d78001126100c61ec803100c21e1c26183dd01220f6c1dd807b00910186048800100620f7c1ed83af00c201a41ec879d028a0f7407281211d5901a601885fd01ba061c1db858107a2002a030c00100620f6c0308069079e0552034c031098a127c0c3406181b61314422857f07b21e742444049893e1dfc0a040319182000600083ad07623e4c0488bd302220f7c01883a301a100c6048840707960f1c1ef803100020f7403083a30092163458f82d3072608641c788bd0fe618fc03440618062182c024c39307ba0f7c088800107460522018c3df000201cc1ec83a301a200c40e284a107ba01841d8804910f63f540f58f3c80c30ec46c540498762012405c8e5c80930ec4703403180e6163401583d907460344061806117260ec400080cf0fe200c4491888107ba246472e8d8b017225e4705862d123d00c61d88001019e01241d1810711ee22746c58031107e2202061c2e900e7030c1c983df0002024408283dd00e60dd41318111029208d40414105800200541ec83dd029101ce06180cf1102041447b839307be0ec400083dd026600c444e83db00e504ce6b28d8703ca357a082c09105f1030e1d183df107d018604883db05650006000809100c1021e1a68132809b119c3964001860e024420384090002013419e835d08ce1912000c33d000101960cb8a488003024420484070002119c43f820304420fa44244001860e099c04884090a12101c1d680010442088c57b80511746021c6f68e9d00ca1062043c0910186021c2de85c11281021e04889470b7e25c2028c015010d0006183826701220eb4113819907f63ca46638fa11f4a3a7415888670ef21dd43b088530122102427b80cf000215e406e805102b20c7410d8349029a052c34986951226247447b890f06d60d1422e8105058e0c5448f43fb8122033c0ac821b122624842dd891c86bb4144658835d0ba502061fd81a1010211a420343fb8936127c24b434f869e0b1c1cf824a875711140a2439381220662061c091121a030c481435d86ae031a030c3db00c10be61ef819905f10ce600b82f987ba084a16acc850e5a17a20e9c1a10811062627584e5030d033e17c8189019e02441d883ad1f26074c16a80a70341074e1d68d7107623e4c19e81d306710cf604881d91492065c2034339875a02441d88f9303b20c1c07086c7075a02444ca8f2b07623e4c0c381f30092139447f887f03d60f947cc430781221bba17cc0910022062406783b1075a0eec27583e7126a3e4a0ecc5090d3210120c4c0cf116104de11e884e819f033c1d783b11f6a093410b80cf03b20f7417c879707b202441ef818903320e8c09b42f981220ebc1d883c9080e3ed20ecc0cf03b10b56048840883b30ebc1d883c71f6a0244203418987623f520a0c5890bea123432b80090311046610a8521030d033e12680ce80f729241ec83db0aee1a042c487870bea0c3c1dd865f093e062403d8118819f0f641ef83db0f3a033a08cc0090919033e1ee818701220f6c03083af0af2012426184c5028207640a2899501ca04845e38ea91d623abc2b886610a49021604281188123033c1d783b11f6a02441d98186850715fc0b0867f072e0c545d641618afe1e6c0b0861e83a701340c340678bfa019a0acc5fd01ba1d22034c3b11c0e3974782806902b1068624d887e82e705cc366835310b5033e13c80ce82cf3a7475286ab1d4105861a986cc819f033c21e8161083619142054161884610941d883ad1f2237a40b383b1075a06842118f9108421094067843d081a058434181d282c30eb41d884f71bd20ebc00085791f2e246c1978ee902c23a6c0a8901f1186232445f87270e52152c3af881d028e17142e1835d02d60ce422c83210f6211020d0c0cf081505d625185ef0909059e1138229051e3c92067c43d080609e421284230842104c06783ad076209e47c9415982d621e2067c49b07d6173c2798487041e121406d85f50bde1b1c0b083ad0dba033c7d88df502b23a92067c161075a059c0ba81a1019e37bc0a88e9e834335d408e8ea282eb0eb477741678d0e22a20acc151019d05261d88fd5026f084c06883b11b16) (ReplayFast.packedGroup 6 0x1d4443283430391066e0cd805f0ab10e760038320866f1404190c41514a20e7213bc2430985066e3c7875108ee0124094803b0d063aa406c8ef720d642ac12683931f8227ec7c184b304ee066c7df4277a156096c1308767065e17ec1d3819d1032125415286470741078604d8a510ea5012602485fb065e42ac3b3824d044e017c1eb40ff8a02017c1e040498ea212dc0f081290076012407f80dd1f7103fe3a8803b0252078402481c911fa03fc15882d1105603741f68d78839303642b940ff81ba3eda024c4b70d0601247e789871d62066c1ee84b30391012634183dd04ee12c4190819b13c601243f18af314561f243e690830922423c41d870d0f4a03fa0cdc2b1092629dc3f087e90e7a40f43fc83c703350c8606c906b065e42ac19b8efc84ef28b4835832f215612d419b41e180761d440f0843104ee12dc06e80d921563ee42b9824d09720b443c2427781ba3e020f0c03b0ea20fb4190812910a212dc21381e10f4a015c841874b15e6261c7588dff0966282c19782770a51109e6c180d9065e42ac2588d53066f093427543218ea200ec1f683dd145a35b40f18e9905720722165c5b11b2d094618d87a4849f16c47cf41e184121e920c6c6eb14a904a63a880dd025200ec0f0818d00be23b42778e60831b00ec09481e100be06342b6805f09de392402f83df0aa1063609485610ea204a401d81e100be0d9c863888b102e1e0c3418501031a14b4301842706820cdc2a681e513e61dc4128824f05960c843d685950f6915360948f9913f63fc2296c50b0f7507864c9805b06361e0c2968fbc82531d4406e8751007604a42a681e11cba017c28083af096e39b22a6c1e11c9e036471684af072612dc72b439383460e4a0f0c0d900b6000c3e681e10a9a22b42808585096e3c422a6c0d9134a42ac126854c83c3016c00187cd1f6a2bcc25b8fca82531d4401d812901b207840f1833b00be000c3f58f931d3e3bbc15c88991f521ac47d341e18676152a0e4c4b71f1504a61ee8f8681ff2bec16884b901fa078431c80ff02521d640e445ab83c607320e1c4b905a2070a2ccc31d0b2713dc1a0450d895614322c2c43f141915f635085330d9d15e62068a6a8aef1f4c3d545718b623992041c6e9010515b62778e5a8ac3142c7ea41cf8562073a29ac32f12e5143e02f805b132d01ee2fc850f00f5121605c81e9032f2efc1b4407b8816102403d8421032e1212241c7ab04971fa484184b10ac100ee29a803b0c2e06ec24181bb04961d4201dc03b0b2241ac18087508a7f16144bb45358a4a14d228fc4390605100e22f88de8077105c01d4277859209da192c73911f5092e12590bb000e245c25483248497163c835403b849615b401d89170f1e380a01dc56d049612dc01d81b11c1500ee2b6824b0ea212dc430840305a212e42fd90ab0a3e093401d424b880614d42b684770bf641ac3a8824b0f1e001c38684a90182237c1928e110a3e14fa2b6c0570bf60cbc3b390ab044e09341ebc31b0f060f5a13ac72d08720ee2125c5fb0ea20cbc3b390ab000e093412d84a9200e092c16482748ab308243c185fb065e1d9c8558227049a0f5e80382c907ae0a922abccb10e5a13dc21c87d08163093405840a788461cb405384508aab13ec46f453783ca2cea03dc41b0a6e108c287807a8aa7015c02d8dae8a9f0b4441744038a9e0e8c201455189de08243d28d3c8a9f100c0dd85350907120c4bb4535837614d213cc27917a5100e201906a8a6b17ec29a44bb95f605ac3ee4403882e153c25d8def1f323e7c02b82290805153e25d84171bde3e7c02b822908aa152e1f68d708a8b13bc7cc44bb882e15fc25d84770a8a1d4400384a88a8b06ec29a43258afe0cbc3b384950d2e0d5c19285418ca20a9229fc5c911c1119e23390648a7300440c94535865e1d9c855827b04c60e341c78a3b1052125415286bd058d0f5e15683d68a4b005421285e51665105e83380c1082d12ee83584bb03760e8c241c5890afe0cbc3b390ab0a3e09ec5e9826309060e3451d8495054a285416345219c0e146c7ea445d88ba295228fc32f0ece42ac2e68c648977245c7c943d58afe143c25d840b191e0f4c1ea44bb8976200a0e0c45d0381146e02b84ee8a1b0b4420c450b80b613ba283c57f03a2097440c82a489df0c6c3fb44eb85a229543c0857f20b2294a271c0db0f250d26164834887f300440a043158b660fe216fc2e90bee0bf41558469062a0ca4485833305bd13862d9848c843322f410c44c992161bea263c31b0851130e21a877a85a7009c06c82d28983008c82442ef85de11f225ec3a913510bbe82c836083ff037417482ef02e211a41948675022e242c0ff82de89330d4456583c0892f0ba4137403f804e097c5de8b67007d123602e803089170e9430f44878bea159428b88d68903130c2fa86b7164e1222025c04b044911c6164807c88d317dc32c82aa88c717dc2314467a0b20d92231c0f105d61962230c5f50b01117618d878288b30d542ac835e8003000447c445780021c2a22ac0010ba9014e0008052888700042304441800218a221ec0010d5910be00084ee8853000433644278002172a05fc001017d01060008040868300041a04419800215f2202c001103d100e000855687f700042a943d78002153a1e5c00108a90f1e0008868878b))))) (q (q (q (ReplayFast.packedGroup 6 0x842c8830120d61e5428f8617081602ac1f68798839709cc084825f05ce15fc110817d02b60a9a095c1090982161c1e78514807f04ac052825f007e0abc0be8311039504ae173825f0b4605f40e583110255146e658857b0e59145612f80230161131668688008107005421a824301061b9224ec72d09330d740268450891b0e341cc826316cd025e02a8096891717ac338848a890b155c125879506b111d62c387ce88c7008c2ae445d90323072226c0030faa12641c08f4a811302247a144318b0e41aa04bc0b9012e0de2097c4230ddd032e2c18463019603c433a866f025d0b7e0ac806b01020c7427b8e85087a375216ac58b05bd0a1e00384a90325019616a82870732031c1eb40438846076403240219e6a010c01043898712198a20ec50300ae0eba1ecc05706c90f4e21582430bad074e211801107ce074c1dd404380863c6a08cc4b300ae01ba021c03b0f2a046402183cf884632c428a85650ace16b4345411980760eac3ca404382b20c8c19485fd0b02163c08c8117008608dc14085d3031210721d5c35d009a01121c4c42b0bba090c181c6530bad0b76281810283870d643f484b30abe0c0a032c0650e59027e0b581c280433cd47a18f1b00423cac01d8f4b013e004401e8ed7096623a204fc03b1e96140c2e38ed70e3235840f4846f049a2d9c04f90290f2625ec6ea805706f1027e6b08e39090a37542128b3320921024670809e8163089439d83290245008679a80211e550206212801501020eea010cf3d1e36037401080b1209238e47a18dd5001600442428d608163008406e882520923d0c6b08dd503d2015c52681970df210e405b80b0826b0eac20e8406804300ec002847b0042064c7a58f471e8a1aac16e8360804300ec00c8021026a3d146b08f431e963b5c21481e90e3e2db474242dd90aa05645a6806a826b001439688150c6d046616e82bd0141041e2d98d9e812302441e040af80be0822054c3950449024e2d98fe480c716c47ee40018002018c262818701260ecc5e9409380c60e2403180db0ea1018e2468001004a17f406e809320920f7c1ee87511776005c218806301520f341ea8fbd0a3637ea054c03100ae37846e8834d1a51018e06e87510b0a024c00080251776005c1ee83df0862017c2fe80dd0ea2041c09a8323065202a41cf8859023227f4000802520920f6c1ec879f01ae13dc03180ae8233024c00080251776005c1ee843100be03743a88107026a2164824816307a6127c24d83cf016a02bc226824d043611d4303845d02310f4e04983df0002009406e87512092061c0f983d30a2e159c223436d8586057406e82f706da0852237c1e900d10f8600989d687ab15cc79a43cd853a3d6a118cf730b5e3dea08cc7cb1bc1041e08382310232001c1e6817521d6145a118c00112ee00040128449046224a420383d50e6211bc43f849d07c213c42238b3102c104466e4843d1cf900060498000821b015c01840018002395408880dd002e17f425280d10362187408684810c0e16d22a8cf010b5e3be2286ce010b5e37e2275c7e51bf1085615a85508223024c08880011ca9044604985bd012600042468fcb0bfa04ec0008111009212341c48efb01ba04640dd8135063a14342c982148233041c1e68a72822300040498f35012600041de85bb091a3d7c2c6811909d61c22049c1110126191410a45bb8bfa04ec000843103620e242dd8ede8b7b000479a459982b2166403545bb80b60c6c3c18f5b05a21dc47de43b183c60ec204cc247042e10e404c45b587f60d8a054c2f1015104d606e85fd026916564fa8360891b17d42c4858085f7003c26c40018362017c000856f006100060d8800082a706dc17d81b88003000406e85fd002e04ec25280d10c3a12340a98481802e08f440383850ba20a2c236400183620fc406e84810001014e08e8052800300042b788a68b0b14a4453400180021234294c5b31ffd0006294810d000201741f88585071227f4018400189be00047a5458585a2137c000888b0f061dc47f945738b663d2a2b7c5b31cdd15b62d885b31e1915862d885b31ff1156626f80008a5310c4294455187ea045c15f832302b911062208f0e8a5b181c0184529836214a21c4c4c5030e17f459383888a5314b41f885288133093404c454d8942077c01a453d847a0882296c29d006114a602e88ce8a0f1c8c1b444eb805604643db84ab09870b2420c40f38bde03ca242c055090912de12c850683ff161c0ff4081802a0202257c42314e9039625180e486bb108c1ae449184fa15ba03fc39900fd08462fb886e838b0714108446184ba242a19cc0110671113624d879c886316340b141738a7a05ca04fc005013d109e2c1846087af108c2eb41d9884207621d3c5b310d50b4e2c582d2831f162c0c74049833e01221d0c4931025062e0c5844c853b16cc7bd41c98a660a740f9419b83d225ec8144089811200ec0248f348113012438c819b0112012426a83df1e55022602480891ac1066e0248f3c8113017c18d8783095e0222094c6730c49012601d87510392066c024812907421e3c06e8fb31d6a42ac701805f0ece093418d82270ef21e0c4338a551fae0e9c7ec43a180761d440cd804900ae0c6c1b487790e461e3c06e8fb31d6a0cbc3b39021044e3f4c433819d1fad07260cd80490076) (ReplayFast.packedGroup 6 0x38401583df1cba08bc1068e2e845f0404041850e841b079c73683ab096a0d8482c81651cde0b3c72a41658746279a070c0e10202103c01840e1875600c204cc0991f2603841068099069e05942c38fab1f523e1c02e84ff0c063bbc01382e70c96076c7d381df0f1a3a7a070c20d01c205962fb90b881c302647c9820d069e026407040ab84e6161c06c802705ce02ac0b284c903b503862c38b3707da022c24e8267045e134c7d48eef01c235c46f78f9f096a02e411489b90e062b5a117c0d9004e0c02106c0991f2602641a7820d1f563e1c511835900ba0822106c099069e3e4c1e78fab0eaa08ba04cc3dd03ce02641a7820d039616d2106c099069e083410cc05b019f3ffc0678fca841b00ac04c834f07be163459b805b041a27f47898efb1e1e13fc0818e7c841b12d4301876900060c6c23c87fb041a1de41b182190b661a347de86351f9108667f98d9f0a8e3ff2015c02b0b1a1bdc06c82e704b20be430583df043102661a7809907be10cc015858d01b20c06173830088670404785805b006210c62d78f12813316340158098869f10c421981f108763e4c835858b069e0cbc4cd8eee869f0fec3f58fa7089a0d3c7c1444d908e12d47d4434f9f16144474c41d18bf641ac197841721561d9c1a781d1054910ce21d8432834b414402681a4887741ac19784b7215510ce21982870ea110ce2fd827321561d9c12c8525069e1b0a213c4b318210b7e16f8e12881f15bc72a44038ae239521f3c003075d02be057835887af017c2b8803087830f9c21a8243008a174a037c4b300dd0ebe3e68af2875739bc2d78e6482af10fc0ab439d848e3fc201ac35921061c7c01a4387870e16bc0458e16870f022c71041eb9b4a16bc6cc408d8116384201ac1eb006a02341dc4381887e3f221a8c91703350d1e11384bc866f3ed47f28333887e0e02192c0571b590c863a187e906490c7e27d87cd10723f2a05ec3bd103602f2188c8391d590c060ee82f9117a04c427487328177358405d8dd4848f07ac0cbc055032d02ee2c6802b0175085e02a8dfa8177085c05d824685bf16bc70d42d98b5e367a16ac0150ad50b2e00a84ce832f02e40cb41cf8a02073a14fc0011e55018e0318fb485373f2c2d88ff4849f093c7c34285859635fa03aca2f00e908d61d287c084030d648418714834b0f5c416905080eb01d40848f3d01b2097c0118273044a08845b381230536089c1428077022e077c100829f034a1b9481e871706bd01d64df80750212001c3a7823505aa094c16f82d90b4a3e2a16fc00705b228b216ac10900ea08d43a782df0a060b544758fca85bf01d408482350e9e02c42f18fd0846b097c06c80230c0e0294372823506520a6c091807716de201216cc05f06410b5602f839c858f12c42598dca853f097c01181230bb6060c38841cb81263ed2084c25f0046072c084857f0b0e02941108b670652048c142811705b22dbc2cf81d48043008479540f9823a03e41b2428b8a02017c1d742558aca132c04241f18bf60bfa0c5c44907be0e8c3cc407580ea185c06c82870a2905f642f828b16e9051e00884ce81fb2134076c151142103562198a2908e61b3205dc24d0872025a045c7131665003601080dd0ea203542b9800d1c7210fc02e802101ba1132006c02101ba20946b0800d01aa3c6c742808b1dae047402f836506f2423c38e80fd120e3d242138f4281170084045800d01aa15cc1f88f1b1e96329407784e31baa02ec02c843d02a20f1418e831f06ca0f043ea815d0e821d7c21d83ff055a039c0a3840f01da13740c540d580420b7c79a400d80420ef40f880d51e6a003471c81ad00ba10fc14f8350801b008406e83bd104a00346b083011dae0a7c74282c9070d035616f8020807f0e3c06a400d84be037458b85fd0bfe11d401f817d001a15d411041f181ba0b520d6c0dd0bfa17fc1738171068e2f9412a81ad03e212fc16383f902610c06011825f03aa1b4c24890e482db05b421a82eb8486198c57b805082c3128c02181608337010c0cd415780ba107c0ab83c085a7010c24e4135808632c41d5850907d204d20cdc4a30bde05860ec80c10b020514278816081af2e6c26240d5873e0b6c22e407584e6072c0118b1704be221c1108b6702461114142807501ae035408b412b848610ac3728789160102ae0b28587177a0ccc5a240219e7a00840038719015638e40b5812b0eca3cd2095ce3900b63a1430c840d084a37540a8836702f21c9418e875b203d02ae01087191e7a02ac26a8f348157008438c80ab1e7902c602f8007066d008679e80211e6a02c476b8751062a3d2a058cf35016238e40958f4905d609bc180412b896222b43e49059108d02c60588f1b0ea220943c98f4b1ac2375427f805906f21abc258819b1e92032c7a140b185ce0b4c1378f491e961c3c71c8793007d008679e83bd07e202c471c812b1dae12cc1888f1b0042311c3d08f490e9a153a188c751090a0b547a4412b816238e479e83f1077a04ac78d80210a4a311c6ea8f4900aa100a095c02705a641247a48dd50962015403740b19e7a1d447a583f1077a0c4476b812b0042311c28d80b11e910c463a88f4b07e23cf41de81cb0daa008421c8c4721123d22180cf3500ba10fc2568f4a8163092c2148f4481570a1c1f880d900120ef430b85150162)) (q (ReplayFast.packedGroup 6 0x1aac2d782a6818717f406e84a5091e030c76042738bfa0374252848f04ca15646fc850d04e50b3e75782651bf90ade75982651c010a9e418835e85473b241328e1e853f37e4755826584ca0f62148c233040e07b2140c2810ca909ce291835e80ff004c0dd83e102b208ec110869705760ca41ca807f04c509be73884571cc504b6321812c81871aac06141679d423a6474e816701871acc061426d87760fac209417581b6422a03dc8210bda128c2678acd01b601ec2358c8b086e1afc0ba85650c3e134433783ee84d7108c0cc4267802e133a132c741208509667798dc11dce03b4776424b8eaa3eaa123c2d91b2d09162188f0a845f143c2a1422d9c1a16bc70242198b6216bc7dd4217865224120abc56102ad08361b1850f000507fe11981b504fa08720fac9ed0bce11b42b38291171507c67ca8d8d1e0e3f9c1168fd683cf09140da41dd8cf602a20edc5f3065a1b6c0eac57d0d4d05560aa85b10b663e920e8c05b0649072602b8542835b231c7f64181807208820b0c0591bd1056e4738dea82af3f442d78fc682ab3e142d78f8c826706945ba83990d9504466c48d2b1b1a363c3768d78821b077c03440f988e20a8a076c4110e7d033e0008a32817b17d40b040bb80ea04ca053c5670391025e26d802080eb01d4010409180d6056427b869080ab38e40458f3d00423c6c0068f2b0116022402a808b004217c40488f4b1d0a3cd428180970746375204bc43d085e0c7438c8748812301747428f4b09fe15cc1f88091215214640f083df002a0ce46b0884d1baa07a4076409189fe000c04887eb0faa00142bc83fe80ab025c02a803b1e69025e74288d31e8d022619d80890ea101567a584e11e6a015408083a30f2a025c1ac4055801a14946e780551e5e0c6c21480a71e51025e0208dd480a310fc04b4035802a10d43318243077601442eb853b06961b2a010c03503ce0082045c001005500d601a829f006a0032010c035004238e2015c00d1e55008601a800d1e560bfc01a802b07be0082015c035001a3cac015808b157e07d2015c035001a00ac1ee8f2a805712ac01a85fb0116034c1ea800d00560bbc792402b8be22f1c2fd86dd0956022c28c803501a602ec58f8b1d00563d241368aab14f218bc55340bb8bf60f542f882c905ce02ec0b5859481773b4c2208eda811700d40068f2b006a0e8c05d403581f2043401a80cf011606c4207805f0179043601a80f9019e022c72a40cf922e033a07cc0f901160f5a07cc08b1caa00d407c808113cd03e60458035122e0eac05ec7fd0002392a046c56d0aa1022e01a808d017a17f406e808b036206b477d89fd02ad022e01a808d017a245c000808b00d6056478984f7063a14743d585af1e1616dc088408d806a023417481710aba001406e8611092e07fc1b984cf04d5023601a80f9011a02f40d883fb0faa3ffc1998fca811b02f401a8001097202341f8843f1072114c3e4908f021a1b7425c80ef00022f8c0b5882f15362a5c164862f04ca028454c81f30c3611fa086c00108a612e407780dd06560604371816b105e2a6c54b82c90c5e028454c89b1127611fa046c035011a03e405e84b90bfa037402d8fcd1d5a160427a85870c8200c4419883d075a3ef41c082b10d09023605e803501ba023207cc5990069033e00082d2817b043401a80cf017a03740008fa90c2215742c582e908d207fc23d82b702a902f601a80cf017a00047d585b3000205ac02e80dd0c620c740b8815d05920ab420c84ab030e29cc2478fa71d3e115c07c854b1f3102f605e810d806a00040458eee819f06c401a40bd806a00042cc8f86811b12e404640af80be02662808602811b130c137408b81b2009c1738273011615fc3a482a7011a08840ad81d481170b9c01381dd03b609cc37d82f9117a118201ac0350132022c72e83bd03ce029c05781cb017902be197899b00b602bc782408b806a022c03180bd940e00c2046c2e7004e036404640af8cce12e47f1408b806a02641de81d1011602ae38b80ab021a36b2055c05b0e2e00c2046c46106260be201ac03507da02640f3808d015602f41e0850f03e2103c05780ce83e30cbc4cd81f109aa38ba0f8c3e71cad033e72b88eb1cb102f620183d70bc6395a055c05b01560f9c06740ab80b60cbc4cd83e7017a0c7a046c099006a079c00881d10a72149401e808c81070de480a8274806b079c04c80350156020c736858720d60862041c099006a02ac041858720d6092a041c099006a02ac2c3906b03e2020c30385e283e32cdc10684b1083e07c2106c4b1083e37ec22d8055202a3f24471831083e3085c01840ab8b0e41ac1de80ab01162cdc24e808d811a07c471883ab038507c60f881c3006201546e541f1877a0e1c02a80030f4202f62598f10811b08bc1de808b041900d604c808d017a07c47368d9d048e020c14d83590062222c01a8fc0848f36747f8824711da37fa0f8c09903e2092e20785e283e312c438040bd865e266c0f880bd00b6017c72b40bd89f202f20f8c4b107ce016c02f87671a7e0d1c728408d81320ef40e8808b079e07c473683bd1b3a092c0188055006a0232125c3bd073a0e1a117c3ab0905083646f824b0006015416f87aa83e3237c241800301c30eac02a82de813302640708e4a83a31d4421d828703a103861ee809903e2) (ReplayFast.packedGroup 6 0x1cac03883590fd20d7c3fc83552012066420d840d138201a40ef81ef055a01e423e807d00fe2954777407f9f463eb41668fb080fb0d8c39581c3058e418c3f7407989ee114420540719c0e02a48318eb91d763ad4712809f1cf501062fb80788033270401683ed001e00f402083df0032081400d81bb099a01c42fb82630c760ca41ba80798cb609cc15240718a1e01c4018808d02ae14ac0aa83af05a21d3446e4071841a086404681570a5605547ef809f1fa501060b3820504e203e200cc16704e20e5400783df0032407404780b5035e0dc4112402d802e00b201bc27102be0882016c03700e209c44e081bb03320a3c2068227046600b462380c3022e0ca4112824d072a0f7402080d905461cd2020c07f05be0eac0708245037a0252016c28f037601e410d804101b2409c0788749001600a4016817f02a500b614787b3052606441bd802c808301e41268041051e089c0cc840d0f6627040dd807d071e28ec5ce826102a6091416f83ab01c209cc0de865b012b06340f5407d80820a3c03c821b0466089c0cc840d04e227040dd8191022e06dc0ef830b054a17dc13180cf0155010603c824d0f6627040dd807d071e28ec5ce837b04c2054c139865b005a010406c827e80830d54804900700d201040f48553006101061ac804105a2101469b40419a6601046a0407d849a0a3c0c8810d036d01e61478233044e066420687b304e2270400d82250652045c15d81b70cfa077c18b831900fa025403c80ab019e091416f83ab037a12ec0f540ab8496091416f87c709661c942b1878315f6418c762407980360a3c1198271044a0ca408b82bb036e19f418b8095138201e406789e700610256088828e80f31ecc112828f046609c41948117057619f40db831900fa270403c807f806201fc02d8a3e80ff070c2f1805b1c6101f65d3865a80f30a3c1198271044a0ca408b82bb036e0d8c0ef819900f227040918009042202ac00180571be60d146e04071806e270400b807f1012216c5bd81df057e01c4103811702260ca410f4071802e01fc42d880903762bb413e860705120e440ef8b7b00e201f4164809501b240a40c2827e812b03d40184071802e01fc42d81bb10122bb41c8827d0c0e0a245bd807103be01f4164808f012a036481481850542043a04ac183006202cc287408f88ca112a03fc2330472005c04780c3022e038c00b808f018601fa047c2390036005c36481bb012a07bc0a981df100a0e3c18b8319061604440478113849a181c0344111846608e400b80d9124a002c8148029030a2fd4089408f8c0e0d8c3708183011e000c07ac50f004a048a047c60700fa0d643f484cd0cb602ac1298259082a11f4047834501ea07843028fce812b08e411982bb022e0254071c261045d02ae10085e31e21025615d807f846608e407c407189e604c201bc9c100fe09c400d8017051e08cc01b80c3022e0ca41128395015500de00d8199081a0a3c113809500e207bc0ef8037044a093403481bf045a02fc3c1403780360664206828f044e025403881bb002e054c1c781ef061601e410d80370152033c05540a99f2e3e441e58f94806f089c38b8363006e036481381d1078900de38b8037001200c409181d0806f1c5c1de809505fa00dc0f88fdb07963f4a038c01b051e08cc1138199081a09c415d81170652089412680390e2e0d8c237872b1c0601c472d40959b1a36241e58d8e805b163c2c08299001600b40ca84f3022501fe05480951382006c1ee807e812b270400d80a9002e06ec07181ef10b6054c0ef8805044e0e3c0b080950306181c106817700d1038e0dd82bb022220240718aec845f143c29641619f023e447ca8de90dda3e5a03fc16100fd044630382bf0576006c11382330222045c194829f0eba11ba0b0c1611f01057e11980f982be045a054c9c1002e02a41f280c304d207bc42d82070472045c39a80f9001208ba07cc32903be181c07c426981520f9413482b685470afc00b80c30466209c08b832905c60a8c15542b7802e0adc150800a856f0afc0548017018606ec1198827022e1b64151ca3709f909a600480d9045f0ef42258607088e08ba054c017003606ec05483e103de054c0ef8805071e181c13480690012036412680310246143a054c01b057e0aec4e0860704d20a5401880a90a1d0a7e14f8e0284d3362c7ea803786aa40541b1870d0e4207a456983c3077200dc16484ab0dfe046c07a8e5d04d23c1214fcfb31fae3f6c3768fd284e713c435c41a18aca13b43668c8282cf0aec5bc40c38576082c0db407f9f2e131c7c8401b8362030c00b80d1055a17f406e84a5091e006c03f8001034209cc0aa81671f5e3a846f88f891f42410c02b850508220bca0b3c001034217f406e84a5091e05540b3835f0e7a1fe4821860f1bea1aac6f641a18bfa03740d084a4818706c42fe801701ba129406181a180d603040d040df895e160406f859b16e9030e00b80d1055a17f406e84a5091e006c03f827301860a8c2fe80dd094a123c16785b3053e36ec76184110aee0e9a14fc05f094a123c13285691c29030e139801701a20ab403f80c31d8e17f400b80dd094a123c06882ad056e017c13982650ad23862139c01701a2006c2fe823d0b0204dc1c289ed01be167423640c38bfa0374252848f054e09cc061829e854f))) (q (q (ReplayFast.packedGroup 6 0x8f44ee80ee805b012c303800f801e00b44e08156805b012c0468106801f00b4007808d1acd00b601682fb00dd00b6007808d009608c2007c02d009601d405b806703f621cc00781b7012e0c2412f8076816f0fd411e822104460cd405b868903f206cc16281f4816f08f44e18b8a80cf012c123402d811a012c0ac80670652048c10a82310a7a08f40d981ed0059023600c806e81070c0c111407f89de3f52037c0b700fe012c03783ab020a34fa037c06f0b5e048c05b807f00aa016c277808d020a04040418d70811b365c1f68fe880df048c03f804b01e2012c03f8e6f016e04bc03787170b32012c0938d9e80df012c0978ff700fe39bc02d8123016e0154037855509de10c404680cb1fe504be0258d9f020a02da093c001009603340ba82448247012c0ab80b7020f08c40828d6681e301747d540b780fe01540258157079a103c02d804b01de0fb427780f0815b288c7c6407f82ae012c083807f1b3e0b646b08d671b2e028c69780cf1ae202b46c5815900d60c7427b843d1a9902b602b8209083a1fdc6ce8c471b2101b60a8805706d205e4391816900da02dc056410781de01fe03f8824815f08840938222813f0abc111822504820e5201cc2af044a00e4154407f81ba001c025807f0e2e12a40e5407f80fe425c2c4802b0b06055c06c804b015e0f344fe80f10fee13bc3f4805f013e3e1a078c85d1f7902be06c80dd000e012c0788417050e0b7c122805700de151203fc0d901ba001c0ab804b00fe02bc08380f1025e048c2548244825f012c04681051fe9048e06c80dd0012001c1c9824d044a202c194812309521cea083c0dd01b201fc0578007009612a438b40f1895208c2057c04b039627f40258607015e3f2c7e684b50a0609dc4cc86ae815f02bc294407f80fe03be02581071afd01fe06e8d8b0096033c16c8d9d1b2e155c6b8404b809605ac02582b507ea05fa025c07f0222012c6b3832f0222245448b8f651d2637841118227001e066403e840d09ee09b424790630d824192025c04b00fe044448d8ee2809703c403f80ef06fe0444197804b03621d447b284170316378408c8f52809703c45ce804a81e31d9c03f811101e20cbc2fd84170d420d5c24a4111803200ea078c07f01e2041629c81d3022103c603f81051ab204bc2118cb11aca13dc060823501e101fe0b9817702e60fd403f817f83020e6a03fc17303f201fc0bf833f0509060619385a882ff21cc4e0809680ff05cc0bf83f504be0294110823d00fe0a145b7822b16f105fe0b981778032057c17d8d6682e7059c0b9816b02be3c54197859703621d9c7468dd9033a3d641138f5d10ce0ac4249877682e705ac0af816182c23c6a0b5c1b100e9059e024802b000202220b0c0490b2e378419781b1033a3a4c7b281cf1eed057e4ce8f7280c31bf460480610ed9055e03a802101ba04220aac019001901760aa815302ae01747e6415782a6017c72c4155828600c20a9c143016a0f7c09080cf080a350a0a1c15302863b1a0a9c3dd016a0f7c09e414382a60f740a18fcd12ee02d408083ab0a1606b20a9c3df02860f740008589016a0f440a98fc31b0a3eec7e882b909de3c0406c904913dd054e1e480b507be0f74396841707b60f242c480010e2e0b7c2058407019e13dc1d9853107561e3414181971b45050e1ee80b50686217209ec1e503c63652095c05f0b622392094c30507ee144a089c28f0332089c206806882230044254410d80323c9c0248f9c80fb089413d84250842108c5cc84c5101e2e6c4d185cd00fa098a07cc451080d03d624787c11eb90336396812f008604d424c40a38dca0f4c21585dd166214cc580812b019a028a078cd47074235a2071c38914f604ac36283d281c308a403440c98f72031681e809c81873adc7f085ab1b1502d600c8f4a816700647a340ab83820ed4221409d83ca027419e40a9a10609d2032ccb106ba311c032409f884e3f3204ac0190055023e1b58901038102362d78ffe80fb066420d807d02e6122c209407d8bd6066420d8017074a01f41628128810f0e5405a407d80fa08cc3b781b480fb01f403fc23903b901f60c081b880f32f74360906280e3124c190406980ae141c83140478bf200041dd84a508d6322c06d8437008e083a00cc019020a01a2022c5fb04e241ac19781d5008a2e74371406980320cbc1388069058604f41bb90ab000e0dd40ff86e7154501a600c85fb04e20cbc0ea80690dc60064022906a80d30df48554045865e17ec1388767215607540ed81910a81010600981e6807b0b0c51889e50b06184a00cc1bb003217c4161858104e200dc11e814303da082c1864037858617c401b8045000e2a8c0dc85a1139500de16185f1007a00dc00382f7027a010432380c9010e188201bc2c30be200da022c291058617c417b813d06520c8c08b8a650cee021c0644041858604f417b85f110ee021c36685650f4d00f616185f10286003c1028167037208e44e5811703420ca4172867e806f216c0f781530632272a016c2bb050227b200dc271047a088412d8395057606cc1058143018a011423682488033006400b84d8803300b400c820502ce09c408b83290446089c01b8b9d14760e54007803d049a006c3d983df07da01044e080690e2e0eac070824502d601bc3ef8fa880d3066420689c106c6) (ReplayFast.packedGroup 6 0x45c532845c807f010401f8e408083005c2fe90b8807f003c00c80550bfa03741a68d3e8063037453983510956007415683a9034d007606e80f302b9005e2fe80dd002e390400e8025801e006402a834d06be031469e401d801e007400b8e41003201542fe80dd028e39ac1af903d039a0274713401d801e005c720801900aa07941ac80bf006236bc02f80811ca1005e06e802500420b5c00b858b05d211a200bc021002e034415f82ad01ba17f4252848f008e39ac15a8001009600fc17382e103ee010400e804c8097003c096403f801e008400b80d101ba17f42528171056a0524668848f055a011c735802504de0a9c1af804b007e397a026c00f0042005c06880dd0bfa1294668848f055a00040238e6b004a09bc153835f06aa40540258e5f01be01cc1dc404b801e1fe439e89d51a8238a43df80eb09560454718404786da008200ec2b503f6007403089dc805b003c3fe402980be006a012c00f114e245c72a40238032012402a401b8062003e011802d0096003c1f8802500460584007802500523d4c0238f6500363b8c0258023052e27ec6f08f7900b20262025c00f004a01b414e4047800200a40128f53004600b601f8156805300b40148023008e055a016c029001e008c016809302ae0fd41fe838b047a099c09b89270fb211b44f6402d805211dc03a803f004500a60078025053a008c2cb8029001e009400d802d00b204a4771402d804a3782014c00f004a0a740128062801f003c01180290ea206c41434029801e00b4007802902ae009400d80231eca04047a9851b1dc500a60078023033e00fc014400f8046012c0078025079a00fe15a803f07ea085a025c00f004a055c1e6400f801e055c0078023008f0ad4197803e801f011c00d80251dbe003c746811d0046165c1fe8dd90a6a0f640a882ad0d69011e00d80251dbe003c746811d00463c542cb8dd907b205443a080e701d20ac407a403f87ea21b44b7889480530094011826b1e350096012802900be012a012c047004a00a4024803f1d65011e012803f140500960148025001e1e94841827500450096014804b004a06ec01180a30119009601480230376038c01289e700950096014801b0046003c017802514f611240238b0f10b20894111824d044e01da014c01900aa00a401d80cf012900fe00c803f00aa008c01580f7005200fe026803f001e006c01187a5020202a4777404d801e078c3d2871f16d900fe045804d0b6601bc01f8049039613547d5408b8092006c4fe404d8092006c4fe804d00de003c08e87a500961d2c3f48049015a12cc09f80fa80df00fc02481cb0092006c4fe800f03c601240a185b305720cc47e5404d807e01240e5403f801e078c01f808f004605b404b403f809200b6011819b06ba013401f4029803200b41ea401b9236006a013c0490055006e045802700360f32013c157004e005c0fe8029004601bc216800f005e0e1424083fd124e0d4c0fb83ef05da1bca014c02300360004014891b01160f3403a87d905fe05f4240823d124e18544f6408b8036008c037891b086a025c00c804b07a901be03783bb002a001c4ca801b01161d441e683d50096025e02f8998811701bc4ca815680df006c011806f12360f3409b815680df123c00d801900de01240458f3d0ea63cd2037c019091e006c03781cb07aa1d4c04b84a70096006c011805705d637ea04bc097009501be03781bb004600042518a75014a052c2c740a58936127c01185e1028901be0b185810bf6006400d848f00de025c052804b1411029600c84670096034a04bc019004600d402b805f0036008c7008df70d7637446fe8503074101be0118019001e184c2eb822700de115402f80570036008c1218dfa80df006c1ea403f804632c40cd81d910fe0d741f481328037246c011801b032604d4254401b8046040401180cd0046246c007802f00de001c04f803f003632c427b8065084600ac16d838f000a01b405183830aca09542658b25051a0c7408d80a50762025a052cde1087a3a4a04bc00f00321e94015408d80ae37ba03bc77d001d01be011842301f203342b3838280db008c05b815680970944007404791ea008e028802300da011c02582791ea6245c7b2891b0c2e3b8c08c8de080db012c0238023091a0cbc3b385251d2612540898de080c706c47b2404b809601460ab804f87ea09c415a804e809708c4023c04b001e008c02387a5003200ec05f808105bd012e025800f0046011c3d2801900761c5c104805b0756033c125404b801e008c02387a5003200ec38b82090a3a015c1d5861705bd011e00c802300761e52011c05100de012c0af80470806008c12f80a51382088418e84eb044e01b47564047811a01dc03180510c0e012c0af806f002e2c140f78bcb09d60ab4023848f04ca3ab203bc08d00b601dc12780510096057c33384f909623bec0c7829a811b01bc025815f07ea0144303800f03be07e40c08915032e13aa03bc04b02be0144037800f137e100c4e084eb0172116c38e854c80a3181c037807700a208841118b1b06de07dc404405180de01dc2d8800f0476384c04680a5073608942b881f9049a1284028824e811b0cbc30340778096057a037c04b02ae057a025c607005b00640b3400f805a003c025808d0799019e6fa80011c1900b60078157005a)) (q (ReplayFast.packedGroup 6 0x1141f68d50808b002401080d9006a00fc04a8dca807700dc01a800900420364003803b1dd603d477b8417007e371a01ec03500660024024802101b2001c05b80f50a063c0201dc03301f6002201bc02101b20024019804707be355201ac02101b22692004c021001203744fb8007006a03d436b403581b20024010841700de36fa019c0350032008400480d904ae00cc7ad8417022636fa019c0350032008400483fd0066095c138850101723ddc2f88036806b008438c40338042002406c80dd1dc20064431402181ba008401a80191e7a00ec01a80330042037420b8520807700cc01d853f0066008406e803d0036105c02b8de8807b00cc01a802101ba105c01f8e06807700cc01a802101ba105c1ee81d100da03347234035801200d2019c009004200cc00c80dd07fa3d8c7ad80d9013a00642088068806700240198035804203747b240338042037479e8fb50042037402f80331b163adc0f1805280670fb406e8021006603ec7d9403380be008406e807e804300cc01d8021006a0cbc855876720d617c400480d901ba001c14387c3102212542e6838d072e1bc4350865105e100d601a8009007900ce01980350012037401482871eb500ce01a8009006600f60588f5a8067008401980071022251428180210be200d4004808d016e0fec2478e410c4e31ec14a82b2806700d4010800900763c6c0038e971eea00cc7ad84171022379420680e0806700d4004803b1e363dd474b8501025637940198d6b07be13547ab403b804217c400483fd04e200de01d80370b0100ee0038aa320d642ac1978377038a00f4092403581ba006401a803b0056022405a403b809200ec01a800701f603d40478fc307ba3e3201dc035003200ec20b8153012e006c02b8df4806b006434180350056015405880cf1e6900d601085f1006a105c022864d066201bc031815b0119011601a841701f6026c00d80571c220f740318df2806b008401a83dd0d62001c07a80630096068c7c5403581f6001c07a8fbc80430024003806700f6021c03b802100123ddc01a8f6d01163c64249841703320a3c0228ddd081a089c03c8f708117124c00482b101163d6c20b8ddd0eee215a045c49309ad00d60048f7701ba001c14384d9006a3d6c78c81cf1bb901de033807b00123ddc04383e507ba124c004808b00ee311c7aa408b8012210c26a80e320b23d6c1ec8c4711b6378a043c0091d220f747458c4701c63a5203dc00701ea021c03d801900ce3cd402480a10272078c0458d8507da3f0a050cfbf07ba023c7c4409b8346012a043c07b000e03d475640358b2e00d203dc019007601ec20b80dd00ce021c75f8db90a06015c3f68466810f0f74623804b011e068c751407b80f6019c04383dd1fdd021e03380870bee19340478f9a810f012c04781a31f5901f60668e6a80f7105c033807b0bee193419880b9011e140c086407b803200ec249804b017202b405f8503096a3882033c00700ce01ec03e80190096023407a8087082e239c05f8dd4810f023431180191e6a079407781cd1d6101f603d80070012037407a8f5b050e3a4c0549059092602e457e8bdd09ee3dfc20490ab065e035a03dc08f00f6002400383311d1602a407a8493017241647ad8bdd09ee3d5c2048767065e01f203dc019066203ec015406780123ddc07d80b280130374004807507ea0ad42008271022e0ca4170825d089e0a940d5821c8067017c003811d06f2026c38e840d0776123c019814f01fd018e259850301e5010e1158526804303d47ad401d803a1a0c01080bd00cd008603180210582128c0c3801d0d0617bc4d980e50d9a010c1db406780c6128c0f983f901ba00743418001075a145c24382f480c706243588021057a128c0f984f7030e12ac06e82cb07f20074341847b00021344098819b00ce05c4087831d02d2018c013814d218e0d9a033c02108f6128c0c386b103e6000426882bd003a1a0c0cd80dd05960b04085851700021d8c043850f0035009e02f80571bcd008625181870bde189c31280a1014e139c425830f0c920f9433f401d8bde128c000801d004e0374244826700420624268402188c60082013c01d004e128c06d876b0c96066c1d6401d803a3dec013c3f9004d00c602d801a804f009c00a8140804f000403d80070ea100760008019004e0064251800108ee00c47528f2f033603741fc81f3003a0b2c6bb84f7055a019c0f1810305920342081c171063a10f2068c01910463cba018c03101a20fb46cf4031816a0fe409e803081a302d40f1803080d33b84747805706f201a438e82270c7a35941ef8f5109ea03447a840ff823a28f41b2409d9382376a007c00f0139032600780c881f7003c22c40b1801e02c207ac00f03c103ce00782ee81e3003c07f40ef801e0d12075c00f060d03a6007820281cf003c1a640e3801e178a06fc00f11d5034e00787b881a3003c3d540cd801e101204dc00f013503160078c6c8173003c08140b7801e1052056c00f077d02a60078360814b003c1ad4099801e1a4a04bc00f03850256007848281270004066408f801e0802046c00f06c5022e00782dc805b015c0164077801e169a037c057003501b6007854280c7003c3df4061801e0d5202cd03d009b003c1af404b801e0d62023c00f024100fe00781c8802f005c1f6803e8083) (q (ReplayFast.packedGroup 6 0x2c000800507be004c00c8035000600fc00780091e6a02d427f80b9000e02ca004c013001a00440f280090072006a004c01309fe002402380071b350046009801109fe011c05c80071b25004601f80391b29003e0058001000a002c01980150002004c00c8003007e003c79a80b51e8a15246ea400f806600541ef8013000600a401c808d1af634a46be86230a6d00161ee8004801b00e46bf40058026008c281803507be00142f88020800b02e403e40018006002c0008013003200d479e80050be20f7c01c83dd000202ec0048d8c800b00040068033002a0174009803500323cf401f8519037604ec109800f00be00146c78d2b0176141407e4005800a004a007c0011f6637dc0f2805701090036000801300323cf40068a07003a0f7472d400d8002006479e805b07ba01fa005c001002600fc008800d001617c4001800f140e117c3ea80170002397200bc001066d003e009801900aa00440188017001e394401f8e59003e037c72b401f802600fc72c80190196009200bc013003201540188011007e03c41458e6f1cda0c540078e2f019601ca005c00d002e00d400080110026006402a801f0562002c025808d019a117c0388e4e803f00c473540178022004c2ec808c801b003400980170021003602e801f0bee004c00880190c9a00340078d90804b018c71640218096075c012401b807e367a00bc047002d004600980190056006c0178003004e00440108f868023000c7c380130036009c008804f00960fb42fb888b010e392200dc0030072006c02f8d6c804f00047c94021803e012c010888b1a75008600880f4803f007c000805d1b15007e001801f004201740718d6c8043007c145805d007e00846a48d771a4e13fc05c8d73000e03b46b7402180a635c200fc05d000635d46c1803f1b4a13fc6a780b91b42001c6cc854909aa34cc03b8d568003012c4488000803b13bc00940018006000200bc1550025000600080130032003400b8d7f00260044027804c801f004c0468623001d005e01b8012800300040018017004e006a00bc0010006004c00c8f230bfa005c0378d6c802f0144009400583c60212001c0130032000c002810100550016001800b013e0e5c009803501ee005c0dd80a30222024c0828cb10e5a108c254803b09ee031c21c800506ba01140d2822700823e9c1f4859b17ea0ee42c087c90f9a423c82c883b0e1a007418e843d21321f44704401d806a004c0018017008a089c0208b2500d23fec7f0816f1e1d005e001800b01ee004c0888ba700ca1cb4222842319421ac43d48ba50d16174c27284f1046e1e6c021865a8017002c001801d0075002e005801302221274001400b8202000e0098019002e09e402a801f002e000413c80130222054c1d1800b13ce0c6c27780030ef21fac0618bdd07ba1fb200fc01704f2005c00f8013037617c409d85b902ca17c40428012803f0f7c00b400b803e00440054017802e004c00c802b0042004c023805d1ae1008600b80311c95005e0098019001a0ef401e8021005a019c703806b02b213dc18e804900ba05ec1f680170a3a0d043fb8dc68093004c00c800d00260444052804710a634c469a80911a59008601e802d003a00840098019001a007403a806d1a5601740e8403d807a00b40248035002600640068095077a0164030806701f6383a033cb330c2e1c4a030c0130562124c1e3807100d901660098111188e105c70e88c51c41012600980cd007a00d40098019001a004c07d809500da011c0258049188e3fac15880708093366402e8e66807b11dc010802d007a004c00c800d01f6025403680a920b2029442980d3207a17c4033831d08ee00840098503019a2f7404c848f0d5203043138c7b055a06a40d3822703be08840578b230aa60fcc6d9403d8026044470d4035806a3af400980191d0a012401e80591d8e3b1406980a900c240f482c90090ab6353451083e31d3d016601a8c471d7900f601e8eb680a3014c026c0cd002d00f6009804d007a3532026c03507da3af201ec04d207a006474281e3069203aa01cc047002500de2fe806e806b004c00c80fb1d09004e00d803d02ae00f41fa803510e600dc0098b0507c201ec0058669038e045c194823e806f00f401b80830a1d00d615a803c800f17c401c838f073e0e5c01a82bd00f2001c18e830f0d52189424780c480830164433403d811a00dc26f8f5a806f00f40408036807b01440208f77009602a442a8051006e245c7bd803d017e02446ef4041803a00da010c03f0041001e00380408073001c01c4025800e0092007c007001d021e00380c8810b001c0554083800e042203dc007162d01e6003845c80ef001c3c94075800e03a2037c00701cd01a6003808480cf001c3a4405d800e2092029c00718dd013e003901c8017001c005403d807a01440498f64808b020c204403f800e1d4201ec477006f00dc0278074806f105c01b403b800e17c43a88101084632c41c185670a5e1b1407c8c7b007100de0378de08047008c02e4035800e31da019c0072065008683384250b5a0e0a004c11f0099001e01a80330012012401080d9000e00ec022803701c603d401e803f00a6278c24784931b863bf416a80d4806f011401b80350042001c07a8a2c80a700844fc4045806e002401d8c470066008406c8047082e) (ReplayFast.packedGroup 0 0xb07ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33343 : (runProg 6 (evenMask 217) (s33343,get4 s33343 0) p33343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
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
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h50 h51 h55 h57 h69 h74 h77 h85 h89 h98 h100 h111 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33343 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,Z5066,Z1023,Z1023⟩,⟨Z1897,Z6048,Z1897,Z1897⟩,⟨Z2958,Z7015,Z2958,Z2958⟩⟩,⟨⟨(R Z295 u69 69),Z3995,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1236 96),Z5259,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2113,Z6268,Z2113,Z2113⟩,⟨Z3104,(R Z7202 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z541,Z4333,Z541,Z541⟩,⟨(R u32 Z1426 32),Z5576,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u13 Z2313 13),(R (R Z6660 u55 55) u119 119),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3322,Z7376,Z3322,Z3322⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z4751,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R u32 Z1628 32),Z5827,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6860,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3503,Z7769,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5122,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1955 98),(R Z6104 u74 74),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2994 u114 114),Z7036,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z334,Z4087,Z334,Z334⟩,⟨(R u89 Z1299 89),Z5298,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2168,Z6380,Z2168,Z2168⟩,⟨(R Z3153 u117 117),(R Z7262 u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z580,Z4415,Z580,Z580⟩,⟨(R (R Z1488 u21 21) u25 25),Z5658,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2351 48),Z6710,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3359,Z7500,Z3359,Z3359⟩⟩,⟨⟨Z894,Z4793,Z894,Z894⟩,⟨(R u96 Z1653 96),Z5863,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2663,Z6881,Z2663,Z2663⟩,⟨Z3564,Z7788,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨(R u85 Z1130 85),Z5173,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1999,Z6164,Z1999,Z1999⟩,⟨Z3030,(R (R Z7103 u55 55) u119 119),Z3030,Z3030⟩⟩,⟨⟨Z366,Z4155,Z366,Z366⟩,⟨(R u89 Z1340 89),Z5389,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2224,Z6574,Z2224,Z2224⟩,⟨Z3191,(R (R (R Z7283 u55 55) u74 74) u119 119),Z3191,Z3191⟩⟩,⟨⟨(R u13 Z634 13),Z4607,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1533 32),Z5697,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2390 112),Z6746,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3417,Z7551,Z3417,Z3417⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4910,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5943,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z2754,Z6923,Z2754,Z2754⟩,⟨Z3620,Z7806,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u85 Z1188 85),Z5211,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2050 48),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,(R (R Z7159 u55 55) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z472,Z4209,Z472,Z472⟩,⟨(R u89 Z1397 89),Z5524,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2266 u36 36),Z6604,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R Z3261 u111 111) u119 119),Z7325,(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4681,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1577 32),Z5746,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2468 48),(R (R Z6802 u55 55) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3447,Z7611,Z3447,Z3447⟩⟩,⟨⟨Z991,Z5001,Z991,Z991⟩,⟨(R u100 Z1853 100),Z6006,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2878,(R (R Z6967 u55 55) u119 119),Z2878,Z2878⟩,⟨Z3697,(R (R Z7827 u55 55) u119 119),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,Z5070,Z1029,Z1029⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6074,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7019,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z299,Z4023,Z299,Z299⟩,⟨(R u96 Z1244 96),Z5263,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2133 u97 97),(R (R Z6278 u55 55) u119 119),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3109,(R Z7214 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z548,Z4355,Z548,Z548⟩,⟨(R u96 Z1440 96),Z5583,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,Z6672,Z2326,Z2326⟩,⟨Z3326,(R (R Z7384 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z777,Z4760,Z777,Z777⟩,⟨(R u32 Z1638 32),Z5836,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2615 113),Z6864,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3510,Z7773,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5137,Z1114,Z1114⟩,⟨Z1959,Z6114,Z1959,Z1959⟩,⟨(R Z2998 u114 114),(R Z7051 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z345,Z4103,Z345,Z345⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5305,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R Z2185 u74 74),Z6390,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3158,(R Z7266 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z591,Z4461,Z591,Z591⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5680,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2362 48),Z6723,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,Z7534,Z3378,Z3378⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4846,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),Z5867,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u100 Z2673 100),Z6892,(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3575,(R (R Z7792 u55 55) u119 119),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3862,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1138,Z5183,Z1138,Z1138⟩,⟨Z2016,(R Z6178 u74 74),Z2016,Z2016⟩,⟨Z3035,Z7139,Z3035,Z3035⟩⟩,⟨⟨Z378,Z4167,Z378,Z378⟩,⟨Z1360,Z5410,Z1360,Z1360⟩,⟨Z2235,Z6582,Z2235,Z2235⟩,⟨Z3206,(R Z7291 u74 74),Z3206,Z3206⟩⟩,⟨⟨(R u13 Z642 13),Z4617,(R u13 Z642 13),(R u13 Z642 13)⟩,⟨(R u96 Z1547 96),Z5704,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),(R Z6755 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3427,(R (R Z7562 u55 55) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z969,Z4924,Z969,Z969⟩,⟨(R u100 Z1797 100),Z5958,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2775,(R (R Z6928 u55 55) u119 119),Z2775,Z2775⟩,⟨Z3647,(R (R Z7812 u55 55) u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z263,Z3882,Z263,Z263⟩,⟨(R u32 Z1206 32),Z5229,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),(R Z6228 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,Z7166,Z3075,Z3075⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4229,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1401 89),Z5537,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2275 112),Z6622,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7363,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z724,Z4701,Z724,Z724⟩,⟨(R u32 Z1581 32),Z5795,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2479 112),Z6815,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,Z7616,Z3456,Z3456⟩⟩,⟨⟨Z999,Z5042,Z999,Z999⟩,⟨(R u100 (R u98 Z1858 98) 100),(R (R Z6016 u55 55) u119 119),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2892,Z7002,Z2892,Z2892⟩,⟨Z3704,(R (R Z7833 u55 55) u119 119),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3774,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1037,Z5083,Z1037,Z1037⟩,⟨Z1934,Z6084,Z1934,Z1934⟩,⟨Z2976,Z7025,Z2976,Z2976⟩⟩,⟨⟨Z309,Z4041,Z309,Z309⟩,⟨(R u89 Z1283 89),Z5267,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2139,Z6288,Z2139,Z2139⟩,⟨Z3121,(R Z7221 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z560,Z4375,Z560,Z560⟩,⟨(R u96 Z1450 96),Z5592,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2342 u111 111),Z6686,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3333,(R (R Z7393 u55 55) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4772,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z5845,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2628,(R (R Z6870 u55 55) u119 119),Z2628,Z2628⟩,⟨Z3528,Z7777,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z158,Z3847,Z158,Z158⟩,⟨Z1121,Z5143,Z1121,Z1121⟩,⟨(R u98 Z1967 98),Z6134,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z3009,Z7066,Z3009,Z3009⟩⟩,⟨⟨(R Z349 u69 69),Z4119,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1327,Z5332,Z1327,Z1327⟩,⟨Z2203,Z6428,Z2203,Z2203⟩,⟨Z3177,(R Z7270 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R Z617 u74 74),Z4501,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1519,Z5685,Z1519,Z1519⟩,⟨(R u112 Z2376 112),Z6728,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3392,Z7539,Z3392,Z3392⟩⟩,⟨⟨Z926,Z4877,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5872,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2687 49),(R (R Z6897 u55 55) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3595,Z7796,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3868,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1165,Z5189,Z1165,Z1165⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6200 u74 74),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3043,Z7146,Z3043,Z3043⟩⟩,⟨⟨Z401,Z4179,Z401,Z401⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨(R Z2240 u111 111),Z6592,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3211,Z7313,Z3211,Z3211⟩⟩,⟨⟨(R u13 Z676 13),Z4639,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1557 96),Z5727,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),Z6770,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,Z7598,Z3433,Z3433⟩⟩,⟨⟨Z980,Z4940,Z980,Z980⟩,⟨(R u100 Z1801 100),Z5966,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6951,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3665,Z7817,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3975,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1215 32),Z5241,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6239,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3081,Z7172,Z3081,Z3081⟩⟩,⟨⟨Z518,Z4245,Z518,Z518⟩,⟨Z1411,Z5561,Z1411,Z1411⟩,⟨(R u112 (R u100 Z2285 100) 112),(R (R Z6638 u55 55) u119 119),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7368,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u13 Z738 13),Z4715,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u96 Z1601 96),Z5809,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2483 112),(R (R Z6852 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3488,Z7622,Z3488,Z3488⟩⟩,⟨⟨Z1012,Z5054,Z1012,Z1012⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7006,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,⟨Z3715,(R (R Z7838 u55 55) u119 119),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1041,Z5100,Z1041,Z1041⟩,⟨(R Z1950 u34 34),Z6094,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2985,Z7030,Z2985,Z2985⟩⟩,⟨⟨(R Z326 u3 3),Z4053,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 Z1290 89),Z5289,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R Z2162 u34 34),Z6351,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3138,(R Z7257 u74 74),Z3138,Z3138⟩⟩,⟨⟨Z564,Z4399,Z564,Z564⟩,⟨(R u96 Z1457 96),Z5638,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2347 u77 77) u111 111),(R (R Z6698 u55 55) u119 119),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3341,Z7495,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4780,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z5856,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),Z6876,(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3538,(R (R Z7783 u55 55) u119 119),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,⟨(R u85 Z1126 85),Z5147,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1977,Z6150,Z1977,Z1977⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7091 u55 55) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z354,Z4131,Z354,Z354⟩,⟨Z1333,Z5358,Z1333,Z1333⟩,⟨Z2209,Z6440,Z2209,Z2209⟩,⟨Z3182,(R Z7275 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u13 Z627 13),Z4545,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u32 Z1523 32),Z5693,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2386 112),Z6734,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,Z7544,Z3397,Z3397⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4892,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u98 Z1756 98),Z5930,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2743,(R Z6911 u74 74),Z2743,Z2743⟩,⟨Z3616,Z7801,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3874,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1175 85),Z5197,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2038 48),(R Z6208 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3047,Z7151,Z3047,Z3047⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4187,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1388 89),Z5501,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2249 48),Z6600,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3236 u55 55),Z7317,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u13 Z680 13),Z4665,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1561 96),Z5742,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2461 48),Z6793,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3439,Z7605,Z3439,Z3439⟩⟩,⟨⟨(R Z985 u81 81),Z4985,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5980,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R Z2862 u55 55),Z6963,(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3674,Z7821,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z289,Z3983,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5253,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6258,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3099,(R Z7180 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4293,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5565,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u13 Z2308 13),Z6650,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3318,Z7372,Z3318,Z3318⟩⟩,⟨⟨Z742,Z4729,Z742,Z742⟩,⟨(R u96 Z1605 96),Z5823,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2500 49),Z6856,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3495,(R (R Z7628 u55 55) u119 119),Z3495,Z3495⟩⟩,⟨⟨Z1017,Z5060,Z1017,Z1017⟩,⟨Z1886,(R Z6036 u74 74),Z1886,Z1886⟩,⟨(R u113 Z2936 113),Z7011,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3758,Z7848,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3763,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1024,Z5067,Z1024,Z1024⟩,⟨Z1899,Z6050,Z1899,Z1899⟩,⟨Z2959,Z7016,Z2959,Z2959⟩⟩,⟨⟨(R Z296 u69 69),Z3999,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1238 96),Z5260,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2116,Z6270,Z2116,Z2116⟩,⟨Z3105,(R Z7209 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z542,Z4335,Z542,Z542⟩,⟨(R u32 Z1430 32),Z5578,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u13 Z2314 13),Z6664,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3323,Z7377,Z3323,Z3323⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z4754,(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨(R u32 Z1629 32),Z5829,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2603 113),Z6861,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3505,Z7770,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5127,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1956 98),Z6106,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2995,(R Z7039 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z336,Z4091,Z336,Z336⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5299,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u98 Z2170 98),Z6384,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3155 u117 117),(R Z7263 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z586,Z4419,Z586,Z586⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5661,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2352 48),Z6712,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,Z7531,Z3372,Z3372⟩⟩,⟨⟨(R Z905 u50 50),Z4796,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1654 96),Z5864,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u100 Z2664 100),Z6882,(R u100 Z2664 100),(R u100 Z2664 100)⟩,⟨Z3566,Z7789,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3859,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u85 Z1131 85),Z5178,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2004,Z6166,Z2004,Z2004⟩,⟨Z3031,Z7106,Z3031,Z3031⟩⟩,⟨⟨Z372,Z4159,Z372,Z372⟩,⟨(R u89 Z1342 89),Z5391,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2229,Z6578,Z2229,Z2229⟩,⟨Z3194,(R Z7284 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u13 Z638 13),Z4611,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u32 Z1534 32),Z5698,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2402 48),Z6747,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,(R (R Z7553 u55 55) u119 119),Z3418,Z3418⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4915,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5951,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨(R Z2757 u50 50),Z6924,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3642,Z7807,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z249,Z3879,Z249,Z249⟩,⟨(R Z1199 u119 119),Z5217,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2058 112),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3056,Z7162,Z3056,Z3056⟩⟩,⟨⟨Z475,Z4211,Z475,Z475⟩,⟨(R u89 Z1398 89),Z5526,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2269 112),Z6606,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3262 u111 111) u119 119),(R (R Z7328 u55 55) u119 119),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4693,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1578 32),Z5748,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2471 48),Z6804,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3452,Z7613,Z3452,Z3452⟩⟩,⟨⟨Z992,Z5007,Z992,Z992⟩,⟨(R u100 Z1854 100),Z6008,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2887 u119 119),Z6969,(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3699,(R (R Z7828 u55 55) u119 119),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3769,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1030,Z5071,Z1030,Z1030⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6076,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7020,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z300,Z4029,Z300,Z300⟩,⟨(R u96 Z1245 96),Z5264,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2134 u97 97),(R (R Z6280 u55 55) u119 119),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3115,(R Z7218 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z557,Z4361,Z557,Z557⟩,⟨(R u96 Z1444 96),Z5584,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,(R (R Z6676 u55 55) u119 119),Z2327,Z2327⟩,⟨Z3327,(R (R Z7388 u55 55) u119 119),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4763,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z5837,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2616 113),(R (R Z6865 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3512,Z7774,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1116 u21 21),Z5139,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1960,Z6115,Z1960,Z1960⟩,⟨Z2999,Z7054,Z2999,Z2999⟩⟩,⟨⟨Z346,Z4111,Z346,Z346⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5306,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨Z3163,(R Z7267 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R Z613 u74 74),Z4463,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u89 Z1505 89),Z5681,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2363 48),Z6724,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3380,(R (R Z7535 u55 55) u119 119),Z3380,Z3380⟩⟩,⟨⟨Z920,Z4848,Z920,Z920⟩,⟨(R u96 Z1658 96),Z5868,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u100 Z2674 100),Z6893,(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3577,(R (R Z7793 u55 55) u119 119),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,⟨Z1147,Z5184,Z1147,Z1147⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6182 u74 74),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3037,(R (R Z7141 u55 55) u119 119),Z3037,Z3037⟩⟩,⟨⟨Z379,Z4169,Z379,Z379⟩,⟨Z1368,Z5414,Z1368,Z1368⟩,⟨(R Z2236 u111 111),(R (R Z6586 u55 55) u119 119),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3207,Z7307,Z3207,Z3207⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4619,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u96 Z1548 96),Z5706,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),(R Z6758 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3428,(R (R Z7563 u55 55) u119 119),Z3428,Z3428⟩⟩,⟨⟨Z971,Z4926,Z971,Z971⟩,⟨(R u100 Z1798 100),Z5960,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2776,Z6930,Z2776,Z2776⟩,⟨Z3649,(R (R Z7813 u55 55) u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z267,Z3884,Z267,Z267⟩,⟨(R u32 Z1209 32),Z5233,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z6230 u74 74),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3077,(R (R Z7167 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4233,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1402 89),Z5558,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 (R u100 Z2279 100) 112),Z6626,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7364,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u13 Z735 13),Z4705,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u32 Z1582 32),Z5801,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2480 112),Z6817,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3460,Z7617,Z3460,Z3460⟩⟩,⟨⟨Z1005,Z5043,Z1005,Z1005⟩,⟨(R u100 (R u98 Z1859 98) 100),Z6020,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨(R u113 Z2921 113),Z7003,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3706,Z7834,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z5087,Z1038,Z1038⟩,⟨(R Z1945 u34 34),(R (R Z6086 u55 55) u119 119),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2978,(R (R Z7027 u55 55) u119 119),Z2978,Z2978⟩⟩,⟨⟨Z310,Z4043,Z310,Z310⟩,⟨(R u89 Z1284 89),Z5280,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2146,Z6290,Z2146,Z2146⟩,⟨(R Z3130 u57 57),(R (R (R Z7223 u55 55) u74 74) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z561,Z4387,Z561,Z561⟩,⟨(R u96 Z1451 96),Z5597,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2343 u77 77) u111 111),(R (R Z6692 u55 55) u119 119),(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩,⟨Z3335,(R (R Z7394 u55 55) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4773,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z5849,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2646,Z6871,Z2646,Z2646⟩,⟨Z3531,(R (R Z7778 u55 55) u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3848,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨(R u85 Z1122 85),Z5144,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z1968 98),Z6138,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨(R Z350 u69 69),Z4121,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1328 u25 25),Z5334,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2204,Z6432,Z2204,Z2204⟩,⟨Z3179,(R Z7271 u74 74),Z3179,Z3179⟩⟩,⟨⟨(R u13 Z620 13),Z4525,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u32 Z1520 32),Z5686,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2377 112),Z6729,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3393,Z7540,Z3393,Z3393⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4880,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5874,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R u49 Z2698 49),Z6899,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3613,Z7797,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z188,Z3869,Z188,Z188⟩,⟨(R Z1169 u21 21),Z5191,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6202 u74 74),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3044,Z7147,Z3044,Z3044⟩⟩,⟨⟨Z403,Z4181,Z403,Z403⟩,⟨(R Z1381 u25 25),Z5476,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2241 u111 111),Z6594,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3233 u55 55),Z7314,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u13 Z677 13),Z4643,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1558 96),Z5733,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),Z6771,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R (R Z7601 u55 55) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z982,Z4946,Z982,Z982⟩,⟨Z1808,Z5968,Z1808,Z1808⟩,⟨(R (R Z2783 u114 114) u117 117),Z6953,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3668,Z7818,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3977,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1216 32),Z5242,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6240,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3082,(R Z7174 u74 74),Z3082,Z3082⟩⟩,⟨⟨Z519,Z4247,Z519,Z519⟩,⟨Z1413,Z5562,Z1413,Z1413⟩,⟨(R u112 (R u100 Z2286 100) 112),(R (R Z6640 u55 55) u119 119),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7369,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u13 Z739 13),Z4721,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1602 96),Z5813,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2484 112),Z6853,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3489,(R (R Z7623 u55 55) u119 119),Z3489,Z3489⟩⟩,⟨⟨Z1014,Z5056,Z1014,Z1014⟩,⟨Z1873,Z6030,Z1873,Z1873⟩,⟨(R u113 Z2930 113),Z7007,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3730,(R (R Z7839 u55 55) u119 119),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1070 85),Z5104,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1951 98),Z6098,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2988,(R (R Z7033 u55 55) u119 119),Z2988,Z2988⟩⟩,⟨⟨Z331,Z4059,Z331,Z331⟩,⟨(R u89 Z1292 89),Z5291,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u98 Z2164 98),Z6366,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3141,(R Z7258 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z565,Z4401,Z565,Z565⟩,⟨(R u96 Z1458 96),Z5645,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2348,(R (R Z6700 u55 55) u119 119),Z2348,Z2348⟩,⟨Z3351,(R (R Z7497 u55 55) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4781,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1650 96),Z5859,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u100 Z2660 100),(R (R Z6878 u55 55) u119 119),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3539,Z7784,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3855,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u85 Z1127 85),Z5160,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1978,Z6152,Z1978,Z1978⟩,⟨Z3026,Z7092,Z3026,Z3026⟩⟩,⟨⟨Z356,Z4139,Z356,Z356⟩,⟨(R u89 Z1335 89),Z5362,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2217,Z6442,Z2217,Z2217⟩,⟨Z3184,(R Z7276 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u13 Z628 13),Z4549,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u32 Z1530 32),Z5694,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2387 112),Z6739,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,Z7545,Z3399,Z3399⟩⟩,⟨⟨Z936,Z4900,Z936,Z936⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z5934,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨Z2748,(R Z6914 u74 74),Z2748,Z2748⟩,⟨Z3617,Z7802,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3875,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u85 Z1177 85),Z5202,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2039 48),(R Z6212 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3048,Z7152,Z3048,Z3048⟩⟩,⟨⟨(R u65 Z447 65),Z4189,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1389 89),Z5505,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2254 48),Z6601,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3250,Z7318,Z3250,Z3250⟩⟩,⟨⟨Z690,Z4667,Z690,Z690⟩,⟨(R u32 Z1573 32),Z5743,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2462 48),Z6797,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3443,(R (R Z7608 u55 55) u119 119),Z3443,Z3443⟩⟩,⟨⟨(R Z986 u81 81),Z4996,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5994,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R Z2864 u55 55),Z6964,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3675,Z7822,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z292,Z3987,Z292,Z292⟩,⟨(R u96 Z1229 96),Z5254,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6260,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3100,(R Z7181 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4301,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5571,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u13 Z2310 13),Z6652,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3319,(R (R Z7373 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z743,Z4731,Z743,Z743⟩,⟨(R u96 Z1606 96),Z5824,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2501 49),Z6857,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3496,(R (R Z7629 u55 55) u119 119),Z3496,Z3496⟩⟩,⟨⟨Z1018,Z5061,Z1018,Z1018⟩,⟨Z1892,Z6038,Z1892,Z1892⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7012 u55 55) u119 119),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,⟨Z3759,(R (R Z7849 u55 55) u119 119),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z5068,Z1027,Z1027⟩,⟨(R (R Z1919 u69 69) u97 97),Z6066,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2962,Z7017,Z2962,Z2962⟩⟩,⟨⟨(R Z297 u69 69),Z4015,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1241 96),Z5261,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2130 u97 97),Z6272,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3107,(R (R (R Z7211 u55 55) u74 74) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z545,Z4349,Z545,Z545⟩,⟨(R u32 Z1431 32),Z5580,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u13 Z2315 13),Z6666,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3324,(R (R Z7379 u55 55) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z4755,(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨(R u32 Z1632 32),Z5831,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2604 113),Z6862,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3506,Z7771,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5132,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1957 98),Z6108,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2996 u114 114),(R Z7046 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z343,Z4095,Z343,Z343⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5303,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u98 Z2176 98),(R (R Z6387 u55 55) u119 119),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3156 u117 117),(R Z7264 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z588,Z4449,Z588,Z588⟩,⟨(R u89 Z1499 89),Z5674,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2360 48),Z6717,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,Z7532,Z3375,Z3375⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4820,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),Z5865,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u100 Z2671 100),Z6883,(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3572,Z7790,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z181,Z3860,Z181,Z181⟩,⟨Z1133,Z5181,Z1133,Z1133⟩,⟨Z2007,(R Z6170 u74 74),Z2007,Z2007⟩,⟨Z3032,Z7137,Z3032,Z3032⟩⟩,⟨⟨Z374,Z4161,Z374,Z374⟩,⟨Z1348,Z5392,Z1348,Z1348⟩,⟨Z2230,Z6580,Z2230,Z2230⟩,⟨Z3201,(R (R (R Z7288 u55 55) u74 74) u119 119),Z3201,Z3201⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4613,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u32 Z1535 32),Z5699,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),(R Z6750 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3420,(R (R Z7557 u55 55) u119 119),Z3420,Z3420⟩⟩,⟨⟨Z967,Z4916,Z967,Z967⟩,⟨(R (R Z1791 u3 3) u51 51),Z5954,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2759 u50 50),Z6925,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3644,(R (R Z7808 u55 55) u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z261,Z3880,Z261,Z261⟩,⟨Z1201,Z5224,Z1201,Z1201⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z6224 u74 74),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3066,(R (R Z7163 u55 55) u119 119),Z3066,Z3066⟩⟩,⟨⟨Z478,Z4221,Z478,Z478⟩,⟨(R u89 Z1399 89),Z5529,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z6614 u55 55) u119 119),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3264,Z7330,Z3264,Z3264⟩⟩,⟨⟨(R Z721 u77 77),Z4697,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1579 32),Z5749,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2477 112),Z6811,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3454,(R (R Z7614 u55 55) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z993,Z5028,Z993,Z993⟩,⟨(R u100 (R u98 Z1856 98) 100),Z6012,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨(R Z2890 u119 119),Z6970,(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3701,(R (R Z7829 u55 55) u119 119),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1031,Z5072,Z1031,Z1031⟩,⟨Z1924,Z6078,Z1924,Z1924⟩,⟨(R (R Z2970 u50 50) u57 57),Z7021,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z304,Z4035,Z304,Z304⟩,⟨(R u96 Z1247 96),Z5265,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2135 u97 97),Z6284,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3119,(R Z7219 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z558,Z4363,Z558,Z558⟩,⟨(R u96 Z1445 96),Z5585,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,⟨Z3328,Z7391,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4767,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z5840,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2617 113),Z6866,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3514,Z7775,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z139,Z3832,Z139,Z139⟩,⟨(R Z1117 u21 21),Z5141,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u98 Z1962 98),Z6118,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z3005,Z7060,Z3005,Z3005⟩⟩,⟨⟨(R Z347 u69 69),Z4113,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1307,Z5309,Z1307,Z1307⟩,⟨Z2193,Z6424,Z2193,Z2193⟩,⟨Z3165,(R (R (R Z7268 u55 55) u74 74) u119 119),Z3165,Z3165⟩⟩,⟨⟨(R Z614 u74 74),Z4489,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u85 Z1507 85),Z5683,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2364 48),Z6726,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩,⟨⟨Z921,Z4854,Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5870,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2676 u114 114),Z6894,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3589,Z7794,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3864,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1148,Z5185,Z1148,Z1148⟩,⟨(R Z2025 u111 111),(R Z6184 u74 74),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3041,Z7143,Z3041,Z3041⟩⟩,⟨⟨Z380,Z4171,Z380,Z380⟩,⟨Z1369,Z5417,Z1369,Z1369⟩,⟨(R Z2237 u111 111),(R (R Z6588 u55 55) u119 119),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3208,Z7311,Z3208,Z3208⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4625,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u96 Z1549 96),Z5707,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z6760 u55 55) u74 74) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3430,Z7565,Z3430,Z3430⟩⟩,⟨⟨Z972,Z4932,Z972,Z972⟩,⟨(R u100 Z1799 100),(R Z5962 u74 74),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2780,Z6946,Z2780,Z2780⟩,⟨Z3651,(R (R Z7814 u55 55) u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3885,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1210 32),Z5235,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R Z6232 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3078,(R (R Z7168 u55 55) u119 119),Z3078,Z3078⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4241,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1403,Z5559,Z1403,Z1403⟩,⟨(R u112 Z2280 112),Z6632,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7365,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u13 Z736 13),Z4711,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1599 96),Z5806,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2481 112),Z6848,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3462,Z7618,Z3462,Z3462⟩⟩,⟨⟨Z1010,Z5049,Z1010,Z1010⟩,⟨(R u100 (R u98 Z1860 98) 100),Z6024,(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R u113 Z2924 113),Z7004,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3708,Z7836,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3797,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1039,Z5091,Z1039,Z1039⟩,⟨(R Z1946 u34 34),(R (R Z6088 u55 55) u119 119),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2979,Z7028,Z2979,Z2979⟩⟩,⟨⟨Z320,Z4049,Z320,Z320⟩,⟨(R u89 Z1286 89),Z5284,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2158 u34 34),Z6349,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3131 u57 57),(R Z7225 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z562,Z4389,Z562,Z562⟩,⟨(R u96 Z1452 96),Z5603,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2344 u77 77) u111 111),(R (R Z6694 u55 55) u119 119),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3337,Z7493,Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4778,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z5852,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6873,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3533,Z7779,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3850,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R u85 Z1124 85),Z5145,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z1969 98),Z6142,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7088,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4123,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1329 u25 25),Z5355,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2205,(R (R Z6434 u55 55) u119 119),Z2205,Z2205⟩,⟨Z3180,(R Z7272 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R u13 Z621 13),Z4533,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u32 Z1521 32),Z5687,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2378 112),Z6730,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,(R (R Z7542 u55 55) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4882,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u100 (R u98 Z1751 98) 100),Z5879,(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨Z2734,(R Z6904 u74 74),Z2734,Z2734⟩,⟨Z3614,(R (R Z7799 u55 55) u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3870,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5192,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2030,(R Z6204 u74 74),Z2030,Z2030⟩,⟨Z3045,(R (R Z7148 u55 55) u119 119),Z3045,Z3045⟩⟩,⟨⟨Z404,Z4183,Z404,Z404⟩,⟨(R Z1382 u25 25),Z5480,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2243 48),Z6596,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,Z7315,Z3234,Z3234⟩⟩,⟨⟨(R u13 Z678 13),Z4653,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1559 96),Z5738,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2457 48),(R (R Z6775 u55 55) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z7603,Z3436,Z3436⟩⟩,⟨⟨(R Z983 u81 81),Z4971,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1811,Z5974,Z1811,Z1811⟩,⟨(R Z2784 u117 117),(R (R Z6955 u55 55) u119 119),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3670,(R (R Z7819 u55 55) u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z285,Z3979,Z285,Z285⟩,⟨(R u32 Z1218 32),Z5247,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z6242,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3087,(R Z7175 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z522,Z4249,Z522,Z522⟩,⟨(R u32 Z1414 32),Z5563,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2287 112),Z6646,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7370,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u13 Z740 13),Z4723,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1603 96),Z5815,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),Z6854,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3491,Z7626,Z3491,Z3491⟩⟩,⟨⟨Z1015,Z5057,Z1015,Z1015⟩,⟨Z1879,Z6032,Z1879,Z1879⟩,⟨(R u113 Z2933 113),Z7008,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3739,(R (R Z7844 u55 55) u119 119),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5110,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1953,Z6100,Z1953,Z1953⟩,⟨Z2991,Z7034,Z2991,Z2991⟩⟩,⟨⟨Z332,Z4067,Z332,Z332⟩,⟨(R u89 Z1293 89),Z5292,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2165,Z6370,Z2165,Z2165⟩,⟨Z3147,(R Z7260 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z567,Z4407,Z567,Z567⟩,⟨Z1466,Z5649,Z1466,Z1466⟩,⟨(R u48 Z2349 48),Z6704,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,Z7498,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4782,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1651 96),Z5860,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2661,(R (R Z6879 u55 55) u119 119),Z2661,Z2661⟩,⟨Z3540,Z7786,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z175,Z3856,Z175,Z175⟩,⟨(R u85 Z1128 85),Z5164,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1984,(R (R Z6156 u55 55) u119 119),Z1984,Z1984⟩,⟨Z3028,Z7094,Z3028,Z3028⟩⟩,⟨⟨Z359,Z4141,Z359,Z359⟩,⟨(R u89 Z1337 89),Z5368,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2218,Z6448,Z2218,Z2218⟩,⟨Z3189,(R (R (R Z7279 u55 55) u74 74) u119 119),Z3189,Z3189⟩⟩,⟨⟨(R u13 Z632 13),Z4601,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u32 Z1531 32),Z5695,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2388 112),Z6742,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3412,(R (R Z7548 u55 55) u119 119),Z3412,Z3412⟩⟩,⟨⟨Z941,Z4903,Z941,Z941⟩,⟨Z1765,(R (R Z5938 u55 55) u119 119),Z1765,Z1765⟩,⟨Z2749,Z6918,Z2749,Z2749⟩,⟨Z3618,(R (R Z7804 u55 55) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3876,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1185 85),Z5203,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2044 48),(R Z6214 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3050,(R (R Z7154 u55 55) u119 119),Z3050,Z3050⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4197,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1390 89),Z5508,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2255 48),Z6602,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3258 u111 111) u119 119),Z7319,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z697,Z4669,Z697,Z697⟩,⟨(R u32 Z1575 32),Z5744,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2466 48),Z6798,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,Z7609,Z3445,Z3445⟩⟩,⟨⟨(R Z988 u81 81),Z4998,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z5996,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R Z2865 u55 55),Z6965,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3677,(R (R Z7823 u55 55) u119 119),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z293,Z3991,Z293,Z293⟩,⟨(R u96 Z1232 96),Z5255,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6262,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3101,(R (R (R Z7184 u55 55) u74 74) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4303,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5573,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u13 Z2311 13),Z6656,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3320,Z7374,Z3320,Z3320⟩⟩,⟨⟨Z749,Z4733,Z749,Z749⟩,⟨(R u96 Z1607 96),Z5825,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6858,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3498,Z7631,Z3498,Z3498⟩⟩,⟨⟨Z1019,Z5062,Z1019,Z1019⟩,⟨Z1894,Z6040,Z1894,Z1894⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7013,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,⟨Z3760,(R (R Z7850 u55 55) u119 119),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1028,Z5069,Z1028,Z1028⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6070,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2965,(R (R Z7018 u55 55) u119 119),Z2965,Z2965⟩⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1242 96),Z5262,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2131 u97 97),Z6276,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3108,(R Z7213 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z546,Z4353,Z546,Z546⟩,⟨(R u32 Z1432 32),Z5581,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2316,Z6668,Z2316,Z2316⟩,⟨Z3325,Z7380,Z3325,Z3325⟩⟩,⟨⟨(R Z775 u111 111),Z4757,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u32 Z1633 32),Z5834,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2605 113),Z6863,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3508,(R (R Z7772 u55 55) u119 119),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z5133,Z1095,Z1095⟩,⟨Z1958,Z6113,Z1958,Z1958⟩,⟨(R Z2997 u114 114),(R Z7047 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z344,Z4101,Z344,Z344⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5304,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u98 Z2179 98),(R (R Z6388 u55 55) u119 119),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3157 u117 117),(R Z7265 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z590,Z4457,Z590,Z590⟩,⟨(R u85 Z1501 85),Z5679,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2361 48),Z6722,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3376,Z7533,Z3376,Z3376⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4843,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),Z5866,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2672,Z6887,Z2672,Z2672⟩,⟨Z3574,(R (R Z7791 u55 55) u119 119),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3861,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1134,Z5182,Z1134,Z1134⟩,⟨Z2010,(R Z6172 u74 74),Z2010,Z2010⟩,⟨Z3034,Z7138,Z3034,Z3034⟩⟩,⟨⟨Z377,Z4165,Z377,Z377⟩,⟨(R Z1359 u74 74),Z5396,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2231,Z6581,Z2231,Z2231⟩,⟨Z3205,(R (R (R Z7289 u55 55) u74 74) u119 119),Z3205,Z3205⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4615,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u96 Z1546 96),Z5700,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),(R Z6751 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3424,(R (R Z7561 u55 55) u119 119),Z3424,Z3424⟩⟩,⟨⟨Z968,Z4921,Z968,Z968⟩,⟨(R u100 Z1796 100),Z5956,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2774,Z6926,Z2774,Z2774⟩,⟨Z3645,Z7810,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z262,Z3881,Z262,Z262⟩,⟨(R u32 Z1203 32),Z5227,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R Z6226 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3074,Z7165,Z3074,Z3074⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4225,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1400 89),Z5534,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2274 112),(R (R Z6616 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7362,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z723 u74 74),Z4699,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1580 32),Z5750,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2478 112),(R (R Z6814 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,Z7615,Z3455,Z3455⟩⟩,⟨⟨Z997,Z5036,Z997,Z997⟩,⟨(R u100 (R u98 Z1857 98) 100),(R (R Z6014 u55 55) u119 119),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R Z2891 u119 119),Z7001,(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3703,Z7830,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5077,Z1036,Z1036⟩,⟨Z1933,Z6082,Z1933,Z1933⟩,⟨(R (R Z2971 u50 50) u57 57),Z7024,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z308,Z4039,Z308,Z308⟩,⟨(R u89 Z1281 89),Z5266,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2136,Z6286,Z2136,Z2136⟩,⟨Z3120,(R Z7220 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z559,Z4371,Z559,Z559⟩,⟨(R u96 Z1446 96),Z5586,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2338,Z6682,Z2338,Z2338⟩,⟨Z3331,(R (R Z7392 u55 55) u119 119),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4771,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z5844,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2626 u119 119),Z6868,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3515,Z7776,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨(R Z1119 u21 21),Z5142,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u98 Z1963 98),Z6119,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3006,(R (R Z7064 u55 55) u119 119),Z3006,Z3006⟩⟩,⟨⟨(R Z348 u69 69),Z4115,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1324,Z5312,Z1324,Z1324⟩,⟨Z2202,Z6426,Z2202,Z2202⟩,⟨Z3175,(R Z7269 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z616,Z4493,Z616,Z616⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5684,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2375 112),(R (R Z6727 u55 55) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3385,Z7538,Z3385,Z3385⟩⟩,⟨⟨Z923,Z4875,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5871,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2686 49),Z6895,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3591,Z7795,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3866,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1154,Z5186,Z1154,Z1154⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6198 u74 74),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3042,Z7145,Z3042,Z3042⟩⟩,⟨⟨Z400,Z4177,Z400,Z400⟩,⟨Z1378,Z5453,Z1378,Z1378⟩,⟨(R Z2238 u111 111),Z6590,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3210,Z7312,Z3210,Z3210⟩⟩,⟨⟨Z671,Z4629,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5720,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),(R Z6762 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3432,Z7566,Z3432,Z3432⟩⟩,⟨⟨Z979,Z4933,Z979,Z979⟩,⟨(R u100 Z1800 100),(R Z5964 u74 74),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6950,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3663,Z7815,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3886,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1212 32),Z5236,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z6238,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3080,(R (R Z7169 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z512,Z4243,Z512,Z512⟩,⟨Z1406,Z5560,Z1406,Z1406⟩,⟨(R u112 Z2281 112),Z6636,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7366 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u13 Z737 13),Z4713,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1600 96),Z5807,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2482 112),Z6851,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3465,(R (R Z7619 u55 55) u119 119),Z3465,Z3465⟩⟩,⟨⟨Z1011,Z5053,Z1011,Z1011⟩,⟨(R u100 Z1869 100),Z6026,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2927 113),(R (R Z7005 u55 55) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3710,(R (R Z7837 u55 55) u119 119),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3799,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1040,Z5097,Z1040,Z1040⟩,⟨Z1948,Z6092,Z1948,Z1948⟩,⟨Z2984,Z7029,Z2984,Z2984⟩⟩,⟨⟨(R Z323 u3 3),Z4051,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 Z1287 89),Z5286,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2159,Z6350,Z2159,Z2159⟩,⟨Z3132,(R Z7226 u74 74),Z3132,Z3132⟩⟩,⟨⟨Z563,Z4397,Z563,Z563⟩,⟨(R u96 Z1456 96),Z5624,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2345 u77 77) u111 111),(R (R Z6696 u55 55) u119 119),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3339,Z7494,Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4779,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),Z5855,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R Z6874 u55 55) u119 119),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3536,Z7781,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z3852,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R u85 Z1125 85),Z5146,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1974,Z6148,Z1974,Z1974⟩,⟨(R (R Z3023 u51 51) u57 57),Z7090,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z353,Z4127,Z353,Z353⟩,⟨(R Z1330 u25 25),Z5357,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2208,(R (R Z6436 u55 55) u119 119),Z2208,Z2208⟩,⟨Z3181,(R (R (R Z7274 u55 55) u74 74) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R u13 Z622 13),Z4535,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u32 Z1522 32),Z5692,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),Z6732,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,Z7543,Z3395,Z3395⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4889,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u100 (R u98 Z1753 98) 100),(R Z5887 u74 74),(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,⟨Z2736,(R Z6909 u74 74),Z2736,Z2736⟩,⟨Z3615,Z7800,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3873,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5196,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u48 Z2032 48),(R Z6206 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3046,Z7150,Z3046,Z3046⟩⟩,⟨⟨Z405,Z4185,Z405,Z405⟩,⟨(R Z1386 u25 25),Z5497,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u48 Z2248 48),Z6598,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3235 u55 55),(R (R Z7316 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u13 Z679 13),Z4663,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1560 96),Z5741,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2458 48),Z6777,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,Z7604,Z3437,Z3437⟩⟩,⟨⟨(R Z984 u81 81),Z4979,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1817 u97 97),Z5978,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6957,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3672,Z7820,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z287,Z3981,Z287,Z287⟩,⟨(R u32 Z1219 32),Z5252,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨Z3093,(R Z7179 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z531,Z4259,Z531,Z531⟩,⟨(R u32 Z1418 32),Z5564,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2295,Z6648,Z2295,Z2295⟩,⟨Z3317,Z7371,Z3317,Z3317⟩⟩,⟨⟨Z741,Z4725,Z741,Z741⟩,⟨(R u96 Z1604 96),Z5816,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),Z6855,(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3493,(R (R Z7627 u55 55) u119 119),Z3493,Z3493⟩⟩,⟨⟨Z1016,Z5058,Z1016,Z1016⟩,⟨Z1885,(R Z6034 u74 74),Z1885,Z1885⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7009,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,⟨Z3756,(R (R Z7845 u55 55) u119 119),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5116,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1954,(R Z6102 u74 74),Z1954,Z1954⟩,⟨(R Z2993 u114 114),Z7035,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z333,Z4071,Z333,Z333⟩,⟨(R u89 Z1296 89),Z5293,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u98 Z2167 98),Z6378,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3152 u117 117),(R (R (R Z7261 u55 55) u74 74) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z579,Z4411,Z579,Z579⟩,⟨(R u13 Z1482 13),Z5652,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2350 48),Z6708,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3357,Z7499,Z3357,Z3357⟩⟩,⟨⟨Z883,Z4783,Z883,Z883⟩,⟨(R u96 Z1652 96),Z5862,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u100 Z2662 100),(R (R Z6880 u55 55) u119 119),(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3542,(R (R Z7787 u55 55) u119 119),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3857,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 Z1129 85),Z5167,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1990,Z6162,Z1990,Z1990⟩,⟨Z3029,Z7099,Z3029,Z3029⟩⟩,⟨⟨Z365,Z4147,Z365,Z365⟩,⟨(R u89 Z1338 89),Z5371,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2219,Z6570,Z2219,Z2219⟩,⟨Z3190,(R Z7282 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R u13 Z633 13),Z4605,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u32 Z1532 32),Z5696,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2389 112),(R (R Z6744 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3415,Z7550,Z3415,Z3415⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4904,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1786 u36 36) u51 51),Z5942,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨Z2750,Z6919,Z2750,Z2750⟩,⟨Z3619,Z7805,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3877,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨(R u85 Z1186 85),Z5205,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2045 48),(R Z6216 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3051,Z7158,Z3051,Z3051⟩⟩,⟨⟨Z471,Z4205,Z471,Z471⟩,⟨Z1394,Z5513,Z1394,Z1394⟩,⟨(R u48 Z2261 48),Z6603,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3259 u119 119),Z7324,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4673,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1576 32),Z5745,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2467 48),Z6799,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3446,Z7610,Z3446,Z3446⟩⟩,⟨⟨Z989,Z4999,Z989,Z989⟩,⟨(R u100 (R u98 Z1848 98) 100),Z6002,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2866,Z6966,Z2866,Z2866⟩,⟨Z3686,Z7824,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3993,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1235 96),Z5257,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z6266,Z2110,Z2110⟩,⟨Z3103,(R Z7186 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4307,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5574,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2312,(R (R Z6658 u55 55) u119 119),Z2312,Z2312⟩,⟨Z3321,Z7375,Z3321,Z3321⟩⟩,⟨⟨(R Z771 u77 77),Z4734,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1608 96),Z5826,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2512 113),(R (R Z6859 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z7632,Z3500,Z3500⟩⟩,⟨⟨Z1022,Z5064,Z1022,Z1022⟩,⟨Z1896,Z6046,Z1896,Z1896⟩,⟨Z2946,Z7014,Z2946,Z2946⟩,⟨Z3761,(R (R Z7851 u55 55) u119 119),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33343 ok33343)
