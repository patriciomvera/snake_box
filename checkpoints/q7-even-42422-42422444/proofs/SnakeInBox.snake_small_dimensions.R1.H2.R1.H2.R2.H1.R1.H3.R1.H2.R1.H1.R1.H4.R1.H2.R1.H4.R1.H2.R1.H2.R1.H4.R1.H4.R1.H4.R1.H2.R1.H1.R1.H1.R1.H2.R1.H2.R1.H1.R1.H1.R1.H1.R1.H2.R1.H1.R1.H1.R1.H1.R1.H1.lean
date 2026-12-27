import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37172 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260783) (lf 8560181040999756775438) (lf 90117)) (node (lf 130854635823246) (lf 112161125400648) (lf 9076843028238220197958) (lf 130854635823246)) (node (lf 1522263958689046594) (lf 7896125290236420390952) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1144050661371822262) (lf 107762944606258) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 113811198713999) (lf 89619861930000) (lf 8781596017478249103382) (lf 113811198713999)) (node (lf 3825639465) (lf 1144046255204073539) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 963872587053187126) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513899808129212) (lf 630578717038575624) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963870386419851410) (lf 819744752982736926) (lf 115454224252964) (lf 963870386419851410)) (node (lf 499761) (lf 7822203197156533583896) (lf 499761) (lf 499761)) (node (lf 778329) (lf 9150666041026793046100) (lf 778329) (lf 778329)) (node (lf 3375385) (lf 9076743914961557405704) (lf 3375385) (lf 3375385))) (node (node (lf 1315079681179164676) (lf 102266259660846) (lf 1108016358136594470) (lf 1315079681179164676)) (node (lf 1786062) (lf 1080949679992668188) (lf 1786062) (lf 1786062)) (node (lf 131957436039342) (lf 1125988427059118094) (lf 131957436039342) (lf 131957436039342)) (node (lf 3293509) (lf 9002956940865608237068) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926016521) (lf 3277175) (lf 891795194289274902) (lf 40134926016521)) (node (lf 11879686313) (lf 954875282128011340) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158341) (lf 9372026945722454507560) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238745) (lf 945863684692525124) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 97316511015053) (lf 1144003925214478352) (lf 130849265975322) (lf 97316511015053)) (node (lf 9150418326558640242840) (lf 702640711539064848) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1117012018962530456) (lf 112162668904520) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1153061709118619838) (lf 675614713446580232) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 50029859676187) (lf 1080953531370700830) (lf 1071965570347876388) (lf 50029859676187)) (node (lf 2105533) (lf 963853888912949272) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 88519813251080) (lf 1777825) (lf 1777825)) (node (lf 3408159) (lf 7231799293808627335180) (lf 3408159) (lf 3408159))) (node (node (lf 89464347826477860678565896) (lf 1135002771931029550) (lf 1098987168514752562) (lf 89464347826477860678565896)) (node (lf 14832738445) (lf 6420241643651337650206) (lf 14832738445) (lf 14832738445)) (node (lf 132507057660081) (lf 1157559254720086038) (lf 132507057660081) (lf 132507057660081)) (node (lf 3457357) (lf 8781325797102559870990) (lf 3457357) (lf 3457357)))) (node (node (node (lf 15944059559947) (lf 3391869) (lf 1125982378402283542) (lf 15944059559947)) (node (lf 11363716799950966136882) (lf 1117005965339246659) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9003002018649834406084) (lf 7896125292435443646508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204713140411) (lf 1157554859894734918) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10537345171) (lf 963859940656201752) (lf 130849266090010) (lf 10537345171)) (node (lf 12685107357) (lf 783705504831881232) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 1117012566838542426) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 891787497707962376) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853224588) (lf 927833893154439208) (lf 1126030756914511908) (lf 990895282853224588)) (node (lf 11953832472922519257092) (lf 837756402578735132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16108036264) (lf 88520081686540) (lf 16108036264) (lf 16108036264)) (node (lf 3326247) (lf 1044912086343516172) (lf 3326247) (lf 3326247))) (node (node (lf 7315267629) (lf 100066497462326) (lf 8560181070686570725444) (lf 7315267629)) (node (lf 12322920488879339913230) (lf 954865386187816990) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329169461) (lf 130852689133594) (lf 68727329169461) (lf 68727329169461)) (node (lf 3424597) (lf 945833992576598030) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112160656195725) (lf 100066497421366) (lf 1071939182068645910) (lf 112160656195725)) (node (lf 65425170161703) (lf 1080981565829988419) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 1144016571611463726) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019261) (lf 1157559260223012968) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 47832447049751) (lf 85766739353628) (lf 1108013059601661978) (lf 47832447049751)) (node (lf 12819325111) (lf 9298239956233342550032) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1135023662652096584) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 945830694041829384) (lf 3293453) (lf 3293453))) (node (node (lf 104464343359630) (lf 94562832375852) (lf 1062958370958917670) (lf 104464343359630)) (node (lf 48933166964805) (lf 837765198671888412) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957301805228) (lf 88520215904270) (lf 131957301805228) (lf 131957301805228)) (node (lf 3277107) (lf 1125976880844259340) (lf 3277107) (lf 3277107))) (node (node (lf 3288719399) (lf 113262181245006) (lf 9076861041537218084932) (lf 3288719399)) (node (lf 5436448841) (lf 7527082322370501181480) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 141303216980004) (lf 69827109511223) (lf 69827109511223)) (node (lf 3473761) (lf 882783596854001678) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 9076743918260092289038) (lf 1335443)) (node (lf 3288719377) (lf 116553870278723) (lf 9224480031222948347974) (lf 3288719377)) (node (lf 133605361361107) (lf 9298086847040151207976) (lf 133605361361107) (lf 133605361361107)) (node (lf 2039929) (lf 141302814277682) (lf 2039929) (lf 2039929))) (node (node (lf 113261375783055) (lf 927820693310562320) (lf 8781713111068560949270) (lf 113261375783055)) (node (lf 8120639529) (lf 1144052854756982908) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 954863182198407222) (lf 5973385289) (lf 5973385289)) (node (lf 69827243663455) (lf 8707493781512778776584) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10330573028833030774806) (lf 89620801454110) (lf 134148203626532) (lf 10330573028833030774806)) (node (lf 1056825) (lf 7822230218754297856024) (lf 1056825) (lf 1056825)) (node (lf 761937) (lf 9298276037806919712880) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 9076842994153359736840) (lf 3490073) (lf 3490073))) (node (node (lf 161631296618535) (lf 918829986596020270) (lf 1126035154961088550) (lf 161631296618535)) (node (lf 59928551661581) (lf 9298077833243826683932) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946257) (lf 88520752775190) (lf 62129856946257) (lf 62129856946257)) (node (lf 3227975) (lf 8781713105571002810380) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92369178460297) (lf 3424633) (lf 1107967979624284182) (lf 92369178460297)) (node (lf 16174686377) (lf 1080976068271767619) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230532) (lf 8855247897879028072492) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302812360888) (lf 1062957275004371012) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 114910844559503) (lf 711652308504789016) (lf 3355754522) (lf 114910844559503)) (node (lf 137451705696443) (lf 6420178585559972954128) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978075) (lf 136351925076040) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056895) (lf 7748308125674411048968) (lf 1056895) (lf 1056895))) (node (node (lf 1270064574955225115) (lf 1134996726899245086) (lf 1062964968028782628) (lf 1270064574955225115)) (node (lf 1450145) (lf 7822347312344609701912) (lf 1450145) (lf 1450145)) (node (lf 2900034) (lf 1044923633363648520) (lf 2900034) (lf 2900034)) (node (lf 3522847) (lf 76968230076428) (lf 3522847) (lf 3522847))) (node (node (lf 127555698294953) (lf 102266662314036) (lf 1062964968028782642) (lf 127555698294953)) (node (lf 130306155323533) (lf 6715398556030482104350) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464106941382832) (lf 1125988427595989014) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3440975) (lf 78067741704206) (lf 3440975) (lf 3440975)))) (node (node (node (lf 42333143965709) (lf 3506557) (lf 945838390623125526) (lf 42333143965709)) (node (lf 134153036562613) (lf 1144027563506122819) (lf 134153036562613) (lf 134153036562613)) (node (lf 48934106488855) (lf 8043735273822407524396) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204578857179) (lf 1126008767151816774) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 14295474329) (lf 1134996726496591896) (lf 945863679390810138) (lf 14295474329)) (node (lf 16980091061) (lf 918836588229263376) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1135039059975962736) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 1098953083654012936) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915351) (lf 1080956277062393896) (lf 115454224252966) (lf 52228882915351)) (node (lf 1671365) (lf 7822131141761518780444) (lf 1671365) (lf 1671365)) (node (lf 68727060930637) (lf 945844441829752844) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522857) (lf 1107962482066227212) (lf 3522857) (lf 3522857))) (node (node (lf 7315365933) (lf 963870386754863158) (lf 9076689904751377694788) (lf 7315365933)) (node (lf 131405666967751) (lf 1116994972773449758) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664576181) (lf 137449758998554) (lf 139104664576181) (lf 139104664576181)) (node (lf 3408215) (lf 1098956382188896270) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1171471) (lf 139648916504643) (lf 7305793441184017317910) (lf 1171471)) (node (lf 135802505322647) (lf 1144031964036055126) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 9298239972726016966702) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 1157555961956515948) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10256777044239291973655) (lf 963859940924637212) (lf 3355754532) (lf 10256777044239291973655)) (node (lf 12819292335) (lf 6198817661073102192664) (lf 12819292335) (lf 12819292335)) (node (lf 9298154428528259072156) (lf 1144046255204073544) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3293455) (lf 1107960283043086344) (lf 3293455) (lf 3293455))) (node (node (lf 270361) (lf 954857689941966892) (lf 1126008766681628710) (lf 270361)) (node (lf 57729259986953) (lf 918836589034569756) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574799) (lf 891801246435426318) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424565) (lf 8707745985290935238668) (lf 3424565) (lf 3424565))) (node (node (lf 7449468967) (lf 117660227756118) (lf 9224444001326417690692) (lf 7449468967)) (node (lf 5436416017) (lf 7896026211044618059816) (lf 5436416017) (lf 5436416017)) (node (lf 1684412239320891446) (lf 137449758998564) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3162467) (lf 1062927584633176078) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 9076842997451894620174) (lf 4630585349)) (node (lf 7583703085) (lf 131952334995528) (lf 9076870056433054236754) (lf 7583703085)) (node (lf 1089990970954121427) (lf 9371900844932887904296) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 113643749955258445950812216) (lf 141303619682354) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9346855575561) (lf 981874338628845584) (lf 9224443976037650251798) (lf 9346855575561)) (node (lf 12416639129) (lf 684626313029550096) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1116992771199664182) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634616894) (lf 639585917232857096) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416393367) (lf 927831144039825438) (lf 945863679390810148) (lf 12416393367)) (node (lf 1564861) (lf 918836588766134296) (lf 1564861) (lf 1564861)) (node (lf 663585) (lf 725156514947497992) (lf 663585) (lf 663585)) (node (lf 3293467) (lf 639588116256112652) (lf 3293467) (lf 3293467))) (node (node (lf 26940786663461) (lf 954858784151855150) (lf 1062957271447273522) (lf 26940786663461)) (node (lf 100344827939109294114897932) (lf 9298113862040845713436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279994892218925104) (lf 945838390623084566) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3375433) (lf 9076897039547911536652) (lf 3375433) (lf 3375433)))) (node (node (node (lf 92369178460297) (lf 3539321) (lf 882787994900398102) (lf 92369178460297)) (node (lf 168228903354419) (lf 1144026463994478659) (lf 168228903354419) (lf 168228903354419)) (node (lf 14832804051) (lf 8043600165833586163756) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 1126007667169984545) (lf 2056315) (lf 2056315))) (node (node (lf 114910844559497) (lf 810737553325326360) (lf 130849265991706) (lf 114910844559497)) (node (lf 4094074925) (lf 7895918111459421437968) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185298) (lf 981896881435787340) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105599) (lf 74770146344968) (lf 2105599) (lf 2105599))) (node (node (lf 33537051025421) (lf 774711505823563816) (lf 1126015363751493668) (lf 33537051025421)) (node (lf 565315) (lf 9298113859841822457880) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 1125988426656464904) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 945832893064888332) (lf 3260709) (lf 3260709))) (node (node (lf 3154485259) (lf 954862087988478004) (lf 1071984262045827122) (lf 3154485259)) (node (lf 1695823) (lf 837768497341038622) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 107762944606234) (lf 16443662547) (lf 16443662547)) (node (lf 3162451) (lf 945833992576516110) (lf 3162451) (lf 3162451)))) (node (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 1098960780235423766) (lf 81000833945388945089052676)) (node (lf 31339772698647) (lf 1080980466318344259) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003847) (lf 9150666019036560490540) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663513274) (lf 1071972170840522834) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 116558702772370) (lf 711654507528044572) (lf 1107993268392067098) (lf 116558702772370)) (node (lf 9298010295745849426076) (lf 1135009370343440400) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241755165) (lf 1144052856300486780) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 891787497707978760) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431767) (lf 1144006675268616232) (lf 137447141163046) (lf 52231030431767)) (node (lf 47834058006599) (lf 9371657643955939688476) (lf 47834058006599) (lf 47834058006599)) (node (lf 1639371844329504812) (lf 1107974028415385612) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3260715) (lf 1071933684510408716) (lf 3260715) (lf 3260715))) (node (node (lf 130304812884109) (lf 1135007172595253302) (lf 8781596042767016542276) (lf 130304812884109)) (node (lf 13893165199) (lf 954849988058873886) (lf 13893165199) (lf 13893165199)) (node (lf 139104664330421) (lf 17247387684) (lf 139104664330421) (lf 139104664330421)) (node (lf 3539287) (lf 882783596853903374) (lf 3539287) (lf 3539287)))) (node (node (node (lf 43432789794827) (lf 734173610343907344) (lf 9076680872263355498518) (lf 43432789794827)) (node (lf 135252279746710) (lf 1117012565295038554) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804116164759) (lf 102266661568564) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245789) (lf 1157562559026380908) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 118208171548823) (lf 1116978477548462108) (lf 127550328455204) (lf 118208171548823)) (node (lf 17114325167) (lf 6715371531134182948888) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 9150666036628746534988) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 8560172030501967134728) (lf 3440913) (lf 3440913))) (node (node (lf 1319065) (lf 1080958476085649452) (lf 1108000964973576230) (lf 1319065)) (node (lf 99135754491495030974873608) (lf 981886983817871388) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1648379043718479918) (lf 1062927584633036814) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3375425) (lf 9224254819355742208012) (lf 3375425) (lf 3375425))) (node (node (lf 91277957943850287122137102) (lf 131953878917232) (lf 8560235114981610897478) (lf 91277957943850287122137102)) (node (lf 14027448465) (lf 981886984623177768) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538359) (lf 108862456250406) (lf 136905775538359) (lf 136905775538359)) (node (lf 3309923) (lf 7305793436785970806798) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1122313) (lf 3309941) (lf 82465788215318) (lf 1122313)) (node (lf 11879702701) (lf 138549404860488) (lf 9076897093423981297774) (lf 11879702701)) (node (lf 1089990970954113170) (lf 9298122875837170237480) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775554777) (lf 891820483057057825) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82209907429036952849072140) (lf 1116982327450206224) (lf 107756703219738) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 9297843639466133225488) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 9150666024534118629430) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889919) (lf 8707502788712033533960) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12416393353) (lf 963859941058854942) (lf 1107993268392067108) (lf 12416393353)) (node (lf 2105535) (lf 1135009370880311320) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 74769206878216) (lf 2105565) (lf 2105565)) (node (lf 3473693) (lf 8781289767206029213708) (lf 3473693) (lf 3473693))) (node (node (lf 57727112241161) (lf 981880382318731310) (lf 945864778902454322) (lf 57727112241161)) (node (lf 14832738501) (lf 9298239962830412316700) (lf 14832738501) (lf 14832738501)) (node (lf 132507192074449) (lf 1062938032812687382) (lf 132507192074449) (lf 132507192074449)) (node (lf 3490121) (lf 675618011981463566) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1812062219) (lf 3277179) (lf 1062931982679572502) (lf 1812062219)) (node (lf 31339638579237) (lf 981897974504865859) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368581) (lf 981886984891613228) (lf 14564368581) (lf 14564368581)) (node (lf 207816020156506) (lf 945864784204152902) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 7674638256168252833928) (lf 918823944382414872) (lf 107756703334426) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 9297915697060171284496) (lf 8389107757) (lf 8389107757)) (node (lf 16846135515) (lf 1144030866067931220) (lf 16846135515) (lf 16846135515)) (node (lf 3162371) (lf 1107960283042889736) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 102265857007656) (lf 1108015258624950308) (lf 85837127663781805736280076)) (node (lf 42336097181701) (lf 6198817663272125448220) (lf 42336097181701) (lf 42336097181701)) (node (lf 1621361844068098088) (lf 88520081489932) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211559) (lf 76969169682444) (lf 3211559) (lf 3211559))) (node (node (lf 19998801930) (lf 1135006073083625524) (lf 1108016358136594482) (lf 19998801930)) (node (lf 12322848423588720590862) (lf 9371765731446508404766) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 2007157) (lf 141301337702426) (lf 2007157) (lf 2007157)) (node (lf 3293523) (lf 78067876003854) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112710479126669) (lf 3539327) (lf 891795194289471510) (lf 112710479126669)) (node (lf 65425170161715) (lf 1144030864524427348) (lf 65425170161715) (lf 65425170161715)) (node (lf 103367511432038939215151174) (lf 981886985025830958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 1157560358258262098) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1107994367903711258) (lf 1237015)) (node (lf 8523341879) (lf 963849490866438160) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 954876376337989704) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 1098953083654029320) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 819749701120606252) (lf 1071964470836232230) (lf 105014031999119)) (node (lf 14362984647) (lf 7822176177757792567324) (lf 14362984647) (lf 14362984647)) (node (lf 132507057627309) (lf 78067540377614) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506479) (lf 945832893065084940) (lf 3506479) (lf 3506479))) (node (node (lf 1062952877965025420) (lf 12483584072) (lf 8707908145663846449220) (lf 1062952877965025420)) (node (lf 5436465229) (lf 7896134291938117009438) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513849524) (lf 141302814277668) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3318163) (lf 1071934784022036494) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9961593105863934074890) (lf 783715955024183312) (lf 8707754997987748134934) (lf 9961593105863934074890)) (node (lf 3825655861) (lf 1117024657037197379) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 9150666023434607001652) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664527037) (lf 1108019656671526945) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 819742003801809042) (lf 774708756708950046) (lf 135247849373732) (lf 819742003801809042)) (node (lf 516145) (lf 837764098891808792) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 9372081008709192351820) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 8781541966586139164680) (lf 3211543) (lf 3211543))) (node (node (lf 29139809902597) (lf 1144008874291871788) (lf 1126027458379579430) (lf 29139809902597)) (node (lf 14631420108) (lf 1144016570403504156) (lf 14631420108) (lf 14631420108)) (node (lf 132507191861423) (lf 1071945231530573838) (lf 132507191861423) (lf 132507191861423)) (node (lf 3506497) (lf 9002902897670079692812) (lf 3506497) (lf 3506497))) (node (node (lf 130854635831471) (lf 138550948683900) (lf 9076743949046417866822) (lf 130854635831471)) (node (lf 1080978823360118928) (lf 1134999473396187176) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140204310421719) (lf 141303082745894) (lf 140204310421719) (lf 140204310421719)) (node (lf 3244397) (lf 9002893891570336563214) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 9076689875064563744782) (lf 548869)) (node (lf 1450033) (lf 113260637044808) (lf 8781713137456840015942) (lf 1450033)) (node (lf 1522266157712302146) (lf 8043699242826365239336) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1117028513516011702) (lf 108862456250418) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 113811198828687) (lf 79169669586960) (lf 9076743922658138800150) (lf 113811198828687)) (node (lf 3825639449) (lf 1135043456478969976) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 981886985562701878) (lf 5973401673) (lf 5973401673)) (node (lf 9445872510601273245884) (lf 630578717172793352) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1253401) (lf 819741998096760862) (lf 127550328553508) (lf 1253401)) (node (lf 499745) (lf 6715425574329711493144) (lf 499745) (lf 499745)) (node (lf 778321) (lf 9298239993616737894484) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 8707908112678497615880) (lf 3408153) (lf 3408153))) (node (node (lf 1315079681447600132) (lf 102266258874414) (lf 1126030756914511910) (lf 1315079681447600132)) (node (lf 1679437) (lf 1134992876326420508) (lf 1679437) (lf 1679437)) (node (lf 139654017433774) (lf 88520752660502) (lf 139654017433774) (lf 139654017433774)) (node (lf 3342661) (lf 9076743917160580661260) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40134926082057) (lf 3309943) (lf 945838390623027222) (lf 40134926082057)) (node (lf 11879686289) (lf 963882481382768716) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 9372062974519473537064) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641238713) (lf 945863682545041476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 114908697059469) (lf 1143993478645571600) (lf 134148203511834) (lf 114908697059469)) (node (lf 12752224443) (lf 7895909104260166680592) (lf 12752224443) (lf 12752224443)) (node (lf 1794139) (lf 117660227125320) (lf 1794139) (lf 1794139)) (node (lf 1153061709118554302) (lf 675614714251886600) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 50029725442059) (lf 1080950779504255006) (lf 1098987168514752548) (lf 50029725442059)) (node (lf 1515697) (lf 981868287690866712) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 882794046778015752) (lf 2105553) (lf 2105553)) (node (lf 3440927) (lf 8707538819708075819020) (lf 3440927) (lf 3440927))) (node (node (lf 128104984289417) (lf 1144009973803499566) (lf 1107994367903711282) (lf 128104984289417)) (node (lf 15906480269) (lf 837764099294461982) (lf 15906480269) (lf 15906480269)) (node (lf 132506789224625) (lf 1107967979624341526) (lf 132506789224625) (lf 132506789224625)) (node (lf 3539277) (lf 9002686725987477143566) (lf 3539277) (lf 3539277)))) (node (node (node (lf 15944059559941) (lf 3416479) (lf 82466727837718) (lf 15944059559941)) (node (lf 11363716799950966136868) (lf 1135020366734786638) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1761367) (lf 9150503889449974857772) (lf 1761367) (lf 1761367)) (node (lf 139105067229403) (lf 1071965573770756166) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 12147957907) (lf 1080953530968047640) (lf 135247849472026) (lf 12147957907)) (node (lf 16980091067) (lf 7822203192758487072784) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 1135026965348057178) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 945830694041714696) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 954855490918711336) (lf 1126034055449444388) (lf 1302559)) (node (lf 11953868501719538221060) (lf 711654507863588892) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16644907176) (lf 882794047046451212) (lf 16644907176) (lf 16644907176)) (node (lf 3375401) (lf 1062926485121433612) (lf 3375401) (lf 3375401))) (node (node (lf 4094009381) (lf 918834390481076278) (lf 8707755023276515573828) (lf 4094009381)) (node (lf 14027448519) (lf 963872585442574366) (lf 14027448519) (lf 14027448519)) (node (lf 1675407238955171892) (lf 141303216979994) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3473749) (lf 1044913185855143950) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112161729937549) (lf 12483584067) (lf 1098960780235522070) (lf 112161729937549)) (node (lf 65424633159703) (lf 1117010366271782998) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 927837185985019950) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366077) (lf 1108013059601661985) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1252030385236410391) (lf 918823944650850332) (lf 1099008059235991578) (lf 1252030385236410391)) (node (lf 12819325103) (lf 5829873772398985314328) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1080981565829988424) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 1044909887320375304) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 918828892922937388) (lf 1071965570347876390) (lf 1318945)) (node (lf 57729259987013) (lf 837769596718465052) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554371571884) (lf 882783596853862414) (lf 138554371571884) (lf 138554371571884)) (node (lf 3309875) (lf 7305793435686459179020) (lf 3309875) (lf 3309875))) (node (node (lf 3288719375) (lf 113262180548675) (lf 9224434994127162933316) (lf 3288719375)) (node (lf 7583965261) (lf 8043591156435308150824) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 134151224066084) (lf 66528440148023) (lf 66528440148023)) (node (lf 3490145) (lf 891790796242960398) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1327250) (lf 3408241) (lf 8707908115977032499214) (lf 1327250)) (node (lf 7583703087) (lf 117658683621448) (lf 8781695129655400267858) (lf 7583703087)) (node (lf 133605361377491) (lf 7896161319033439420456) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393833) (lf 141303082745906) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 927837191354318991) (lf 954852740864573456) (lf 9076861016248450646038) (lf 927837191354318991)) (node (lf 8120639513) (lf 1144052852273938499) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 963870381587365942) (lf 8120901717) (lf 8120901717)) (node (lf 69826975227999) (lf 5534662808028219293704) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 84628054252200188107210760) (lf 86866250981406) (lf 135247849472036) (lf 84628054252200188107210760)) (node (lf 401441) (lf 7822239225953552613400) (lf 401441) (lf 401441)) (node (lf 761889) (lf 10805583898) (lf 761889) (lf 761889)) (node (lf 3522841) (lf 9003083039456151584776) (lf 3522841) (lf 3522841))) (node (node (lf 161631833489447) (lf 927837191689322542) (lf 891820483057057842) (lf 161631833489447)) (node (lf 12249124504285802504260) (lf 8855364982673246896156) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 111225898279995991999184976) (lf 882794047717539862) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3260743) (lf 9003074034455920082956) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10201727113) (lf 3449251) (lf 1125982378402201622) (lf 10201727113)) (node (lf 16174686353) (lf 1117004868713644108) (lf 16174686353) (lf 16174686353)) (node (lf 119311307530437) (lf 9150395803058917769260) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812229816) (lf 1157554859760517188) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97316510998665) (lf 756694357796782104) (lf 107756703236122) (lf 97316510998665)) (node (lf 16778756283) (lf 837756401773428752) (lf 16778756283) (lf 16778756283)) (node (lf 52232909905947) (lf 138550948364360) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056893) (lf 8559964864919107715080) (lf 1056893) (lf 1056893))) (node (node (lf 1270064574820999178) (lf 1134993975838007326) (lf 1071972167417741348) (lf 1270064574820999178)) (node (lf 2105521) (lf 8855364980474223640600) (lf 2105521) (lf 2105521)) (node (lf 1990819) (lf 1071945231127920648) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 76968364294156) (lf 3178789) (lf 3178789))) (node (node (lf 127555161366664) (lf 98966985834548) (lf 1071972167417741362) (lf 127555161366664)) (node (lf 130305886822541) (lf 837765198806106142) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818463007429755056) (lf 10804822042) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3457359) (lf 78067875921934) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42334217707533) (lf 3539325) (lf 1044917583901671446) (lf 42334217707533)) (node (lf 1499191) (lf 963886879429279828) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 8043744281021662281772) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204578660539) (lf 1157562556476244038) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14295670937) (lf 1144003925751349272) (lf 1062957271447273498) (lf 14295670937)) (node (lf 12684992669) (lf 954865385248292880) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 1144046259230720112) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 1107960283042971656) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870927) (lf 1116985077504344104) (lf 127550328553510) (lf 34636696870927)) (node (lf 1736901) (lf 7895918118056491204636) (lf 1736901) (lf 1736901)) (node (lf 68727060930605) (lf 1157540562351046668) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162411) (lf 891789696731234316) (lf 3162411) (lf 3162411))) (node (node (lf 7315234829) (lf 981884785264377910) (lf 9224263857341322543172) (lf 7315234829)) (node (lf 114912858267791) (lf 1135009371282964510) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028053) (lf 10804838436) (lf 139104933028053) (lf 139104933028053)) (node (lf 3424599) (lf 1107963581577854990) (lf 3424599) (lf 3424599)))) (node (node (node (lf 25840603766799) (lf 734170311808974864) (lf 7748515298953851863062) (lf 25840603766799)) (node (lf 104465954168982) (lf 1144031961552699459) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804250415255) (lf 9372026949020989390894) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672121417788) (lf 1157559260491448428) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047979033116695) (lf 981874339434151964) (lf 107756703236132) (lf 1252047979033116695)) (node (lf 12819292319) (lf 837756402310299672) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 1144050653250650184) (lf 6376087639) (lf 6376087639)) (node (lf 3326223) (lf 1125974681821003784) (lf 3326223) (lf 3326223))) (node (node (lf 270353) (lf 963864889196724268) (lf 1062964968028782630) (lf 270353)) (node (lf 57729259970569) (lf 927843788289327132) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574767) (lf 1157533965415399438) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506485) (lf 8781532961585907662860) (lf 3506485) (lf 3506485))) (node (node (lf 7449600047) (lf 117660227125315) (lf 9076897070334237114436) (lf 7449600047)) (node (lf 7583965201) (lf 8855256902879259574312) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537855774774) (lf 141304022384676) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3195235) (lf 1071934784022134798) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 2483134469) (lf 3506545) (lf 8781713106670514438158) (lf 2483134469)) (node (lf 3288670225) (lf 131948912115779) (lf 9076897078030818508882) (lf 3288670225)) (node (lf 981902380739747986) (lf 8043744278822639026216) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 113643749955258445145505848) (lf 135247849472033) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44531361898505) (lf 981863889644314640) (lf 9076897045045469675542) (lf 44531361898505)) (node (lf 16711622839) (lf 7600743184681767469072) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 1144014369366540342) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186097745982) (lf 7231763262812585050120) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14563877015) (lf 927828389891956766) (lf 1044942872669356068) (lf 14563877015)) (node (lf 1564857) (lf 954865385785163800) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 630578723279699976) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 7231763265011608305676) (lf 3375389) (lf 3375389))) (node (node (lf 22542605918217) (lf 963865988708352046) (lf 1071964470836232242) (lf 22542605918217)) (node (lf 14027432133) (lf 8043744272225569259548) (lf 14027432133) (lf 14027432133)) (node (lf 132507192107241) (lf 945844442500841494) (lf 132507192107241) (lf 132507192107241)) (node (lf 3408201) (lf 9224470992137856385036) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1006739467) (lf 3187075) (lf 891795194289356822) (lf 1006739467)) (node (lf 20535738419) (lf 954876381639639118) (lf 20535738419) (lf 20535738419)) (node (lf 134704470319301) (lf 9371765739143089799212) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979483) (lf 1126007669787672644) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674566190327676371080) (lf 819744752580083736) (lf 134148203528218) (lf 7674566190327676371080)) (node (lf 4094074909) (lf 756683907067609104) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844770185242) (lf 1144026468021420108) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2105597) (lf 882780298318921736) (lf 2105597) (lf 2105597))) (node (node (lf 51129237069837) (lf 783718705078321192) (lf 1062977062656868388) (lf 51129237069837)) (node (lf 581699) (lf 8855401009271242670104) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 639588115115261964) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 1062926485121351692) (lf 3309861) (lf 3309861))) (node (node (lf 163830319906826) (lf 963869287243235380) (lf 1108013059601662002) (lf 163830319906826)) (node (lf 52232104501263) (lf 837769596852682782) (lf 52232104501263) (lf 52232104501263)) (node (lf 16846348531) (lf 108856349040666) (lf 16846348531) (lf 16846348531)) (node (lf 3195219) (lf 1071934784021938190) (lf 3195219) (lf 3195219)))) (node (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 1107967979624382486) (lf 81000834017446539126980612)) (node (lf 65424767508503) (lf 1117009266760155220) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 7600878309163263246382) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663316666) (lf 1157555960211685458) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 116560313385106) (lf 756694358065217564) (lf 1126007667169984538) (lf 116560313385106)) (node (lf 1564735) (lf 1144016569598197776) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1080976068271767624) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 1044909887320277000) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 1144006672785104936) (lf 891820483057057830) (lf 86441664369572614550798358)) (node (lf 1468216364308684866) (lf 837761900136955932) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1639378441399271468) (lf 1157562552583929868) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3309867) (lf 1107962482066243596) (lf 3309867) (lf 3309867))) (node (node (lf 103365905588364) (lf 1135007169977540662) (lf 9002956971651933814852) (lf 103365905588364)) (node (lf 16040714383) (lf 963857187447832606) (lf 16040714383) (lf 16040714383)) (node (lf 1135043461982863572) (lf 107762944606244) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3359067) (lf 891790796242862094) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43433863667727) (lf 711647910458277904) (lf 9224254824853300346902) (lf 43433863667727)) (node (lf 1107989974287310998) (lf 1135026963804553306) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116066455) (lf 963872586918969396) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245757) (lf 1157559260625666158) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118209782161559) (lf 1134996726765027356) (lf 129749620146212) (lf 118209782161559)) (node (lf 17114325151) (lf 7822176175558769311768) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 9372026965513663807564) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 8707745983091911983112) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 1116987276527599660) (lf 1062977062656868390) (lf 1319057)) (node (lf 99135754527527676485877768) (lf 1080966175620202524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1648386740299874350) (lf 1062938032275816462) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3408193) (lf 7748524300655548481548) (lf 3408193) (lf 3408193))) (node (node (lf 131403519221903) (lf 131953878499395) (lf 8707809067571555745862) (lf 131403519221903)) (node (lf 16174948557) (lf 927833887450136616) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672215) (lf 115459526115366) (lf 140204444672215) (lf 140204444672215)) (node (lf 3342691) (lf 7748515294555805351950) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 13745036271621) (lf 3211639) (lf 82465922433046) (lf 13745036271621)) (node (lf 11879702697) (lf 138546787188803) (lf 9224480053213180903534) (lf 11879702697)) (node (lf 1744981) (lf 9371909852132142661672) (lf 1744981) (lf 1744981)) (node (lf 136905775554745) (lf 891820489163980868) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 82209907429036952849072136) (lf 1116971880478695440) (lf 108856349065242) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 5829873768000938803216) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 9372026953419035902006) (lf 16711885013) (lf 16711885013)) (node (lf 140204578824383) (lf 9002650693891923230728) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14563877001) (lf 963857187447791646) (lf 945864778902454308) (lf 14563877001)) (node (lf 1548473) (lf 1144016570135068696) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 88519813136392) (lf 1810593) (lf 1810593)) (node (lf 3490077) (lf 9076437672385918910476) (lf 3490077) (lf 3490077))) (node (node (lf 57727112224777) (lf 1080959579020197934) (lf 1044943972181000242) (lf 57727112224777)) (node (lf 15906480325) (lf 6715371534432717832222) (lf 15906480325) (lf 15906480325)) (node (lf 132507192074417) (lf 1071945232067444758) (lf 132507192074417) (lf 132507192074417)) (node (lf 3539273) (lf 7231799294908138962958) (lf 3539273) (lf 3539273)))) (node (node (node (lf 122891) (lf 3309947) (lf 1071939182068531222) (lf 122891)) (node (lf 33538661834789) (lf 1080977171206242382) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443449557) (lf 1135009372222488620) (lf 16443449557) (lf 16443449557)) (node (lf 207816154374234) (lf 1157540566243360838) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 1237139) (lf 927831143637172248) (lf 108856349179930) (lf 1237139)) (node (lf 8389107741) (lf 6420241635954756255760) (lf 8389107741) (lf 8389107741)) (node (lf 16846119123) (lf 981902378993926230) (lf 16846119123) (lf 16846119123)) (node (lf 3187075) (lf 74769341120520) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020239958028) (lf 92369916067880) (lf 1126029657402867748) (lf 10478164998020239958028)) (node (lf 46734143692805) (lf 6346391615862070296604) (lf 46734143692805) (lf 46734143692805)) (node (lf 136905372803241) (lf 88520081571852) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227943) (lf 882782497342259212) (lf 3227943) (lf 3227943))) (node (node (lf 19998818314) (lf 1144013272338382900) (lf 1126030756914511922) (lf 19998818314)) (node (lf 12322920481182758518798) (lf 102265185173534) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68727597867093) (lf 127554154201114) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342675) (lf 78068681310222) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112711552868493) (lf 89620801413150) (lf 945838390623223830) (lf 112711552868493)) (node (lf 30239992635415) (lf 1144030862041055299) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 1080966176828162094) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727732084845) (lf 1126015366369067090) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30238650343447) (lf 102265521405980) (lf 1062964968028782618) (lf 30238650343447)) (node (lf 4228243487) (lf 1080943082922901520) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 1080977167783411784) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 1107960283042988040) (lf 3211529) (lf 3211529))) (node (node (lf 855771900802154638) (lf 102266125443116) (lf 1107993268392067110) (lf 855771900802154638)) (node (lf 1687751) (lf 7895963154052764991516) (lf 1687751) (lf 1687751)) (node (lf 139104127393965) (lf 88520215707662) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162419) (lf 1044912086343630860) (lf 3162419) (lf 3162419))) (node (node (lf 129754989961356) (lf 12482838595) (lf 8781695121958818873412) (lf 129754989961356)) (node (lf 5436465225) (lf 7895981175048344272936) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982617780) (lf 129753177489444) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3375457) (lf 1098956382188912654) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9961593105864873598986) (lf 810737552788455440) (lf 9002902903167637831702) (lf 9961593105864873598986)) (node (lf 3825655849) (lf 1135039058432458864) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270018969750) (lf 102266795786294) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513900345131228) (lf 1157560360539963508) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 963857191877664914) (lf 783715955963707422) (lf 137447141064740) (lf 963857191877664914)) (node (lf 516129) (lf 7822194189957278826520) (lf 516129) (lf 516129)) (node (lf 6375989279) (lf 8855392031758801862734) (lf 6375989279) (lf 6375989279)) (node (lf 3277079) (lf 8560235080896750436360) (lf 3277079) (lf 3277079))) (node (node (lf 29140078338053) (lf 1144008871808360492) (lf 1071986461069115430) (lf 29140078338053)) (node (lf 14631420108) (lf 927827290380369948) (lf 14631420108) (lf 14631420108)) (node (lf 140203773255855) (lf 1098966829294845966) (lf 140203773255855) (lf 140203773255855)) (node (lf 3522881) (lf 8560235083095773691916) (lf 3522881) (lf 3522881))) (node (node (lf 130853696299150) (lf 138550948364355) (lf 8707908146763358076998) (lf 130853696299150)) (node (lf 1728595) (lf 1144006672785145896) (lf 1728595) (lf 1728595)) (node (lf 140204310421687) (lf 130852689133606) (lf 140204310421687) (lf 140204310421687)) (node (lf 3342701) (lf 9076680867865308987406) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 548875) (lf 3309935) (lf 8781596013080202592270) (lf 548875)) (node (lf 3288719405) (lf 113254932742211) (lf 9003083073541012045894) (lf 3288719405)) (node (lf 1522266157846519874) (lf 9371864816135868874792) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1144050661371592886) (lf 115454224252961) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 95668115996815) (lf 918823943845543952) (lf 8781695096670051434518) (lf 95668115996815)) (node (lf 8120639541) (lf 1135043453861691459) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 1135009372893577270) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 630578717978099720) (lf 2089087) (lf 2089087))) (node (node (lf 10330428900450345598984) (lf 102265521422366) (lf 129749620244516) (lf 10330428900450345598984)) (node (lf 466993) (lf 837768496938385432) (lf 466993) (lf 466993)) (node (lf 778273) (lf 9150666042126304673878) (lf 778273) (lf 778273)) (node (lf 3424537) (lf 8781695088973470040072) (lf 3424537) (lf 3424537))) (node (node (lf 30239724216359) (lf 95668450951214) (lf 1108019656671526950) (lf 30239724216359)) (node (lf 59929625468997) (lf 7822338307344378200092) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 88520752676886) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 8707908114877520871436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205143287027277828) (lf 3375481) (lf 1071939182068449302) (lf 9740205143287027277828)) (node (lf 16174686381) (lf 981896879892283468) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731908) (lf 7527082324569524437036) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641107641) (lf 1044942876494856260) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 97316511015049) (lf 734172511369134104) (lf 135247849357338) (lf 97316511015049)) (node (lf 137451705696443) (lf 6198817656675055681552) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978131) (lf 119859250413640) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153061708850118846) (lf 7231799291609604079624) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 50029859659787) (lf 1116982328389730334) (lf 1107994367903711268) (lf 50029859659787)) (node (lf 1515681) (lf 1080947480969412632) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 891801246032773128) (lf 1712289) (lf 1712289)) (node (lf 3473695) (lf 9076473701182937939980) (lf 3473695) (lf 3473695))) (node (node (lf 128105521160329) (lf 1144009971319988270) (lf 1126008766681628722) (lf 128105521160329)) (node (lf 130306155323589) (lf 7527046288075924013086) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818464107210014928) (lf 1107974029086474262) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3359055) (lf 9076473702282449567758) (lf 3359055) (lf 3359055)))) (node (node (node (lf 24740152582149) (lf 3441021) (lf 882787994900414486) (lf 24740152582149)) (node (lf 16443187381) (lf 1135020364117164099) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587159) (lf 9371864818334892130348) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067229371) (lf 1107994370789785670) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14295441555) (lf 1116982327987077144) (lf 137447141163034) (lf 14295441555)) (node (lf 12685058221) (lf 837768496401514512) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1144034164602814554) (lf 8389369947) (lf 8389369947)) (node (lf 3260675) (lf 1044909887320260616) (lf 3260675) (lf 3260675))) (node (node (lf 17044242358287) (lf 963862690173468712) (lf 107756703334438) (lf 17044242358287)) (node (lf 11953868503918561476612) (lf 7526983236581629083676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136355549880488) (lf 891801246301208588) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424553) (lf 1071933684510392332) (lf 3424553) (lf 3424553))) (node (node (lf 3020201997) (lf 927841589735833654) (lf 8781541999571487998020) (lf 3020201997)) (node (lf 16040730831) (lf 981886983952089118) (lf 16040730831) (lf 16040730831)) (node (lf 139104933028083) (lf 134151224066074) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539285) (lf 1062927584633061390) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112161730035853) (lf 117658683621443) (lf 1107967979624480790) (lf 112161730035853)) (node (lf 93696104730989123407757334) (lf 1135024764781297750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 954858784151896110) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658419804) (lf 1157560359734657128) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1252047977422454807) (lf 927831143905607708) (lf 1126029657402867738) (lf 1252047977422454807)) (node (lf 12819325087) (lf 837755302798655512) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 1117010363385823304) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 1062924286098292744) (lf 3244303) (lf 3244303))) (node (node (lf 270367) (lf 927836092177694764) (lf 1098987168514752550) (lf 270367)) (node (lf 40136939708425) (lf 9371765730346996776988) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135039063399170220) (lf 882794047180668942) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3326259) (lf 7748515293456293724172) (lf 3326259) (lf 3326259))) (node (node (lf 7449485359) (lf 116560716128340) (lf 9003083072441500418116) (lf 7449485359)) (node (lf 5436448785) (lf 837769597523771432) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 135247849357345) (lf 69826975031351) (lf 69826975031351)) (node (lf 3514795) (lf 945833992576712718) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 872488965) (lf 3441009) (lf 8781695092272004923406) (lf 872488965)) (node (lf 3288703017) (lf 117653516124227) (lf 8781713144053909782610) (lf 3288703017)) (node (lf 133605092909203) (lf 8043735271623384268840) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393817) (lf 130852689133618) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 113261375897743) (lf 963859940119330832) (lf 9003083047152732979222) (lf 113261375897743)) (node (lf 12416639157) (lf 5756068777307456864272) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 981884780365283382) (lf 5973385241) (lf 5973385241)) (node (lf 69826975227967) (lf 639585916293333000) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10330573028833030774792) (lf 918823944785068062) (lf 137447141163044) (lf 10330573028833030774792)) (node (lf 1056817) (lf 8043600154838469885976) (lf 1056817) (lf 1056817)) (node (lf 1056857) (lf 134151224172660) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 639588115316588556) (lf 3244315) (lf 3244315))) (node (node (lf 161631833538599) (lf 927837185984978990) (lf 945863679390810162) (lf 161631833538599)) (node (lf 12249052440094493409292) (lf 8043735265026314502172) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 111225898279995991998988336) (lf 882787998994300950) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293511) (lf 9076861010750892507148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11275468937) (lf 3473785) (lf 82465922514966) (lf 11275468937)) (node (lf 8855234388183685070992) (lf 1135019267223158860) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564368595) (lf 9297969755648862617644) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302006923448) (lf 1098986072023400516) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 114908697043081) (lf 774708756306296856) (lf 108856349081626) (lf 114908697043081)) (node (lf 16778772667) (lf 711647910793822224) (lf 16778772667) (lf 16778772667)) (node (lf 67626341195803) (lf 139650460008520) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056889) (lf 8781325793804024987656) (lf 1056889) (lf 1056889))) (node (node (lf 1270064574955216906) (lf 1144003926154002462) (lf 1098993765584617508) (lf 1270064574955216906)) (node (lf 2105505) (lf 7896161310237346398232) (lf 2105505) (lf 2105505)) (node (lf 1982626) (lf 1098966828892192776) (lf 1982626) (lf 1982626)) (node (lf 3195173) (lf 76969169600524) (lf 3195173) (lf 3195173))) (node (node (lf 127555698237576) (lf 918833290969448500) (lf 1108000964973576242) (lf 127555698237576)) (node (lf 130306960629901) (lf 783713201413275678) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 10804838426) (lf 16577896691) (lf 16577896691)) (node (lf 3490127) (lf 78068681228302) (lf 3490127) (lf 3490127)))) (node (node (node (lf 24740957888517) (lf 3359103) (lf 1062931982679588886) (lf 24740957888517)) (node (lf 31339772796967) (lf 963886874261880899) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641470535) (lf 9150548925446248644652) (lf 52232641470535) (lf 52232641470535)) (node (lf 138005018534075) (lf 1157552661676752978) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 14295670941) (lf 1143997876692082712) (lf 1071964470836232218) (lf 14295670941)) (node (lf 16980091053) (lf 981886983012565008) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1135043458022473848) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 74770146443272) (lf 3326211) (lf 3326211))) (node (node (lf 52228882915343) (lf 1116985074618228776) (lf 130849266090022) (lf 52228882915343)) (node (lf 14228750533) (lf 8855148809891132719132) (lf 14228750533) (lf 14228750533)) (node (lf 62129722466349) (lf 1157554856002420748) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195179) (lf 1044912086343532556) (lf 3195179) (lf 3195179))) (node (node (lf 59926403915789) (lf 1080963977066709046) (lf 8560235113882099269700) (lf 59926403915789)) (node (lf 131405666967695) (lf 1144016570537721886) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104933028021) (lf 17247289380) (lf 139104933028021) (lf 139104933028021)) (node (lf 3473751) (lf 1125977980355772430) (lf 3473751) (lf 3473751)))) (node (node (node (lf 43432789811215) (lf 734172510832263184) (lf 8781532967083465801750) (lf 43432789811215)) (node (lf 135252682408119) (lf 1080983768276009050) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804116164807) (lf 837769598329077812) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 1108015261510713452) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100615582834835) (lf 1080953531236483100) (lf 108856349081636) (lf 100615582834835)) (node (lf 17114325175) (lf 7600770210677578252312) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 8043735291414593568844) (lf 6376087631) (lf 6376087631)) (node (lf 3375377) (lf 7305793433487435923464) (lf 3375377) (lf 3375377))) (node (node (lf 1319071) (lf 981879282807103532) (lf 1071972167417741350) (lf 1319071)) (node (lf 99135754527527676485877828) (lf 954865386053599260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856700463) (lf 945844441963970574) (lf 62129856700463) (lf 62129856700463)) (node (lf 3359031) (lf 9002893890470824935436) (lf 3359031) (lf 3359031))) (node (node (lf 7449468943) (lf 119859251011674) (lf 9224471022924181962820) (lf 7449468943)) (node (lf 14027448525) (lf 9150404808059149271080) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672243) (lf 10804936742) (lf 140204444672243) (lf 140204444672243)) (node (lf 3228003) (lf 1107963581577969678) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 4630618117) (lf 3539313) (lf 9003083042754686468110) (lf 4630618117)) (node (lf 7583703081) (lf 136350381572168) (lf 9076870068527682142312) (lf 7583703081)) (node (lf 1089988771796639890) (lf 8855401018067335692328) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 113643749955257345633878072) (lf 141303753916466) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 44533509398537) (lf 1080953530431176720) (lf 9224480004834669281302) (lf 44533509398537)) (node (lf 12416622761) (lf 7822104113566684741648) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 9371864823832450269238) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711701987074490430) (lf 7305550239107557474312) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 119307280507017) (lf 954852741804097566) (lf 1062957271447273508) (lf 119307280507017)) (node (lf 1564849) (lf 963872585039921176) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 725157614459142152) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 8559928838321111941132) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241189) (lf 963865983540813870) (lf 1107993268392067122) (lf 57727112241189)) (node (lf 15906513101) (lf 8855401011470265925660) (lf 15906513101) (lf 15906513101)) (node (lf 132507192107217) (lf 1044923634303172630) (lf 132507192107217) (lf 132507192107217)) (node (lf 3424585) (lf 675618011176157198) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1812045835) (lf 3219847) (lf 945838390623109142) (lf 1812045835)) (node (lf 20535754803) (lf 963883580894396494) (lf 20535754803) (lf 20535754803)) (node (lf 14295916741) (lf 102266124697644) (lf 14295916741) (lf 14295916741)) (node (lf 1702429936701104218) (lf 1126007667640188996) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 7674638256168252850316) (lf 102265521373208) (lf 135247849373722) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 7600815242275805528080) (lf 8389107765) (lf 8389107765)) (node (lf 14832853203) (lf 981897980947415118) (lf 14832853203) (lf 14832853203)) (node (lf 2105593) (lf 891787497707880456) (lf 2105593) (lf 2105593))) (node (node (lf 10478164982626875817996) (lf 810740302842593320) (lf 1071984262045827108) (lf 10478164982626875817996)) (node (lf 680003) (lf 9298239960631389061144) (lf 680003) (lf 680003)) (node (lf 62129453998121) (lf 725157614727577612) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 1107962482066145292) (lf 3326245) (lf 3326245))) (node (node (lf 19998818348) (lf 1080962877555081268) (lf 1126027458379579442) (lf 19998818348)) (node (lf 61028197523471) (lf 819741998432305182) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 108862456250394) (lf 16577880275) (lf 16577880275)) (node (lf 3227987) (lf 1098956382188814350) (lf 3227987) (lf 3227987)))) (node (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 1125982378402299926) (lf 81000834017453136196747268)) (node (lf 34638307680295) (lf 1117009263874179139) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003799) (lf 7822239238048180518958) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135045111048782010) (lf 1157559258746617938) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 116560313417874) (lf 774708756574732316) (lf 945864778902454298) (lf 116560313417874)) (node (lf 4228309039) (lf 927820693310603280) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 1135019264605519944) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 1062924286098194440) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 783720904101576748) (lf 945863679390810150) (lf 86441664369572614550798350)) (node (lf 1468220762355195970) (lf 756690504137375772) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 139104396091597) (lf 675618011645919246) (lf 139104396091597) (lf 139104396091597)) (node (lf 3326251) (lf 882782497342373900) (lf 3326251) (lf 3326251))) (node (node (lf 129754989985965) (lf 1144014371850010678) (lf 9076743947946906239044) (lf 129754989985965)) (node (lf 1071971074416623758) (lf 1080950779504295966) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1135043461982863540) (lf 141300532297764) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3391835) (lf 945833992576614414) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9961448981879765196810) (lf 756694357259911184) (lf 7748524306153106620438) (lf 9961448981879765196810)) (node (lf 135252682399894) (lf 1144034160575987779) (lf 135252682399894) (lf 135252682399894)) (node (lf 1108004270019068102) (lf 981886985428484148) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067180221) (lf 1157560360137310318) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100615985488019) (lf 1144003926019784732) (lf 130849265991716) (lf 100615985488019)) (node (lf 9371806279240076607646) (lf 7895963151853741735960) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604055) (lf 9298276018015710412876) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 8781532959386884407304) (lf 3490065) (lf 3490065))) (node (node (lf 29140078370853) (lf 1135001675037114412) (lf 1071984262045827110) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 1116994972639232028) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203907735759) (lf 1157554856136638478) (lf 140203907735759) (lf 140203907735759)) (node (lf 3440961) (lf 8707754992490189996044) (lf 3440961) (lf 3440961))) (node (node (lf 131404458745999) (lf 136351925428344) (lf 8781596043866528170054) (lf 131404458745999)) (node (lf 14027432081) (lf 963862685005971496) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 127550328455201) (lf 140204444672183) (lf 140204444672183)) (node (lf 3211625) (lf 8560172033800502018062) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 22541666230281) (lf 3228023) (lf 82466727739414) (lf 22541666230281)) (node (lf 11879702673) (lf 139648916504648) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 9371927866530652176424) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775456473) (lf 891820487016497220) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82209907429036952849055752) (lf 1134996725959720976) (lf 115454224138266) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 6198808649475800924176) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 9372062982216054931510) (lf 14564368537) (lf 14564368537)) (node (lf 140204310388927) (lf 675614712641273864) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7969822190145161576584) (lf 981874339568369694) (lf 1044943972181000228) (lf 7969822190145161576584)) (node (lf 1548465) (lf 927825091357114392) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 74769341095944) (lf 1777873) (lf 1777873)) (node (lf 3522845) (lf 675616911664529420) (lf 3522845) (lf 3522845))) (node (node (lf 57727649128457) (lf 1116988376039227438) (lf 1062958370958917682) (lf 57727649128457)) (node (lf 13758931085) (lf 837761900271173662) (lf 13758931085) (lf 13758931085)) (node (lf 132507191877809) (lf 1098960780235382806) (lf 132507191877809) (lf 132507191877809)) (node (lf 3391821) (lf 7305586271203111387150) (lf 3391821) (lf 3391821)))) (node (node (node (lf 221195) (lf 3342715) (lf 1098960780235407382) (lf 221195)) (node (lf 64325524299827) (lf 1080977167783411779) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832804037) (lf 1144016571477245996) (lf 14832804037) (lf 14832804037)) (node (lf 140204713140467) (lf 1044943976006484038) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1728659) (lf 927825091357073432) (lf 115454224252954) (lf 1728659)) (node (lf 12685107381) (lf 837764098354937872) (lf 12685107381) (lf 12685107381)) (node (lf 137453719216338) (lf 1144031965579558998) (lf 137453719216338) (lf 137453719216338)) (node (lf 3195139) (lf 74770146426888) (lf 3195139) (lf 3195139))) (node (node (lf 12684861581) (lf 92363809120296) (lf 1099009158747635748) (lf 12684861581)) (node (lf 46734412128261) (lf 6420178592157042720796) (lf 46734412128261) (lf 46734412128261)) (node (lf 16644964585) (lf 141296639705100) (lf 16644964585) (lf 16644964585)) (node (lf 3260711) (lf 891789696731217932) (lf 3260711) (lf 3260711))) (node (node (lf 1417261) (lf 102266796531766) (lf 1108019656671526962) (lf 1417261)) (node (lf 12322920488879407095822) (lf 918836589168787486) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 68727597867061) (lf 129753177489434) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375445) (lf 882783596853886990) (lf 3375445) (lf 3375445)))) (node (node (node (lf 112711552966797) (lf 94568939282476) (lf 1044917583901769750) (lf 112711552966797)) (node (lf 65424633258023) (lf 981902377450422358) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 1116994973847191598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084797) (lf 1157562557281550418) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 47830836387863) (lf 102265050914844) (lf 1071972167417741338) (lf 47830836387863)) (node (lf 8523341871) (lf 8855391997673941401616) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 963886874261880904) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 882780298319118344) (lf 3178765) (lf 3178765))) (node (node (lf 87971601760398) (lf 102266124656684) (lf 1126007667169984550) (lf 87971601760398)) (node (lf 1753287) (lf 9297915703657241051164) (lf 1753287) (lf 1753287)) (node (lf 138554573168844) (lf 141296773922830) (lf 138554573168844) (lf 138554573168844)) (node (lf 3195187) (lf 1062926485121548300) (lf 3195187) (lf 3195187))) (node (node (lf 1062952877965025420) (lf 112162669617228) (lf 9076843027138708570180) (lf 1062952877965025420)) (node (lf 7583965263) (lf 7527055300772736909352) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 141303082745892) (lf 2023543) (lf 2023543)) (node (lf 3408225) (lf 1107963581577871374) (lf 3408225) (lf 3408225)))) (node (node (node (lf 96217938927759) (lf 819744752043212816) (lf 9076689879462610255894) (lf 96217938927759)) (node (lf 3825655833) (lf 1135039055815114819) (lf 3825655833) (lf 3825655833)) (node (lf 1108003719927611542) (lf 918836590779400246) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131196) (lf 1157562559563251828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963870386017198226) (lf 783713201077731358) (lf 107756703334436) (lf 963870386017198226)) (node (lf 1056831) (lf 7895981166252251250712) (lf 1056831) (lf 1056831)) (node (lf 8523603999) (lf 9298239990318203011150) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 8781596009781667708936) (lf 3293463) (lf 3293463))) (node (node (lf 1315079681447624741) (lf 810743601377476654) (lf 1108015258624950310) (lf 1315079681447624741)) (node (lf 1687756) (lf 954848888547246108) (lf 1687756) (lf 1687756)) (node (lf 139654084813006) (lf 1107974028549603342) (lf 139654084813006) (lf 139654084813006)) (node (lf 3547567) (lf 8707809035685718540300) (lf 3547567) (lf 3547567))) (node (node (lf 1071961176731410574) (lf 139650460311678) (lf 8781695123058330501190) (lf 1071961176731410574)) (node (lf 50033618231379) (lf 7600977385056530694184) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310192311) (lf 137449758998566) (lf 140204310192311) (lf 140204310192311)) (node (lf 3211631) (lf 9224254820455253835790) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 141841429250052) (lf 3342703) (lf 9002956941965119864846) (lf 141841429250052)) (node (lf 3288719401) (lf 116559171977288) (lf 9076870049835984470086) (lf 3288719401)) (node (lf 120410953392339) (lf 8855364989270316662824) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050111280234678) (lf 115459526115378) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 113260302041231) (lf 927831143100301328) (lf 9076843001849941131286) (lf 113260302041231)) (node (lf 3825541145) (lf 1144050655733727352) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1144016572148334646) (lf 5973401625) (lf 5973401625)) (node (lf 69827243729007) (lf 8559919828922833928200) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10330573015638421454856) (lf 102265185132574) (lf 130849266090020) (lf 10330573015638421454856)) (node (lf 466977) (lf 7527082313574408159256) (lf 466977) (lf 466977)) (node (lf 761945) (lf 9298239994716249522262) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 9003056017858387312648) (lf 3473689) (lf 3473689))) (node (node (lf 1324087980348211239) (lf 918829992434565166) (lf 1126034055449444390) (lf 1324087980348211239)) (node (lf 51132458639373) (lf 8043699236229295472668) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946281) (lf 82472029437974) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 9076842996352382992396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 1098960780235325462) (lf 92919001391241)) (node (lf 11879653521) (lf 1080976071694614604) (lf 11879653521) (lf 11879653521)) (node (lf 12544308438262711230546) (lf 7896017206044386557996) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302812360920) (lf 1062957271447273505) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 114908697059465) (lf 734173610880778264) (lf 137447141048346) (lf 114908697059465)) (node (lf 137451705696443) (lf 6346391609265000529936) (lf 137451705696443) (lf 137451705696443)) (node (lf 51133398278171) (lf 131953878499400) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105473) (lf 7305586267904576503816) (lf 2105473) (lf 2105473))) (node (node (lf 1270031589472165898) (lf 1116979577060089886) (lf 1126008766681628708) (lf 1270031589472165898)) (node (lf 2105529) (lf 1134990677303164952) (lf 2105529) (lf 2105529)) (node (lf 1153042465383121056) (lf 1044909887320236040) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3490079) (lf 9224047653772882788364) (lf 3490079) (lf 3490079))) (node (node (lf 101166882300040) (lf 819754099167117364) (lf 1044950569250865202) (lf 101166882300040)) (node (lf 114912724033677) (lf 7895981169550786134046) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107209818288) (lf 1107967980363235350) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3408207) (lf 9224047654872394416142) (lf 3408207) (lf 3408207)))) (node (node (node (lf 24740957921293) (lf 3473789) (lf 891795194289373206) (lf 24740957921293)) (node (lf 16443220149) (lf 1144027565989544014) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254343) (lf 7896161321232462676012) (lf 65426915254343) (lf 65426915254343)) (node (lf 139105067032763) (lf 1126008766681628705) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12147990681) (lf 1116976278525206552) (lf 891820483057057818) (lf 12147990681)) (node (lf 12685058205) (lf 9371765723749927010320) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 1117024661466447984) (lf 6241869853) (lf 6241869853)) (node (lf 3285391) (lf 1071931485487136776) (lf 3285391) (lf 3285391))) (node (node (lf 34636696870935) (lf 1080956280485314600) (lf 108856349179942) (lf 34636696870935)) (node (lf 14228750533) (lf 7600770212876601507868) (lf 14228750533) (lf 14228750533)) (node (lf 1941613) (lf 945832893064945676) (lf 1941613) (lf 1941613)) (node (lf 3506473) (lf 1098955282677268492) (lf 3506473) (lf 3506473))) (node (node (lf 7315234853) (lf 954863187500105782) (lf 9002902928456405270596) (lf 7315234853)) (node (lf 14027448463) (lf 1080966175754420254) (lf 14027448463) (lf 14027448463)) (node (lf 139104664576213) (lf 141303753916442) (lf 139104664576213) (lf 139104664576213)) (node (lf 3359063) (lf 1071934784022020110) (lf 3359063) (lf 3359063)))) (node (node (node (lf 918828892453732493) (lf 136350381572163) (lf 1125982378402398230) (lf 918828892453732493)) (node (lf 135802102669463) (lf 1135024762163740739) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1080959575597318190) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419772) (lf 1157562558757945448) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1252047979033067543) (lf 954852741669879836) (lf 1108016358136594458) (lf 1252047979033067543)) (node (lf 17114325179) (lf 7822122132363240767512) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 1135039055815114824) (lf 16980353181) (lf 16980353181)) (node (lf 3260687) (lf 1071931485487251464) (lf 3260687) (lf 3260687))) (node (node (lf 270365) (lf 927836086473351212) (lf 1107994367903711270) (lf 270365)) (node (lf 57730333745223) (lf 102265050955804) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 891790796242821134) (lf 1957999) (lf 1957999)) (node (lf 3391797) (lf 8560172032700990390284) (lf 3391797) (lf 3391797))) (node (node (lf 3154436111) (lf 116560715481155) (lf 9076870048736472842308) (lf 3154436111)) (node (lf 7583965257) (lf 819747495990444072) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 141303753916452) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3539297) (lf 1044913185855258638) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 2483101701) (lf 3457393) (lf 9003056021156922195982) (lf 2483101701)) (node (lf 3288702993) (lf 119857706909768) (lf 9076861049233799479378) (lf 3288702993)) (node (lf 133605361344659) (lf 9298113868637915480104) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440393785) (lf 141303216980018) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1187857) (lf 963849490866397200) (lf 9076870023447705403414) (lf 1187857)) (node (lf 12416639145) (lf 837753103238496272) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 1080963973643829302) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634747966) (lf 639585916427550728) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10268893321) (lf 918821190502998046) (lf 891820483057057828) (lf 10268893321)) (node (lf 96718788214909369626001440) (lf 9371765728147973521432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729121) (lf 137449759055994) (lf 729121) (lf 729121)) (node (lf 3277083) (lf 639588115450806284) (lf 3277083) (lf 3277083))) (node (node (lf 1384489) (lf 954858789453594670) (lf 1044942872669356082) (lf 1384489)) (node (lf 12249124504285802504204) (lf 8855392004271011168284) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 111225898279995991730552880) (lf 891801246972297238) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342663) (lf 9076870017950147264524) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11275534473) (lf 3506553) (lf 82466727821334) (lf 11275534473)) (node (lf 168228903354419) (lf 1144026466477916236) (lf 168228903354419) (lf 168228903354419)) (node (lf 134705007206611) (lf 7822239236948668891180) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854496202495295672) (lf 1107993268392067105) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 114910844559501) (lf 783715955561054232) (lf 115454224154650) (lf 114910844559501)) (node (lf 1548349) (lf 7526983229984559317008) (lf 1548349) (lf 1548349)) (node (lf 67626072694811) (lf 963882482926272588) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 9076473698983914684424) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 1144001175226966046) (lf 1108000964973576228) (lf 1286173)) (node (lf 9445588753034933305504) (lf 8855392002071987912728) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908841) (lf 1107974028146950152) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 891789696731136012) (lf 3227941) (lf 3227941))) (node (node (lf 1044936280432255112) (lf 927840490224205876) (lf 1126015363751493682) (lf 1044936280432255112)) (node (lf 8707854109071898083468) (lf 7822203200455068467230) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846332147) (lf 10804936730) (lf 16846332147) (lf 16846332147)) (node (lf 3539279) (lf 882783596853805070) (lf 3539279) (lf 3539279)))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 1071939182068547606) (lf 42334217805837)) (node (lf 31339772796951) (lf 1080980469741125716) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232641470487) (lf 9371909854331165917228) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144052860663513306) (lf 1157554860700041298) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 98966516727954) (lf 734173611149213724) (lf 1098986069003108378) (lf 98966516727954)) (node (lf 16980091037) (lf 1080966174814896144) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1144050657277231224) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 882780298319020040) (lf 3350935) (lf 3350935))) (node (node (lf 52231030431771) (lf 1134999476013858856) (lf 135247849472038) (lf 52231030431771)) (node (lf 1630279) (lf 9150296715071022415900) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1098966829160628236) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244331) (lf 1062926485121449996) (lf 3244331) (lf 3244331))) (node (node (lf 130304007577741) (lf 1116992774085738550) (lf 8707809066472044118084) (lf 130304007577741)) (node (lf 16040714439) (lf 927828389891997726) (lf 16040714439) (lf 16040714439)) (node (lf 136905641074869) (lf 10804936740) (lf 136905641074869) (lf 136905641074869)) (node (lf 3490135) (lf 78068681326606) (lf 3490135) (lf 3490135)))) (node (node (node (lf 43433863553039) (lf 702640711203520528) (lf 9002893895968383074326) (lf 43433863553039)) (node (lf 1107989974287310998) (lf 1080983764853276739) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 118211661586583) (lf 9371765743541136310324) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 1157560360003092588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100615985504407) (lf 1080949679992627228) (lf 115454224154660) (lf 100615985504407)) (node (lf 12819226783) (lf 7895918115857467949080) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 9298113888429124780108) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 7748515291257270468616) (lf 3408145) (lf 3408145))) (node (node (lf 1319069) (lf 1080958479508570156) (lf 1098993765584617510) (lf 1319069)) (node (lf 99135164195684672269221896) (lf 963872585308356636) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826438094895) (lf 1157540562485264398) (lf 69826438094895) (lf 69826438094895)) (node (lf 3350935) (lf 9076680866765797359628) (lf 3350935) (lf 3350935))) (node (node (lf 61026049777679) (lf 119859250413635) (lf 9224480030123436720196) (lf 61026049777679)) (node (lf 16174948559) (lf 102265856262184) (lf 16174948559) (lf 16174948559)) (node (lf 136905775538391) (lf 108856349081633) (lf 136905775538391) (lf 136905775538391)) (node (lf 3260771) (lf 1125977980355887118) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 4630814725) (lf 3178869) (lf 9076870019049658892302) (lf 4630814725)) (node (lf 7583703057) (lf 136347495497795) (lf 9224471044914414518380) (lf 7583703057)) (node (lf 1089990970819895442) (lf 9150548923247225389096) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905775554793) (lf 141304022384690) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907356971112272592904) (lf 1080943082922860560) (lf 3355738138) (lf 82209907356971112272592904)) (node (lf 12416622745) (lf 7895891089861657165840) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 9371900852629469298742) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889967) (lf 8559928836122088685576) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 119309428007063) (lf 954849988058832926) (lf 1071964470836232228) (lf 119309428007063)) (node (lf 1564833) (lf 981886983549435928) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 725162012505718792) (lf 1810641) (lf 1810641)) (node (lf 3440925) (lf 8707502790911056789516) (lf 3440925) (lf 3440925))) (node (node (lf 57727649128487) (lf 981880387217866798) (lf 1126007667169984562) (lf 57727649128487)) (node (lf 14027432077) (lf 9298122869240100470812) (lf 14027432077) (lf 14027432077)) (node (lf 132507192107185) (lf 1157552657650221078) (lf 132507192107185) (lf 132507192107185)) (node (lf 3457353) (lf 675618011847245838) (lf 3457353) (lf 3457353)))) (node (node (node (lf 106507) (lf 3244411) (lf 1044917583901655062) (lf 106507)) (node (lf 1482805) (lf 963883575726948419) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 918836590108311596) (lf 16443416787) (lf 16443416787)) (node (lf 207816154382459) (lf 1157562556342026308) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 7674638256168252850312) (lf 89620398800920) (lf 137447141064730) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 7895963147455695224848) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 981901279482298452) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 1044909887320178696) (lf 2105585) (lf 2105585))) (node (node (lf 10478164998020239958042) (lf 819747502097350696) (lf 1108013059601661988) (lf 10478164998020239958042)) (node (lf 46734412161093) (lf 9372062965723380514840) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 725162012774154252) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 76968364376076) (lf 3162407) (lf 3162407))) (node (node (lf 163830319906826) (lf 1116991674574110772) (lf 1126029657402867762) (lf 163830319906826)) (node (lf 12322920488879407095878) (lf 7600878300367170224158) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 16846315731) (lf 115459526115354) (lf 16846315731) (lf 16846315731)) (node (lf 3277139) (lf 1107963581577773070) (lf 3277139) (lf 3277139)))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 882787994900512790) (lf 95118293082253)) (node (lf 34638307680279) (lf 1135023665269669972) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426780905495) (lf 927843789497286702) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052310303523002) (lf 1108000967859552338) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 116560313417880) (lf 783715955829489692) (lf 1044943972181000218) (lf 116560313417880)) (node (lf 4228309023) (lf 954842291477479440) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1144026463994478664) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 1071931485487153160) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550765582) (lf 783720897659125804) (lf 1044942872669356070) (lf 86441664369572614550765582)) (node (lf 1468220762757849154) (lf 7600815248872875294748) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 139104396091565) (lf 725162012908371982) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359023) (lf 891789696731332620) (lf 3359023) (lf 3359023))) (node (node (lf 129754184654988) (lf 1144014369366499382) (lf 9224317900536851087428) (lf 129754184654988)) (node (lf 1712209) (lf 7896125284738862252062) (lf 1712209) (lf 1712209)) (node (lf 1117027414004367540) (lf 115454224138273) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3539291) (lf 1044913185855160334) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9961593097067841052682) (lf 774708755769425936) (lf 8560181045397803286550) (lf 9961593097067841052682)) (node (lf 1515577) (lf 1117024659922944112) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 1144016572014116916) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104664527069) (lf 1157562559160598638) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 118209782210711) (lf 756694358199435294) (lf 134148203528228) (lf 118209782210711)) (node (lf 516153) (lf 6715389545532692463640) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 9372062994310682837068) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 8560181037701221892104) (lf 3522833) (lf 3522833))) (node (node (lf 24741763391493) (lf 1135001672419401772) (lf 1108013059601661990) (lf 24741763391493)) (node (lf 14698537165) (lf 1135009371148746780) (lf 14698537165) (lf 14698537165)) (node (lf 140203907735727) (lf 1071934784021995534) (lf 140203907735727) (lf 140203907735727)) (node (lf 3473729) (lf 8781541968785162420236) (lf 3473729) (lf 3473729))) (node (node (lf 104465417232526) (lf 136351925076035) (lf 9002956972751445442630) (lf 104465417232526)) (node (lf 16174948497) (lf 1080956277062434856) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 129749620146209) (lf 136905775308983) (lf 136905775308983)) (node (lf 3178861) (lf 8781532962685419290638) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 40133852274697) (lf 3252619) (lf 882787994900316182) (lf 40133852274697)) (node (lf 16174686383) (lf 139646433034307) (lf 16174686383) (lf 16174686383)) (node (lf 51132995625029) (lf 9298239969427482083368) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456441) (lf 945863679390810145) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 79724190736521) (lf 1134986279256612880) (lf 129749620129818) (lf 79724190736521)) (node (lf 16711622809) (lf 837755302261784592) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 9372080996614564446262) (lf 16711884953) (lf 16711884953)) (node (lf 1153061709118619886) (lf 675614713312362504) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 17044376608779) (lf 981871586225709086) (lf 1062958370958917668) (lf 17044376608779)) (node (lf 1548449) (lf 954846689523990552) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 74775448043528) (lf 2105561) (lf 2105561)) (node (lf 3359007) (lf 675616912335618060) (lf 3359007) (lf 3359007))) (node (node (lf 89464347826477860678582280) (lf 1135002774548742190) (lf 1071965570347876402) (lf 89464347826477860678582280)) (node (lf 15906611405) (lf 7895963155152276619294) (lf 15906611405) (lf 15906611405)) (node (lf 132507057856721) (lf 1098966829831716886) (lf 132507057856721) (lf 132507057856721)) (node (lf 3440973) (lf 7748308128972945932302) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1155085) (lf 3375485) (lf 1107967979624366102) (lf 1155085)) (node (lf 64324987412517) (lf 1117005968225271886) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443416773) (lf 918828887084433452) (lf 16443416773) (lf 16443416773)) (node (lf 140204713140443) (lf 1062958374515998790) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14161207443) (lf 954852741401444376) (lf 129749620244506) (lf 14161207443)) (node (lf 12685107373) (lf 6715398548333900709904) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 1080983769819512922) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 882780298319003656) (lf 3219847) (lf 3219847))) (node (node (lf 14832345229) (lf 918826693899681832) (lf 1108016358136594468) (lf 14832345229)) (node (lf 11953868503918762827842) (lf 6641539521041959993372) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 136355549880488) (lf 88520081588236) (lf 136355549880488) (lf 136355549880488)) (node (lf 3309863) (lf 945832893064970252) (lf 3309863) (lf 3309863))) (node (node (lf 3288703013) (lf 102266795745334) (lf 7748524331441874059332) (lf 3288703013)) (node (lf 100949364644900102929432590) (lf 927843788423544862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 141303082745882) (lf 66528305913909) (lf 66528305913909)) (node (lf 3391829) (lf 891790796242845710) (lf 3391829) (lf 3391829)))) (node (node (node (lf 94568470151309) (lf 95668450910254) (lf 1062931982679687190) (lf 94568470151309)) (node (lf 65424633258007) (lf 1080981569252753494) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 1135009372356706350) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732019293) (lf 1157554862176436328) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 47832447000599) (lf 89620667236380) (lf 1108000964973576218) (lf 47832447000599)) (node (lf 8523341855) (lf 8043744265628499492880) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1080980466318344264) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 891787497708077064) (lf 3244301) (lf 3244301))) (node (node (lf 104464343359638) (lf 94568939323436) (lf 945864778902454310) (lf 104464343359638)) (node (lf 14362984647) (lf 837764099160244252) (lf 14362984647) (lf 14362984647)) (node (lf 138554573168812) (lf 88520215805966) (lf 138554573168812) (lf 138554573168812)) (node (lf 3227955) (lf 1107962482066341900) (lf 3227955) (lf 3227955))) (node (node (lf 1433647) (lf 112162668904515) (lf 8781713136357328388164) (lf 1433647)) (node (lf 5436465169) (lf 7822203205952626606120) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 130852689133604) (lf 69827109511255) (lf 69827109511255)) (node (lf 3440993) (lf 1125977980355788814) (lf 3440993) (lf 3440993)))) (node (node (node (lf 113810124972175) (lf 102265521307664) (lf 9224263832052555104278) (lf 113810124972175)) (node (lf 8120639543) (lf 1144046257687216240) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 954865387798429750) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 1157562559697469558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963870386419859607) (lf 810737553727979550) (lf 108856349179940) (lf 963870386419859607)) (node (lf 499769) (lf 837765198403452952) (lf 499769) (lf 499769)) (node (lf 778333) (lf 8855401042256591503444) (lf 778333) (lf 778333)) (node (lf 3326231) (lf 9002956938666584981512) (lf 3326231) (lf 3326231))) (node (node (lf 1315075283132653572) (lf 819750800632234030) (lf 1099009158747635750) (lf 1315075283132653572)) (node (lf 1786060) (lf 963856087936204828) (lf 1786060) (lf 1786060)) (node (lf 139654084812974) (lf 1157560353694859278) (lf 139654084812974) (lf 139654084812974)) (node (lf 3178821) (lf 8781596011980690964492) (lf 3178821) (lf 3178821))) (node (node (lf 1071961176731410574) (lf 139650460008515) (lf 9003056051943247773766) (lf 1071961176731410574)) (node (lf 12470404365078758056002) (lf 7822338313941447966760) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1144050661371822294) (lf 141304022384678) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3244399) (lf 7748524301755060109326) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p37172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb40ee48298da21ac435a8c9d0d6620a464f4ac78a461b4435886b719361ad464e88410d66327c619854b1cd620a62de8c968a471adc35a853d0a450cb601f86b10d6e326c35a8c9d192614c424786b3193e1a9c99c832d0a922b1c02d8c948a4716e436886b10d6e326c35a8c9d192614c424788410d66327c29185191cbe152c2a48c33192a20a41d7803f00b601745638b65065a0a2c1428b0f192f032c6374829887e1b461a586b1192e2ee428c852310821ac43598c9f0d6e326c64986d1192a0ebc01f86b5193a14c44ea8e5f0a9630cc02d805d158e2d94414828b050a2c3c63780c38186002a5dcc6b70d6a14f2368c549066e38aa196c6b30d62327c15d84d30d6e326c1f5821702d61ad464e86a7065a1b42414c6b30d62327c15d84d30d6e326c1f5821702d61ad464e86a7065a16ec24586d18c2a209c41486d10da61c5437887df02720264289814d00d24c4c5dc53318da21e741c7532f813a211637886d30e0a04320a8c0d90d661ac464f86a7065a0c6426982bb0a260c3c0a8815f17711e16922878490831ac435a8c9d1082123c6494841908a1adc359855d0d621ad464e8c9f0a3e146442085b90b76325c1cd844090834cc42a386b10d6a327435b8c9b0d66327c353932f16ca134c15d93390cda0c1442086d1101616441f38c92a65f1adc359855d0abe4cc42a386b10d6a327464d86a7267618544138829105e1b4436986d710822034384933f161e05a40868019265e2b1c9a0c21707d6164299fc6b30d62327c35380c9018e325c63784cb267b0ad4336533b85160a1458780c718dd4ce615d84d30c2a19b499bc827266b210c420532f8a460cb4195805b0171494e2d892528f031f643c04c878b6214b2422c6b113aa14b49978c868ed31da44158844a6671b6438553318d621ad464e86b7193614c4649477f8a521dfc41987e89a9b35340e28ddca65f0c8418c85b7054937e673481e91bf11ede20280070f6e200c362532da4621ed2995c73903194ca612d86bea64f11bc1af53258d62149a991c4db02814c861728160a63f14ec317531d8442069a98dcb5f05722dda98cc30f0c264c5e9798774a62b4bc409d531386320582988c37700c54ba628992e908514c36289930d0d214c3e28992b9261b21343ed530b82de136c29353098b6a14b2983c16f05820b84197530585d209aa981c32326030c4c0fb52ff8b5e14b297ec21903b14bee15e82a2a5f3097c92745ab8d6e16aa913c4d509ae0d323b9c773061d318e2949227036d2f3e2c38570975b2f3c037806d17592f3e5e7806b18c54b96972830e82bb05b40ae52f78b6617fa59bc6a90d5a2cda97ac6d90fcd4bce3698828a5e3144c38a88430fb94bb626084eb25d94bbe0b784e500ba0502976c48107fa4bae289842525d31f743dfc8430f7d1f8e36b87e30a254b9e13c85e5061e4ae4972c771109b213c42646f9906a1be23b3c8430ecd4b8e09687b50e1b207c38652e1887e092296fc22125bb0b140e952db9bd237ac19752d98276090c38b882b0ed14b5e2d9852ca5ab0b1412452d3852a033a968c2c504420cba0adc16d02b54b3e34d8582a59b138c34152cb85c20a8a964c70f258f200c3a8411d82e20472962c16d05ca056a95bc2bb256d4b0e03d92c18e764afe40f86e48d2b1aa427a8694a57b1a5c30352bb8d5213e434a52b98d521a5295bc6ab09a60c3c09d8773256b210c38a52b38d5e163c958c30f101e20443bb52af886a105a956c5b508314aae3da92a9903e20da3e3c84f0f8d4a9e40487a5909e1e92365c7b90b861b2c40c52a58e961fde41987f6a5471ce40c447eb8fd614a2950c73d0df7200c37d478d8fb21e3294fc03d252248ea360c6c1000d4a7601d929b83ce06ea94cd22924754a5e92d8736a52b492c3865293821e11ea682c6b70d6a3412367c6cf0ea94a463a9928f800e1b2636586c88e831b3c3a0528d8e820d5c367878e8f670cd43d946e3906a1b8a35fc6bf03194a2e3c687d90e7d326635b86b50a6a14dc64c5287866a4a1a682c5350a6e3412944c6b70d6215f2943c4510f670d5c2028787106a1eca942c34525071dfc35d86b98d72001a3a7c0170d871d3c0bf86c30e5d4a0619a842124d91cd63678734a4ff48a40da527d873a0d32201c335080549ee92d874aa4f349143d8523f800e48fc0c15277866a16f42dd823324ce100a93ac7d90f7149ce40187b6a4e307a40db47398a521ce441a87eaa4df02ec005526d88061b1e3db86c70fdd48f635986b1247949ae1518650a4d30cd4202823524cf1ee43ec8762a4cb07bc0c652638d661ac42db923da47a1942930c25d249f14a492782348d7f1ce435f875d0469497e910875c985b097411a47ef8fde14a2612c23f184a30a42a48c2ca4bb1d6c92dc8330e55496692a9257a49e14a292ac23f04651b7641986dca4a71ad435984370ba549462948233249f1fbc926c8030ec1492e40f86c0a49348a40dc5247886a0d32922c8330efd490e35a86b108da17fa920c09f011148fe39588330d7148f61908319054548ee01e81baa47314a41ab92378fd648d641a8786a46714a491381baa463207c3a7522f8d8648b63f68528a457487c914c529244f1d3c40f87eca44b07a490f818d24471d34910c8350e71487e01e81e903750ffe19a83fea43b0f9c10a85350b1d) (ReplayFast.packedGroup 6 0x1dbc00347658ede1d9237fc76f0dfd1c463ec87108dfb1f6437e46e18fb21b823d5c8110f551e8640887a08f9720ac3e547c190561f023cac82b0f291f5642187d48f3b210c3ce47d3909e1f4a387c8030e1d1f9e40f87f88dbf207c36f47e1906a1fd236dc8350db51f7e41988168a531fc429445138fce144a3eec7e10a251f6e3ef85128ef31f7428947778fb6144a187c779061d1b363bb830e800f1b3400346bd8d7a001a200c3350801101619a840482a705940a9415582ca055204dc16b01350d5e199835682af05940ab537b87ce4dea9b8c6b326e14dd63599374a6f305cc9bc52fd857e4bf29b1c2b526c54d560b59354a6831abc9a0532382de4c8a990c16d26414e6e14a931ca59b1acc9665399852a4b5205cc173017102ce0b980b2816f05cc05b40b582e602d20a0c16f0281057e0b6815e8b531adc2d445a78d6e169a2d2c6b70b494876357921c8d071acc341462f8d6a18ba352c6b10d4918b635a862c8c571ad431546298d6a18a2313c6b50c4d05860b681608d471ac435146a18d621a8234fc6b10d3d1a0635986808cff1acc33f467d8d6619f233dc6b30cf54dde0b99376a5df0b2c9774775833e0c3c3ba874590561d1297ac2350ec206e23bdc30f0a264bd43bd52c78e561cda3b8c771061d3216187877d0ef520de0ca87388fdb08d40dd8761a58e1d823dcc529249e1fc43f687d9103e1ee441b8c850809080604f808483f707ec18a82008dcb00e43724757909e1d5a9cbc39d03b94e561998ac6a45f1a1c917535d8d661ac49ae5393880e174a961d2c303194e4611f817c8dd71dbc37546e98fb21ba25f3c45706ad2d965f38b649c770ccc19a8e3aa71f116c60bc7ab10221f325f3cbe7182d48a625d864e9043200c4104d058c7220e6401883897cf17945f34c239c96308c73f4ce5a4524a7260bc6b5182e3392611c4511cb9305e35a8c231a0a305a1a9c33306a533966118ce50a662fd29c6c4af19894e2e35b8cbea713196c294863925521fb2924c33324911ffe40f87fe8e5720cc395817ea45f18ec9178836a70f12bc5f55385831a1b2600386c90e7d4e0e29480070d921fc2611c6b7184533ae2298bec984730546828ce296cb1ad43588ccb16ca308c29a8cea993318ec9558404992317849274c8f8496493a3aac7550c761dbc41e4bed86660d5c3c3c0070f0e20d435e4beb8d8e10125f3c6b70d6a2f9c64c8c8f0a6632425f3c6b70d6a2fac5f6853117cd308e35a86b116ca308a9c0c25b249d4a363438572a4974a440dd47fd906a1ff2924d28d0319305e2988c16990b179431d41518d6605446418633190948de01e924899ab30dc5af80491579334e294923706a530fe66a8c3f0a96334a372c14500f6001c92586e4a6ff059c143810ca6b304341b9870ba6b21c2a9bec01f041e011c98945c78b8e14b29bdc6af042a14d42c85379844602d208cc11901a54dde1fb822b016d4dd616786808b1f1abc2c75373841616329b8c5d109be19fa9b7c6b305321734315536d857619aa9b5c53b00590e4619b83e10721335e2898cd702ad4da6244833706dd4d9e24380dd021104ee0b5804909a204ea9b2c167056e011c09d53638d56132c2e0866ca52b001c94a8126a6c316c405e8437082d1bce14584930a261bcc084535f8d661ac41908319054633429aec5b30ca121160b5828b0926211404d47398e72062a3f9c7f30a51490e2da9242a6b70e7403046f78dee4d663be879aa6af204c37ac7e50de94d5610b83eb01310e36261838ca6a710fc1a553518746075264ac5ad066a3252679c4d319e64d2c3364c95992a106c2e9534f82d20a2c24981091c5618529a6c4d3057619b409b934b90921c6e3f2871aa69316b4296472996f22f340908cc48db31b6439452b1a5621642369c6d30f82109a9a3c2bb268b134c9a1c16702754cfe14281670926042238ac1690e294cf6109931299971ac435b83210632332a99dc30f02161dd4382c82b0e094cbe3ba830ea62f4c5c187531382d24cba978c70510561bc23b6c84f0ed9332e1518ccaa5b3059c09084f125e204e272fc28b0c220434715c82f0e131f943844cf98416164267bc0f3023933ce15d813a99d302f420a4c218b7a4cf236bc6d702d21c240864b658d6e1ac45b2853118412d9635b86b116ca33a266bc71f0fb5327e28986f38e0a20ac3ef46d58daa1bca64ec8090e3f213c38f4715821a1c5409d4c9b8bd6325e3ae881b906a206a64ac6b50d661ac42d685ff0c021754221824b046e1004649d26704611b1636280068ed31da41204c6f821e02ec07e4c458a7a06a235dc72b0d761d6c1194c33895e49a2610c53718412d962998bfa961f03342e946d197721b42414c6d90ded1b4658786d110512c3e36886b10d6a33dc3598cf90d6e33cc622854b1cbe14c466b4ac7a46e14a2420c16725b1203e12a92b28eff1dfc1a247e98fd214a238ac71510861c0a3cbc6d5101d1b4635986b70ab91a9e416852390221e5a196c795105620320a8c6b10d6e326c64983e70d6a327429886b3193e2b1c619854b0d4e08442c8880f0daa1f843bb880d0da61c1429188411cd616f4637832d161e0a2c0b486d1091e0334084815116c92b1e420882986560c840ea47498db21d22196c6d10d621ad464e884106560c845638829019603246378b65050a)) (q (ReplayFast.packedGroup 6 0xa94a278e7128f239dc2c386b70d6a39f43058cc698871adc35a8c42a97b072ca2854bb929e251c2a58930a61b13f416f930ca9730b7c34954b78a5649aaa5ac09f005504e609c935529671b5438c54998b0e394a368d4990da152c614584930c2652be2c787971059325635a86b3192952b62c79357013552ae12d8230a937513ca4d54a98d9e06e29e8d3d126e5529e062802aa94b182c2c38a78a8ff11cc13652af807251fa67ac03b246533c605e92ae9887310c67846f78dee0dca621c6b50d6633d42a58c42a9474bcc3ed54a18fde527e9268230a4730ec491c549d807601e2a4dce6f038e379aa4ccccb0a924d7aa4bc2370836176a9eed2b52685206e19a8bea8bcf513c19a86b50d661a1c3f587f30fde4d7c40d876524e6179c20085bb083639ac9ee8232a71700f419a86b10a320c8418c8631095e12f41548cc5271615ac91953db802e4a42655d3db00f532a65e18bb301be2baa653c633179932861ce837c99230c8418c82a5289e1adc35a86b30d62329c6558cad195232842a48e6f1922382aa4ac4370829524e00f9312a923075402f46638cc61deaa47d24f1c2d52360e38c50a69b097c9a64d4da89e0cac1938321063239c40e392da9a7b35340e381cb1a79522e412884d0d2152263438e72a7db4fb42a95487802e0d12a42c195031149e693c8400a8bf517c1195297a52e0622a41c6b51981520635b86b106560c640fc81f707a615f29aec32106320a8c9ae547f828a01eaa3ec3d128a951ee0c79466a8f31adc35883cf0af9334e1b18cd28eab1d540dd547790721d42a3ac1ef031151ce4a389510ad624caa38c9a30ad2266aa37c1e903111d3e3a781b8a8db4cd43bc546ba6824d5c9aa532b83d24caa6ffcdff1cfe097470b54698546194aa33c01702fd4d9e0199366a8cb39643438e5ca8c700dc97a5461868a1e041988528a8bf499c201545d801a4a3a631c1e918c5516e37894598e0a043236bc6d7061d515e7258e3706c6399aa2ac3a306f9514e3d58854a8a300dc0db544f86421adc359855f065615741d181d286a71e141a9544d8af61a92a25c2930c5951260b587dd0fb61b54382809b060a0432a23c141058e034aa22c21f0b4d510e1778160a883161c9f685508f0f1e1c1a9543f85d250f6148826ca87749d42024d9788a20d5a6cacd971b2a0cbaa1cc1e9254550de99a8772a86b4a440dc543385ca0a8aa18c263031550be221841b082150b62c183ef0b5550ae1d88356a853097c11a5427858a08641974d4b8cae194426c94029a93352c6a4832e9b7336e46db832ea84b0efc953858ea8470fcc2d5542188ea03eaa0fc2250b4d5076410873ca837198c262877aa833043c015541786ca3adaa0ac45106a9504e2d3941187de0d6a972d2e50d253ed62108fb4a81f16041158088a6f30fd49bc540d8802502e221835ca813493436254078ca20bb435254058cae193c1618682a8070b243415401852618aa9fed3fd00c14f469e88732a7ff04f406742758ec208ca138c275062609c29fec2cb03a94fee2db93f0a7f310cc1a54431817a10c420b53f784ba3a8a9fac5410a7a0a7431553f38a461f7225bc4b70a4d4fc605e8416a7df195434183110d494fb63fb87e8a7d716dc29653e98b6e10629f3c0a100bd4f9612285d6a7c7072c79c5283a5060d029f0c3f30b4d4f7e1f785a6a7bb08dc2ed53db8dd21d4a9ecc41b08054f5e10e81f8a7ab0a2c3bd537383264dca9e9c1ed036d4f46007928ea79f079c9e6c26303191be637c80eaa79709743f653c98e4e0c3a9e3c1e703194f160078eb2a7871eac3ee53c18fd614a491a927508024a3c19d8354a77f2b1c1aa53bd86960d2424a84dd0a4d4eee24b862aa773128c20253b783aa25e29dac26d27670a4407d53b188360d2a9d7c1e7036d4eb698f8692a757027c01653a9821e00ba75ac36b1d694c5698a8528a74f1bec36253a580224a3a9d1d28f0ec608c29d0c5af0cae195434d8673065d4e7e24f80d2904f18f429647df904e4cd4334475b8fbe1d6a9cec36506a94dfe74f801120614df6228845520654dce007817ea6db0b343414c93992610029b4c3b106b519c62d786710ca94d9e048800d0d821b7c02953598462497692e8182a69f004c0bf534d8fd6206c2f453398842100298fc7e310ad4c5693a8400a60b1af491a8354a5cf163496cc7970fb94b4626b84bca56f0b649734e5f89224d6264cc335193133e60b3931499e70fa49be46f382d21bca610c16719e521061598840909f1aac99c48438d5a397a41ac4c725b120ce14793049057059c9a6481f82ce4ada40bc48d26fd2046357937290071ab49a747f987c24da23fac16926cd0e4626483908fe31aac9b647e58d5a30823ecc6af19f11f3e35a931e8efb0a54968433f86620cfa1a2c3310689185635686148c271ab4309413982ce04e209bc167026d04d60b381348d231aa434846938d521a4a347c6a90d1d025e0b5809686870cc41a1434186620d02308c6ad0c21199e355866686ab0ccc1aa409d82d6027204cc16b0131162e357858a8b231abc2c8410d82d20432083c169020d04260b48108820b05a4082410b82d2042a334c6ab0cd119b6355866c8ccb1aac332466b8d5619aa2c6c6af0b191c763be871c8f5b1f943e747998fca1eb23b7c7e50f311c9e3f28726800f) (q (ReplayFast.packedGroup 6 0x4ef2195c139096d0c9e09c930a864304e43be431982724c1a156c1390a4d0aae09c832e836b0aac18882ac82a30454a5a41398d6a1adc09c81510b5e06d418c853d1cc10c6609c86b30d620c8418c9469067e0cd409c935d0d8e14a493a81510b5e14e40da8e730b0e332c7088e7b094610142f2924e836b1b1c29c813902a216bc931944f0d6e1ad4359851f0a320cac193832103aa092436881b50c161cd46f0858718a231e46848d3d0a9e17046218d01073a110239ac7350da206d43058327027205442d7832104920caca2781d50d8e1ad40e3823f18551cd636881b50c160c84195944f03aa1b1c29c86b70d6a383c6e88587291906d635b86b5036a14f470441b5867e0cd439a924f0d8e0cfc19a87e924b61ad435b853f031e06d4368825d1b991cd619f83350fde493492a8dd88da30c9c09c81510b5e0c84124832b289e075419f833526ba1b1c3f4925b0a721adc35a8e751c2a526c6f39391047e063c614853f0b0e3992363d44f1bba0cfca278e0b027205442d78e6b066a496229cc13925120ec41e99479067e0cd49ae87eb246a14e46b58d971afd14e619f8335245a48c435b86b10afe077c2f3433f8272498c35b86b1067e48b49188539251215fc1e981df1ade179e01d81ba8a7304e493185e70a3e4d7423a81510b5e395419f87eb0fc239645dc8e4d0c160c9c18c8cc70a72063c1368b648bcf04e4931944f1c9e0cfc3f587fd17723934a3c8e5306b64da41e88bcf03da35ba19fc13924c64d7472c81510b5e39545dc8e4d0c161adc35a8e3b14f251e466341b5838e4e420a8d23d0273054435b86b1027215fc0ef928907a60cfc9169231036a06ec0e3803b1ab90cfe190832b289e075409c947906320ccc6ea81c7054a25720a8c6b70d6204e42bf81df25120f4ca3c944f1c8235d41998cf48273513c358832b06420c643638ccb26be0a9409c8c3b1cd104e619f944f02a20cd4363935f1996179c91692a9189a197c330854b0da20c8418c82a50d620cac61e863b03b2016c02e84af03da00fc569813916f1179e39a8c250b5a054419a944f1cde1fcc3b285e6989b1cd461285ad02a20cd4a27922d0fe648c43b28c4d0bce39ba626c6c726be332c2a581b48bcf0c8418c82a50d8e054419f944f0d6a1ac470585e7046a178c6674c2586420c6415486c726be332ca2786b106560c846128e6b1877152c6a64c258d8e4d7c0a883fb067e196c62646c782a2513c39a86b50d660c8418c8c250b5a0a943638e0b1cd630eca2786c7067e1cd46128e0b02a216b4735832106320a941fd85190c6649dc25e94828d8f054419a86c702a21cd461285ad067e317c32d8e110c660cd435a86b1080a110c64786049aa7110ca1d4c9187060ec41be4c5f99220c8418c82a50d6e1acc1958cc90ad607e462f4c9186420c6439a8c25054a16b40a8833f289e1ad43598e691ce6383c32d8c3b999a0cd435a86b1249e1fcc12587650c0a08cc22185bf262930960a8833f187639d46488c251aa5324635a86b306420c641528c911999354e19a85df17d5324661d8151067e18cc6484c958a9615ac93f4c3b867e1a1c0a883fb2716371a0a8c735067e513c0a88c950b6216d46a98c3b1cd21a1c7374d53a91239ea61dc33f0cb60c8418c8735192a0a940a885b5067e513c359832b03aa30ec0e3949b0d0e378264ac151067e513c39a86b70d660c8418c8e4f192a16b472a82a50cb633246638bb91c99054639a833f289e4d7c0a885ad0b6a395432d8e4e82a34d7c665944f0d620cac190831902a2393c2a582a51a9b075461e4151a6be1cd4a2786b50d620c9c19083190b620a940a88e6b199e09242de8c7682a31cd42d8935f0a560cfc32d8e7b02a2002a663d44f2932393a64ad4651ca5324619a8e750f72383a207c12116ed054639a833f064e0c8418c85b1081e02fc7088da104de0a9c12f815098c300cc94747358d6e1ac439a94810afd3136a278dbf067e1ac428c8e4f097a4e3239ac73506420c641528c4c989f317c630863318b13136a27832b063207e46fc89810a5930962578dc29033170c20192751031308e1c193ec8e6b513c35b86b306560c8418c852d03aa0a944ad89f10a9627e219fc6b70d6a0cfc29e8e66867f0cac193832106324b6c19f944f1ce2308c73e86b70d660cac1938321038e075470b824918490cfe19f8cc71c960ccca278e710fe61b3c35b86b107060e746a98037039606dca2081df0afe39da19fd44f1ce2331c7258333184639f429487810fe61cd435b86b30a3e146471b8c4f1cce515c6268e5d0882108419f8ce10a92337a627ce370d6e1ad429f818f1bd63534a334c4d9c6e331c72583330a521e043c6832b064e0c8418c836306aa110c626801725b53136725833306820d0c1c1841b19d216d46484c23a4a60c84195944f03aa35346638e4b066614a493a87f30eca385c72e86b50d62147c6118c95291e11d473f8c4d0bc2313a611ce5d192a308a6ffc39d0691331e6638bb91ccd331e195832706420c6470b8cc72486397419a8c950fe639f43b28dff0466385aa4bc3d1070137fe11f92da998f385ca278e7128f239dc2c38ccb1cfe331c6ff85df0bc2494c72e83350fe614a43b29275291f1ad43598401292e08c26ffd44f1ce251e473b85870d6e1ad453c8dff291d331e73f83210632) (ReplayFast.packedGroup 6 0x5002a62c325062e09b2a61c82d0d05530629283290aee169aa5fc10d027610a400d9282a923007c086548f8b9a172c06b5489803a084c36b482d862e4d24a274095862e18c4a4486a1105a17d42f9809502da05c407f851b063e18c4340817302c605bc2928329178a2b346618b71162e32ec64186ab09a60aec070848709ee09f416b8d990cb6367c30b85ab197e085c1f5877a812b18c418b86a10bba1a8c28d831f0d0205b40b18171095212bc2568ae5081e1aac04a8121293232a45e184870fa31f6c3e5845c812b1aac0b6817101fe05cc0b1816f16822a7c5b18b6f01b609f416b848708ba36643e887c70cc24ccc3b88777012a042a416d489105a18c418b86a10bba1a8c0b9816f29465244a47949902422a7c1f583df16e615d45b5548f95ca124c145851b063e18c4340840f0d5612b4254817302c605bc2928329291e1f8c297882f0b56184432e877b2936048454f821716e5526e0b9816d1556085c5e354918a360c7c3188681081e2b9418b86a30ace1a842ee949b2921528e0b6816f179204845ba440f82da05bc207549b82e605bca4c812105b62a7c5b083eb0aee2dcaa4cc17302da2aac1f583df178e15d45df4ae582da05bc0b88ae502422baaa48c2f905ee0bf425684a902da058c0b785250652124ca4787e30a5e20bc40985ab0c22196c2c68bc702422dca416c631062e522435185670d42177428d831f0d0205cc0b681630a4a0ca40b8882d0b5652645e28acd19862c5c6608cbf0d560aec1458493042e0faca489333190a051c084549982de2dc2a48c831102a184432d858c905b18c418b94890d421774351851b063e1a04297882ca91f1ab414584932946184a416c56702e605b40b1816f02e22f145668cc316e22c5c66086ab09a60a2c2498613105a20bc3cb8e53197e15d465a84fb07be1f8aa44c51b063e18c4340817302da05bc292832902e21ca43549469178a2b346618b71162e13f42699489291e083c10b8213041230e465f8bf1189e507c2d5853b0af233046528cb50926007c1f4806d2891523e0b78b710a360c7c31886811986134c15d816d178a13f416f8171162e05cc56686a902c6523c65283e909221deaa47c16d178a13f416f8171162e05cc56686a90a420c940b1828704fa0a2c1418bf11906330463a948d197e0faca47862d288a17742fb8cb7257232ec240931ea91f14bc2c78ca5102612443f1548d8a4a0ca429d85aaa913146c18f86310d0205b40b7872928d2149419485670b4e32fc2b58c4f29070ca418b81f8a9031b54366547f8ee21db4132547981b609f49e48156a8d305b40b78633081f103c5e553cb83d24f2aa32ce170559515e194831f02de05cca48467189ae19c29dfc33506623bba9d7c1c502fd384e01d93ae9687059c0b28b429beb05a40b2845301c9349e1998363277d34766fa8d27032a34726fac193033637d26f2ce13047e3792a27d2ff0d41513601780b6a88b0a642e7862ea883088c05c54278072001a9dec39b06fd39ee0e38e7b03714e8601e8006a4f749ec0c15397859a08640e953918b66195a655ccab03754e360ed84af25c54e2e1bf83ed07014d7e2d7866f0ca94d761f785a8868300441a0534f8836035228fc3ed0b6e147c2db93e918be105a955c403255618e2936c33524d94c2e0e6934ea60f07e404252db82e605bc0305289864a05b418b817101f251fc07d52778d2e15f2931c17302e200aa92ec0371a6d494e22a926897b3110c07d4aed82da05c457680df17b1369622884531b49490e229825b24d148f60b9816d010d39fe0b9816d07a2021a73ec17302da05bc01d8e7d007a00dc69c806106ee021a73ec03d1ab539ee000925d046539de68b81931b0539d630b85d49ce716d43034e718cb64fb2737c17302da0212389c13702a61c7c3894e6b821239a6382932e9ccf13f416f81549ccb0aec3344e61a81208d272ec3b1010d396620d823701ad34961b583631a4937561f88dd49cab0cc494741db895e10120ebc1d7063a076a729c21707d6163a727c2ef0aee1a92726c28b0926042c978809a9c9701ac16d81569c830f9426487da9c770a2c3084e37895e100a70bc49506b9385617685fd0d4938461e8837c9c1f0d2426e834a9c1716a4704c3f7005937e61e9837c9bd7114c2004de787e651126f0c3ef0b49377617981609bb313643404dd5843a020405a4dd189360d2a6e6c2f12899371e32986570b5e1a0a6e1c2ed0d4136fe2be85831b43087c2d54d97892a0d2a6bfc29104d535d6a3686689adf466c1b2918e9ad7180430384970c5d35761cd939686830d941a04d4d89764fa269ec49501a530ee61d944a81ef0bac07b815a9a13088415f82aa9a0300fc0e94cf58076001a665c4530f65331e0b981710051323e1f78579043e16a263cc43506951bfe07583570dfe1e3a62fc4950559314634b85fe989b0b940af4c43a80230ee2f8852c985717dca004c298a962d92612c4970c592f3e24a840708f12ee605f84710b6a10525bcc2850b7a18425b2c2110b191f8607b877d85d6057a39ac2ed0bfa1a82368c39b06f91b1e166855b0d011ade11580b88c0b127c24c86048d6b1a04359d2ff0d051ac624f862e8a7312ec1bf452787560d2228fc4d709ba105a28cc3a106f912de82d842120ad04e609c9426867f04e49d0432f8272)))) (q (q (ReplayFast.packedGroup 6 0xc7c19481d312ba48b255ec0430e2734e409ac3a306fd025604a8713026a010a389c1bd02e605bc0338d390096011c5b44135874634e40e28daa812b37245d88095026a36bc0b98ad10086151c0b6816f02e22aac55e8a8f153e2b4c56284f10ab6155c26382df05662b245678713026e0f8c06d871928c62b2e3d0838e826b0c7c0b6816f1b9205cc5d88ad1012a342c0218163065205c49b88aab157a2a3c54f8acb09e2156c2ab84c7091a2b2456783e30ef2074c95a803f026902560de816f008605cc6d581c51a720e8c033404382de02540b98043037a017a021c31f065207540214ad195a218cc5694bb182e62b32021c0431761025604a804306520c7c0ec8dbd1a72072c5d8c1731579010e0b780951b7a05cc02181bd0396017c69c404386520c7c0ea804296df52cc04e404382de025435a8d39006e25740dc8b5f0ea6010c9474b6da522514235ac17302de017a359c6170a79198e30b853e8c1f0a2c24993188b8f329c5e241dd83be05cc0b683b1011601bc6ad414ba8b21f6a04ac6b3012a05cc0b6816302de0c7c292851b06522b940a58b411556241433181dd29460a2c2e3850307d60f7c5e38bbf0b4e183c2bc86b50ace1ca45d5840f05ba082415d92e48b8f05b40b9814b15561acc572816f16820774a51828b0926198c26381630b8e1ca427785130ca6006c09189072705171e33186b315ca0774a51849302da05bc0a58b41098e058c2e385130516048c0b98aab120e194c416c01b2705194e999810c8b8f1acc0b6814b120a0c5c27584ed17862efc41683cf0b8e194c35045c78d2e148418f851b08ea11ec2db80bf0caa171c20b482d82da241418b87598d4a194e2fc852c8c1f149419485750b4d0776331816d02962414359816f0c1e194c0ee84eb09de2f0ca6687288cc705b40a5890502de0c7c28d86a90d561ca4a618bca8ca705b40a586b315ca12445dd460f82da05cc555860d87d22eea0eec6b302da05bc0a58b41098e05cc5558ae502c61f8c3bc851310924ad43df933303ba2f1ca468b9d17760a1ca4841dd8d6605b40b7814b1682048c2638ae5012a0c7c28d860d0b721a0c20787f10a962e8c0b6816f16820aec0ee803f2689077618f832903b918360b68173155605bc5a08907063e146c7328bcb0d06172c2e68bc117620a0c1599491297d052e28d831f0c1a1a040a58dc68c1b1acc090814b15ca0254329817302de2a7c9318d31030f007c5b3414b829605cc0b786b302422a7c46d84f1012a1484192816d02c61494194818716e6169ca6085751cd62d845b5808b105a103c104806b07be35cc6c086ab0d2e4bfc6be862b1af6528c306860f0cc5061e0a5816f0d66048446d8ae5012a1484192816d062e05c40c38b6d0eb2528ca6394cd16c603fc06d8da90d2e513a3acc56702e605bc0908a9f16c201ac1f582170d5e237409284f115ca058c249882d0fc61ddc289875910261c7c41481f10b1e392c04d853301b6062c00d86c896db1acc090814b062e2db20c3c14b0d66048418b818716db1a942ee8b6d294620b43598ae509260a2c0b9816f02422a7c1f582170d5e052c2788163063e146c194877b0fc620bc30885b90d06075498d4b6d862e1a940b9816f02422a7c1f582170d5e236c2788ae5064a05b40b1831f0a360ca40b894c7299a2d8c07f8b6f01b609f46cc84871b36161c6ca86170d06367ca0d840e830f05cc0b78121153e0fac35788db09e22b940b185670af62dac036882d030e528ca6394cd16c62dbc06d848719ad061e2498186905b05bc46d831f0a3613142608b7716da171e2e38682830f05cc0b78a9f07d6085c35781630fc6204c2c7853116cd052e0b9816f0d66048454f88dd11b60494572809502da0be416f814b028e0b6c16b872916c22d8ca6094c716e6528c1f58e4d003a006c947873f030e520c6fe869729891ace0b6816f178a20b465f86b305be0b6c39494c118b11ace0b78b7102da2f144f68525065220b465f85a71cd6330c15d84d30ace05c458b8d0f1982124c14586b302e62b3404a8163299e1ca427e869310ae21643f18c8507be082465a857918b1533e29283290b4e05cc566816d178a058ca60857518b232d410484fb07be1deaa5cc4fd29711f7e3ef86149cd70c7c28d86b4905b05c458b8d0f1982124c14586b302de2dc40b98acd02da2f140b1831f0a360ca46ba8cc30d0620b40a782b703aa30e2416c9ed02da2f140b782df105a1ca20a7c14f07d6085c3bd830f02661bd43849355028a04220a7c217029d35d610b849305160aec6ba814f829e052473554c98e1204226bac2bb09a60fac10b849305161dec0a386f29a1f1acc4f68171162e05bc5b88173159a05b45e280950a420c940b1831f0a365324a67828704fa0a0c5f88c8318ea5234a638cbf0e520fac27e8d0f0d0618ac66185dd194a134c248930c9a1f05c458b816f16e2058c2dc85cf0b9a32dc66184cd091a35d2359c9ed012a0c7c28d86ab1a1e1acc66154cfa9a65324a678171162e05cc5668163061e534465254d393da05b45e2816f05be0b5c39494c7190553260b78b71063e146c15982bb18ea532466154d18e121244a4854cf82e62b34109821717e2523465f54cd8a420c9418b85f3289f513c31554cba98e1ca2a44c287291153262e68682a98f148418b85f5289e) (ReplayFast.packedGroup 6 0x1c5c5728a9f16d62c5c5a9c3e916cd2c5e0b9816f153e2d4c00e8213162e026a5b5c17302de2a7c5a9801d050e05b45a083250a4218bc297854700d205140368b6b16e22dcc9a088130e1204125b8c1730a4a05c42c9803107aa345c239835c962f05cc0b78a9f16a6007414386f10e0a2d9c567c49102192b36a2d809a8e2f025408f94a3064a1484562862f0a5e010c2a3871702e605b40b1816f15ca2a7c46e8b4116e62d9c09284f10d5e085c1f593410922007c40986f50ede1f8c04e83750986130400a9284909f047c2908325158a18aa38bc11f0a420c940b78b75158a1f3a08fc16f023e2dc2286c145029a327c085450789260a2c99d414f8b661952098c8270ca9047e04a8043064a05cc0b6816302de0c5c0b889ed178a2c5c566811f0a1a1c5c2838cc10d5a124c098935f0efe1ca416f84fd029e32fc427852f159e32d46478c5926920824035947904da1c4a567c163012a05b45e28173159a05c458b850719821ab42498717023e05bc021813113da4d7c3bf872905be053c65f84fd0a1a151c1ef806d159e083c61c85571986134c3f188490cd92b3e366877b0daa04cc04c413182e22c5c2838cc109261ab438b811f02e62b340b68bc513da02540b1816f063e146c0988cbf1aea053c66182df0cfe209c394413182da2f144f6809502de0c5c09882df05b61ca462c857705ff1a8c96b86a4826305c458b85071982124c35687170a1a047c0b98acd0086151c0b1816f0a4a0ca4427852f0b5204c464282ff109630e40238d4f00ce15546618acb89a619b2098c171162e141c66084930d5a143408f8173159a05b45e280950086151c0b1816f041e082461c8c59026215642bb8cc319621ca4269866d07ca13f4a36484f8d5a151c4278615198620c42ab8c85041e30e2283c7170a1a047c0b98acd02e22c5c04a80430a8e1484192816329a6141c686862f0a5e2ec465f87cf17e200c400e8d2c8a0f0254a6987170a1a047c0b98acd02e22c5c0b68bc513da010c2a3816302de4d7c3bf87290d522b2c65f8217029e3214283848d109632dc33685cb19852b2e0b6816f012a010c4f6935f0efe2b3c39447178a1a047c0b98acd02e22c5c0b68bc513da0254021854702c605bc184827d05160a0c3898cc118ea531c39484fd0e2e17342e78cc3196e134c246866d1842212402380490fc630e465883eb0ab232fa38bc171162e0a2c660827d0e2627b42908c428a1b05c458b89ed0a4216e4286827d05161c4c6218cc08a1b05cc56687171872083c08f8171162e02540b18acb0a1a141c249936519821c6ca69830e959705cc5668717187205c458b8cf319491c5e2dc811f02e62b340b88b1702da2f1404a80430a420c940988cc30d56134c17f83050426085c5f88cbf0f9e15646608cb109260f94024934319f21c5c0a485c98e0a042217fc1311986134c0b98acd0086151c17f8cbf0ab232c41f28049159605cc56680430262330c17f8cbf0ab232c408f871902750bfe26986ab023e05cc5668171162e05b45e289ed012a010c2a38521064a058c0b78d7507d6330431794d30a5e4d0440a8797190a09f438994c7194a1ca424884fd0fb904c608f8173159a010c2ab855b197e32c402484d102621c649a1413182e62b341f580430a8e2b2a08fc09502da2f1408f8173159a05c458b804305fe0c0415b813105660aec61c8c751986155c65f8bc1003a17245f885b927312f060b98acd07d605c458b80430a8e148404e93130dea12342498813196e33042c8852f2889172663a8173159a05c458b89ed13de007400d928f0e6605f429685c91bc52ece33683e528d92ec610b83eb25612d8e2aa946896c30fac96c934096330f9402493310ef12b1604a804326be16e42a3816d02de05c446d877f0e52523c0b6816f16820b7c2788173153e2b94290832502e2103ca3484c50cca20fc423884d0f2e1a4434985dd0ace18b4297934116e614ec5628b5295ff05c40b7948e959f4d2429083250c5a05cc5668171162e010c2c9853b17e22b16018801d1a6234bc3438d2a8eff0c5c5674713812a05b40b78c83176604845b146cb847e1b2c200409580861c4c1bf8043012a4d7c6e28383073636c419880150efe0c9418f8329062e106c21093fb1b7119760ef808a83bb164c2968bcb0c7a157204acbc1012a2ec462c816d02e62f14566806b03ba356c1e98cb4812b0c7c28d80950cfe197204acbb1158a0c5c04a8acfa6921a82562cb191301197632e8daf1b8a0c940b9831f1b56092411f8ac48cbb2f045d8816d1b92010c0b983170cba1a8458c8acf1ab60f4c0454acf9302342c2a3852d0bda159c0b6816302de05c45d58aff16c213c403684c718ae15d45674b1982e605b46d6808503ce356a32ec567163237140218d0b0a420c94627865d0c5e2f2e2c9857e8cbb08240b6816302e22f3458d8cd1199e13c403582db02aa197414593c8963305b46e28521064a1a142778633189e2f2c16e806b02aa1c9c42b92b90bba18ac58c4bc1862e1a8c04a4b7787a60e0258cc16f1b82342c021854702c605c46618b7716323334263860b092636ec564859319912ec604a8329062e07dc18b86a30af648f2569c5e124912b4610b858c959f316c62e84931593085c1f592e6957b124c9ea495d8d0e17aa04ac095157a00dc0dc9231007e)) (q (ReplayFast.packedGroup 6 0x2dae1c1948696d30e841564b67897a006a5b1c23f16c312bca2f4b5f88422bfa5a9c7bb1c6d2d062518b1987060dfa55ec16915792c5e0b4947895ff0cd498a4ae586624a0a568c6a9256d061e2468186959f1abc5b0450782d2141a564c16b1591183e0b4860e958b05aca444aab807632aa54fc165261923760b48e5e812b09ec04a484f807a4f2a422c16b1c81210e00b9460867f006c19f482d892233ca415c2bb1841209e0b4884285ff085c17f411f8416047a3f8c013275d1f3e19980068eff1aac415438d87b20e323b6c33317cd09962e682648087124c021475987d62b420d6c4d31cc906ae0d6832303551ca62498e3a8e2f16cc95e47158b663142389c4d30fe11bce14e87ce8d8f126ca2246b785e61a82358c2f302b5194e14f86b08c8b125c615460d87ee1ada2fcc4e30d8d17c627393748bdf0fc405a45ed87360d22286c5930a7d103e18a832304d50c06264838e85ff0fac04c935715a10bde24785310c25099616482990cfe145431741af89b219fa0a7c21903ed052e16186450cfd048e105858e823f15b42c7409585ba121c06f85e5030a011608582650eda1c02021c28b0c25006e08f816d02de0254021804526be006c09089050efe1ca427781731556131c17b8ae509261ab42a381631632047c04a801b024205b40b78043008a4d7c482877f0e5213bc0b98aab0246131c17b8ae50516124c3568bbd029e06bc0b681731556058c5e383eb0295061e08684290f7e1c0a0a7c16d120e05cc4168aaa8037047c04a816d02de2d040b98a9f15ca053c00d812511ba4e0a0a7c16d02de0254021804526be236c3bf8729023e2d042788173153e16e417b8ae50516124c356854702c6061c2868b73029e0c041078b5f0ab2155c5b48bb3081d053e0b7816315ca05cc54f816d168213c42868b7305be0bfc1f2814f16c62da2286c21707d60bfa0c3c095008601149af811f0952129c9b08e5a82630d149d08782808b0bdc04a811f15ca0a2c24986ad008605cc0b1816f026213c40908a9f0a1a2dcc10b83eb008a2d7c0c382ff098a130c207855b16d1061e0b7811f012a04c40908173153e2374092882d15c9011608f8095026204845728187012a047c098812102de05cc54f850d16e60fac10b88dd024a0bdc572828b092617b40a2810b0e0e1b5404e80452705061e0b78173030e2a7a2f6c17302de2a7c1f582171089143608f80950262048427882f715ca124c356804302c614342f68513266605cc0b78a9f15ca0a2c2498187021917b608f8095026204840b7817316a62a7a2e3c705021514360b784c50986103c2aa8b6885ff143428988290135053e0b9816f153e151c0b1850907ca2da42ac85552636103c642884b0cd504c617b8095023e2b941458493008605cc0b6816f15562d042638131173a00740a785ed07ca0fac5de8bc7035f15645d182b7008e1c520a7c16d02622e740b98aab05ee047c04a8043062e06bc1f283eb29322ef45e386a50d4615540a741af95ca05b40b98aab003a05bc5a084c7120a0a2c24986ad0a8e058c18f851b0ca6212c28984ad0b8d04c60b6890502e62aac0218525065204c4a4d820f04122e8c5d58559177a0f942f682ff0aee16a2098c11f02da05bc5a084c702e62aac17b809515ca0a2c24986ad02c604c439484ef035e2eea2f6c095023e05b40b787290bda13bc5a084c705ee2b9424986ad0086151c290832502c60c7c28d831702e21f8c42487f1081e19fc9c886570b6e1bcc06c826f08f232a22f6c31f0a3618c433f9468835f007c1f4814a8263047c0b6816f1682131c482817315560bdc04a8ae50516124c35680430a8e058c09881af0a5e0bfc5b08bc685ff0c5c2c982fe835f05b40b98aab02c6149419481af178e16a4a4c8513266652445dd41af864a058c19483eb0a26194c00c81ae826305b44828095023e2b9417b80430a8e0c5c28184ed09d62efc5e185ef0be22f1c2f686a50d4617e409845ed82da05cc555828b0ace2b442f688128be3149419485750b5117be0b684eb1786140c4828547062e14bc2f78591178e164c3ac45ef82da12b40b78b41098e24142a3831f0a36202c99a85c78fe2103c413867e85ef047c04a80430a8e1484192817302da058c0b781710e2e04842638aab120a2bac5e485c705ee18bc3e78bbb0a5e18345e384910d5e4d0440994d10fc609f427794cb0e250bde2e3811f012a1c5c090816d1792241426380430a8e05bc29283290b724d7c3bf8aff0e52103c2779469057619b441f884d05ee0be4a4d86930a76159c2d442f78b721c5c04a811f024205b45e48aff081e0aec26380430a8e19b44238797107e21340b7935f120a1dfc394946909de171c0b98aab0a420c942f782f70d221774316852f0a7618342c88bc68bdf16e438b8095023e04840b68bc915fe103c15d84c70086151c336884902da05c45758173155617b6a688bba8b8f047c04a8717024205b45e4817115d624140b98aab008605bc5ce801d0b8e4d7c3bf8aff0e5251a46638d308b8f025408f871702e205b40908aeb02e62aac00e8213179224140218521064a18ac306884f013a011c0248ba3177a156c296840f0bda17c42f785b30b8e32a407f8da8909f05b40b98aab02e22bac00e82870de21c145678bba8e2f047c04a804302e605bca518ac5109e) (q (ReplayFast.packedGroup 6 0x522619892f8a1bb02f486e543b817a437a9a6c4a328754cae01c81452a061b12611c1c7007a4bd22edc0bb20a1060ea4181830662498433080170662176c3f98c3919ea51647da45db8cc2071c0c1801706624fec12f845526b208dca4c8529269a106c93a8609080a176c2518c22a16702ec7ca41838cc20cc491b818327820cc4859825b178e4cac87350b3a16a060e3308331246e19840e380170662060c93f92bd178e51647d941838cc2071c004852d0b5a005ca8394890e66060c11f90b2aa0f002429685ad084242ca93fc1e924fd52ae01c814529561b12a41d4830cc1541630b86b30a8608a49ef4c2b8fd6488461554fb817640b261cc331187139ae00a8e6aa9b702ec82754d78176414a9e0c0bb2051198633090e9017640b419893c125f243e29e0c66129b64f0400485dd25ae43eca6b94fb0a59540e37d80eaa45f12bc9175501817640faa7fd4990842428aa6dcbc7214251647d4803b0cc20cc4a6d87f2a9fb07b40dd54fba1f216b487b54f98b5a3602a72c3cf19e5535e21094e4a8174ae49bac1571b8f1b6442c4d818c2e175a330d4d70f5a198492047ad978e371a330d4d724f24f041a78331245a14a49549275281653dc25793751b02494492781db0f7218ec31c841d04f21a24330824308be1eb43b554f781764102a05c0090a5a16bc6e2842128162bfaa6bc33129ae425c12d932b29c1535ea6b94d5178e441aa6bd3c1066248b429492bf24ea4894a7b910d03b6110c1af83b107a23eec01c814529ad53de004852d0b5e16cc884910b08425262a7ac6170bfd1036206852ca9e70bb413554698c0651a42ff53c1817a0cc49e09398a9e3193ca77c2e70d4953b614c8c24a9d740a412d90b4a9d3196411b85d8a44b096c912538584b64e12a73c0bb017a41d2a72c4af0cb64aaaa66c1952999538e178857b0d4553865e390a0a9bb00f4a6e54db8d9e536c0dd54df807a1fcca6ec6cf0376487ca6dc1ed1f714a46948929ca9b32f1c81d53a384b64e8aa6bc1ef00f553561989380a9a7096c73046e583ce1b92353c6130d4e0dca9e0d3c122014a969528550875b0ea41d654d1838e06daa67c1ed0dc953363649474a9970f2c1565331a66208d2a63c31503a9531601e8cb6a57b00ec94792bca98700f4a60c017196d4d2e334934b268d3436a5184b91a1952fe2218b5ea9674e84a06528586624a12a55c70f0259528e5b4837ea93f0ba40fb549b828a4b8e971840296832d041a2540d8f765032a4cc45515fd52263c09275290e2d065a08402a52b051401e928f0d824a543a987630e1a4ee411a8233025a072ca44549183ce1afaa47d3c3076d52360f486bea913093c2538840a9070cc491b5479838e4ee2a34c2ed0d4551861bb835aa8b7119c1ae545987a20d6aa27c0bb2039511685e80bf20394e4605e9390a7834f0492754358f421f72a0dc0bb017a41aa9fdc0bb20351be637c8234a7ab02f485753cb838e1d869dc876124a94f2629187c2a783096c87753b9807a06e2715c0431c56042a811c0bd204532c61998cb0a73302f49cc53af839606e29ccc0bb20694e560098037038a48fa9c8c0bb20b5408e05d90228fe306543f852c7832a4b1ca425389806a001a9c3c2270bdd4dd62579388a6e34ccc4255345833e1d2440a4e6b806a4a3a03bc077257e48b25d9cbb324be39aa99dc0bd23194cc609687110ec5308e1bf865918454ca60f39328a6330ccc9c1530d876a4b9e0f692d9828a2aaa1a9c36506a54af63a98e12a46f071c91b52b7873a0dfc251926d08360d1a5e0cbc10e7d39ae0ca8e6aa5631e3493a8bbb1af5499e9338404977f1d745df87628df31be43ae5283813e00a293dd3951af5409e0009026a4f302ec817524181764062813c45306664f02735c25b0315399605d90269cbf49e4a434e5b80724e0a072c0e501d609f40864e418f1e1eec5de4e3b88d61c526fec0bb20490d4e1a983409bc70d8c7624dc9a20606648744dc7817640ea6e2c0bb2079326e12f8c9a9b7b114c9c34dbb895e3ea26d5c439068d36a63b2883c9b332b1c6bd4d95843a0aaa6c0c4af24d935ee22983569aeb06f40478062987314a493687811871353e04f9241010e34c6177815e9a5f114c3d9cca1073a0ec43d9837e9a5b114c1aa4bbfa46a2efa695c51508ed343e155852108ed0eb61d682ac9a1b2da415683c306f9342e2cd857c99e70e04968837c99a33f6c2108fd4999f0b140ea4ccd84920b1c0684cc9857a0922663c65b0c711f9e09f80d08e5f060c2a987e70e5d330e1988bea99830ea40568062997f04fc0324cb786624e0a65ac03d270532c601e943495cb0d945724cab85864b2a654c2e105552da61cb8b68994f0c4c0ad4ca5a7160ab263ac2ef0b0531761a88f9c98b700f4a04823298b305c40b780ce98af087405b4c5188c20d72398c181293e1cc25e2c2f10d4507460e881cf05551d6e24a8bc48b871d6c2e14c4f893200ba621c6970c0130e65a08344985707a49e64c2188d20d725f8c4d509ba0dfa5f3c49b0c4d2f3605f8465179310b420a4bc7879e0d6a5e2c49901a52f0e1e2839706f91ece25187b297831e345dfd275177b0d5c5ddc3b127720e0228fc4bb0a72147c1c04bb3847e52aa5d8c7cf0fe52e7600b938296eb00f4a04925496e7071c93d8e7a96e31d8c251878106fe) (ReplayFast.packedGroup 6 0x1e346fa84051af634b427683db06ca12cc3eb87d326661b643bb80e505fa01c40aa444d849e3664a8394e10899366672d833120fe128c1c083b11b3141fe72d8453198540ae22992689cb7538472d90ff1cb6093ca7080092056108497f91a0a057005c61c4e5b9cb6531400b94e106623e8a810c03d1bf93e8e97c91249ccb4be48b34e5baa0e093a3dcd2252409093e12787b91f4640aa3dcc24f0f72005c92087b9002e093ca7090272135210624a860281c705940b480e28f730cc412788411f4614a43c6944f1cca40849e084511cb61ee2810c00926913e8e420845306624ac42944e65849e399272dc4a328560e02226c44d2176522486c4841849e21026dec543193308a42d34841a9c20cc4856844d270242ea226c0bb2041093e420824f089a005ca7b476b88a21002226c76b049e538422688419932409c4204c998ed621025d8c03d214237f4119918722f2462411b94f89083093ca708841002e449a420c24f29c2469419890a122d1207e3c692751a5a0cec6f5444d817641fa127cc99049e11343b5801724f11dae01e8331176111361988dbc849f326440f824f089a0cc425787b9271a535a226cc99103e093ca6185b9095e0cc47d1938324da1fbc9278e5b006a107c387924d24e620e412682550466076c31c8841089a0ad4094824302ae1c9c3b5481f993212bc127928129863712127c03d095e0cc4229840524d21edc3da824f04ae00543869231255204ac91d93b90c72081440f5389866200549c44c9999325384a7d4c99a9fa542405d94e1206612bca708009193253fc01e83312142096c00a80110fda08d40ef81e70ec61c440968f3d1d823efc0a18200aa1312bca709281224553f619894e1002e2d8ca7e80bb29c200241989509208e49849a4907caa13005c25794e100120cc464c90a129ff4d248b354fd81764f72a7dd4c321fd4e362d6938d24d953a62d686170ba54f7683d90a122c94e3620d87ef24a7493441c823329d218e264cc25f24a5051e01e8331095e076c9c68c990f6a1eec0a381490e1a48c49d092b9025606e400a8851056e4f72a70c3fb29c153c6337855c8c6b1a1c31a54e18bb62f1ca7094f1298a005ca7d81ed007a0cc491954fba8b2176c7dd54f1a98a005c88354e18bb60cc4a2c8fad0fe633d400b9096a9b307b4a6c54db862a1a92a6cc6870ea952362c98540a87736a431d4e6b831e150265ac3311cd5201e19890a08bb7523400b8cb50662176c850943a8bb75234a1d8017196a0cc401e8dfd0bb6201c8b8543b8bb6201ca6c943aa91b5234a6cd489196952362ed8807225d32d62ed833120464e6400b8cb4a907005c85052e7851e09b23d6c2f30d49176e19885db27021eb2850c03d29a51eb62ed87ad04ba42823d6c7ad002e201c1988cb5278148bea488fc68f5b176c40394d50f594286198924e8f5b4904a808c2d0ebe48c490f87ac9cab00bc01582270351325e05d8f98986700f41988b9d21f1176e2ed8c972142005c198948d1caa097c22a8c33265648bca2c8fdea45f51648598fda9cab428464b8017100e2f1c72a945923021d4c7ee81ed2475395601e8e54a143325c2ed8bc7100e522489f835b28b20ec49738fca992f176c4038c97178e005c198945925f2439c7db81ed0076492a6fed4092851325e852825f08aa37f485094ff2166429c4ae8c97285142ce00492fe9bfb159ca7045db978e201c19880091bfa53eca6d94d7007a48bc916925928b214b491885db037616bca414dfd978e0cc46fe9459245a42cc91885e783da179a815c0bb2055533617382a2a4cb19bca78935ea2d719bc2ec50dd84ba49926a9c25d2921201e004916b26924b5c6a9880721ba00f467981b50786516ca4c92d1097a13642b181bd27724bd43a8825b249a43bc92a916ea74b0cc49d250dda8b2354c1988fb1213a00ec00b8bc7251e43743a994fca57f489477e516b8306354c5e3920d100e2d4c8b54fb5828a04b26a9cfb5257e002429685b3036a33cc1e1945b2932128c96884bd09b2158c0de93b90ea6354c1ae549986fe006c1cf82ac904f124c413548d884249543b2940ca57f201ca628017178e060c95f8b5321e54afe0c18331270245ea7dacfb5002e0054004852d0b5a4afc794813509464a048514fb5801214b465b94590b5a30e401d8fb4a57f060c84f5055849e1dea5a9c25b2919201e403801716a53e8e00b801500020cc491687ef249e4a04936870d249a093420f812b108208ca403c80706623e8a7d3c6590ac53e8e65a9022900f02eca4c80090a5a16b42d98b53066241547d38b6328b22f1c67983c31f4642341d88039299a201a7d3d499001214b42d994591f4d4156a4c80090a5a16b42d98b5320aa2d8c8284d9d8f8e117a5b1c42116c5201e257928103060cc46cf8d9d1f464234a2d8039284e07bc15687bb100e1b043db84bf080615cc2b892bf09ea107456780789f4f0cc472d8fa6a933002429685ad1cc94a4601d92909ccb52647324b53aa0e02ec920903501764104004934916a52d9e18b851b063e0a9c5b34b53a8b2536481e94dd08422d4aa83c00925ad540e1118ccea90707b47ef527f84be53aa330c25b04be45c20c1d483030642a40c18661002e0cc40e392bd24fd52662108c38a4ff51647d64183a906060c3308331178e071c86e927f27a9))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc13550fb81820bac0b4816b21f6027c435800b01eb03d40af50fb81820bac0b05027916a002a547c16902d6409c5474d9585d2365287bc22303a5428e02b81d2a0ff0b2c0e94aeb9212002a060c16515d603040878291081e0c646fbc905001535c66fb81e71ae12bae0b28169204e2baa83cc2c10545360602c8d80a0ab03d4005502ba66e1852668c3f719a1409e16092ca81c74e9c071442f885e330a7a5c2911e9533de1488cf699a70ccc6694cbf8d6a0ab45b48cbe99530a34654427584ea4ee2810c335251d3ed6616803d28112006946868710013e8e95281b696e310dc2d8841529f22dc423d44e1819e034c27081409e97126467b44d589aa0ab273ac00f03264a5c0c04e6b80723ed2732d46507a930e65f88c389cb742c40a2904e900318ec41c88009c931564a0f4e478ffa4a326fad09f0cb6428a6efd2270979372e1ad847c9b8b057c0424da987ee16a26ccc4e70281360627281409a5b0a043b84d2780fe0572685c10f01f5334611580b4998716c420b4c5f85d2087c1554c5b8ac2157416684df0cfd30e624a8ca4977b135462f4bb18a96289a5b9c00901a52dc69cf85d696d704fc2744b638a862d8629e8229034d2d06312849f01fa03ec58bc2eb04d92b469c59324959f175406585d295930a5414c8542953f26ac4d78351136520ae1648248903f079c0f6916c900f266c4aa854b133d051e21081468f730b5c58b47b789ea2b423d8c3350f6d1e1e0b58ace8f071abc56446f986661e1a253c6a9153d113e355882a823f0f7408f424f83ce00ec9c24129889e114c693803d089e114c0948331049e43c400b80071c81113ea628017089e0cc4a2c94df094e2f1c87a44a784b62f1c917444fa98a005ca6a90ec888b0afc15143438cde193a19fc3b106f1093e198833f024904a60949027049d0cfe12d881f0ec608d2092c45304b6534c81581250df1093e0948231807a1f3c098c78f0f76114c5de412982520cc411880171f46522400b90f9002e04c2118c129066208c481088070662093c251945907022f1c7ee83b1299e4602127c331295651647ee423182520cc48508e64826348945e3913e825304c409441478f761e0c5a04131828e4b5ca2d9459026216e4127833f083653a4337844f002a111491283430d2e0f3c6858230889f0cc48508fb9252a43ca19fcbc7067d093e2d98331002e093c20d8d81046e316a127c331296504c60988bc7049e108419fd459067e00541a19225088b372c6868f368687377c6868f44867f0cc4a0690a129ba43d2127d0f7244a44f2098c0d928b205741fd8017026210845e3833103f642848bf8cd1028a07b447d4131802e50342538331284e42840988383049d051e2d980d907f6051c30b83430d2e1c54300840f088a08c62d986170d2e1804125871508863604a74823705920a3411892cb067e4d343b143438686113c8764343828e16cc19880170686106c6c094e9046e19bc8508b7322c10d0e00b814701b20fec1a18131070654141be43438c2e16cc33794e9187208dc1a1824b0c06111624a84768687005c11893590ec606f43c08b6b0ac5051e0a386970b6603641a1842101b20d0c25390ed04b6111411a8f3d0ec649d420184a306fe193c32b813505864b321a1c331068504c61988130894f08fca2f8b7124a9051e0a38421094e43b411f93cb28be1d848b084a3038a04d47a544a78662113c00b8b74889f489489041478f724592094c14702520feca728331224e520c8b44147825212bc1fd8147269206d44f6844f09aa12f20a3cbc7028d11161988015006a534a0a3c0d90662051c12d82350ec649d471b84210687448c00b93dc828f43b45b19164825304a40a39183100e005c8a04147825212bc2ee84450836108420f84a7089e45fc12d803d0fda051c0f3844306864052253c44f2409111671b87bb0eca08d412d9163088a51647ec4445895e00e4a4d41298252106c2108445094d1c3600b8b72894f14bc1fd83311b8a129c38680390f62005c6cc47b18d8a49345d8470da44a3f7a253c3d119e511162228128889f16b46c094e9046e19641198da90c7111161989381083603642228443089e16b430b8d810c0617fc14694f2889f10841ae9164888b12bc661434387a20d7a094cd2d088614bc0948343002e0d748934343866252cc227844506623924723803d27421eec3c18403068a0d0c25383e10fba148c1b993a50ea61d8c9dc923b046a08cc158820503d64152094c44f088a12bc71b8b6125561ed43d887bb0d560ad438692450eca08d407093890251371691291689b33489487d4129a5c604a400084d3068a0d0c1f08cf89a5b0cc498a4c398b5a39d2127d1651c223f6a072c66f0ac501c6127807101ca513a5afc25d278d1f5e2c9853c849f039403893fb01ca01c4127800906624b5c93093c0883b0d8c8d940e5883a538403880e5017641623c6c66f0abd0396072841d883a530c038824f00121e3497f8dc48f1b11445af441d849e01c4a61841c89db48847358188883b002496b950085fb0c5415140e5a9c201c420e94e100e2005c12783310fe648dc61c92590eca039420d82fd046608dc226c5af22d5107605d903285fb02ec83d40e5817641e2038c071204e1132038c44d08a63664127863106622bfc3f785292706107c20e86fb24e6) (ReplayFast.packedGroup 6 0x5b4194831706fa05f46ab83d3260d05f628284b31a6e1d1c1c1837d076230ec5e9817d1b3e07fc6c78bd9269214b42d88bb517d92f6603485051a6e0c7c19483171b06074c6c281f7038a0f3e0f3895483ff01a43a383830a0a12cc69b837d02e605bc1948317079e366c5ec852d1b0a07fc0f788d7009221e25ecc50502fa367c2d885af16cd2f4e3a3838302e605bc030850524b91d1e28284b324ba14142598d3717a6355c6298d8b066231649b38d170e8e2f6262cc5051b06141425981c51a6d314e282817d26a6367a5e9c50502e605b404281df17a612cc69b924b187714140098d828e8b02f43a24bd98a0a360a5e9c505066639fc6c746bb89460c1a0c0c17302de4d6a0bec5051b12360c11f8bd30d7605f40c081bd00261ad469b4bd38a0a05cc0b8818f005239dc6c24bb78a0a36c46b294ab1b152ed62828da515c6364a5d5c5b108290d560c6928b06a92d0e19986c98d92062255dc1731b9e34846f681e715751416282843c957702440e28aba951f05cc0b68a8e954734549ce834b1ac91d5e551929c8a0b1414259c17302de1ad425980608a0b14146d787571c0e128c0b681711a822d0c700807127121eec5ec840497530c7c18b84bb060d2d4619993048a0b10f42828757817e05b40b781710ead1d160b78171086a0342282c325063e141405d8744969f01e49608188969b4b5c5b34b4b89262d261458611167f53244174505a6a62cfc1a780bb169205c45b38b3f069e2d2c0b9831f062e4b5c151802b0a0a27625a5c617064a05cc19481710056069c2a14b498a4205b40b89420968f072c97a4b3f967e05bc0b880bb01a2316420d823702da05c407c80fb0496110c6494b3f967e38e25a1c32502de0c7c0b880bb18b24b840684b3f81764a2259cc1e725452bb65768c8b01ba2ed2576c0df01b62f4a571c45308ae395a282cae30a0a386a571c5051c4a0da46914abf9c262a8e91193c6952b128c21e4a8f98a62afc0368ba891a3097ca3148159abe35846ad92251aad20360a2816d15da2eda3eac1a70a811df60f392c68eaf03ec20380d08e930c7c1948d5c8e8f005c198817302e21ae492d947b00611d161248c588e8734dca558d388dff008c54a46f7896619f6194831f03a517be0a28baa8a33006c18f83170551143e1e980868a0b349469483651c7912ce18f832926a110f618f8317060f0a8c00d42fb887210f4156427389364e7a0f8c62d184a068624d8414833f1f0421241638cfa3764217868081ef126424e841481db125426f82ac81d30bac07e815c81c70b2433f40c581fa057a060c6030d41029624780210a6e1bdc04d40778faa12ca03ac0c1052201d4175912080eb0304052816702ca233c03a80770015030e1a8837280ef03b41748d7e80eb059c0528165018205ac54d80271672233c5a1807700ea177400580ed04e102ae1a883be80eb02ac429816502ce029400c80c100ea2d0c0b58a9b013e009c59c8b3d119e2344288850f06160c1c17d85050496002c07680c51692030c1ba8071067602f46a38d91006e038a061c0ed05221e6c3a4819f03d24ae4a798b50815705940b380a5003203045a1816b1536009c59c816702ca233c00580c5169202ac03bc8cf00ed02ae3e087950e8a059c0b288cf0a22143c285830b060e06841ba8071018602f42138b3f047e381203ac0c1014a1444185816702d6059400c80750efa2a6c5a1802719a22ce45a6853501562d1c2f78dd504462cf459d80e90e8a203490e859103da072c69940e986160c1c0cf81a103ce071469940ab8a6a05ac0b281671536144428780ab16a20bb4074811f243a2cf42b3821d03f903a6176829110261dbc1b98351169603cc2fe8272815714d40b2816711a21444287830b060e05a412585690b1e204c40a876f0e920dcc0cf83510fde1fcc5a586fb0e8203cc07493c71aa901d606080f5018202940b3816b02ca2a6c5a188cf004e2ce403a80778a5e14dc5a7849f187501d60b380a502ca03040b58a9b004e2ce405580ad168603dc2218075003201dca4f8b3d03ce07a41ae8d6702c637fc6b1416382c600f46ac416382ce059446788d106160c1c12581630e8a068400b800b01da038c6aa41639aee059c0b288cf0a220bec2828853101a048c5a6857516a24ae422b8d5501da002a03bc16702ca2ce4288850f06160c1c0cf87430e8e1d143ab876f101a0dcc1a783d502ce059459c88d107620c2c17d816b0ace48745a68579167a07c401d807681ef01d41d880c105220294288850f06160c1c0b3816302d6059400c80f7004e02b405580f516862ce45a58a8f01e612641568519033e1d1c3b78373069e11dc25a83a106fd14660b381650496527c59e81e703d235546bb86ff178e359a03ac07502ce059405280c102d603dc07a8b4b093202b428c4a8f8a5e14dc5a785f7184914660b18519055903de54d80f7154501d6221835f014a059c0b2877d16862d1c1a88d6702d605940b38a8f007601d4373870f024e36ca547c1e71bdd1df606080f585d603bc0ad40c182ce05a405288a502ca2b8c82a816702d202940b2877d15c5029606082eb01ea030417590fb058e058c14682ab151e02940b04a8fa27a2a3a87dd13d21f61384160913d02d2409a8a0c19f0e9220c289ec0c105d6448a87dc0c105d643ec891c2912243)) (q (ReplayFast.packedGroup 6 0xc7e00694ca862f003468642ad801a528a155c00d0a3d0aa60068b6883a300340e84253801a342209cc00d027107fe006832e83030034195417d801a4c920b9c00d064105c600682ac82df0034155416da7622bfa020c6a905b24cba00dc05b2881003602081ff003606046da817d066601040b7817326b60aa40068ba91b6e1b149398127a76237aa00dc04102de05cc9ad82a900360604006817d024e2ea40b88e571c8a114c19287530e8e01040b7817326b635440b6808b0da2077ca5e8e6c82e3006c0938ba902fa01040b7817326b60aa4006816d02e22b8c72e8bec82e306045d4804102de05cc9ad82a902fa38e422a8e39008205bc0b9935b1a8a003419287b10ea6128c9de93af1c7d049e00d85210a0a060423d804102de05cc9ad82a9062e1004093817d001a1d1419e412782fa0514020816f02e64d6c006833308ae049c5f68b5126560ec412986d102da05cc558817115de0c7c194882d03b22e9a200c17d062e0514020816f02e64d6c154801b0a4214140c0847b001a05b47228d510666049c3a28ae3156201240238bd70e922e9a19ece39067a380a18bc17d008205bc0b9935b0552006c0c0800d1ad235f419984570d7a1b145f6923524e60ec41838d6d0802106c0be845702e605c40158aa2860f12ec1c042a9807a0aa20c0c31f062e0604183433d866a37f20c0c1810a0a148400d84bb08f20d720c0c31f062e06042594325801a4a3c81083331c7107fe3a28b66803701043a28505064a0c5c135800d02fa1484292832916ce07fc0fc801b06660d3c23b8e6f0a320f5428d880d076a39446fd81251c1907fe2828325063e0ca418b8717178e343a00dc17d003639fc7018e431be248946da401b86520c5c0fc831f0546006c73e817d008205bc0b9935b001a05c40ff8519067a00ac5a681d315362aec0a28dad0cfa217c9c2433d8a3201040b7817326b607fc18f83170546006c73e84a3001a0ca41bb839b03b2146c32e8ded1be60cd419e45198a0a146232ec329062e07e40be817302da05bc0a281e715522cf40238ba08a370ca418b81f90a0a0c94135817d1ab636b46d7867d04b62a3a0ffc31f062e0a8c00d84a3001a0c9419481ff066a352228cc8151af106063a28040801b01040c08519002600349318d1a8a3334ec00792631a21013605e85da8083013437b85210a4a146c0208cbf075d010602683a30a32197465b80408cbb010400b80151a75146601e86bb055300dc69c4041952a01047108ba90a320aa46b28e7f107a36c432e8e7d1cde4a3c0ef875324750aa632e817d00d20aa46d8465d809a19746a186b5074638a40de8003008238841c1816f02e202f406884371c5a39c45d48e328cbb2a9c6d8817d0cba386c73f8d65055305145db80411c4205b418f8317123e12ec15489068cbb0ccc6d88035251e1d4c6d8804d02e605b418f83170546006c5db83770cba48ea020c04d0e1e0fec282852102e605b43a18e7f1c3611dc553808702fa114c0b9816f06ee1ec45c9804115bd1d0e3878aa7066a2eda387cd430d7701341d19456887b0cd49c1404d887a013496d8d42809b0c7c18b86bb02fa10f40268db10e1e35940a2816d0e860cd448f84bb1c411d0e21e8743154f004c6e94743887a2edc387c43d009a05f473f923d06fe14e470d83b10946332c710412782fa1b143878126887b10f400a801725b634ea21ec17d063e0ca421e803f0e862a9c0a281d315352a9e0268ba90e8610f40198325063e0ca418b8db9155e2a545534aaf82fa110c229835d1b692a9e18b831f064a0ca43d88db88e8710f4026817d064a0c7c19483170e86356c73f837f006e14e46da84a315f236e23a1c04d02e605b419483170a721d0c6b68df9260d1d0e0be81290e8639fc6b0474382fa04a43a184531c051d0e1bf84a3087a00d43d8443d809a4b6c69c817d064a0c7c1948317007a10f469a8e7f247a14e46a283b119d6352221ec3310a0a10f4251874295372a6c5534127828a049a54dc17302da05bc54d8b45008e2aba54dc17302da05bc027804b15352be622987b089670aa42594aa782e605b40b78ba516760124553483d86660cc470d483b828a1a1c497474787622fb233ec1e91b8112ce00d851b09790cf60b78171000e4a3c3dd87630806396411941ff8a0a1d0c69a4067838a1d82026cb67017a0c7c18b82a5009a07fc03384b31a71019e0b9816f00ce01846a1406782fa006c0b9816f067a06f4033867d2476077c3a38763046a096c69f4747894605f40b9816d0e2239ac0428d348cfb05f400d8e7d094605c43a987510e224934096823501b6409a19ec33102fa006c73e84a302e24ee497a87530e2204b406d80e1251e2c4458a833d080e2c4a0ffc4b31a81013618f8317054a006c73e804d1c0236bc1988015251e1d4c9dc81c51b9d01360268db102fa006c73e8331002a534c6d6404d803639f425187471c6619f402681ff1f4e18e2026c83b107a1c44367812b0372013c02689df251d19f601f867c8e8f00fc18f83290e8e074c00d84a302e605bc2b1865915f237a40e28cd495f318e465a883a8e8f006c2518015066200fc18f832903b21d1c57c81c51bb52be60be94ab1ae639fc6588e3e8e8f0e240e58c3683ff05f400d8e7d02da05c471481cb25ea2e8c06d8af882fb14143a3838302e6) (q (ReplayFast.packedGroup 6 0xa7414f802e98171e844234bd981024c0a5ebd04720a611448244bd3915606144574bc992b2015c46c4bbd81f211f25dbcc0b099230025b3c28f16cd2ed6114813f09320a6c0b8859903512ea60a98dc70d212e9e27b84fd14d12e9623f849d093e271c4e78ba38b7e0a143084ba185c250f25c9c25b12fd2db6295800917912dae089817096d30a445b3c2ed04d92d8610d81f696a318fc2ae4b4d84da2d1614680d2968704fc1ad83c902e12cf600480fb287e040259dd03f037a07140318f249627064c0078b42962307140098b6c95ff17742f285df134e26dc149826c8ddf0f9426780990cd64cd43774af987fa388c9764aef835604fc013829b022a06a40b8822107da018a571c39706fa0fc40304adf801227b40908df695a30fcc29e4abb8012046c0684ab183560a6c5b04aaf954e2abc75f8ec106c62aa2557caa7033243ac1b58aa9942a14cc5084aa7928e252c298893a954700ac46288b7115614dc762802110d52a6e51f8351142903a60748160952b27f42b78980951f1adc179847102bd136e3a98711025504fe26d813e94e70afc0e94997804e069a48fc009019d23ae141810c906b123c3f2c2850fca16f4815482d859a155c406c22503a91dfe18e82a287b30f641de4671843207e209fc13f00122fc406a44e5847e26a2227c00901a904fe295880d09ca1dfc26b867109b61dfc26b882d036a04fc22789fd007e14ac4068bf109ca174c46d804710fe23ac1cf81cb106923ae4f6803f001204846fb8ddd0d6e0bcc03e807f0be617d40af86a30b020314087860c889f113c3bf84d7036a23ac31989ec91d720b409f877f039607141cf913a889f06d440689f8827f06d440689f9027e136c0da88da827f247c3bf84d7036a20b427285b9027e145c28a844f0a8e27b44828121197e23aa48fc91f105a13942dc8247089e151c2a5877f09ae06d4295880d17e213942e982990a2e27b44f8863313fa377435b82f329d205bc3518da1045615d4044491f905a0ae427285b9097e4d2a416c13f105a20343bf84d70a561394338c6710c9e0af4a66482d836a256a3bfc13f0efe256c3bf880d105a27e2475c6771e5120b625f84e50b72136c3bf89dd0572153c33688490e36236c02793428eff12e40da44e98a9e1dfa25cc80d17e2136c25c84e889cb20b426dc4e509b60dfa416c80d17e214ac00480d1052e092415e882d09721952416c82d17e20024068829704920af4475922713d923ae4168bf10012034414b8249057a23ac26b89ec91d72fc400480d1052e092415e880d123e23ac4fc854f13b923ae48f813f101a158c03288eb17e20024068829704920c7428b896312ea25a42a4896f0b4e265c539833712bd29ce7b6865b1ee1265e4b1804910ee37e405a491f827e2fc400480d1052e092415e895b027e20342b1806517e223ac00480d1052e092415e83110a2a27744f2804f1f163da47ae8f4f107a10843158f7d177209ac791825b137923ae5f8800901a20a5c12482bd11b520d633b909e905b2fc400480d1052e092415e85170a2a128ca4c800917e2034414b8249057a20d446d89e5052e092415e880d13f2145414b862b04920af4295880d094619545f88009082e0c4409f895b105a04846fb815f02c203c4077860716ee1a8a416c8eb0c6637d44fe882d0be6196c4f483fd21b520d60048bf101a20a5c124883517e2203415e883c91d743940e390a6907b27e44fa85bb13c920d60048bf101a20a5c12482bd094614ac406865509d20abc18e8311027e145415488db12b627e44fa89e50d56122c41a89fd0c6620f241ac4a30702145c35183d30aea02d40b089f110fe24141f58047106920f690b9143039a3e4a416c1c721c5203626c84e306fd1f9e473833711c519de0e281c71e650e86023804912c504fe1d0813f09c6139c33b880c87430b145f8800925aa0c8c14b87e703a504fe1628bf1027e128c1d08b6b10291c6600b872e87430e7c1d081d6827f1c6409f84e509ae23aa09fc2c517e216e441684bf102a04fc3d888e711c6151c41e88de8e330b145f885b9105a12fc097871914e6295c26b8a2d102a1ec42a38a19107b122419b839108521f043cf4815902a075a38cc12f105a113c9a385470e32075c66786d50f620c541118219044a135c448899714da4d54034806b02c22472416c2c5007e075c0e98323044a092433b839f0ab91b4e27583fd09021b4c3ed48158aba08940e9480d83ae1ec6030950300c91d2624387788e8f0b9497d47438012385c1ae8497093211a4233897312be22b413889590e8600bc3a2c02b044e04660d4829502311d0e0d589310a6e008c387ced31e12097477146f7851214cc30946d18936035a361c21701351af60c692a101d51aee05d8d0a8d6b3c1c762823f1dc519f61f683488cbb0d241f681fe8a4b1b0c0dc4521892a11d2193c07f07e2349c0b0831106260c5417582e5016e0c9c637451f83ce2aaa193c3f1016a02ec05b810f01b2146c937832b01a2034c1938249005e125c2dc81a90a5e409c40189f48a3710041bf805901a114660c48505a5160d5a26aca010a5912ce5e184b902e100360068d9485f7003417d40ed801a03b223cc00d18bd10060068c38875b0034568433d801a3292197c00d09a90cae0068bbc865300346544325801a3992190c00d0759) (ReplayFast.packedGroup 6 0x355600490269aa334d41318ee89a8b27140c2898a97a72f4c4594041808204fc3118170993b0ad44fc42578aee07e20cbcc9d02ad01060cb8cb1053e0a6414e802f008222c44d58491135e0a4c4d3851d07ae3434121827706460c4c43d8d4504264c0c0fc80690ace187c04d8627194a1bb437886f50bba213438288130216487412b89b5257615dc4dd4d4590f626bc4be8089030a01bc74742a586460c4c98181f900d2159ca564197832e0a7c14e8d0d0a3a090c18d83130c3e0a94313461f8b321502152c61f004634244ec83f724ee0a9230fc009116e409c01082a510d60fdc93b4197853e0a4c14e8d0d0c3e0c8c18981f9032e35146a48d511aaa22bc45b856d0042230c1fb886a9aab008c684898507ee15b45084d519176008c5014d49a2ea066c87a4d45853a34e42a0461f992622ca0cbcbd3030a008c4c240419a1a090c0048293053e0c8c189819701fa35140fc8d3f1a92187c35280409a931dd46528d2904b6351e0f4897e9a8b002414f8293032e03f412187750a3a3434295831b062635143138ca51a52181c34b825b054a26f26a2c51d0486187c6a241979a8e010602081969a8f147412183130be6189c3528d458b324fd268cc9cd28d621f2562c5990b011dd65628ecc832f0c6c18982a313f901061218d0d05260a7c13b832306261dd435a8ca5158a06540cb8d191d9208f40208d3f020b34e42be40418ace07e40f488af12fe096c020870502092b1676c823f1d751dd635482431a1a0a4c14f827706460c4c2978d4303f234fc562898b138a22ec16a8207030a05a47668ed9047a1dd2562c6a91a1a090c09f8293053e0c6c2b78569115e25fc4cd82d907ee167c43c89850d0612444cf82b51589350e2cc857c9a7f3b1c69f8ee69a8314741f785410c4d34fe11f8f0a9a7705c469cc3f306f9347e43a8029128222ac49b800901f223dc04380db00da3a2a686c29d06360c4c68643bd8f4a0ef2680d05908a2416a66ac7ab0779188e004829904e50cbe832903f047e424a121c13f053a0a7c312832f048622ac311817118730fc436bc8750cdb007c49d4623853a0a7c12188ab065e189409f817107ae0fc431184911275188e121829d10ea0a7c455832f187209dc18d832307de0fb44a382171a02186e49f894710ea018c49885610096153474442438dae0cbc61c861b0c4618942dc813f00120a64149829f04ee0c4c66a8d2307ae0fc41f7866d1a12090c68f8d2901f2034c21b8475063e058269bcd0910fa27044e68213092214d4762817512b2340668093129a3f329406c8d3508f627044e6834f0a6a2372121c3f11a1232941f6834907de00241ae80fd1a3e34a411d8c5f02b6020c69a89c9139a25fc243856b048534d612f825b1db534ce0708d249a5334a47554d259a4a1c3c694ce9f032a3a82692cca91a1e40b4690c19b2095343e0c98d0e99ab04fc4d388b102e20fc41f78d09135634844da46d7865e30e430d86230c4a0a7414c8293053e09dc18986d71a460fc41f7866d19aa34244d589b51a42269a691c13f02e133561898277053e0a4c14c829d0c4a188c30d8c39065e1b5c1f883ef0cda342466a8b430d4a287453f89d51a4314d43874cd58c4630e41898277053e0a4c14c829d0c4a186c19786d707e219b46848ca507da0d2468f823b19aa28744ea8d150e1d347e7658ebb1a2209744e0466d865e0fb41f883d7053e19b445c4cd58c360c4c3528567065e37341f6834907de0fc461c86230b720a4c13b82430c361894243849119aa282c21b84748487342408687030e0e1d9c3cb82431a3e270490e89cc9a3f34243878d15032a22044c28d1f05aa2b1236bc13f126e22ac49a895102d205f46e686a507e20f241f783ed126621d449d894706920b541048491003e3444357870f1a2e08ec36b4d0f8332097489b4ca99b92064c0cd914a865f002414c829f06360c8c1978d0f10d622ec1ef866d117232a445681d300ba033a65bc021116d32a614f8d0f065e21ac14e88ab053222c414988b31872186c311817506b622dc0108ca9196d19b614f829d11560a644588293116616e4004866d0b96034a336c86b042605ac13b831b0646232435582b5099e346c45681d503a6151c01f866d108e212c36a8c8501320b540349303115d346e1c181bd02ea012c2a780630ac63d0a68bcedd06c63b7a65fcceb1a22345465f8ed29a2b065476783631da134467608de31d7d32966528ebc9a1f0cbc14e8299053e09dc18d83131a1a343c15189d89a1f342409f8009019e12441518141007e21fc4f083df2679343615189389a170754a2a81d29a1300740118880865f30e430d862500120a7414c8293053e0c6c191831301a6033c2e58d09065e32c61fa837c865f14ac05c8057054632c419786549a130024151902699d732dc1b48ca499ab12342488a0699630a9465889a8997f09747844cb1996224e21b4cd6f06d20dac8c54cb79d7a43fc1b491029963256c4de89d902ea008c75e8ca99d96097475d4ca59d9a06547714c93926e008c4e04c8b92ca0d444b54c5388fa317c62c8c5298bf317c4e480db123131be00480f906b60d2445988b7117222fc46088bb114e0cdc1a880e120d1317e06e80df12013166834907706d63a9a629c47d15da24ec5058bd72066064c7534c3b91be23a41a888e49873)))) (q (q (ReplayFast.packedGroup 6 0x2c2e5848b8509a633ba584c4c9099e13445c84b0780fa510a26fc5cb09be1102582c26506d52c0e354930e81af035c580c2c91ced035e06b8afd801209cc6914af982ca17124d7c9bb135e23fc4be8af785b636c2579c17506d51b5e08186d71a3d2bc611481a8958723e4725887691d736fc2d247b787b61aa427c855686d71dec688836b06ca44723d0c48d11d51dee75f9113033243aa37fc3330662443a368c3370992061a34ace811d0e0654741463d8d524b92314c48909222bca313c5cb17cd0a7e24f829f0c5917161f084c91b09155e26484890fba1e841c845118a221bfc56b45118042007458f450b806231945ef8b0118aa2ebc561802101b63a9c75584e786c63a92132c14b1a923b5a0a5c193032a3c1206bc0d725ae052a06bc14b04ca14b42d6865301ae0c6c16786d10c5d035e32982650cfe137c27380d689df0b6434a429d9bde11720a5c14b0c521714296414b86460c6c13b829f05320a7414985ab0b5215542ab85670a5a1714313851508fe125c24d867f02960d1c318863d0b6e190c57b84ef0a1631dc2888c05183a30445fd8c1b07c20cdc57c451182ea32e46568cc5197a32cc1fe83372221142e0b48b1a89df2bf4277850b0a221dec2f28de51cf11dee0b48af116162c340ba83fd1bad144615884f50d52144410687b7190631f463f83e1066e4bb2288c6a90a221a4c42b8859190a08143bd8af595ea130c2648c0c95eb300c2608bfe8ef71aa43f18d8b07c22ff46478bdc8a230b645f2450b89ea1aa457a869310ae142c3bd8be317c2130c1f087e28a1705a4285851116062c1c5848337185d1dee57a8b0500461dea57ac2d918d91dee27a869310a61c1408580df18d913be3bd84ef18e51dee3548be918022edc57a8c1305b20f840b48d7289df0ac41068c810d520b6465d8caf162a13bc26183e102d21dea57ecca318e22fbc158820d02ea2c8c57e8c8917b62c7a591cc8d16462f6e0b487b695fb0ff489785e518f52bde57b8c3c95f7008c0864af7986a1aa457b8afd188e2f6c6208c4b184e05a401184c907c213bc64f88ea95ef1aa427a8c3707c22bec1f086a9066e13246178af7186205a49764c2f89ea1aa416c85e51c5e4c3a57dcc2f15f6312416c85e502d2130c9874e77853217341244e6f85be1a423ebc4970fad39b628e84769ccb0fcc0b84e5d872605c272cc13f08d6395e0b882a91c890d0e2d783429ca30f0c1ad4b6f841e2dba722c3c706f9390e05f8465022a03f2674c5b519d138061f88e009c7f49dc2c1821f293d38f61b18e398f0a3b8c0948eaa9c670fd42b04d0b8432342a716c20d05620c3a714c27d01be042267cc4cd008e0adc67c4e25841e134c5b7425385c6094a3a4c1690e910ca615e83289c431ddc70dc7c708b5383631f92f69c0f0fb40b8484189362102702c311063a07da312c5af0c4a10ec9f2465d86ba19741ad4e038b6a105c20a84b508c605c2700c08118ad37f611f8013038a4d626fdc21b2602069a6fac1e928a137ce146826d1be30c441244def8f96214a133c04104ce180a6f6c34906960fb417d47858f0a0d8ca0b47859d6a435a1a0d39d0f0a0d02666cccd01a537a618e83230491378ea2380d09bb7100420b4dd9893203426eac0a7010d374e25d84169b9f16c4a4a4dc985e6057a5cdc4f51735371e114828f02dd06be0d780e3059e03525b7d365008e2dba6e0c6970afd36e603181409b6f0fa45c340ab87b602aa6dac53322821bda6d9d37b004214d49a24db189fa01cc2b7940a9b5f0a6c0d34197823e01cc16d81969b5b0f74a1243bf87ba15b408f92a7077d369600f827d0922042a6cfc35d07a907f6188831d03f9366e10e80b49b2b0bc43504d938aba4e5c2b0430d9ca64d5c3614309a8920c241868acc9b231bc436a87050fba0c240854aed8eb2204c3848109021a007c5764d8f8b6210dc6744acb85762b2a6c5c4f907b61f8a6c4c16709a651b43894d8589120cdc9744d83859e36026bec5cb0c5d35e61a883b89aef03c40af461d8c3a05c233ac31d06221a8c33a85a69ae713bc9d64d6f866e0e2a6b6c62102e134362aa85a699db172c31546778cee3ca40e5909e971b0c6c6864b8780d6082404d44c7898e2e345c284c1170d2e3626184c91719131e26684d1098e33b26b4c0db04fa042a5d1c48b1745359e0b283df00da13ec66b4d65853e127c08e47f9908a1e543fc401b87ea006a5cfc49f053e18aa5cdc5e50d212ba65748b9b15ea03845784b9b81b603745f44ae9973e2ba406f8b9a9ac70f8c2c640ab89e602aa6b0c16909261f8a6afc5f327751b0e1f586c29abb356c88f81cb1e79356e0e381c51ee9350606e810a9a6f0fa414194928acb0e0c2a783370aca0d1c7b44d0d863a069a201d24d24e620e411984030b8218e264dc5930af92b1e21581708eeb0ccc56394148c47098c22b80e68487326ca14404185320a4c12189a7053e22cc0208d0d027e002414e827706360c8c017827302e20f5c1f883ef0a8234da121c0411a1a090c09f829d05320a4c14f862302e20f5c1f883ef07da35040178541069232dc3ba887b136a356c29a89aa9ab7084c76982a5030a25f23bacca5027e00243ba825b01a634a4220847101f932de6848cb710d534d669a8ca49aa335449fb8eae9ab30854106896e9aaf262c51d856b148d) (ReplayFast.packedGroup 6 0x220448488df1416284426684f7090215343c14139801204041ae802d02720a7c2eb8297018e04743d8847f03ae0a641c8844d138224246998a0a889b0d3417e87e709a20f8419b8969181a222a1c8c009020224345118d3313850bf61b582fd0336064c8ab42fd8b2e3bc214cc93b127e250c47b8875128a252c469893107c213dc3568cf8827300b40048101069a04e449d893f128621d457488ab066e007c75241398012040463b4095805a00240808c6f0dae317c639408b8b5e16e431885470cde11342e9829905fa0b1409c8559044a05bc16985910b3e0b9c172832901160fbc859852d03a60d3409f803f182205c42b38593093e125c30c8b4103520344017835d00ae02544e0893b141622dc06f8d24812b205c3db88510722250c2858a4b138e22fc2888094902f25444ea8cb7197d1ede34994b909ea24621c8d3350f3a30dc1c88a2c811704e422682fd044a16bc33785d305320b140b7859f06520b9404583f705ce16442968583027e3042045c5af0cde113417e82c50ba60a6409c822502de164404588170b3e0b9c2ac854703520c2429687b703a5205e22682fd058a16bc33785d3053204e4112816f0b3e0b9c2ac85470a764bfc0e983090f6f24fc4a089431276254401f87b68b3f19bc2d786510d321a6c40b86210b3e2fea40bc5a90a3a18b22c8c2f105c61942045c2fd0272113416285af0cde174c14c822502de4b3c045818f0b5e19bc2e9844d05fa0b1409c855925fe002440a835b005a01840638cb701f2164424b847b001203e417e81390ab20d1c33794e91a5231542cb8aeb1382036c45b45979a2a34422c8c00901f2063c0168c6f18be165ca748c7289570fa41f583df19b50efe16a82d918d50ece10a8590827319bc2d785d30272113417e83b30c4219bc2ae832125bd0ece2a0813886e70d441df430982ca05ac552417385c209b209cc66f0aba113417e82c50b5e174c14c85470b7218c4638862d053e53b428e847f186a04e40b9935307460c1c9778aad06124b7c54885670d4a0c540e94309a5de063c0188a9706e605a401184ab07662a3440b84f307b6304c1848ae0902f2e2c40b8cfc861305a42798c13173231a4266806f06112a365ca8d07102f205c9b8871287672b745c78d0319fe33ec1f486ab076512ae01182870a6a4dec77d8eb71dc63bc440981290e12042a1b9c18f00622a341f4837315ce2cbc5988b2d16521abc1d9c4f31b110dce1f4816b06e62cd45998a9316550dce01083e9042605ac357853526f63c2477d8eb71de2204c20f86f50ede1f8c04d837309560ecc9434a97a5de2a645468b1f164e2c845928b1d02d62a5a556c223016a05bc54ec2f301192a660b492ef15322a74550c0891bb92a7654e8cdf15ae337466c8ce118ca2f4435784d315412a762668a9d15b6338c6738cdb18ce2f543558aa185b603746b34a9d8d5e2a745608ad5155a0f7416d807315b205a427980dd19ad2a7610a8287003a2eb41f58acc95332a845c08b7b16fe2e0c5be8a9787d62a4e2798c4895232a5c5498ab317f22fd45fb8bf309a62a42549ca9915260fa43558acb1b12211c3cb8759182a13cc6034a99956e2ad45fe8ab8952f2d5c5aa8a9d16b22d6c5ae84f307b605ac6094a93981e30646048c1f099a2a462798782951b2a5c5468a9315222ff454c41738cde16bc2ae817306ee19520b9cc350b5e19bc2e9844d053231c4316847f29da0a7c17e82c50a8e0b9c0b9816f0d4a088c2b3852d006242cc1368b4107a64b145768c77996e31cc69a8c5f11652bb649b8875128e22ac13e8aec98e732dc6944c358cde16bc328855d05fa30d41d1844d25ba0bf2638c66f0aba16bc2e9861918db0e5462cc39f02e1315677b8f051d6e4c3474b4c4b91da30ec46f88d711ca15b429a91fc989312046094c4780d64032620c489094d30f60a1844318be03844594c3789961992609c6ab0996304a61ac315088930c611285a8985f0b942224c2789fa4dd43474c1d89fa171260dc6ab07c2133c609c779266a19925c4c16b09062e2209cc2f1027130466b685a8981b00845b74c0589ae05c2601c36b1a2a3b4a5ffc45504c627222cbcc5f0dae32dc7518eaf1d3a3ab44278ea085fb0394337855f07e616bc2e9844d053214b409f82fd06864d7c17382bd02de165c0b8861924c90bf62d7852d027e0394337855f07e6174c2268bff0ca20af46b682fc9803115c8fa919921aa48948af42fd87e60a8c1bb82fd05c6160a5ffc5af01ca19bc2af83f30ba6113414c81710c4218645ff869b0b2e091c0b74bffa9b616a214ec5e5053a13ba5fec4f307b61aac6c44bfb82e204fc2964b97899a132c5cb42fd85fa16a23bdc0230ef63bc40ca8ece967f010c2498b3e97df50eca14499989760de2449c99911260fd46cd4be99e1a072c7e245c3847e170c92a4be79e5e3de47ab8f7527963cf25f2c3f31c912f8e2f381ed1c8e1d325f0c01720592f7e04f8dc497bb086c17481f897b700eca3a922327a52edea3792231be92ebe01d94d08dbb021c6988088868b1b749228055068a04bc9a74b9190a61f2c22f40ff82c203fa586c4c9161913be2f284ee97130fa43bc4b8586a201b48014b2386a20f6c1db4b1b86a231623d0c7a126e24d8a58ac3e916152c361f08d6e961713d45814b0996122c2c26584cd1711)) (q (ReplayFast.packedGroup 6 0x4bdc004860700821944170826b01f6127c09c8e070bba18c4269878309f3140c27a84f90b3e282a3c1d2f70a56194430382e10012010413580fb093e04e409f8e0709a60aec0b386d30d5203642ee86310efe0b7c737885110ae4cd439381ad0cd6055c2dc80690c5e38fc1518445063a01a42a3949f27c2201c2a08af700d6069c01388868eff246448883e512111b4e09f852b25ee002430380410ca20b8413580fb093e04e470380d90bba29a44968a89148e13dc0b286ab05460b0447a84d3143a0f96241835107b636743bb41398a56181c32882e10efe04e218ccba705be2ea209cc1390ace4bdc020852b0ca2181c17084450ac6002413580fb093e04fc18c832903f21e0c36986f302e20d741f8834907ca185c3db47c38a9a153c53d43e5869206a4016878506ce15ac51783e513750d9e1b389868f0b251c508896f15e626d23c1c52b24511bce6ab94710ade15b453f459f946a24445238483094d0f964a889791512346c45043858b321e121b3c93312fa255443c8d1b133d0d8643c806d13150c268098f1907123fda09cd2f70a56194430382e1008209ac2228563001203ec24f8139061253d4151831d0f0a16ac1f783f7010e38fa184c0410a56194424f813f0c5e0a8c18e87850b3205c209cc52b0ca2181c170844502720c241518563058201944af8a1911be013c2a78f88861314ac26a4139a5ee14ac30380410ca20b8413585dd0c620c2409c85b929ea0d9c1b0878312190d8622282a30b720d741a48563063a0b040d48065098e0d842cf86bb160a23da09cc30906ba0d2497b80410a561944327860705c211142b1800904d603ec24f80d90bba04fc318862f027211040c086bb0192032c1518065063a0abc0fc81a707ca15041f789af1a7e0e148ef9193222e47949e590cc870b0d94901838917cd04e697b80090a56181c020865105c209ac07d849f0c5e0c241a484450ac6092c2ee86310de615045ee877f0632069c0328b09004e1f0c1c28a2707ce04e23e1d193222e47946fe8f6a870b0cdc1c28a5905ba263a379c77f0da74f7c1be430986924bdc020852b0ca2193c30382e1088a158c004826b01f6127c2ee813f0c621f0c18486170da605bc18c83290f0a0abc03286f30b320d841f2818107c20cdc2638441122a129c52c47c386924bdc020852b0ca2193c30382e1001209ac07d849f06ce18bc36983290f0a16640c08319093e04fc3dbc441089d1ec6244848314951e1609f8dc124ee07dc38bc3cd02e11b4e2cd8541043637021b3d2f7008214ac328860705c21114004826b01f61774a7a85b906ba0d2429586510c62039436987830e2e120c532896b0a9e470c1b391d88f0728bc51694b910a24cd40d6907911c51c5e2cf84c9099e131c0648a568da70d2447c8929123224b4486854f090613d47138c1a86134bdc004852b0c0e010432882e104d603ec24f862f0b720d742ee8631061205bc0d4831906520abc15f80e500ca0f9426383610b3e23e446789291aba013c2a783631f09167e1f08165174e129c4bc8a890a9e306a1b0c35d06c2120c6ae896a898f133c26888f287cb2434517893f135a258c0b28ba705be0a04106863c861314ac303865105c21dfa09cca21121a310451740958bba0dd434b81390e2a010404a835d069a022c31886730b3e0f946e0821b005a131c323830905fa0e14510890d110a28bc512848907d213042534309927e250c1848af5128a25441f086d2898f1c541f28dc104361a5c2ee834d098e277417e83e112860c244a2895109921b4e2448b0a8b3f1a5c0b782e9285a3702263c6970e2a177431883e5070a27721f2c59d01ad0dd62ee809504960d741a680090b5e105409f808b0b7218c41ba83e50d3217d42eb85d3051a3834320826b01f61aec08980c702e2131c1eb859f140e22045058a15141e05ac35686d28b3f1e1456f87e687cb0d7409c83e50b3e292c48a8a2114b213dc737838510aa16941f787ab164628ca2cfc3370912107c4868a23110a28bc0b28b1487cb482c1b191f4870b0f8419b8a4b111624545278a59090605ac27b8e6f161621541c287970eb10dd68e891db222e456419a88368273280450388811212282c50e84c902d60f9427b8481160502561ae834d001216bc20a813f0116040409c87170c0e180c34c861902e20f5c04a83751402281c44089c11212282c50884c902d6038427b84810d5e41b48449085209e40ec66b80170a9a1df204ac0410012040457883ef005a359404a437587ae01041a6808b07f217341ba81d700c20b2c0b78221005a3bd477c8e3d1df90dd6020834d0b5e018c1ba859f005600b406381a90bb20c746cc45cd803206ac6b28cb7187222aa2cfc1ab1a22099430d437580820e446b28375005a080c0d44391801203421bac063008200243188d6501aa00b42e6824703522c2410d82a306ea21dc445889d110a21b4027856486eb0dd41c888d52636235c47688f3119e152c025806b0ddd0e465b7895a86eb28b44b18e2511c504e62dc813903560064015829b053e2bc40d485d704060884063839106ea28844b1888511c60fa42668b6e86eb0f841ba89691116239c214c4d116dd0dd61f083370992122421487c50f8620a429183750a2202741d0804b11a9144644a85311131142e35786ad14ed0e46500895f140e) (q (ReplayFast.packedGroup 6 0x4a41a5915a89ff0254004824b020253aa18cc0090a56105418094eb207e0c641b9c03d08790786004852b026e105409180950c62078412582d702020c0419a94eb049e40fc8298375007a077c92583198026005c792927d20e1093e07089e883c304dc09180950c62093c43181e0849f093c4de89fd046a09c416f875f01b22cf41ba923121f251e400b917d0bda456a127d0a50026005c79a927d21a1078609180950c62078485a8373049e079c18c9029167a268a1b9c52b0cae02540048137082a437c85a84a3024618c47db945921b227f4921831883c300f47304137826e07841b989bc89bf08fc30843738a560784328841b02460254004863104e2036459e80fb052209b41698311062a0dcc1bac9fd130207a40f38c2686e7196487c85c3230a19bc8be81d50567071c4ad41e1812a00240f0825386ea04020f0c13702462e9c04a863104e2275473788570e4e04e40f08e67292242d20f0c137012a09c409189c9187a032c4d381e121f208fc8c28437087e45c4094915a83c3048c0a2809504e2275416f8ba702ca18c401e92250d7e077c0f0827110c208d4a69875d2442062c14081790c7a3f2c15782b3056202144ac8bc921ed04e65d3827113aa39bc42b872705be414c0ab806903ce08e44bf413782462e9c0b280950012092c16b8101026e29a407090531b4e40fc12689fd06e625e40df825303860cbc3b8830f13761c7c384813903ce055a129d03f038e06fc6d386310b72094c54482b9286e199a1b9d053057e1114189831505c6074c4d1818503ce25447d28201034d094e81f82c30cde0a8c8458315038e4eda09bc41b174e14ac3188e6f10a2214c95a92f3026e414c81f8253049a19444f486590b86424c2e589f5090a184209bc41b01b6038412d88c121f2032c4d9823f0476461421b843f019219848ad88e90252397c268813684a72e9c73788570e4e214c38288590d520b5c0b29053207e0c640ab824d007a01a40f381390472217c4be832f0476321421f81bf20e24f6c0d9423985c638141514139857a032c15182e313261fd44574123812a18c448c892d027209c448082d91736214c3828123114e121c7144123812a24b40918915027213fc26f89190c6209c448082d9173621642f286a9019623fc129825b04720d748b3425384e2240413c8da320a640fc11d8c8503c206fc0c888fb11f223dc14d82528473246413889010bca096c22990f906e608fc21b823889bf246413889010bca0024832835d2346114c6a6837282730254004810101f60a440b98df6824724b448c80950a56002420d84150272048c32b891d07fa0dcc1388375a76605ca1b9c9190012040448085e5235a0c068b8825b210504e64968919012a14ac00486310ca224a409c804102e6040448082d90bca2e6c4288853266a1c1418085b90b82332447f430182e624044948481083614ac11c85d9035a233c0638e29114d04e6494841b123214ac00485d3124a16ec2ef813904722e840804239a37a4614138909304b6240209cc00901f6229c1388c5f2125025604a81390a56181c11c81238012191c6fb409582464bdc020852b0c0e04fc004809505d209ac07d849f02e2035e1e283c703f5025609192f7027201042958607027e002404a83110ce609ac07d849f0ca605c41f78541021e2e3204ac52b0c0e4b2c04a92f70272048c5d381650082177409f80090c62035c0b88e0707ae0fbc1f883491a9a137c49c83730a5e185c34185470ac208840e9931d007e00641ba8e6f10a221543ce86d50f2e155c180898f170e222a2abca270fb2261a1baca7f143a28bc52c86af0aad0dce091852b027e05c41eb8e0725ee04e402086070bba0024318862f0cde0dcc07d8aef1b3227f44f28375094e120427cc7b114150dd626684c911c50dce1f883ef0082103c2e681a903aa00b430d40d7960200241394095824604e497b813f012a0fbc30e80d6812b048c97b852b0c0e010404a80d904d60b841ae82d3081e063c09c83731602150427c851d07da0fc43178d7d069200b433783750b3e07543c2856b130113e627c92f6812b048c1ae92f702720dcc04a808507e213e65808afc86e704fc6e083ef01ae185c2c98682812b4bdc09c812306e6063c5d380410bba18c427c837f07aa191c28e83f10a8200b43178d7d0b3e0b7c737809510ae1c9c4c08e4b0ad622522cfc349145e287452c8503866e0bf227cc1230a56181c1bb92cb0cad0dce1f78d9e824704e42958607024608e6655865682474bdc09c852b0c0e177400486310c8e13e4169831505d202346fb8041174e08e40d381a9003214bc29d86f306e639bc42988550f2a1e5c281898b140628ec1f381228a07140c4c9898509060f6c0614503823e27c21b9cba714d2291c4d18a1d14fe01cc1b94239974e160c58089fd02ca1aa4737884d13c22604039856f1f8e3f647f589a9127208ec0c882390ee113fe0048df689f30024295860725ee010413580d90272191c27c89e909ea37dc2ee863105be39bc42b89e10e4e2bdc0ab898100d238fc0fd44f98272191c4fe4139a5ee010429586070bba04fc00486310ca20b8413580d901f6127c09c8e070da641e427c84ff0a06286453289291486120c1a88b911cdd13fe46788e909f230ec46f8e6f09062e4227cc4ff09f1140e369813f0a56) (ReplayFast.packedGroup 6 0x19dc4b5409592320174173864b14ba04dc278864114ca131431881e314c6010413589c905ae4bec4d982b504f202520f1c07712320174173864b14ba04dc278864114ca131431882011392317c16b827f118208bc04a82b5057626cc06388e8812b1aac0b28669107e212c38f8c8502aa080c03481e3012908be3558165052e0a6c4d98945056a19a441f884b0e3e32140aa8207041a01a44c9814f12d508063208a650d560b9c0b28271081e09ac14785dd0d2e0ca40fc8277052225144d9899311820ad416d8207262e1ca20a9c271081e17d4194812394c616f44d9407792320174173864b14ba04dc3208a65024601dc4e4413782420a8c16088e880ef0b5c27884c50c62054c03b87208247192c52e864114ca131417381650a5618c4138840f04d617d434b832903f209dc53189b30baa264c2de82b505b641443558669211a212c0f48c851326080c0fc409582de38144c9405d8a56002404a813700ba048c534820104e2272412e825f0bc2298c020822f13662c04328864f1992128c2e784152092499c119422f84e2272412f825d205a2194295800913d208fc8288dcf209208bc32784a317d508be81686590c8e19bc82681c716324fb2100c123012a002412041739346177c4ce412380ba04dc0918ba7012a05cc138835704a6094413985e5045e08dc10085b90506191c2e589cb138e12041fe84c105621ef421342b18c621f4c258428384e20d5c12982730bca08bc11b82010b720b7c5d3852b0c62193c2ec89d106ba126c15a82b10b7200246e78282856321843908727266a215c0d686670cd21a4c46c8547192a133c2b39079139a270c18a93e08507106c25185e505be09c431882b1266a49b4141844b088e41d2158c271035a23640648c3d17ae1d5c0ab42838bca1aa40b2870305621de426988d9019222cc14187f4856304fc1eb8170845f179416f835704a601045d3852b001218c44d3822f19922c042e7875f0b72274420a89c724620d7415888510e421a4c2b385e702ae115460042b18902132c99a87bf0cca109c73d937c84e709c41ab8253008214ac00489d504ba097c15889bb1992173c20a8272856340b4004823f20a2373c139c35d17ad09464fe8137012a05cc13885e513790806020800904e618aa0b9c13702462e9c04a852b001218c406c8b3d020203ec148817304da19441698311062a080433781d506ea094458089a884a327f40b2898112b608141588251297218f442b82810e4e24e472581a7004e21fa128c9810ace2a542b589e127be27c2100c0950012040407d829102e604dc5cf837480bb002404a813700ba0804128810101f60a44136831102e60c54159837593fa177c4fa42b38a5619442288009093e2e7c676866f082a46a40ea82b32201094622884570a560024138905b06ae1054129849b0082373c315420180ba04dc091809504a20d7410043578bbe178c4ea4253950e17944e7420184e214ac00490590402115461e89d52332177c20a89cf01960a7c5b88b9e84a3017409b80950a56002459e810101f60a440b9826d0ca20c4418a835d21fe09444d185df133a2e7c337919d03aa071c4aa4251a28e04fc0f481e7233e3f8c2c183cd16d5017609b809500120174120827113920d74100d05904c6451a02ec12314d204dc04a80091a9a080402e8241820203ec148817313d1017653482df0d522e9c0b2813f0c6209c44e485e114c6010431585b904a2230408e8253149601744d9936f018e29945cb88e9035a05c442483d709f21f8a02ec08b0b7214ac004823704f2176406a867300ba09043b38773040607544b5820f041a2234013894480bb0ac44f4896b0c8e075c02e837e84a716e42e585cf019229944d988e904f20ad43b481ac84a329a42f08a630012353416f86a910ca2e9c29580db205e416c128841b0b96173c32789b309460ffc80e87b50f7600f49d0923102f606e2128d0430012353482d902f10ca0594525808b091a417c0e3896b0fd61fcc3ba81d7246a1b3c6ff83571c26415c1ed841f19ad08060f0827113921784531849b093e292c4608a0b0696036c82b84b706c6418c310905c83c3002408980fa82730a54664413782462e9c04a80090c6204dc8a781390202419462f81e101c209444608a691cde214c979820106ba468c129803d028a0dd47f6444987ee15f21bac13f06022fb41d8837d010e0c661fa81708603442c00b8013232a37fc7af4253812a04dc861420188fe127424f835d0696282c53191a3232a0d8c30941e1826e02548618095024604dc09c8009020241944de8ba70c622754737885325e6272461e852b028a3fb40f088d90242272c323835d13a2468c26984530892129c8d683d701ee06020f0c13f0582031c0a082a3134e0c4c1718ba50402047209cc095026e453c09180090c6209c406c8b3d01f60a440b9826d05a60dd209bc123012a002409b81e10602094c004852b082a2e9c3188271027227544e48e6f10ae1c9c18c8e670b86114c1ae949122cd170ea48917086332e9c318827113aa39bc42892b5266a272409c89c7001214ac20a8145063245c480492250d7e48442abc1df09ff0f4c2c14319807a18c41fe823513961d8c3af86470e2248c44e8812b09960aec38993af26850c06004852b026e105404a824b02020c0418c825b09fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21241b38d710fc513c635589b7136223fc4d585bb15f10e3e64e844d0a9219ac605838e889b1aac4908a771422293c0b285bd0b890a6629585d30012040407d8291026e37a496a86bb11c6237c6d7844d0531137e242848114a512de27b84f3122112c626584cf1441129e28e813f0a56032c2ea848d8882112e1c98348874f00246a6418980ba00242ee818902022da407d4189801235340c441e187da0fbc2ae41898bba09c40c0835d00ee01740f88189120207841d38451089627142468087011a0fd41fb80a31b2635740eb8958891b3e740f3806d12fe21f41788455843a07da225c2711b9a0fc44bf808503ce3e721d3c1f104e241d44e08351138a37341f8897f010a079c7cf41e190c20d742258076830301dc02e852b00120784080818106ba348c24f80f70c0607c412b818910c20e9c225cbff08ae4e048cc43a78a56002407b81f10312270424e834b093e0e9c83a906b06ca046c75443a7938e14ac22883fd20d2272c210863f0ba641ea12bc52b093e180c00480f706ba07c424e834b04ae419483e908320e20e9c08d8ab11aa2150c687836512750e9e4e089c706a20cdc1fe89c513860ddc4e54257893a0d2c12b91c929aa468a12bc52b001203dc1998453270246b20f8cbd703e2459c229917083e3115422b915e831309741318d0083030d7412b805d03c206040f8852f00ee08bc00481010a86112c0c48485074d06262258257030214f402e81e103e201dc11780090202129c2468188894f06040f081f100ee08bc004810120ca3534680448d84ba41f454d8dcd0aea26740f4908e874f063c2f1827f20ca414c83e861304aa209438f8b3f114e22dc27b835102ae0e9c01d81e7169d112e0f088b304ae273c1458077090e240427b89c10302150c29e8229031e01740f8852f045e0024080844b138a37342ba897f0d4a0f5416d831300d2069c0ab80190b8e1c8a225c28b06a20f6c82c9033100608fc398800f11b9111e20f84b708420974838441fa106097482d43ff83d23e8212bc181027e095c0b842b383f207ec10e808684af0104004849b0c4233320f8c13f0a561874301418180ee0784004813f0a56060402081f102e218644208ccc83e301041178009020214ac0f8862d06ba126c5eb834b1caa06ac120825712760da475142578356090449b88ab1276354412e8c5306ca41c20c0c07703c208bc00481010a56180c12b8181035624dc47b894b11560b5c24285e304fe3abc829903f05661c0408442b389ee1c7c3e3815708be00ec0f38b12830314ac0f0860300ee08bc004810103020d740c4cd4d17ad060600c82570a5607843018077045e002408082b303024194843835d005e00ac83e822703520c4c13b829507fe121c0858709105e107c0c489cf09be269a20fc92509be23fa1ffc8b706a20d8c45d8ded20e1062627b8255090e3504380871f02ae01a40f3818903ee26721d3c1571c9601b44578dcd1175062612682550e021c2438f882f02ae18440f3823f0312497c119418183c2095c1598077045e0024080805d06ba00bc015822703520a541d3905908a2416c9f48b6d03010e9e12e89011166273c4e089a7047e200c29889cd1b5215dc2ba897f011a27140398c5c85670064295860300ee08bc004810100ba40fc817903704ba240445989cf126e13dc243828b1a82182c380903d0e3e0acc11381a906ba0a549be85d5206a18fc9f442b3920221f4725897f05e2373410d808703ed095e0f08077045e0024080818f005e090669482b3048108be61e8c5f114d078603b805d027e002417681e1064609dc020828f051a0a4407d82710bba1a5c0b881f90a8611fc2d4822f005e07ae12b826503d634a4159c1931a4107ae68e850b04e6081c0f481eb0566037449288ff124214cc8a5823b0c1d0ace28588b1118a230c29986f7229620c411d8c8484e723ec06e88ae84af090413980dd124a23ec12b892084e7231446188af04af14cc89a81e921e10906694902d033240da117c8f711560374455894b154e2cfa0f0c05d05da04fc004826b16d603ea03bc13f00ee08bc0f08170845f0174004807702020bb407d829104da1a5c117891905da09b42ee85f514c609044c982db07ae1ab40b2825702de069c1578945051202543668c850daa20c42a1827314be0bdc50542739b5222345058021170d095e4c9825704e6251415983a70b4614fa1d3c28303ce07b46a44283850606640cd8fb8856702a404242b183ce07b48ba42839f86064c7eb4273863a264c48c8dc7044e08840d58a5f111a02144b58ad100d6288c2b080630a9a012c78b4257863a095c6e3853d0355095e4c9835d1232251412b85a307de0fcc5058a35011a0d242cb80731d2d095e4a28a6314be14fc2998f0504a307a4769424187ae092c0ef81fb17ba07e410e821f00d2021c4a28203111a297c50583b1051202942478021249236d20f1c24103c63f3a120c1e703da4532117c6bb00ed054e0a981f880ef01dc4f44201814e02120f1c1e91fd5054e058821b005904de29582c7161e0922091d01b04ba40a204ac207042a264c12b8a5e80ef01743208a6500ee02540a98c5f118204dc0208297024504de02e864114ca02542dc891905ce192c52e8137001214ac20c813f199226cc2e085bd1496298c24d8441069205c422283a5074e) (ReplayFast.packedGroup 6 0xb4451d4361851221f444a85e30a6608547319177101e46ca14cc3d70532270450882d18bc609ca14cc21306a20292139c53303d745dc89b819783260c320c0c937129625042f1818083130f6426193c2830324ec5538351240105d600c830c823f0f3404483f70b0102c61e681f30152022203bc25b221606548d9405d80ba01dc0c0851d06ba06240cb81eb008202c4138862d023e08bc6b2801909621504013827305e23734061411fa0fa047c26f8fa509f223ec0ba83ef07ee0d820bad053207e05d41f683f10cfa13b459d854120e21cb4a3d41758b02262c1da908e823f0bc46e686a50c3e030e10d81a71baa07da058c1eb0082065c0c0835d00ee017434c86970bea047c28980b1018605d410ec21b03f105d61f8800909be4e2c3258df710fe08744c040c38566137c0618911131628ec357820b02ea221c10ec06b04030ffc7cc4175938a262c16a8165044e280c0d3816f0906006401382af117635a413e8e6881870acc26f83d702ea048411381a7035205bc00c80270a5e0abc100807312fe2614457848301861c2c6b44201920223ec49088a705aa082c2b6816904fa4aca090c12111f601bc43841759f3a3e647d0835102a707a44c240b183020d740cb81eb00ba17d408f851300ee139c058802c824301cc03688788163065c0f5818100ee0d7402e86970bea047c34c851309ce00bc0a982010082062428e852b07ea0fc405880ad0a8212dc0b7862f0ce6091c2dc855d0bb2075c06482d10532192c0b384f1043a14ec54f812106a2322c6a28175205904862958a0f143213544af812109d114ee8239033032a41da278c93b128e250449f86af098e0f92273cd6509ce0fd41f885410692090449d8b1b1281139e2a08c73115621d449d84f1003e0fb47558ea70692139a289c3ef1a7113c636b88aa865b010419644b187ee0104704936b15e1047e02e81eb0bea1a5c34c8041032e060403b822f1aca00640a9811f004e09cc196c53b15e109ce13980092716192c6fb427387ae059427b80e112fe27344e0887d0d5e120c0358db70dda1b543d287dd04e627141f689c32716133c31f89d084e715b4055411f840200641eb85131c120874070897f139a00b44e083f1090614d44e280c3065a047a10ec90111f6061449089090a8214d41588fd683d7065c0c4818106ba01dc02e852b096213c410e86990d2e180c0fd826b051e09dc14682910a8609cc01785a301ba121c47b81eb07de0fdc4888cb710e224241a8806f1d29168e01785431156231424281eb07de0fcc1fb88bb069232dc55188b706a2345477b421d89e212c40cb818903020d7428e807700ba09c4117821d0536047400c80270b4603844e0887d0b8e0fbc5c289c48b8f27044e7853d139a06a4298821b22ee40440f3897e8b470e3c4808925121209fc2e3853d124214c42d191768b8f0f5c1f78af1122214bc2e1c3510d4d087613885430a26170c00c821d1202249424285c711f606148bb85371211171e13f82f103f607dc2bb8203124214cc6da85a384b646ca10ec0190a8603844e784850b46171c4bf82f103f607dc6e685670aee08744e289cd10fa14cc036830c8b8f0a2400c82070b8e0abc2e686a5062a382c4e685331b6a079c80845cd8d3605bc058802c8b8f081c16d82890d5a05941eb86cd190a1b544188b870dee21f41fb89cc8b470c4c191831b052e4c0c2d186a48b8709c428985430a3a0474189832306360a5c98186a50a9e03842d1c97f134e168c4ac817521f2079c7e545a383a607541d485950aba19044de454f920223ec69a818521f2066c8bb44f18962065c0c0835d0a3a01dc02e84df05e213c438a83cd03e615dc13880870a7a08bc05383f5014604740d583491b260c6c0ea85130b46038448489110a9e23e22d1c9c5138225642a7c3511ab60daa289c93701c223da258c1970312060402e84b109be0bc42788715079a15dc043853d014e421c12081ab154d12c60cb818900ba12c417881fb03ee1c542bd821b043a40fc8298fa50a86421c0ca88f7128201b443a44b18962065c0c4851309f22602289c4b1032e017429586990c0609ac14782910a8600bc120893889f3414c0f38fa489e314ac35281f9081e180a26fc08507e20232258c18100ba129e325938a832f06040cb938a889b012c1d3c0210d290e3e242848314290a6662588d2832f0174004810105da03ec148826d0bea1a5c06c818903020f5c03b86310c7e192c1d384a709be065c14c812f06fa035c57183ef07e207840eb850b13f204bc584838f09ee2454486890910e223e40248564871f059c2898d890db2201c561854f1761065e26f83d707da0fcc1fa82b3096e142c1c784f102ca12c40cb8a53089a28fa278c91510e2132c0b5877e832f05942588197149e113451d44b1940e2614501888109960b6c6b3419782ca14c40cb898f1316113626583e4832f059416d81971466221c265806b19ad0e3e4948a831432290c53d899f0a62065a14cc4df0012040407d829107ae0a644948a5711e62a0c516816509ee132409b86ad0fb626e49798ba28533137c004810101f60a44258829909ee12dc49288cf121a0fbc09b8921121223fc2a485310fc90a661ae83d706fa035c1f783f103c20f1c29e82990d7606ac4ee84b10d5613c464e844d071e152401f866b03ae)) (q (ReplayFast.packedGroup 6 0x9ac0778ccc835b03fc02e82f3001206b489180ce835b16e425884c704ce025407f85f50a161a5c02e82f306ba0f5c0048631051a09ac077802b0356140c123816f045a03440fd80830ba2157c27384d509d20c2c65b8e2509a606b499a84ec8a07131c02e82f30962025434b867103ae19bc0f08aa08963131c04a869700ba0bcc02f80610ce20fb455040ff896203fa1d0c3a1008e185a1d0c86d0096238a0cdc34d110a2204281888a81ff14ac04a860300821a5c02e82f301fe37741d0819b098f0fd41f8837c833704fc253806302820c740fc819a894f04fc1f6808903f20c741cb8140874301746ee80950d2e0bcc33882cb02de088c0cdc3c7011106161c1855d0692150401683a11422270450c89850a9206148b98ed5033643ca1d0c3830aba0bf41d084a7112a266c4e68021030a300a253c5350a9211368fd83651e050e8653d889d13a2267c29a8021030a3b4a07fc52b012a180c02082670d2e177402e82f306ba147431880ff031e168c25383a10ce2075c01f806107e2028c2a08c4b0d6218bc0b380d90b72171c5328a7b145a290c50c86af098e16321d0c63100ba025434b82670a56180c07f84a70b46063c032860f07e2150422683a70742185e0278884874f063c01685410c260c0c61f83a711090c0e3e183028c273d3c7a181931d1111360c7802d00ca21b446a88e3089a237a307c63100ba025434b82670a56180c07f84a706f9013e1d0804f10ed171e26982bb2695129e2d1818f00820d7428e83ed07ea150431785b9094e017c26a84e906161aac26981ad10924cd438d936509db25ac2768964894f0bcc25345a385e607842ae855f07ea129e3388aa081ff129c07f458d89e60f92185c1d70616290a07fc26700ba18c407f83ed07e207846ee806913ba01840eb887f0b46235498d88f3009616322d1c9f903ae0e8415d895b0b1b083c3e186ee89e321dc00f88ac81ff14ac04a86030082099c2ee805d05e613c41fa855d0a761ac407f80d90b16251c4a2893f128224ec46986af09e6131c0b383e48b17089c4cb453b86ba02a405380a3034e075c0c444f186ba017417980950d2e099c2738aa089db257c2798b8889d3235461d8d5c89cf07e40fd867104364f9c2af8188861729944ba84b71431099e04a869700ba0bcc1f783f7014a2a82130c52b04cd091629b836b043f071c7814189928a24c44a084b71275029610f81f8812b017417987ad04c2139c02e84e9012a01040528a7703120c6c191805d0f5a159c122897303aa074c2a3803f05fd091604a8041014a29dc0c4805d05e61eb41308567061628ac1228ad11ca62854261921d154d0c2e025854d05fd029602e82f30f5a0984052838306160f341fc430b9bba0172088c00902222d1407e40a5814a062404a805d05e61eb4130831b0646159c122830b12c6289c0ea81d30a8e00fc17f84e980d23772185c8130dea20243d280410ace0f5c1f68ad10b024c0c034830b098613a44a2430b86360c8c1098099013600fc01081d312bd0916405933510261bd40c4805d05e61eb41308245012a010418d83d7027e18c4107830b07da2b442c0930300d2026404d803f008e00640d5814111a6008446f44e9928202ac49d430b837a04fc51380630ac21a0c516854b05721c4c33588e3098a4c8c51240a5831201743d68567014a297c7298531141502960c4805d05e61eb41308245012a0c6c19185670a3a0c2c05284e903aa074c2a383210eb2289a274c96f1ca614c44af40a58636159c1eb813f041e02947298759185214c42a386831431029602083d7144e0fb4568858114762844981835100d202944a384c385360d8601581aa8617062404a805d05e61eb4130824506360c8c2b383d7027e18c41c1830b098606f4107804b06c2018c2b088470d061b543e180990eb23d3c03481e703ee266a261c38306360c8c09f84c30eb215242a381d50d0625d2261c31b064625bc5368b5103a90d861c1813f037a012c03185610d061f0c3ac8f4314f6070c267866a8617128c9c5430392de15244ba4189812a0104285805d05e61eb4130824506360c8c2b3851d07ae18c4446889511321214274887703aa074c2a383210aba221431f889109d6130c18188131ac620442c5830b10f214c49818dcd140601a40c4430380822264242850b07ae1f8c6b0830310d60a4414d854306c221d2274c0411132225418d856707ae04fc0de821109d2227434185470ac216341f688090b02221c44087a5260601a405544e98a960ae4614880b266a199c38985bd0b7621b443d80cd111509861fb826089cf0fbc7278aa089ab223443b8887110212de1a88d5c848b0914258c63f27150ffea578614853314cc9594245812a010429582450ba9025602e87ad05e6002413680950b3237246ee80c50162150408781a684e7088430f426187e2060403e858084b3166428e93f4812b017404a8ddc83d714dc8bb418187e211542c040958a3a18b402e82f304da1eb42b3835d07ae01a41e680b1035205bc157811f03be393c03e81811392298c4a28a5f111a09fc04a853304e605ac12c41818a16060414c89cf147e29dc44c84f304c207aa12cd2b3061a0964654426182d6085413d8a3f10ce0f5c66a86cd04b2098494c90a883d707ac1ecc53514290b4612a948085330f5c1b08299138a) (q (ReplayFast.packedGroup 6 0x174189831b2866031414680410152044404a813f02e21284270841b051e150c017835d02be09840b083230a5651541b083d30d4a501c2d48659050e32dc1d38ec50d6a32947838efb1e121b2c57f89ba850f150c01788ab126a24ec5538875003e1ad2088c52b0cde1752054c31300ba0024263809500820c8c05485430b5502a6143831b064607540208313012a017409f800909621a0c054814102c237240b880c5007e0984088847f1c2e10e45b3828d0d4a106c6fc838300b2129c43a88ab126224d449d820f1a6d131e14780c48963025409f862502e1129e017853f196e0e9c77888431d890e9e5578d1515510d8603f944c850f0024143828d019d0a1e189805d001203120c4c02b06ba150c0c48cb70d29094616780ce81530c6c18994b6812b144c02e80090152010412880950a82162c11381a7014e03a2057c4b1117502561d3809500ba02a40a98251050e0fc4379804106ba1474295862d0c5e181c1b0867305d609ac077816f1caa088c0578227029606221d3c09500ba02a40a98251050e0fc437983f5008214ac328855d264214ec053818f033315040a5c265029643d40cc913484a3017404a80a902a6010428e852b04a214bc316862f0c0e0bac13580ef06c2131c2738651094e41e42228061009e39541d381ab09da22aa273c05d012a1474054804104a214bc295862d0c0e0bac13580ef160235f45b944c780ba025428e80a900820944297852b0c5a181c175826b01de054c00483ed094e2c046be80d2894f14ac3289321286602241dfc31d03f10d86a7883bf0f190946128839506c10efe295855b185e19421b0c251072e0d821d0c311298d0d8612883ed00ba0254054815300820d7428e852b03ae13541b083a105de03fc2a0802d031218b43178607071e09ac27480ef008e32dc4bc896f12ca15a478243a180ba0d7404a815304a20fb41b081d709aa04fc04483a1008e13a40a0831102c10e86379897912d625bc4b2895f12aa13d410b8c8b00de36b21b0c1d706c203fc3798f7707b20c2a1b0c1d70a8200b40c48f411d0e064c7a6425180ba0254054815300821474295863104a2181c316862b29e20d840eb838f009e0e841df83d99e8a071c7c443bf83ae013c1d0852b0c0e0f5c1ec84a7098e29fc52f88951422289c4e683bf11da1aa427a816b09062e6c268931e898f1534517856b130d129e7c68f4f1eba09746a343d986ae0df21d0c52b0c0e25e44b5896f12b217947c782a50ad20d5c4b2404f8742013c4b1438f827e14ac0a08673058219421b0c06300c20b2c0ea82210a8109461be805d05d60f1c0b04153878a15f2054c09500ba02a42bf857d079a510a054c05d012a14ac2ff80a904a6087426382510c62054c37980ff0a7e0bbc33881fb07f200b4253805f06c20e3c5538173150e15a453b438fa2ee44dc7848f87032607145db436180be23944438a03147e28ec4b280470a623e1a0a9c52b0bfe094c10e84c704a20d741d883ed02a60d5e04181fa82a714f41a4821d0a5617fc0a9917722b6459c1b18a1d142209562b5898482a70d2410e852b0bfe09541ab9119224a0d8c0a942558a7a087429585ff236607a44d18993133a266c4bf898509ea09fc12a948b05ed0d5e29e8349032a2a9c14d81a90442018c2b082a51aba334c8f081cb1edd0a964bc896f0ad62552128c35d240e0a9412883b107da0d2429e91e719a64852152d181227e03fc29f9215032a2a9a128c08904a1094e175943c84a30d7480b92072302079c4c9898b06a2261210ec21d04a6298a054c52b012a17fc1ae805d01520fd41f8853d069215f4128802f050e1bcc13389511296251455385df24290a1e17793d684cf0994557913484a300240d68227035603f40d480a7194d02a612880a8843b0d5c53485e1139106b617592e681ff0bbc10e40a9805e025405480ff032305cc1ec8a7682e714cc29b8a1081ff025401780a9196e14fc29585ff1e1203fc46088cb0bbe231207fcec51da606441ae8ef70a5602542ff8f090e1e0f5c02e80ff14ee298c44c89cf08ae0bac1368287054a079c0b940ff9e12025407f88a10bbe223207fced31e121c3c1eb805d01fe297c4e482eb04e209b406c82a51c9a079c4c940ff86ba3bdc04a83d700ba0d5c22b82eb1c9a01a40b040a98a7e14ac2ff8951129621d44a288ab154e24ec2ef801f1e11025602e813f05e602542ee869704ce03fc2fa81ad1b92377489180d904c20d8405483b1071e02240fc8671063a05041cb806288970a2c59f414b9d8e052c76b438f876232c21b0c251044e3112128c53d06c102a6281806906ba0f5c29f802f01520e3c0448251129621d44a38c39042e39321c7c0830895094603483d71a120a1c44c88951102144410a8251296102a605180a920fe139a128c06907ae3424143888110f214441284287850e084c04d8e4d0de2298c382838f0215140e46088c5118622ec24283f1010614f4015886b115e06ac10b88ab154632dc144826503d236d2276cc390c35139e29f83f507e2280c1a48561147e25044b282458046091225bc533296112c646088b7096e22b2225ca3f117628ec4a082890a662cfa0d6c09501fe17d4133853d089606b2185cc8b12bd091e00e8e4c809f0e8402788d4835b00246a680ff00ba0bcc28e813f001206b4220844f051a) (ReplayFast.packedGroup 6 0xa14004805f059e366406980ed092a0b9409f852b02be05841ec868304f20c8426085270cae0fe422083cd08e21eb21ecc05d050a002402f80d301da058403a815f01b21254172802b00ee14ac2dc866f086e172c23a85dd0c021a5c1ec81ab01fe541404443d98012034c15083d9196e22d44138a1509220f921ecc8ab1696252a142c02b00ba04fc2958b73092a05c414285d500820b9432882f31bba02542f980b10c5a069c30f42e585ca0af2142c05d027e12540b8852b04f2193c32a82f3057909e624a83d880bf0024067827900be018409f8009091a156c142936c891b017429580090e8e194432a8ddd091a0cac068448d87520fb42638cce84f3017409f852b0012247c3a384a11bc612540b882790caa0f66203848c84f3017409f8009123e12846f1849502e200ac1ec827900ee2c0416494030a8609242a3831302c213041978cb703221a540e28ec489830fbc2ca80a50111128648f8009050a017413c81bd084e247c3a3802b07b201dc29586510caa0bcc6ee84a10982174c289832a898304fc24b809502e215dc08f44a18a82095c2f994ec8877010424b843a888f010421dc7d50c5d0b462bb808884f30b4413c802b00ee017409f800912b2257c43b84f104fa12441f4843b123e0f6449882131bc64c4c24a804f02e20fcc12b85410d8d10ee0158009087624c41ec80ce8877151c43b895f07d2124413e84f100ba04fc00482131bc64c4c0868495009e1c1c0b8879707e64dec4b7442780ba04fc337808b01ca157c24a8e6485a3002421380ce84f301dc45988b710d60b4445681d70a8e109c4588279087629cc45a443b8406088410c822511562f4c6d988c2884f075c09f82c503a60c546f48219044a058404594f1011210ec70342d1916e21ac1f488a5005605ac023891f07b222ac65b827b05a10f6609f8009052a13b40d38de90b9e378a168cd1305a10f3e75d81c51d050f2e12d825d1c550b4615b820f008e027474182d11d090ed64e7853713810cbe015853d035624dc49d88ab10ea2a9c4a3801f26823b4c771881304b61c246d24257805614f40d581d704ae24ec455893110ea2a9c469801f008e3a1a12bc1d70a7a00ac65b8d59194a1a5412b81911da63c0c0e5897310ba257c4b7895907ce0974a5881cb006e318a143c1d71e320f641e78f50850b174406840a99e2e3e247c28f691eea0ed466940958be61a9203bc7e100b901d61e5835a80bb04fc004805d012a02a40b88075093e126c14282eb09ce09b203ac075012a04fc0b880a900ba1c5458b82850226046c6e48076850b01d402e800901d203f41e98dc918ea057a0b9cb6d02e101d61ae805d0152025409f8171065e0a1c2ee80d908fe14ac004844705e637740628603224601d4142843b094218fc0b98427142905ce225852f1caa06ac2608173154d13062d2855506fd128602e844705e614ac0548095027e05c41978287001203143019123057a01d4142843b0bba036423f89f50516112c084852f0e1239540d5882f0942286449d8b7902e626ac6f485a8894314bc2988537128e253c2d48b791bd224d215ec00905460b0415e80ce884f00241f2882b019d0f9609f82cf019a05bc0a089b70406028401f8d3711310a1602e82f30a5602a404a813f02e20cbc1438009018a180c89185dd01b211fc66685b90ba618fc5a48a7114a6130453184eb07fa0a1203ac05d0a5602a404a813f02e20cbc1438009018a180c2ee80d900e90a1622e84270f7e1f2203ac2f32246231435688c11bba04fc0b8847f094222dc17d843b0a7613b40158e5500ea068c28883270a7a05bc14288bb0cea22c4279813711920f9426988a48a7722dc462802f0a8622ac29b8ceb05fa0dac29d88b1199222d229dc6b5047e0d948ff4511916e00640158e5500fe14bc45d83db0b8513b60d381ab045214f2062c2f3093e17d4062444780ba02a404a813f02e20cbc143852b0012181c97b80ef06d3126c273428780122c5c143432f812a04fc0b8805d0a5600246e4815f189a194417582ef0c0e14446a6853b09da0cbc8d6914f234641940f4845313250cbe02e8095027e05c4626852b1b9219440af8311062a0bac32b85110012353425183691a4e0ddc276853b0762181c2c68db9069206f41d0882d29e20cbc81490d91996437a197c05d1b9214ac0af82eb0c0e0cbc87c876123090cbe054805d02be0c44124852b1b92313432b84a305d6181c3288659244a0cbc8499083134e111c40c458d80c2074c0278f351e4a48947a944ed9b920024276453b80123534288852b00ba372462686570946057c17586070ca2025409f81710a761634276c11709da08721b4cdc90a56057c175860705de0c540ae813f02e21b741be8d831a1a1bcc29d858d0012045c1b4821c8b1b4604903908f2486484229dd1b920c246ac5ff914c8a230174281d45902b913b624d8b0101a501de10e807684af2294456804710d501de24f8ab10a86095c53189c914162514692853700ee45da0b5c16b02d221aa273c6191999131e1118219011112c6792825b1ebd0e9e0f9940e86d3126c0684287822603f208bc5dd093e094c10e40a981520c4c04a805d027e05c408b815e8153010404a813f02e2128417d80a884c332dc43a866d115502a604a813f02e22db4054411186d232a449d40a98012)))) (q (q (ReplayFast.packedGroup 6 0x27410b814f0b0215fc6e0863f02fa00b45a183ed08ea018420b86270192064427282610e1e2afc76942178e2e021a04ec567013206144168049007e017c02e813f0a5618c416983130d360e842bf85470cde156c17182e90c5e195c300802d168606440b8847507ae101c0cd859f0426073c42a86d50f2e02741d980211421073ea5c868f124a17844804099830a0b344168049007e21d44a38099043207542a381cf0ace0bfc034814f05c624e204cc94707d6085c02f88f70c6224cc03580990dda213414482c58c8224e2144d47329722542132cfd703d240320e7c185105a251c43a805f11ee012401f805d0a8e073c3378265126619c40fd831300d218bc553946a84cb251c43a806b28d600b421d8aa683c3021c0fd814b04ca0a0c05a8e8d032a3a3a0c2c185027e12320c2c13f02e2012402f805d0a5607841d0818507da021c0a7858105120254222865085130fb42c08ad1098e080e11084c30351061602481e1074204fc0b883d7007e017c02e863100c20b2c0ea82030646088410c8185056a025409b8288856b14ac83c865085130b9c042852b0a7e175418c832105120b1451589ad0a66129a144c50b124229dc44a89b514f6059416d828901320ad4a4042c58a56175416289b9136e1524299900a858b129c2998899058a2a0a253cfe71f8608fc807432192fa266c4cf8879058a261a18cc0b103da25f44cd899f130e26744c28191099e152441a418580be01240f080610596075410c808504420c8c10183a1027e05c401f805d001218c413985810afe37041e485cd04da309423d813701f20324173819b09ca0614486806b130d0b9e47b88751266253c49f8947126a01ac162c2b50a921bba0f0c3210ab9012602f813f0a56075c02485590ab60b9c162831902e2078404385810b22053a18cc1d700ba125424c808b05a20e446f4907e85a30b4402e42c5844643dc18c907f058a129a173c04900ba1304173801b189e0c62173c4c10092075c2ad805f00ba04fc295851106ee193c32a82e70d4a19c404284f089834b7c260451180be021c0fd804903ae156402e8541098e010424b862f0116173c26044c7898e02c2278c3ed07aa13ae2338170898f00b429f808504ca139449989470ada2502260c4c7098113960c880b4898f4bbc02444c1894e01240eb813f072a05c218cc049027e0c62253c05d0012125406a404983ae017409f852b009220b4112881514e641fc18886550ca2130425383f70c1a05c41958aba898315dc33844a78a56194402f805d027e02141be81e10aea05c41ea84670d4912860908911110e01ac4c5444d82e203b41d3c499199901260eb94f10aba0b340e98221062a017c6c983a7010a1114016893900920e3e482887f00d62602024c1d70aba0b3409f8141062a11141d3838f1e1a236c43f804913b90e3e6f48221071e1504141438f9d22139474d4265824207b44c5415b810a00b42a0862f016251cc0c880b503da25f44c2887900421ad205ac2831d2d02c62a0802d0162064413291348163150404288f710ea24cc5538c4680bf02d402f813f0162017424c84970a3a02d40ad932100be14ac58381611bba160c18983150ca202dc1be8e551a1a14f205ac32700bd02ce0b88499016a02cc113802e82b70e3c02e815b0932125402f807f0012034402c837c87cb04fc0a043a7859a43da1c7c05d02b604fc24c84950012378a168c499092a2dca142c42101a5056e02f807f027e02c66588170812f14f40c8844d05f901de29e81ab0c262a9c7c2405f80ba04fc02f849902e203c40ae83c70db9017e02e813f0a56017c14282c7019a01dc0208497160205c43a3865105e602546ee80b102dd01de0158285084206ac130805f058e08dc03b852b0696025c189831505e60924300808b071e0e840319423020e24dc553870e820f32940c883f8812f0d2c0158285084206ac130805f058e08dc03b813f0a56056c30087470282057c0b086510cae00fc06c8069074e05c423f8097194a0b44197882d262223aa04bc261115624ec43a810707d24bc404b43a7807e0d2c01581ab04c20e9c1f282d1127618a418143e587e620b403142d1805606ac13082e50322151c1fc415b80120aac1a5802b050a10840d58261046e017409f82d102e20f940ad8513032212820adc13f02e22d0c03a87ad08e6056a250cec51de24efc02e847708ea4e547438b9d0076396474b448d8a2605c21f2c34b027e05c41d381ab00ee24ec314851306050e9e0d58ca51dc624ec55394111a2d0b461a5802b050a10840d58261046e14ac1f282d10ba619641d38ee51dba329475e81c7002e24ec4a183370e5d10865648b62874f0b4423f851d00be0a141638237005601dc312816f07f210842d28575074e0582210c19106050fe67628ef10e1a3c0a181c1ab115624dc4a58aa705160f2c76942d18a3a017c14282c7005601dc02e813f1bd2500c1248ccf052a2b240a0815f0b560b4423494bb060632dc0c884a71e0e3bc42108efa87cb017c14282c700ee017409f85470116092456482d102810f667878f1104ba3c6a168c03f02be058423580690d4a0b942ba82d0865f20b42aa806285cb00ac1978cb703221c3c68c428580be0a14167805d027e14ac00482e51b32034c07683d905e6195c13c83970cde0e8403143d980ba) (ReplayFast.packedGroup 6 0xfc4015829b059a06a2056c171092a12640158227015a0462112c05d012a04fc1448225092e18bc0b883ef0a810896004813f00ba025414482cb04f2012402f854305ca0bfc04283e5058e0b3c1b3856327be064405881ed04490bfe13c8095009204fc2958c8f03f21584173c3110d061642172c13f059b0c740a042cb87e205c4158c495074d0a2609f831b028109e602e8095027e00241f68171092a126414494470512002402e8095027e0fb40b88499092a0164666805f06260c8c98382788513002402e8095027e0fb40be427980ba04fc29584f106ee0e8c352940484e7125424c8390812b012402f805d027e14ac004809503f60acc043831106260b8c17885910cae1a0c11f817106560e9a11fc3f71c65066e0f48ff6832f3ee47dd80b717263e5a051c1e3047e028a05bc19b1f8d028e0cb9014812b017c046805d027e002404a80a309420fdc9bb822b02e216a424a84970932150c056c1a51999028e02f808d0092028c7dd81e312aa071c0e28fe928aa3c42051c0a300be02341398863130207a47ed92591f710256051805f011a025405b80ad04e73f1c80a823f0466218c92b40b780be02347f580ad93e226042b689e0812b028c02f805d094202540568041092e357c31782f50a82089c0b740ad812a04fc051805f09420124004853d016e089c0d581a9004e0a5405686830ac2360c06740ad80be017405184a1012a02dc113853d03520a5400481ab004e14ac32a8273015a1382139c0090656034a05bc53d016d025602e80a300be1284046852b06220c7418d82730592195432880950a7a06a41be83f5180a1264a264273863604fc02e80a30a5609cc24b8d5f02e2194432b8279059e113a139c31b063a14f40d480b783220ac44c040a3816e028a112c4a704ca25f2111c75b02e10756046806519a2128402783d8816f017c02e852b00120aac1be83810c96018437983f31809028e02f808d00ba14ac004837d05560e043258061180a0fd41ca84a120263ecc7f58fc727964052030c4970932180407c8dca80af125c0b840498092018405180ad00ae017409f8171092a2aea051c0b700c238040ea804900c2028c02b805d027e080e004817c83ab080c0fd40b7809201840ea80b6843307b40a5894100e623da0eac04900c2015c02f805d027e002426f817d82e2048624a8dd8816f015c1118ae3016d02760d5931d008214f204cc1e91fa5018602f805d0012026428e8495092e1264015812100c20a140ef8085035630c4058819103da0992030c05f0242077c042805d01321264015851d092e02742a1826102fa06140c882250b5601842ac837c830b079c74b417d80ba026424c802b013a098424b854300be04840ef80851da63a3c250819100c3017404c8497093200ac04e8543092a1474024852b001220b411285ab0aea174c2ac865100c241e40a7c3131999048602e8099093200ac24b84950a3a017c0a78185013a04842a1826102fa3b4a0c2c02b03aa150c13081851da507560158218829f017404c8499005614740ff8497092a11fc024803f00be053c0ea8219844206ac98e939b0a7a0c4c41685a7014a267c2a38879130a263c457897d003e1e820eac02b037a14ac2a18261030a3b147788017066209cc10c867103f616a41d082e905e201a42a3860105c906162a18185043216a40c8c191154d053e02e8099093200ac24b805f013a04840a7817d82fa06140c88579010e080a0a7c05d01321264015809d04c2125c2a1851d03fe11fc024803f037a017c7628ef1002e0cc4139850f0432017404c849900560274130851d03fe125c2a18ef106623b1400b8ee308fe017c295800904063a5c702814f293e15e401d81d50b2203e4181866f04821ad49d142738a8609840158ec5010a21e44c288af12663a5c109803b1a6e48fa090c05d0132125c24c802b013a150c02f83b1010e080c4998121030a02d2101c52b029e164434d882d0af906164c2899d0a6e24ca0bec941126615e4553409d892e06ac98e87d70a7a0c6c40640998092017c09f852b030a20b41668099013a085c0be814f05e20b8c259865682fb04fc2c0857f1b8205f49fa83ed04e653c40ea419b83d23ee20cbc1e91fb5056e47d899b10f2268c4c28987131e13f435784890ff1027602e8185105a026409f809d0a7a0b342a0822103aa19bc32280411abe01240b881d1078e017c09f81fb05ea191c19e409d813214bc0c282cd105a017c09f808703f6128404e86f31f8e3f647f5815b074207549b683230442198c136901704ba21f44e68197126d056e02f808703f612840c2882d013a1bcc7f58fc7037a19bc80a87611f65027609f8289030902661018185105a012401f805d027e14ac04c809d05960c4c1d085470cde156c31792d505ce00b40c8815b05c60ba40fd82f10cae35ac034831f08ea101c0cd946b13e1056e01683130c5e017c042815b09ca19041c742e780be0b9a165c09d0132061441681bd00be19c416582e7805a0782165c05f010a04fc016817102960fb416582e7050607b443c802113090b9e1a4808505ce06440208d7d04aa248444a8a27142229fc52784fd0b2e1aa4244834f0ff1095629a825514390b9e05a8ec51da63bc4198801725790b2e09f82898c7e0cf204ec099030a20b402481bd00be017409f852b0012)) (q (ReplayFast.packedGroup 6 0xb0c15182390d060c545e581a883ab2f3c195810f04b206aa0d1c00901a2035414b8cc8821301740048109024205f603b806500be017409f817103460c4418e831b01320e140d441098012017c03b806500ba04fc34d869702fa032e28e80990646167410d82590b0206ac051c3c92526395204cc51d25ce002404a829b01f22d0c23d409584b206a203bc0650092017c02e813f0a560024318809500ee02641248cc9055e0b1c16486550ca21a5c6af80a30932032c0b88109122a23dc49289011252122c26585bb04f607543ef8533124104261eb8567137a075449c82d702ca042413d89f5041a356414c896e841b059410686cd0f2e27c4299858e83ab15d42bb83f303a9042635586ad1505028e07c8bcf1999026604a807700ca017c004827700820a5c0cb80f9005e026456480a30212218449b83b51166324c1208ee327023b4a084c16500920b5c0f5893b1262252c455848f0d5a036c084870904220c3c15c82c5129d08461088205128e15dc49941eb848234d406d8ca9118a22dc12f825b03d5028e004829701f223dc4808297114e2b244848241004634d204cc095052e00bc004805f00ee03e40328041032e09dc2b386310132140405188f7124a24b448088a70bc20b6434788530e0a2bec48440a3852e13f44a889d51196036c5648d248133025409f805d052e00bc0048065062637a404c806903ee15fc2c1937707de2b240b885ab092a09cc15a832f288d026631880650ace025403b827700820a5c04c80a3027e00bc004805f01f20c6c189852b0546068c6a581710a1a11fc111895113aa232c06d824084470b7ca5c815710a61c1445a80db1926043204cc095027e017414b802f0012017c03b80f900ca01040cb82770ace0124295863111f223dc492892d1202229c10685e105b205a4249863d25720ae415b88531252241446792f30e0a500c32380cd0dee04242868417124202642a740a38e461c9c382885729722a1c4ea88cb01b6124c084409580ca017405184991686025409f81710c3e194c0cb847500120aaa0c0c02d1c12029c0c042038afe0fbc2c141a380ca012409f852b0ca21a0c2ca857d07da15820cbc52b1885028e04a805f00ba002407c80a3199a1254032805d027e14ac5a1817108f6187c34b8d6a82b70b3c15a40a380820a8204cc5791b950256032805d027e14ac004809506261a6c17482e10ca215fc2c183ef0899025602e800901323d2c04a80d2813300bc9d48d7e812b017424a813f001233dc06780950556110204ac05d00ca025409f8c79069202642fe82b5059e1a0c1d281fe813311d402e40959686119c234827080cb04fc04a806500ee0b440b84095812a0c8c18981f900ca0a44147831b00ee0174322804900be04fc017854309be0264341823f02b615841f78261094207847468935014624ca0adc55507da131a050c3a900c5026604a831300ba01941488e150131025602e80651c2a01dc322804900be04fc00480a1062a0c74207826d01e611ac0b8815b0d0602520adc3150b4208fc2b08ad100560fb40d582b3098d0286032804900ba04fc2958009014205bc17086510cae1a0c226819702b60d6c1f683ef0ac1065e28e80770092017409f8009080e333406a8141198233da0adc51d1cda09a423a40b989fa055a050c06500ee0174004831104d603cc12880650622017413580f3013301dc0048095856a033a03bc05d0a5637a41468df3065209242fe82c90ca10196024805d027e002404a827900ee018c1f88171092a126403280d3199a37a414a944c80cb017404a813f009209e403b806307e205c424c80650012026416393fe813301dc09f805d012a012413c806307e205c424c94b50142002402f80f9092e0d24295809902de02e4210829526ba0af42b081911aaa352c35285dd08ce118c0ad8241029e242406d89c082b724dc47b894b01b6112a0a7c0230ef638e477d40b9812a012413c807700c6002402e813f07e2088a04cc077027e017404a804904f2018c1f881710932002424a814e810302040fd407780ee02646f482ff03f22b246f8409980ba012404a8279013201dc09f83490a56002406780d5093211040b8840707de158405c86550cae1a0c17883be81730b8c1df82a280ef026409f805d012a09e4024805f00ee006410183d707e20fbc26f804f0ac20a1c058895511ae21e42148986816307b40f48f0e80ef026413c805d012a04fc024805f02b601dc139817107e20fbc1164077827e01dc1f7935d02e2125c2a14077869215842a0843b017206441f884df009e02c47a08f671e9a3c5403b83310076071c63140b9827e05c405c849904ad056e04c800902b636bc96981a682b709e4024813f00ba14ac18a831d064608a427685611abe1a0c935409984f204fc02e8049044a026414484ed034e357c1968315063a0ad42b08682815b086c0d3831303f102661128279012a012402e813f0a56002405683ef0ac20b2c0d1809905ce07e204cc05d044a04fc04a8009009209e405683f100560a6c1f782cb0a7a357c28e80190692017c08780c9032e0d3c04c815a832f017400482ab08ed02661f8808507de158404c8287032e0b340e282e583ce43d2166c8f900d621da0cbc287032e0c240e2896281330fc404281ed07860262165c225027e017404a8009015a) (q (ReplayFast.packedGroup 6 0x174c24c805f001215fc6e0869b0c7e330c23e80f9051a09b203ac05d0096125c2a1849900ca14ac24a85d30092109c23f851d0b7216940c88075126224ec4a588ab128e081414583e707fe0b14a3940758012012c28e82ab00ba125c2a180650092109c2d28191093200bc0ff805f04ce01d4152895f115a385407c814e80eb01740258497093200bc2a180650092109c28e81ff00c2025c0e3836a80c30174025849700ca14ac24a85d3142215ac50e864113b10036032852b00ba012c24b84950bae0124213851d03fe126402f835b00ea0254034800d00c2150c01793770146160410c40a38a8625544ce88af130a09144994061801a017402f80490096019421384970a5612542eb85d30ce601d428e8295044e06a40b7853d259e3262006c05d0096017c0248065084e125c29584950bae174c3398075012a01a400481fb26061154006869b00c1025602e805f0092012c0328427092e14ac24a85d70ba6196433980750a3a126400480950a7a150c5648229193205bc34d858308f201861558060813300f426d923a812b08dc0ff8443012a00bc14a8e54812b0d6c0d58095011a077c6d0850b0322026478191731cea44ca04cc1ab06b60264498895f12d20bf41b583370e3102661ad81c7223a3b148789113039207041b28909140622dc1aa84fb0f7102560d593770146064480581c71f8501d61ad851d03fe126424b8087005610840d5826100ea12840518e99038e3a3203ac497084206ac11b851d03fe013e6d0819107f23b8a025c04b06fa013c09f8e64809f012c061927700ba00241ad82ab08e9012e0278069013202540328049027e05c421383f107de0fb4031802d078a07ec4998955130e266c43c854d0096184a027c099012a0194024813f009e05c421383f107de0fb4031802d0a820d2403a83c9079a02a203ac3ef0a820fc401683c703f624cc4cd89850a6a02d2027c04f00ea030e04c809500be04fc0b8837d07ea00b42a0808703c207ec4994075827e34ea027c13f009e39940278383012a019402f805d088604fc93b857d02e21a6c1fa835b0302150410b847502324fe40c88e9720020d047fa404f812a017409f804f018649dc2be817100ea150423a80cb023204e431f80ce8273019402e852b2726195208cc0411849033e9b080648197019432593608187017c027813f042e0fdc0b8404f812a04fc0b880650092039409f80c324ee15f42c0869b2606381422a826d00c602c44ac83d90282013a058c0b117d1030e70483f70b320d6c1a48063015302a405180b1838a071c78b40a39262257c05a82830b2d026609f81df0146026469d8580813304fc0b8805f03be028c0468099016e0254024837d07e60fd42a0802d03c224c44a08947038a15b41548f18814702640ef809500ca012402f805d088604fc0048171084e137c1f783ed0a820f1405b826503220aac19e80a3078611d425185f301620954a3940a99f7a2fa47df8e8d06ca257a04cc1df012a012402f813f013205c405483f107de0fb430f80630afe370402f8049059a00b40ef80650a56079c1e7838f04c2190414f8ace815316041fb84a08133079c05481ed00ca012402f813f02e2109c8bd81c711f20b3403983f112c9025604c81df012a0194024805f00ba110c09f800902e2109c26f82ab067a128c06180b7016207a440d8fd48163404c80280b11f65030e00482ab00ba110c0f680a903ce207c858917b016310149969478815307b417240a383be137c1be83f107de0d24031892112de2254513806b009602c41844099812a0194024805f00ba04fc0048099055605c421380a30a26266a051c13f02e2137c4aa85850146262c70383f107860d244c3887900c611d42a6804b0d6602a2051c585027e05c41d8837d07ea0d6c23a84770d6650640d54099812a019402f805d027e14ac0fd821b015a07e41898591035219bc0b88075014e00ac04395052525025602f813f012a02640b8810907e20fbc2bf821b260637ec0d4806500ba2d0c01586b32525026604a805f027e05c42be8583027e04246a1930315e1025602f805d027e002434d869716ce05c404a821b1b9a07dc0618075053603e423d4095827e05c404a8581158a0fdc2618af0812b017c09f805d02e21a5c5b3869b001215d41f883ed079211d423d80f9012a043c6d740958092018c09f831d02820c74024806300ca013c151843726c218fc4ad89d913ca27e42b289dc80ef05940b488a680cb032c04a80a300ee019402f8099019e05f2051c31102b5026602e8499012a01dc032813f01321a0c3eb81ab014615f472a802b17b215fa051c07700ba019409f80990d061f5c0d58495001208a408c409980ba126424a809500ee14ac00486510272034a04ac07700ca017c02e813f00121a6c34b809506460a6c14a8098812b0174032869700ee0024158813f02e2096404a859d0356086c05185808133026469e8170819f04fc0b88109019e080a084c3cd0892085a067c2e316c1032e03b8109027201740048121019e068c03b806500be017409f869b0d2e032c0b841a380ee0a6c2c5813f00be0194004805d0242085c0d181d5041a101c5da844124ee0ddc1a4420d80ca04fc295864f05864b2c11c8683179635aa0eac13f00be0194004805d024201dc14d858b042e068c29581d50c9e) (ReplayFast.packedGroup 6 0x14134813507023d8c1d883f1078a47140f685e70e9a1b8c03c941901223bb2134c3330bda0cc409290c7094612ec8e5826907620f145f191c484d30cc419994551ec609a43a888390c761a1434391c50b2a15f2134c33106664ee40e2910e84cf01a419885ed06660494863839501b205140ae8907033e26640da419f86620ccc1d883c5155607b48e2412580a2053c092839f0679017602e8149836a241a092c051029e0dfa028c49506960524092805108c211a424a84970a2a12f428183350662022c8e9800d122e249c2dd892b0c8614b20a4c125066a0cc4028846108d2119c8ea8381292e0ec419a83311fe62f1c835800522aa059c13192c2824b0cd4198805108c211a4835812507a23fcc0a290c8824b0d6c028c499092a125c23f854706620cd41998443237e119423190692392431c0cf83810946102c25d826700d20df413485670fae470413c827b0292014450b8a09140a182c1e091c70f4e1e942e987bf101215542ad8423142625842848b6480a30ccc19890c702920e0ca2a8f631c3a001400182810c16231c52a8a4101b60f041ed85e90f521e944118795024a1b841b7801f00a10a06199833128aa3d8c8638e1d1c32471c2e985550cf24c8c140853107ce295452088f107761e940924281866223bc51e8a5102660f6c974427b86620ccc493890b0c1614c48e389230aaa174a13cc3330662431c83480050286454c8c58263266109a6199833123960cd48df8463239211948348e1d1c32126424a847f0886471434f86871492296c50f88cd07b609a449787e113ae097c8c54269866613ec06d83b912ba1e9440e87772552132c31a4267833e0e041988333066a46fc232815d218e41a47f8814510b6102c296419f86660cc48638335237e118c8e4846520d2125424b847f0a8e099c0cf87d707a647040ae8ff1028a245c487892712161324586860b0f3e1f04211419f86660cc419a91bf092a14e48e58463239211fc8e2869f0d0e28c452d8a1f161a13240cf879e84cf0ddc13383d306660cc48e28335237e118c8e4849504d216dc8e5869f036a1a1c4ff426986660cc419a93f1237d099e1998331218e0cd48df846520d2118c8e484970a3a3fc41ea815d028a1f5c493885b2382182c12ccc87238d095e70884d7292d0956234817084a30cd494f42458bf6370a0d8d2a30fd206c439542419b7e36543508581062a508a11fc263286250742f54239807600f47d4422d9d22079c76642278396071c79d422587a616020cecd8728fd042e145810a821b13ec1db404389264bcc3828043033a0432111c7b5024d08860bd9250843f37e49688b76843705140f386bc843300e47874211838e1d3a107c43102e108360ca8b38840b1d9461642039aa63d6a0fcc4511c8107de00692d683d70b8c0fe82a283c3126460241d5892e04761fa8c04804f0a6c013811c80b7016c9bc41cf89e60d442418e20839b0e8c6fc41c38076079c36441afa71631641bf41a3881e527a0cdd3b928ee18da0cbc39d1bf106363e38458830f02f48df418189462dda0becdbd0a79059e0ad819b1fa1056e0f381ed22b1053e25a81708283003497f413986a2120c1b7412582ce13343bb40e781ce4a840c6412389b206ba083c0371621033e0b48d90808b09f40224095812a048a065c4f50539030e1408e2c8173004457240b5807a1d52054c4f31af1025e1998124812b036493f407586665172032c4f31645018616f80b880bf16b4a7a405d8b6e374a02bc03b27a5013e0eb822127f9012e30386011a5639b402b4049839a4dca01fc2ef05d203e2006c03f001a0194295805d0096125c24a85d70092109c28e81ff0932189402c8e0109da098402740598056395404085790a79013e11b842109da013a011c019003e008c70084ed10e900fe006806500ba012c24b8049084e14740ff849908fe04fc004805912aa267445789850516017c4c383af06ee00fc28d887907d2083ca49405f80ba012c24a8059131e13244c28337093222bc24b899d051601942dc8625030e006401184ed1265016600680650a5601740258497092a174c339805f093201dc2eb8049084e14740ff847f0b7204fc004863100c20a542768121003200ac72a82270a5e14f49ef816f0ace15d41698059012a01d417089dd012e287454380a914b1025e4ec8097124a2454054c28b0da1025e35484fd297217144298a5325e60a2c30a409580ee229c45b88bf166e232c60e88b880b301641d7407580ea04343808709109a20bc0e78615150d01d613e828b139d018602f805d0096126403b849708fe01942dc80490a8600bc03a846708d21d0c1388205012a142c0c8809700c223dc4a588ab126e0b6c145861501b620c481b80a383863212030c0650092012c21380a900ba126424b805f0296028c01180608153087c76240a384e2229c0f588b2812f0254025805d08ce11a424c802f092e14ac03284950bae08dc2e98049084e14740ff847f0b72017c2b3857f0c82355404b81911276252c4a3828b07ce0ffa04bc2710a86041c0118c9303d6242204ac04b00ba012424b854300ca109c28e8bc70b4901d602e804b092e150c0328049084e126428e805f001201d404a85ab0556025c0cb8bbc812f0c8c18a805d0096125c2078e3b04d9025602e804b092e14ac03284950bae))))) (q (q (q (ReplayFast.packedGroup 6 0x294424492e8835f25c40d78966839318cc0e48a6e83a708a453e419b86620ccc19a91bf180a083a0a9c3f317ca30140b8896d09c618cc4bb405d847e0cc4199801b00d60e0c02e81530b0a0fcc2a88c050ff62ddc3678ff11c26454a0a9c0e70d0a054c11f83310666017460280572396039c342828902e1017611f805d06620ccc24b82430b0a074c2a291c081cf08fc11381d904b20cc41998335237e015c8e582570b0a006c035827b0d4211c4834915301ce160486381df033602d432d84a326c2471a13dc3310666001434e91c923164bd412e915284b30cc41998335237e015c8e2869f08e241a48c58b5322a5076602b806b047e01441988335178e1a8c5e2869f06220c54233846d055247448aa81d903d2255a12bc06b00ae01441218bc70d461a7c188831508ce4f8415481d912e1090e11f801b00d60e0c19883330aa21fec36793b9218d089e00d806b047e015c1988335066621a44bd85f91516089c5408be5178e472c8df865b04b1089e02b806b12f617e4545801b047e0cc419a8333044e472c8df865b238e4d8402b806b12f617e4545801b047e0cc419982272396197c32d8335237e01744a98377080e292450f8a5b07ba14d4244836d2792108a113d46100ae01ac4bd85f9151601744a98331066a0ccca4b8a7500b6131445183eb143e1004010853514b60dc4244825680370cc40288057047e478c19a833323862f1c8ef91cf08da4784343869f00d625ec5f28a8100ba254c00d8019143e0cc4199853526f60f9c409876f06e1006e0358335066208fc028833323862f1c02b91cf08da1a7c8f191df23c21a1c4bd805d12a63bcc00d88a30042287a035c335066208fc12181c7222201ac11f833104861184154822684870cd4198806b047e01448e7846105523da40e2911480d708fc198833300a201ac8e1423f87260d2c26e849502e108a65458569148907263198569147106be02b85690ada25ec5e2895680bb01740e48495035d07261a5805c83834ee486a41af80ce0d2202ec05706620cd402e8243178e03ac07681c120d611cc34f91d50d0e07240d78ff28393516412141c180ba090c0768bc701d6015c198846d08de1a7c838868728b20cc47cd81af83da07ec4d240ed80ae0cc419a91d708de41ca075c331066a4744237906c81cf0ccc19883b107a63fc486381e725b1017602e824280d7071c887405d80ba0cc419a846d00a2473c0c78005000606bc888405d86620ccc02e91c91ca20cd4198833300ba47248ea846100a2478419a833123aa053c19991c9178e479c03580e71ede0aa41bd83b107a23fec96c90d081cf0cc40c794bd0e96496c985911880d707a48ad405d831e015c0288331066a0ccc221805d2396478c8eb8bc708c201ac0758171029e12fc8ae83310666472c5e391e91c6238d40029431047e098c0f4873b0e7a1a2c34680e724621ffc41081b7297a17a40e481c11ee20a2c55e8c85055216243d18a290ae20e3453740eb86620ccc72891ca80d70ccc19891cb0452504a02ec0d900ba01ac23d80d900ba01ac23e805700a2145406c83310666454c13180eb0a5a09c443040eb86660cc48e185b10cf6471c138865b13a501ae1148051178e504a02ec18f06620cd422180eb00ba4744343823f22a90176075824308c251641ad83c302e2053c09f82ad081a4e1c0fd814f02e210bc02b869f01b201440ae827b00ba1a1c49788a3134a01ac05881d712f5017606c815d00a20cc48ef90cd1fee196c0a2805d01da24aa144c37f09c606d44ff89fb0c6627ba141c313034d090e0c780510dfe0ccc19891c3000a000c0d740eb86620ccc2218bc701d61a14121918a81d70ccc1988bc7031e110c2be83d31fe2454c5e3943104c61cfc37e80eb028a431a12bc7930f7e1092092c125122d086e199948e83a7074c53c8a170a6a25320e9c1d3127a14c44a441d38a6e14cc50941af838e1492092c9270b7624aa02bc1af028201445e38057024a16dc23684bb280a53bc9f74125835e015c72881711b2e04941ad81ae824b0cd40a0833123a606bc5e3805100ae0f0c0b8849708ce47540be8335066247448e78de1294a473202bc1af066a014419881250b6e16cc0e991d5231a145418b8331066a3d9412b8ff3178e47448e781cb00ae1d3491090dd22a9074e28b81fe835f07dc134852106660cd4198834b237d0496006852c81cb098c10d406787323972028c051024a06bc18b828300ce16bc337808b068619441958c6d01ca157415f85a103a50a0e0d7805118da14e4028812518da38446ee8bc70bda0cc419a91d121923fcc0f6828308e641ac0fd814511f90a0e028812518da17b41988335178e47447088ff303da1a94a7782f11305019e0288c6d024a01440d785ed06620cd429c90c906620cd429c91d3062e3d948c68067222106be0288125051231b40d7828306f90a262f68331066a475c0928bc723a20a2434385dd0d3e06d44ff4289866a17b41988125178e474402891d518da11cc708906b1fe607b48648145050e2aac251833e850f48ec9648e6a85070f0c0a74281a32e1a1c8c9427b8662433c8f291ed10763fe213cc1b5130509a600693ea84cf50d41c54125824a0ccc19a83310bda46fa092c331066617b409283951c8a3fc419885ed0666099c83485ed06620ccc23891c9024a) (ReplayFast.packedGroup 6 0x128c1c0405b860e06d200cc01900d60154198805d06663fc4776801b01d6510c033805b05523d8c05480910906220a02dc05b01d6510c00c806b00aa0cc402e83331fe23bb424f80650126007c502806d1215024e454806d117901ae1fa8c5680b7510c02a833100ba0ccc7f8801900b6315c00d80eb01da0154198805d06663fc4a21805b01ce11fc00c8eed060e431c03380a928aa0194049814906620cd4199814d00da051422d8a0514821f34291836d0a5e14c46d08a3c80cb01741988055066603ac23f80a928aa470c00d8ff100ce145407683072396431c70e8e19066a220c444887307b613cc0a2845b039e1f3432f87ab113e019403586808153006c0758055066201741998ff100ce006477680ed060e472c8638e1d1c32077c19a8f630122220c444887307b613cc0a2845b039e1f3425481330f56224c4378065264601ae2b381fc80b7006402a833306620174776801b01d6431c19a83d707e60fd41cb80671ec60244441888910e601ac241836d09e6051470d8790803302a400c801b01d603b41988333024a039c23f805b146e28341ed836f0f221e941dd810d00d2510c48d405b803603ac076812506b20cc4054833300aa4714073805b0aee462c097824b1c8641a412f8e73239104be0ef80050fd9039e0a7838080b7006c0758359066202a4199805501da0c1c8e590c700b60cc419991c503be2ddc25180b50d0a15f202dc01b01d603b400c80a900aa0cc41998359218e039c583808f024a0c1c8e581df000a3fc46cd805b28aa0aa48e1838108fe128c0978a3d00f2259c373854b1a0904be198812f09e60cd41998a1312160f740868145271d039e1988333030e12ac07384f3076e1ea43d787951052054c50986c300d2510c09c41878662220c444812f87b604bc032413986620ccc25580e709e601b41db890b025f1ea43ca8138824b0cc4054833300aa006c0758359238a03b418391cb218e387470c801907ae0fcc1fa8bc3072a3d8c8e180e7024a14041db87af105204bc2418a1311061b0c034806d2886242a097ca61111e04bc361412586620ccc0928a0d06de1e443d283bb025f01a4a218066824b0cc419984f304360edc32f81330f521e540a98a1b0be22382073c331066a0ccc51b8a05147a2224241836f0f221e6c3e388290d8601a4a218913029a051422d40a9803203ac00d80ed060e015419883330ace0d6486391cb024a0f5c1f98395178a470c0548a37140a120c07340a986620cd419981870336120c09c84f30f221e943e380a8824b159c075801b01da0c1c02a83310666386470e90c7239604bc8e18de7031a053c09281b50b12278c4f789eb13b604e425684a909064fca0c6c56706620cd4199847f178a039c0c383db06de1e443d287c7033613cc054c0a908b6063403481450d0e510c497419b94d615a4530418d866a0ccc2798458830f287c2b48a1282a70f6c09c40e786620cd41998a49146e281451e86890d0e1624073412f80aa03ac00d80ed060e0cc419991cb1c3a38642b381df18da11fc5e2842d0702462c251812f100233a48e4412f825e06d44ed412f86620ccc1ed836f0f22148c3e3812f14d629344f5868905c60a9c3ee82c105862e5a097c335066613cc22d84590d0e2fba073c0e706dd049618381b513e503b61988055066a03ac00d833306be46fa06ac42b029d015600d80eb06be0152033c88f146e01b448d405580aa0e6c1ce80bd01d901561cd839d066a0ccc8f98f7303960ccc19a839b23e60e4c1c1919901aa1d2c3fb855300aa47dc03390d504ea17042de8dd105f6295206ac3350666070202ac39d06660cd47b9843f23320e0c32c90d5000a0cd41998003277209d43a98751046e1b8492685d900aa16b409791f901aa50a4a7340eb80ba0ddc00d8331066a0ccc6f691bf02a631b409280ea82a70cc4199805d1bda0cd48df80bd00ba0cc46f6833323860cd48df837707da006c6a692ad0832104c8e591c90b6213748e3867b02e2196c24d8a67150a178c2ef89d3048a2a2a092c33106660cd40c340ed8666002c6ae81d710b903ae216841281cf06343c8406b912e220c298889a80bb0d7400dc331066a015c11f80e700ba2f1c0cd81af06ee0f44200801b01da475c7fe80d908da11848f78171050204fc271825f081a10bc8f690d302ba051409294011205006e11f801b00ba0cd41988bc7033606bc1bb83d101d6039c03580510d0e07248ea846709d6054c15484e303a618cc32d8a6f23a6161ca8291cc83a725dc53e856b13424bf44fd41c9866211b4230846f1ff605c4838813f09c6103421791eb03924342075c05706620cd407591e923a23fdc06c846102e204fc271840d085e479486681c982ba196c0a2892a835f0cd4198805d178e039c035823f00ae06bc07591d108da118415491e71ed6234414041af83360cd4198805d178e039c342806b047e015c0e98585035e07648eb868723aa119c2fc8c05039208a20ecc0e703a615a42b5898d00d601745e38585035e014423082a925fa278a0e9c05d178e039c03581d30ade259c5f28a3c83a701ac00d8383000a3e8a0cdce5100bb039c3548685003601ac11f805706620cd41998e19239646fc02e91c50d0e1a248e485b508c6054c0cd83d707da06bc2fc81d30cb6197c0e491c7080e53a48e085871426)) (q (ReplayFast.packedGroup 6 0x2404980a101ae12f40d08170816b075c4ad80a927c64412054c1c7038a3d72050c00d036a27841be89e9005a024c1ae80250a5600244ec8351217643fc91d87530f0249d4050834b082a27948c5919906760942050c3830836126c71b94872332462c1c9814e813b075c4ad4093801a06d44f4898113ea024ca718bc50aee0d7c4f089f113b214f41a885312335024e00681b513d22604016813f0a5600242ff83750126035c25e8171082a035407b8e17232a2764033841d2345024e4f4835f13c2468c03cc35113b1019e29e85430af202b4040802a805b00340da89ed001a06d4012802d00a20dfc1c1838113d2019c0ef94e313fa18cc4fc85f912b601e485e909707fa07140e388431e5a42fc1d590b880f3000c94c406780a20e04012800d036a260403384af229207a40f391ab07a63f92033c00d036a260402890a903ce07a47d6821f2181015e24d8619093e3332016c00d036a019c02b9459178e00b2033c0030702110c91c405780a2009400681b52176466402ac4af13d9014629580091bb61062016c1e303f62602012c00d221a009400980171ec237fc8cb4025801a00b402891b7004a3d8409f84bd026900b6001800d00a246dc02a9197004a3d84862915128aa04d41d183b100ae3fbc372906700ce01cc0a7806519820fc48dd81bd005a063c5ed40738a56002407b846500d703a407d4067800600340128f6100a246dca2a83b122a2431402a919700ae3fbc372906703ce443409f8eeb032601ac033817080d7515406b83f107de24cc04e80a080cf14ac5e64057801a4544886852b0012516403381cd234a03dc8dd94b503d23bac1b28193130a02b449d4051801a00947b090c500ae46bc001800d221a071c8a88051257a3fba028c003001a00f48a8910d0a56002403380f7296a0142033c13f1cad016e154837c80af000c006910d038e00947b090c5007a454495e93d11fde3bac04f8003001a454488681c7257a3fbc01e90210ea649c40db91bb03be0f4c0444055801a431401e865d26324692028d3d11dd500960068051232e0d240068051232e43148a8910d00aa48c40128fef03ce2ebc1cd91b680ab000c01e86c0804b00348a890c500a2465c012803d18f246bc81087531bea46ec6ef8b7680a3000c006910d004a431401e800900a21ae491f82370689014600690c5071246dc65a800d004a454488687330ea605fc3f88df5031e46d4a4691ba804b0714886401980e2060c2ed91a8800b000c20187ee800700140018333066a0cc402d91be800b0064708805100ae0d7c02a8019069a0ec402a8057066a0cc45e3800323a2019c198833521923fcc7118e1f23a201ac00c800500e6053404981bb0e9a1b8c3fe80790ae20fac0f58991132a1204012898881270cc419a8ff3219201cc0a680d91c4601ac00c80050666279c4f589df037612043a6845b0dc61f2c422807880e70cc419a8ff300d62aaa033c331066a43247f98e231c3e01ac00c800502ba41ac0a292af121e246c48b86e30dd21324240874d100a06dc2b8857307c6153427a826680ab2f1c00c837d17e20f0c1924051978e07ec035827880070064001837c804b0cc419a84c925d5000e0398003078631440a74003800600641be40038032491c02883b1004a019c035801906620ccc8e590c724761d3437187fd000641a49578ff11bf2471494691c9017a380a001c06706620ccc8e5806b218e48ec3a888390006470c0288025017e01cc251814f198e11945d591c680a30ec4012806706620ccc1e283c700aa472c86391c51fe22f8c0cf91c9028a2ee48344025886a0ccc19880032386019c8e5806b000a06ec3a8883900e6128c6638437238d000e033806b00320cc41998055218e48ec3a687fd0152024c07589830006102462d83790b0a15e41d880e680070ccc198805500ce472c00c90c701d6277c02889eb00d6260c054923b0ea220e43a987110e9a1b6c70e8e190a8e001400180bd085a10640a784a307ae391405a812b0c723fc4a2184f509a60aec143838b20d21e8c3ce86bb0e3a1d243bc8eed0276120c01240eb80ce06d2073c571238902a61988333239601ac863923b0ea201440da918b015216c420884a324a502a6198833300d648ec3a8924d231608cc4f391c70b8227ec05e81230825024e0288d8e81230f1c0b8406b80b601ac2b3833102ce01ac00c8331066638440f4915280d7016c198833300d64714a2c815b1fed01ce00c837e80d700641988bc7066637e47f881e722a5019e00c853880cb0df41bf83c5029d017670b834680ab10d402a405b80320d2202ac0190699006e26e8ac680330064075801b01da0c1c02a805b00ba06d41988333120e260c4f1807306be3fc202ec05b003203ac076830700aa01740da8ddd06620ccc4ff898313c615bc9938583238901760ae805b803203ac044801901d60fd40468069003203ac00d80ed060e016c06c815901ce11fc0da83350666260c4f189eb09e6116c3e687ab0782159c2b786a313fd016e1998dc9036a260c4ff89e313d60b742b784f307821e6442b92b909de17742ef89bf13ee0bac149826e803303ac00d80ed00aa0cc4199805d0032019403e918b00b604bc4f58863120e038400580bf20d1019600c805501d60cc4199805d218e077c0028087028648ec3a98711025a) (q (ReplayFast.packedGroup 6 0x1be29580091082180c02084e680d704fc00684bd06ba002402380e9007e00940da827100d627b44de89e9012a07c420f825d095e4252035cc5f045e230201fc047001201ac016813f007e0f0c12a403f808e00b4057802f08860ec401f83f107de0194130854108e204640c88ed31dee06143879248807f02bc01680470012028c07c8161062a0c4c09f803f012600340b8836107aa01cc24a84970afe12f403740af805a011c00480a301f2058418a8313034e0c9c01540a3805a110c02383b1014614741f883ef078601940158471015e0a3c0d3831525cd02be015824b0a820984a2581911da63bdc0c29248814700b409f803f008e024c004817100e611a4235849507aa15fc5a2813f001a12f41bf8171092e1254004826d06220c54054806e813b14140c5406f808e04fc004802b034e150c2d581351bc500fe023802d027e002498180d7007e05840b880fb01f211ac136406d93d203746fb404780da3774295802d02ba03c407a860706ba510c0a18047027e01bc01d809d014605c41bf849d022e04541c1834b21b2434405c8eb8813b00ec1d8800d27160f14251851f216242dca6c90b480db01b4023802d004a003409f852b03f6538c06b857902e2126424f853d0bfe2cf40d18095139e08744e689c10a624382036c047005a01bc00681b5027e26041c781e707e2028c02889ed02e242bc24c849d00d901be023802d001a06d409f8fab130207a47d983c5014605c402889ed093212747d8806d93d20ff44f24047805a00340da813f0a56002403683fb01ee01440b8837707de035c1e2834913ba27c44ec898102ce0cdc4f2840713d2120c0378ddd008e15ac4fe406f801a06d4016813f0a56002403680f702e22764028837713ba0f141a480d71302059c19b89e5080e27a424183ef13e20fc443f803d1bee0e3c27b80b700de02742978541031e0844a3583870f0d02766c7865280df27644f889f50a7a14c4132406d800600b400681b5027e14ac25e806513da05c423f8499093a127c4f489e513b20d741a589f507fa0f542b3804715be236c06389a90bae16fc80391d322de0cec9484047801a06d46ee815d01ea27f406c804680cb003409f84bd271500b6016800d036a27841be838100ca260403780a3072e0e54036809c8147003409f852b001212f407b817080db06f41af837d072e0fd41ca806d09a901be0f0849918da0e5c1fa81d710fe256c036c06f016101961c0837d001a06d44f0802d03f63814685895b00da15f403283f303c101b6004800d036a510c6fb813f0a560bc425e845501ee21fc1548c6d00da02c2032c00d036a27a400494431bee05947028d0b12b607ec2b380250a5627f403286a905be26f4303810101c217942779053207e21640df824d0145024e00680091bba03ec39a80f880cb07ec702930308f215f2023c0cb137900b6006813f070212f41c0837d005a04fc0b883f500560aa463681d706b600246f18407086e03a405780fb008e1384188831d0636381413581a70942317c1308e8a808f0fd401581d706b60fcc0668de909d2111c0eb83f506b6135401583f315a206ac0c482610322011c1858ef6805b0df4006813f00121474039815d16da04842168de301a6118c24b813d1b020e8c0158163084204dc12081ab0b4a4c0c2634025801a04fc016809303be009405981e300ca0df42c083f302e22db425e4065812602cc0f18025005a003409f8377097a2db403240b3804a00b409f800d097a02cc5b6809081670094016813f001a024c0ef84bd06fa0224050c3f502e5009604981df005a003409f8009097a00941bb80a1011a022408e846502be0c44054cd8102410286016802506ee024c09f800d097a028420381df0a5600240f185810b060fcc0f08c051c061a84188831316e609242e981210aaa17c2012c52b005a04fc00684bd080e00241a58093015205c407b8461004a37e405980b50e8a06aa05ac02f022208b2059c02d027e003425e852b0012024c054817101ee02842038285001a06d4016813f097a101c00480930152380c0b8846504e2077c0128df902ba0df4050853d0aea0bd42cd85430a5603dc0d2802b02de02cc09e8272804b00b409f800d097a101c00480930152380c0b8846504e2118429580f706fa02840ef81b507aa1a7c01280b526ba150c073807f05ea03540168093027e003425e80a106fa00940ef80a902e2119423083d5016a4d74295800901ee101c14240e79b8a00ac14140b5862a08ac6e24025805a04fc00684bd080e002404980a91c061a7c1be817108c20f5423282710a5603dc05081df036a14f405a807f05ea00940c881ab01ab2f7c6f14025804a00340da91b323621a1c4fe40b58a7a00ac0d5819104c23b8a054c37d1c8a0f140f140a1827e125c0b880a100ca39140f140a1827e125c0b881df06ee07541f980890b02078a049c00d036a024c050837d0152125c63682a9016902a600681b5005a02841be89d913ea03546368c0505520fcc56881d713e2256c29880a922050356001802d012604fc00684bd036a260423184651b2a09c44fe89bd0bc2430c180929e814300340da802d012604fc25e840713ca00241a5844313020ec41bb94e301ae27744fe89d902e2380c19b8461092e45148c5919515a627d2049c00d036a2604016813f0a56) (ReplayFast.packedGroup 6 0x14434f89fd005a27a402a83750bca010458b89bc80ab000c0a18051001a1a7c00f81b513c2008c012805502b2017c873921b227e00f4a60852924b2479c388921927f204b4257921080bf27f454a8569014a27c202ac051001a1a7c0da801f13c2011c847815f05de2a52028c5dd001a06d400f89e1005a008c034852b001201544fe860700960bac02b80ef204e017c5838bdd014a21fc49c802900a1017e00681b50046007c02a89fd005a27a44f084f300d2260454a82dd2572215402cc7ab0156276202ac00d0d462f1454e401f805a008c006813f0a56007c02a94690c0e538c35182f309be05c424f806e80ab00340da802d13d2007c4de869f13fa179402c8023027e024400681b5137a011c0168025027e14ac004849f093603f420a8095212a420c25e805480b300340da801f13ea016445a8023027e017c089809080bf000c00681b5005a27a400f89bd0bc6011c012809520a648ac8474059800600340da802d13d226f42f18485008e0094004810301fa40fc92c8b48803f011c00681b5005a27a4011802500120164041807f05d6015c4c0887f0d4603bc10489fd204e1aa416e801f04da4b9c020828d127200a44fa837513520074283823b1d95007e00681b5005a27a4004805900ae03bc81384870046020c4c082eb0d4627f416e84f500fe21fc104804700d204fc2ee89d907d2007c04d86ed019e21343e3869108ba0fec25284bd13d90166006802d004604fc295800900b2017ca34804104d603ec24f809080bf00249da827080b300340da802d13d200246fb84f7008e008c03482d306220c4c18a82ed05d2055c4c0871f0e4e215c02c827101f6044c011813f012101664fe86a913d213dc0b2800d027e14ac2ee9469257215ac4f8935d065a017c49c82490cfe081c4d48c9d1a59015e138852b1b920bac2ff804104d5012e02b808c808f003409f804b008e12f41c0405785d20aca023c0d9001a06d4012804704b626f4138802d004604fc295809128d2010424f826b05d601b2025c0d9001a06d4012804704b626f4138802d004604fc2958009082a012c048849b28d1012e011813f00ad011e06c802d004604fc023804b00af0df405086dc809700b4004852b01b2011c20a800d036a27a4011813f012203dc24d902728d2037c13889bc808f008c016800d036a27a40049459027e14ac0f8806502e251a40208056805b00340da802d1302008c09f8bc513fa011c0b8804b13c201641fb80a713e202b42b481991271016600681b5009627840168981178a27f4011806900121b74043887f02b203fc07880a5005e24e4813805193e200742b4830d0a5e052a025c13f008e02440114047801a06d40168981178a27f4012800908fe126424b902713ea27641458047137a0b6401f804b01020d5c033887f005637dc647801f0356036c0c883cb1d41012e00681b500121264813802d13022f144fe8047137a0b6401f80230dba2c1c159831101520df2023c00d036a00b44c082e9009500b60118069001a06d400481df005a1cd43f089fd1bee011423f8499092e409c4fa828b008e09c406c80610b921c8a023c02d0046077c3f0804500960c44006800909321254042813f008d012e24a84990012012c5a2826a8097125424c800908d62d32023c463097a0dfc6c080d0805b00340da813f005a22d424c804b02e1011609f84df02e100b600681b5137a0b540ef8023027e0024081802d01f2056435189fd007e011c0b8403f81b2009400681b5027e11fc234846b08ca125424b84bd069627d44ec89ed0bc200fc028804521a247bc25791d480a3436490484af23f1011613e836506c60f2a01fc04522b60d948b3402d801a06d44de8025027e002401680db04b6097c6fb803f009605c424a846306960254619915a8097077c01180479c8a0f1c1fa8088807f3724011852b28b2012c23e402d85aa0094016904f03ca00fc816827d02d2040c0128009046e08ec0ce80d30bba2f3c200403f80064942016c44303d2000c00690912076409401e94c10a5241b493a81db18f24202011c00d036a0024023803f02ba409c6fb8073137a036c01181fb130208040f681e71cb5008e023800d036a0024813803f00d605746fb8073137a036c016813f13b214ac1e28171092e01444c0930329c6016401186011aa23a82028c00d036a01ac09f802d078a05c424a89e5092e07fc5e380470012409c01f815d1bee01cc4de80db13b2009403b847d09f2014412e8377208a0cdc4ee407793ea159c29585dd0c0215d44f8820b012501ce023800d036a0024813802d027e01ac4ec8491007e05746fb8735034609c42fb89fd130217744fa82dd09fa0a2c0398567078a4ae40b88853092a4bcc4f28611174616e441e80e3135101ce00681b5007e068c4c08271005a04fc03589d909e20dfc1a489dd097a101c0b3833713c901ae01f8047005a009400681b5001203a403b806b07f6014425183770692409c4f48df713ba01b44ec848709ee0f84051901f208a3e6c6c681e70132354c03940a3800600fc0518f9519ca406a051c003007a0ce49c1407389a21f42036c00900da409a035c03f005a011c1ae813f00ca05c4035806f034600341ea81b51302002481385dd0ace14ac03985ff13ea15d44f8820b13b2024e1f38531296101ce004804106d1)))) (q (q (ReplayFast.packedGroup 6 0x13c01840e19bfe3fc402590692652462a06fc1c7014d03760658013002e036e7b1814106920e6c5f340d780e2002a06acdf90696034e1c982fa81a30974611406f8b26364c03740cf83d20072066d18b244a012c83440cb807a0162063c00b1bfe01c48e2407f8026071403f401fa34e3d6400f8fe4818b01547c040c382a2353a05bc0b7018300f405040b7816e09a40608bc728b240140fb92111aa646aa060d1f501823ffc5bb83d3028247dc02186492332326c9e591f2818307dc8fc8d53233102de05b80c1178e51641349005032a079c00f94851efe1cfc39b873b0dd2496c9188baf241a0e8ca2a85ed07624744a4e8d7528cd01e61318078818302dc134800b216647dc8cc8bb329cd02de05b826923e1029e0538e12816f2f1c134920a816b005c9e2402784be009a059c01300b1025602380590d9e02540dc40af80be1d8a035c06b008d02b605e800a8157063c94140a9838e52a402340a78d9e011a052d27327b2494a051c195003902860f4808c8007000c0d8409b8006083204cc00327a1025600182208127000c0e1400980124c22046c003246502260018106810f000c630408580063ed2041c003214102060018c2a80ff000c95e407d800648da03cc003265501de0018b7480e7000c9d0406f80120772036c0031ce101ae0018cf480d3000c360406780061b12032c00324590186001852880bf000c94740078006001a02cc0032705015e001819528710156001925880a311440b6404b801249ba023c0030fe5011600187388087002429640418206188a01fc003270100b600194a0804f000c927402580124d22005c0090015008e00187ee804316dc1d7843308560eb4a02401f838a004c3be401d80064a8a006c25b01390026011800d036a04fc2958009003e007401280270d3a008408f8171005a27c42ba808d1b9211ac06280c0805b007c01180210b0a0892010c01d003e009c34e800d036a00942b3802300d214ac2bb81f313e200b40608041007e01f443f80431272008429a89d8804300340da8025003e008c0f9801d004e1a74295802d018201042bb89f1007e01f443f80690ace010c49c830d00422762021c1a9034e14bc0ba403f801a06d400f80270af6278401689e909e600944de8567004601a40048df705ae03840ab80590e4900b600681b5003e009c2bd89e10aee27c41ee801d004a26f42ee8567004601a400485f313ea09fc0168df709f6276417b83bd104900b60068027003e15ec5478cf2804f00340da8025137a00742ee801f0ace008c295800913fa181c30086a9004e0b64020898103e607d40b782af005a01f46bb808310fe409c4f0857d25760cb449c816b04fa21641098c84805b0094295801d0c02181c24b801f004604fc0164025803a177400f8567004601a400681b50012009417c8305007e27d402287350fc227f46fb802709fa260495c81f510a6215c393806101b209ac41982911272010c813403f803a00340da85f5007e27f2022c025003a007c00681b50a5618242ff804529c615d44c0820b13e1011600e801f0a5618242ff869d004a008c00681b5008a015c135808d051e15dc49c821513e1011600681b513c2007400f89e9090a17742b3802300d203640254025803a00340da802513fa1cd42fa89e913ea01146e480d9090a007400f85dd0ace008c034800d036a011c4f0804b93b213cc1a880ab182e117a023c01f07a6008a022c00d036a007401289fd0bea27d439a89e9090a008c00f869d027e0024022826b01f6011c08f8b6a808f00742ee801f0ace008c00681b50af615dc4f0808713e2162c1ee89390dee14cca574045801200340da8df7003a00944fe85f513ea1cd44f485dd003e159c011806904ee0a44147902700da24e402282db130215ec2bb89e113e20f7425b404589ee055c39187050fe9009600e85dd003e159c0118069004a00340da852b00121a143548027130207d401f89f50bfe1f846fb816509fa0b7c95c885310ae2134979872700c20364135827705220a343b89027135208f4394403f803a17dc342801f004604fc2958009007e106420a849b01220df40a783f30af900fe011801f001a04fc25e8b76804f1a1400f85570045007600f8023001a007435b84ff003a0bbc01380d902bd009e00681b5003a008c04189e100fa21fc1ef80690012009c1298b17035a409c020893913ea084c1234027801a06d400e80230106278403e86b713fa007c2b38069027e26f436e802702e2276401f89e909de514c055403f801a06d400e86b713fa0b6400480f1007e409a013c00d003a1adc0118083020a007a00ec00d036a00744fe8d95003e009c011401d803e008c00e802787a6023200ec009001a06d46fb802300d2009c02289bd04e2036403087230e0a1c9c16f86a902ca007c1748b3d03e609b497380f3063601041468939204e27d44d484930216030c99f801d12b6236c851887e808b00340da8685003e008c09f85e50bc227a44fa8497005b04240b840278006002400681b51bee0b7c27e801f0ace008c0348025027e4ae442b872700c2055406c8271137a036c12d824f116a43e424c803d008a085c0ef8027249624e40bb817904e9007e011800d036a002401689e9008e007c4f0835f00a21a7c4fe8055009626f408085e500f241f202ac00d036a) (q (ReplayFast.packedGroup 6 0x3484c8f290472005421e4045801a012c0298f2d007e3c72016c02d02f2011203bc34b01a60d22029c037016500361fd801300ee00c4029805b010201ec041804b001a021c9bf400d9a9e002c1d880712062046c22980ab0019020e0258088810337fc029407b87f601dc018801300965164040809701ae40c2029c3fb0062004c04180cb00f6014c025808b010e3c7a045c5ed0002004c0fb903f2272096c5a3407b8196020c1fd80310026014c0fb807a81070fec01880770026020c000809328b2022c2f6825b1aba4bd2049c01307f601dc025803101135164040408380ee00c40098083009651648194081a21e04a4819407780ee00c40408088812302c4a3140898026012c0438f96810300c4a48825b1aa6004c0fb804b207d01ee88c80151e9101de0188013011201dc03d800100ba01247df407b802600f48108753243e4a6c040405d80ba0c5a03bc01300ee02040098d5300f5022e0259032811300c400980d7221e012c8188bc7244a445a03dc07b178e07dc89f40819f7e2f1c7e3407b83ee449203bc013014200d401c8f0c8063004c03b91010062035c87e839d19420dfc1d8804b0946332c81740318026440403b801f1e7200c487e800b0bda44140e5807b1bea0354883407ba462088c93c4077803e004ca2c90fe80d3005402c40118022020200fc01f002644046ff804f81ae43f200fc01f00263eec79c90fd009e015e0e580a680634e240fc910b004a00c4884401f803e004c8808fbb1e72079c9c48cb50f761d4ca5e910503ee442c228876b2672106c0459108809f17b48824031802a4e240a3401f8026007c87f865d21f9007e0099101007a004c87f814100b200541ae94bf1e8d004e134807b0026015c02d801f009e01a400b800f009600c47778ea9032e4afa018c01300ae013c00f805b00f601a400b804b001600c46a7941b07a648948e8406980d201dc21c834a80ef01dc04291d3004a4752034c079011201dc042806880f709a40098057003e013c048800f00f50246048803d00b601e4770819300be1cfca3791ab032e4632048c07b011300f4040c3650172324437c407b80b63b8403cc11b296901be13184570139016e02d8091055212e2034ceff004a3c0202bc2690026007c02b8dff00de005c7f9932900d101be0fb8077010a05049094031873a32842f684b91b5605c41f8803080d3012c8354057803e004c6ff805726760aac8c64057803e013c00b800b017a4e440fb8fe500f246b2029c20503f1007e00f8021807a025200fc013009e0084697804f0042004c00f804b0462005c0078edd1a9e07dc1e991950102464a010c0131bfe012c06b9056803f004c6ff8013009e007c11880210462005c09881f70d9e1bac01e8ffb028a079c03d8baf076251548f04021802e114c0728fe0803f007c00b80208093079c04640218096415a00fc07303f207dc02590648027007c00980210bda07dc63c8f831eb203447be4021809e007c00981f70bda012c0108f5f1f1a12c4611402183f21d9461680c28027007c02b81f7004217b40e280350026017c03487330ea61b7c0298049010a51e4907406383d2022202bc01f009e004c01a87cf03f207dc00980350f9e1eec81087530bda012c02b809728f2422a029c3490696002c1c18053011e529a00fc01f00c6024c0378f551eca12ec1558b77017e3dac9128f2080df018c049804f007a005c0378f5900ee02147c080251f05024e031804f01ae3d540258f21010f096c2298bbf046901be25d85b70a72026c1c04063809e004c01a9318809346a40248ee080af0d2c025841b1bd6419200fc03d00c6007c02b80951e21015e01e801300be004c39987f11fce015c03b8025201d007e031803d298601bc05181e7010e02dc0ca94850e761cf4918924d03ce00f404980dd18f2007a05bc0c90b6602da051c03d010e3d547b28d5309763dbca4880bd255a096c2388f2080df018c01e94c3009e028c0f3807f019a521439e8741249a01bc0fb80da81bb06cc0bd823281b73d7c0a092551f21033604a8f5a814700f40f3808701463d9a043c1e7002607140438753036502de05b8f7a8193080c7c340b7897633c2037c7bb27621daa031d4c3016e03240fb80631e223c6c12e884f18463c640378f1680c7530c05b80c903ee004c0668c7900c50336009837281933c4c7f08013010a01dc7fd80251ff102de05b80c900fe07dc0668021869200841a540cd9f06354c7ac40c9816e07dc027807f06920e6c0618d5301be3e32061c0511ebd02dea61807f1eaa354c0fb8f6e80df0e6c0374021872613741cd84bb0041026e1c183b1250a50bc5f6407988ae01e2031cfe5010a402202bcfe7010a4042027c04f28b202dc02780cd062e018c00b800f0192015c95b8ef101363a4a02bcbc728b6030c6ff80571fee479c6a9919280af015c8ee884f231d03260078017062e2f1c610945902ba07ec6ff80db1dea032474940db862e308428e8bc706ba516c24c8497008600bc0be8271034a04d41d186490c8619342b182f503a101761ce805c81870f4406140cd809e018ca2c8bc70cba004c00b8f131ed6032606780c782ee029a031c373016d013e0658013002e02dc02780db008616bc6ff80cd2316471c06393cb039a470a027c0cb002e038406e4031873a0d1c9ad80630192) (ReplayFast.packedGroup 5 0x37e41c1802f207a00a478f402b809640cc01f90fe8033449c0179040800702b400c40018002000a012c02b1f76011c3b2802b004a3f047dc8009185a3f2a012c02b004a3ef47dc8fbb29aa012c7cb402580563ee4006802b1f7200c47df8049004a3f2c7dd84510bda09743d980911e1901260158fc91f9a3eec01580231b76100a018c02b1f722f1c7e380652462487c7d4402b8092016c018802b01ae43aa018c0490062016e01590ee806300ac01892b71e6d00c602386cf0bda00c2024c0090076012487490f9008e1d94a14902d017e002a02bce5106ba383c275404f815a013c880404581524642020c01f223500c601890f2806f18cc052401f801602f4005801f006e445c038912a806f002c01b807122024e645a990ee806f007c00580bb206243f45a990ea806300dc9d7401f803e43d40209106803f007c0119273009640b463c812721dd007e018801e808300fc025903a80632d4c0f4808d001600f4920402da1fe00b40059279005f018493a8453177649ea016c0ad220100ae03292312539007e06090968037006c00f4029839601b200fc0af185900765f09044803709740164015a4a6019a009c45108a641c2008c1e7018e0072006c269002a004c0068dff222242740068013002a006c02d80791d8600f4a2c8011223500560068013213a004c006801500ee444200ac0290026003479f8015010a007a014c013001a00c484e401b8036004c0068fc11aa6007e0fb912e8037004c006801f2139004e00d8013001a002c01f9022803700a4009800d005612ec155853907024e2ca4b9445005e42e400d834a805f42ec1d8838306a63ac40fb90c30eda01bc3c5818f005e1bec020402b8026003485e402984d2004c0068fb1001a004c01490bd007600ac00b804300be16cc39f8b5f21bd00ae6ff90c88053004c00682691f6201fc798400f8326003c0018058801b011400680290056426c06b9099073a32841bf83b10096128c665901880570034014804500ba035c84c4029808a37fc00680450056015c06b805b009600a405a8eb30326033c86681cd2196071c00180988053407c229809f1a9e0ec41e98d7b219a1e243c781e90ffe1d0428c92490ae64f340c7824b0d0a4344302802880af00ac00680d728b2431a015c045001a01a40008017016a3ebc025901f0056114c5e093cf03ee4342015d0c700ae0c5c0f7811b005600bc047818f26d22d3a034c00d00d6035c7d74057a18e2f1c866404580ae011400680692132002c920807b88a605b2034c00d008a3ca401b806880af0114006805728b2426a02bc07b008a00347d48f290bda015c84f407b808a))) (q (ReplayFast.packedGroup 4 0x1d9461694c3206a002481f400580e2415c822800d20e601940308023095e4aa493a8005002618ec31c906f0b5a00da00bd14900e2451200ac001228d000e001801f1fa1000e0158fd3002a3f540128fdf00f63e64011927300c23eac71b841b192e49f41a68f0f00060e6403a80171bc5009600f8fd103ee0092015c057004b19747ee8fd3002a01447ea401f802a035c7ea4015802a009200bc10f1d1d005602185b11f9e01547ed400fa2c201f4856400380063eac0198f2a800700d410c4001802a035c0078015002e00040568bc72356018c7ac800b000601aca3e8fe4801f00640274001802a00b4000801f2981000600a802d0056003c0238017298201cc000818f27563ac2015c015005a011c00b805300e63cb200fc03b007a3eb200ac015004a006400f8fe0802b005400c802b007a42e2015c053008a3d540e680a12325005600c90fc800f001c3dd8e37095e106c00a401380261012014c0712045006600680ad0bda006200fc03b003d006632e80190696012c6ff9353083600a40158053018a3d62015c07b00a649b479384af1e3900a60298be6803f004402c4019804a00642f6865d005a44a4025911f2072007c0c0924280334d4c32e8019004a44b48988041032e37e479f83830051006632e802500960064015801f032e) (q (ReplayFast.packedGroup 3 0x42ac006800122b6001406c8bc703ee51640da800302ce07ec0ae85ee801f1974006c0110012003487685ed001d0046004800d000e01c48a940018002009c002400d800e00bc00240098012000600280070002197403d80148003001c1fd8001002d001e05e8011000e003401093d4802343bc006c007001300fc002400780024522002c0bb000e40b400380050bda413403e93fa800f0064002c007000a407a003c029000b0014003807100120134a734007800a41a4a2c9057208a0034839903100aa41bc056906b1f3600e400d90710b5a00440034009815a416a002c005008e00740394005800a4e44002941b008e) (ReplayFast.packedGroup 0 0x16003c004800700e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37172 : (runProg 6 (evenMask 217) (s37172,get4 s37172 0) p37172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h50 h51 h53 h57 h66 h67 h69 h74 h77 h82 h83 h85 h89 h100 h101 h111 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s37172 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3822,Z7139,(R u1 Z4 1)⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z4554 u100 100),Z7785,(R (R Z1200 u83 83) u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5384,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z3047 u115 115),(R Z6494 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z336,(R Z4010 u100 100),Z7379,Z336⟩,⟨(R u32 Z1424 32),Z4719,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),(R Z5657 u29 29),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3208,(R Z6717 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z564 u67 67),Z4206,(R (R Z7515 u82 82) u89 89),(R Z564 u67 67)⟩,⟨(R u32 Z1633 32),Z4972,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2457 48),Z5847,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3432,Z6867,Z3432,Z3432⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z4378 u29 29),(R Z7628 u83 83),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z5153 u100 100),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6166,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3639,Z7019,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z160,Z3855,(R Z7298 u77 77),Z160⟩,⟨(R u96 Z1238 96),Z4594,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2144,Z5414,Z2144,Z2144⟩,⟨Z3092,Z6542,Z3092,Z3092⟩⟩,⟨⟨Z382,Z4046,(R (R Z7407 u77 77) u82 82),Z382⟩,⟨Z1463,(R Z4758 u100 100),Z1463,Z1463⟩,⟨(R Z2292 u100 100),(R (R Z5708 u29 29) u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R Z3260 u111 111),(R Z6766 u83 83),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z622,Z4238,(R Z7535 u82 82),Z622⟩,⟨(R u96 Z1651 96),(R Z5015 u100 100),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),(R Z5986 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3462,Z6922,Z3462,Z3462⟩⟩,⟨⟨Z1015,Z4415,(R Z7702 u89 89),Z1015⟩,⟨(R u101 Z1959 101),Z5208,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2882,Z6284,Z2882,Z2882⟩,⟨Z3675,Z7064,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z249,Z3874,(R Z7319 u82 82),Z249⟩,⟨(R Z1330 u10 10),Z4639,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2183,Z5475,Z2183,Z2183⟩,⟨Z3135,Z6584,Z3135,Z3135⟩⟩,⟨⟨(R u74 Z486 74),Z4098,(R (R Z7440 u77 77) u89 89),(R u74 Z486 74)⟩,⟨(R u96 Z1548 96),(R Z4816 u100 100),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R Z5744 u29 29),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3321,(R Z6797 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z721 u77 77),Z4282,(R Z7563 u82 82),(R Z721 u77 77)⟩,⟨(R Z1735 u50 50),(R Z5062 u29 29),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R Z6058 u89 89),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3506,(R Z6953 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u21 Z1099 21),(R Z4474 u100 100),Z7735,(R u21 Z1099 21)⟩,⟨(R Z2003 u37 37),(R Z5261 u29 29),(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨Z2965,(R Z6334 u77 77),Z2965,Z2965⟩,⟨Z3710,(R Z7088 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3927,(R Z7349 u89 89),(R (R Z295 u66 66) u69 69)⟩,⟨Z1378,Z4679,Z1378,Z1378⟩,⟨Z2217,(R Z5541 u29 29),Z2217,Z2217⟩,⟨Z3167,Z6664,Z3167,Z3167⟩⟩,⟨⟨Z531,(R Z4151 u100 100),(R Z7477 u77 77),Z531⟩,⟨(R u96 Z1599 96),Z4899,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R Z5772 u100 100),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,(R Z6832 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R Z4331 u100 100),(R Z7600 u83 83),(R (R Z774 u77 77) u111 111)⟩,⟨Z1820,(R Z5104 u29 29),Z1820,Z1820⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6126 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3559,(R Z6991 u89 89),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1149 21),(R Z4522 u29 29),Z7761,(R u21 Z1149 21)⟩,⟨(R u48 Z2041 48),Z5343,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R Z6388 u82 82),Z3006,Z3006⟩,⟨Z3761,(R Z7118 u89 89),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,Z7156,(R u65 Z31 65)⟩,⟨(R u32 Z1209 32),(R Z4563 u100 100),Z7796,(R u32 Z1209 32)⟩,⟨Z2115,Z5395,Z2115,Z2115⟩,⟨Z3052,(R Z6512 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4019,Z7388,(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z4730,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R Z5665 u100 100),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3225,Z6726,Z3225,Z3225⟩⟩,⟨⟨(R Z588 u10 10),(R Z4214 u100 100),(R (R Z7519 u82 82) u89 89),(R Z588 u10 10)⟩,⟨(R u32 Z1638 32),Z4984,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2462 48),Z5869,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,Z6872,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4387,(R Z7632 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1943,Z5163,Z1943,Z1943⟩,⟨Z2843,(R Z6250 u89 89),Z2843,Z2843⟩,⟨Z3645,Z7027,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3860,(R Z7305 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z4607,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u10 10),Z5439,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3100,Z6550,Z3100,Z3100⟩⟩,⟨⟨Z389,Z4055,(R (R (R Z7412 u77 77) u83 83) u89 89),Z389⟩,⟨(R (R Z1516 u77 77) u85 85),Z4770,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2305,(R (R Z5714 u29 29) u100 100),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6772,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z641 u9 9) u29 29),Z4246,(R Z7547 u82 82),(R (R Z641 u9 9) u29 29)⟩,⟨(R u96 Z1655 96),Z5029,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6006,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3467,(R (R Z6932 u77 77) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z4426 u29 29),(R Z7713 u89 89),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1966,Z5223,Z1966,Z1966⟩,⟨Z2891,Z6290,Z2891,Z2891⟩,⟨Z3683,(R (R Z7068 u77 77) u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z262,Z3878,(R Z7325 u83 83),Z262⟩,⟨(R (R Z1355 u82 82) u89 89),Z4647,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2198,Z5489,Z2198,Z2198⟩,⟨Z3143,Z6599,Z3143,Z3143⟩⟩,⟨⟨(R u74 Z498 74),Z4114,(R Z7446 u77 77),(R u74 Z498 74)⟩,⟨(R u96 Z1558 96),(R Z4850 u29 29),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z5748 u29 29),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3325,(R Z6803 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z737,Z4299,(R (R Z7581 u83 83) u89 89),Z737⟩,⟨(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),Z5066,(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1761 u66 66) u97 97) u100 100) u114 114)⟩,⟨Z2748,Z6074,Z2748,Z2748⟩,⟨Z3515,(R Z6957 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u21 Z1104 21),Z4490,Z7739,(R u21 Z1104 21)⟩,⟨Z2009,(R Z5265 u29 29),Z2009,Z2009⟩,⟨Z2979,(R Z6346 u77 77),Z2979,Z2979⟩,⟨Z3718,(R Z7092 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z300,Z3971,Z7353,Z300⟩,⟨Z1405,Z4690,Z1405,Z1405⟩,⟨Z2224,Z5582,Z2224,Z2224⟩,⟨Z3181,Z6676,Z3181,Z3181⟩⟩,⟨⟨(R Z537 u3 3),Z4166,(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z537 u3 3)⟩,⟨(R u96 Z1603 96),Z4921,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2399,(R Z5785 u100 100),Z2399,Z2399⟩,⟨Z3388,(R Z6837 u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4342,(R Z7604 u83 83),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,(R Z5139 u29 29),Z1828,Z1828⟩,⟨Z2795,Z6134,Z2795,Z2795⟩,⟨Z3566,Z6996,Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1161 21),(R Z4530 u29 29),Z7765,(R u21 Z1161 21)⟩,⟨(R u48 Z2048 48),Z5357,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6398 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3765,(R Z7123 u89 89),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3830,Z7161,(R u1 Z39 1)⟩,⟨(R u32 Z1216 32),(R Z4574 u100 100),Z7828,(R u32 Z1216 32)⟩,⟨(R Z2130 u97 97),Z5402,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3075,(R Z6524 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z354,Z4030,Z7394,Z354⟩,⟨(R u96 Z1445 96),(R Z4741 u100 100),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z5669 u100 100),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3234,(R Z6737 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u74 Z594 74),Z4222,(R Z7524 u82 82),(R u74 Z594 74)⟩,⟨(R u96 Z1643 96),(R Z5003 u29 29),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2469 48),Z5954,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3447,(R Z6890 u89 89),Z3447,Z3447⟩⟩,⟨⟨Z990,Z4395,(R Z7692 u89 89),Z990⟩,⟨Z1950,Z5176,Z1950,Z1950⟩,⟨Z2866,Z6265,Z2866,Z2866⟩,⟨Z3652,Z7034,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3864,(R Z7310 u82 82),(R (R Z192 u67 67) u100 100)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4619,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2169 74),Z5449,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3105,Z6565,Z3105,Z3105⟩⟩,⟨⟨Z398,Z4070,(R (R Z7419 u77 77) u83 83),Z398⟩,⟨(R u32 Z1530 32),Z4778,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2316 u37 37),(R Z5720 u29 29),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6782 u77 77) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z679,Z4254,(R Z7551 u82 82),Z679⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5040,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z6026,Z2645,Z2645⟩,⟨Z3493,(R Z6939 u77 77),Z3493,Z3493⟩⟩,⟨⟨(R u21 Z1045 21),Z4442,(R Z7719 u89 89),(R u21 Z1045 21)⟩,⟨Z1977,(R Z5236 u29 29),Z1977,Z1977⟩,⟨(R u113 Z2927 113),(R Z6310 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3697,(R Z7075 u77 77),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z269,Z3882,(R Z7329 u83 83),Z269⟩,⟨Z1368,Z4659,Z1368,Z1368⟩,⟨Z2203,Z5503,Z2203,Z2203⟩,⟨(R Z3153 u117 117),Z6638,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4123,(R Z7451 u77 77),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1570,(R Z4857 u29 29),Z1570,Z1570⟩,⟨(R u48 Z2363 48),(R Z5752 u29 29),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3331,(R Z6809 u83 83),Z3331,Z3331⟩⟩,⟨⟨Z743,Z4310,(R (R Z7587 u83 83) u89 89),Z743⟩,⟨Z1770,Z5072,Z1770,Z1770⟩,⟨(R (R Z2757 u50 50) u53 53),Z6094,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3522,(R Z6967 u83 83),Z3522,Z3522⟩⟩,⟨⟨Z1141,Z4506,Z7750,Z1141⟩,⟨(R u101 Z2016 101),(R Z5270 u100 100),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2991,(R (R Z6360 u82 82) u89 89),Z2991,Z2991⟩,⟨Z3724,(R Z7097 u83 83),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z315,Z3982,Z7360,Z315⟩,⟨(R (R Z1410 u83 83) u89 89),Z4698,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2231,(R (R Z5598 u29 29) u100 100),Z2231,Z2231⟩,⟨Z3190,Z6688,Z3190,Z3190⟩⟩,⟨⟨Z545,Z4179,(R (R Z7495 u82 82) u83 83),Z545⟩,⟨(R u96 Z1607 96),Z4940,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),Z5811,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,Z6842,Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4355,(R Z7616 u83 83),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1841,(R Z5143 u29 29),Z1841,Z1841⟩,⟨(R (R Z2810 u51 51) u53 53),Z6149,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3614,Z7000,Z3614,Z3614⟩⟩,⟨⟨Z1173,(R Z4538 u29 29),Z7776,Z1173⟩,⟨(R u112 Z2065 112),(R Z5368 u29 29),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3029,(R Z6414 u83 83),Z3029,Z3029⟩,⟨Z3773,Z7128,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3848,(R (R Z7293 u77 77) u82 82),Z141⟩,⟨(R u96 Z1229 96),(R Z4582 u100 100),Z7849,(R u96 Z1229 96)⟩,⟨(R Z2135 u97 97),Z5406,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3081,Z6533,Z3081,Z3081⟩⟩,⟨⟨Z377,Z4038,(R (R Z7401 u77 77) u82 82),Z377⟩,⟨(R u96 Z1452 96),Z4749,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),Z5702,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3250,Z6743,Z3250,Z3250⟩⟩,⟨⟨(R u74 Z605 74),Z4230,(R Z7529 u82 82),(R u74 Z605 74)⟩,⟨(R u96 Z1647 96),(R Z5010 u29 29),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R Z5973 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3455,Z6897,Z3455,Z3455⟩⟩,⟨⟨Z999,Z4403,(R Z7698 u89 89),Z999⟩,⟨(R u101 Z1955 101),Z5188,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2872,Z6274,Z2872,Z2872⟩,⟨Z3658,(R Z7055 u83 83),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3870,(R Z7315 u82 82),(R u1 Z205 1)⟩,⟨Z1309,Z4631,Z1309,Z1309⟩,⟨(R u74 Z2177 74),(R Z5459 u29 29),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),Z6574,(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z405,Z4086,(R (R Z7434 u77 77) u89 89),Z405⟩,⟨(R u32 Z1534 32),Z4797,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2329 101),(R Z5737 u29 29),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3317,(R Z6791 u77 77),Z3317,Z3317⟩⟩,⟨⟨Z695,(R Z4270 u29 29),(R Z7559 u82 82),Z695⟩,⟨Z1725,Z5057,Z1725,Z1725⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6042 u77 77),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3500,(R (R Z6948 u82 82) u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),Z4462,(R Z7728 u89 89),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,⟨(R Z1999 u37 37),Z5257,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2946,(R Z6324 u77 77),Z2946,Z2946⟩,⟨Z3704,(R (R Z7082 u82 82) u83 83),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z288,Z3886,(R Z7344 u89 89),Z288⟩,⟨Z1373,Z4670,Z1373,Z1373⟩,⟨Z2210,(R Z5537 u29 29),Z2210,Z2210⟩,⟨Z3158,Z6648,Z3158,Z3158⟩⟩,⟨⟨Z512,Z4142,(R Z7459 u77 77),Z512⟩,⟨(R u32 Z1579 32),(R Z4862 u100 100),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),(R Z5761 u100 100),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3339,(R Z6815 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z767,Z4322,(R Z7593 u83 83),Z767⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z5081,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨Z2776,(R Z6109 u77 77),Z2776,Z2776⟩,⟨Z3542,(R Z6985 u89 89),Z3542,Z3542⟩⟩,⟨⟨(R Z1145 u85 85),(R (R Z4514 u29 29) u100 100),Z7754,(R Z1145 u85 85)⟩,⟨(R u48 Z2032 48),Z5286,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2997 u114 114),(R Z6380 u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3756,(R Z7103 u83 83),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3994,Z7365,(R Z323 u3 3)⟩,⟨(R u32 Z1414 32),Z4711,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2238 u111 111),Z5647,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3202,Z6701,Z3202,Z3202⟩⟩,⟨⟨(R Z559 u67 67),Z4194,(R (R Z7499 u82 82) u83 83),(R Z559 u67 67)⟩,⟨(R u32 Z1629 32),(R Z4955 u29 29),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),Z5816,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3424,Z6852,Z3424,Z3424⟩⟩,⟨⟨Z897,Z4366,(R Z7622 u83 83),Z897⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R Z5147 u29 29),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2823,Z6154,Z2823,Z2823⟩,⟨Z3618,Z7006,Z3618,Z3618⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z4546 u29 29),Z7780,(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2079 u100 100),(R Z5380 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3037,(R Z6432 u83 83),Z3037,Z3037⟩,⟨Z3813,Z7134,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7143,(R u1 Z7 1)⟩,⟨Z1201,(R Z4558 u100 100),Z7787,Z1201⟩,⟨(R (R Z2108 u9 9) u57 57),Z5385,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z3049 u115 115),(R Z6498 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z346,(R Z4011 u100 100),Z7381,Z346⟩,⟨(R u32 Z1425 32),Z4722,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z5658 u29 29),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3210,(R Z6718 u83 83),Z3210,Z3210⟩⟩,⟨⟨Z565,Z4207,(R (R Z7516 u82 82) u89 89),Z565⟩,⟨(R u32 Z1634 32),Z4979,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2458 48),Z5848,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,Z6869,Z3433,Z3433⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z4379 u29 29),(R Z7629 u83 83),(R (R Z908 u17 17) u50 50)⟩,⟨Z1924,(R Z5155 u100 100),Z1924,Z1924⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6238 u82 82),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3641,Z7020,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z161,Z3856,(R Z7300 u77 77),Z161⟩,⟨(R u96 Z1241 96),Z4598,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2157,Z5416,Z2157,Z2157⟩,⟨Z3093,Z6543,Z3093,Z3093⟩⟩,⟨⟨Z383,Z4047,(R (R Z7408 u77 77) u82 82),Z383⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4762,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2295,(R (R Z5711 u29 29) u100 100),Z2295,Z2295⟩,⟨(R Z3261 u111 111),(R Z6768 u89 89),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z627,Z4239,(R Z7536 u82 82),Z627⟩,⟨(R u96 Z1652 96),(R Z5016 u100 100),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),Z5990,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3463,Z6927,Z3463,Z3463⟩⟩,⟨⟨Z1034,Z4418,(R Z7703 u89 89),Z1034⟩,⟨(R u101 Z1960 101),(R Z5211 u29 29),(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z2885,Z6285,Z2885,Z2885⟩,⟨Z3679,Z7065,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z258,Z3875,(R (R Z7321 u83 83) u89 89),Z258⟩,⟨(R Z1333 u10 10),Z4642,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2189,Z5478,Z2189,Z2189⟩,⟨Z3137,Z6586,Z3137,Z3137⟩⟩,⟨⟨(R u74 Z488 74),Z4106,(R (R Z7442 u77 77) u89 89),(R u74 Z488 74)⟩,⟨(R u96 Z1549 96),Z4819,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R Z5745 u29 29),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3322,(R Z6799 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z724,Z4286,(R Z7565 u82 82),Z724⟩,⟨(R Z1736 u50 50),(R Z5063 u100 100),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),Z6062,(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3508,(R Z6954 u82 82),Z3508,Z3508⟩⟩,⟨⟨(R u21 Z1100 21),Z4478,Z7736,(R u21 Z1100 21)⟩,⟨(R u101 Z2004 101),(R Z5262 u29 29),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6336 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3712,(R Z7089 u82 82),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z3931 u29 29),(R Z7350 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨Z1380,Z4682,Z1380,Z1380⟩,⟨Z2218,(R Z5543 u100 100),Z2218,Z2218⟩,⟨Z3176,Z6665,Z3176,Z3176⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4154,(R Z7480 u77 77),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z4904,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),(R Z5775 u100 100),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,(R Z6833 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z777,Z4334,(R Z7601 u83 83),Z777⟩,⟨Z1821,(R Z5127 u29 29),Z1821,Z1821⟩,⟨(R (R Z2785 u114 114) u117 117),Z6129,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3560,Z6992,Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1151 21),(R Z4523 u29 29),Z7762,(R u21 Z1151 21)⟩,⟨(R u48 Z2044 48),Z5347,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R Z6390 u82 82),Z3009,Z3009⟩,⟨Z3762,(R Z7119 u89 89),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3827,Z7158,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R u32 Z1210 32),(R Z4566 u100 100),Z7819,(R u32 Z1210 32)⟩,⟨Z2121,Z5397,Z2121,Z2121⟩,⟨Z3054,(R Z6516 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R Z351 u67 67),Z4022,Z7390,(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),Z4731,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R Z5666 u100 100),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3228,Z6732,Z3228,Z3228⟩⟩,⟨⟨Z590,(R Z4215 u100 100),(R (R Z7520 u82 82) u89 89),Z590⟩,⟨(R u32 Z1639 32),Z4995,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2464 48),(R Z5895 u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3439,Z6878,Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4390,(R Z7688 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1945 u37 37),Z5168,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2861,Z6254,Z2861,Z2861⟩,⟨Z3647,Z7028,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3861,(R Z7306 u77 77),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u96 Z1247 96),Z4610,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2164,Z5440,Z2164,Z2164⟩,⟨Z3101,Z6552,Z3101,Z3101⟩⟩,⟨⟨Z391,Z4058,(R (R Z7413 u77 77) u83 83),Z391⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z4773 u29 29),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2308,(R (R Z5715 u29 29) u100 100),Z2308,Z2308⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6773,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z643 u9 9) u29 29),Z4247,(R Z7548 u82 82),(R (R Z643 u9 9) u29 29)⟩,⟨(R u96 Z1656 96),Z5032,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2519 113),Z6014,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,(R (R Z6933 u77 77) u83 83),Z3488,Z3488⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z4430 u100 100),(R Z7714 u89 89),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1969,(R Z5224 u29 29),Z1969,Z1969⟩,⟨Z2892,(R (R Z6294 u77 77) u82 82),Z2892,Z2892⟩,⟨Z3684,(R (R Z7069 u77 77) u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z263,Z3879,(R Z7326 u83 83),Z263⟩,⟨Z1360,Z4650,Z1360,Z1360⟩,⟨Z2199,Z5494,Z2199,Z2199⟩,⟨Z3147,Z6600,Z3147,Z3147⟩⟩,⟨⟨(R u74 Z501 74),Z4118,(R Z7448 u77 77),(R u74 Z501 74)⟩,⟨(R u96 Z1559 96),(R Z4852 u29 29),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z5749 u29 29),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3326,(R Z6804 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z738,Z4302,(R (R Z7582 u83 83) u89 89),Z738⟩,⟨(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),Z5067,(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114)⟩,⟨Z2749,Z6076,Z2749,Z2749⟩,⟨Z3517,(R Z6962 u83 83),Z3517,Z3517⟩⟩,⟨⟨(R u21 Z1105 21),Z4494,Z7740,(R u21 Z1105 21)⟩,⟨Z2010,(R Z5266 u29 29),Z2010,Z2010⟩,⟨Z2984,(R (R Z6350 u82 82) u83 83),Z2984,Z2984⟩,⟨Z3719,(R Z7093 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z308,Z3974,Z7355,Z308⟩,⟨(R (R Z1407 u83 83) u89 89),Z4691,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2225,Z5583,Z2225,Z2225⟩,⟨Z3182,Z6680,Z3182,Z3182⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4170,(R (R Z7491 u82 82) u83 83),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R Z4926 u29 29),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),(R Z5787 u100 100),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3390,(R Z6838 u89 89),Z3390,Z3390⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4346,(R Z7613 u83 83),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,(R Z5140 u29 29),Z1834,Z1834⟩,⟨Z2796,Z6136,Z2796,Z2796⟩,⟨Z3569,Z6997,Z3569,Z3569⟩⟩,⟨⟨(R u21 Z1163 21),(R Z4531 u29 29),Z7766,(R u21 Z1163 21)⟩,⟨(R u48 Z2050 48),Z5359,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6400 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3767,(R Z7124 u89 89),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3831,Z7163,(R u1 Z41 1)⟩,⟨(R u32 Z1218 32),(R Z4575 u100 100),Z7830,(R u32 Z1218 32)⟩,⟨(R Z2131 u97 97),Z5403,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3077,(R Z6525 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z360,Z4031,Z7395,Z360⟩,⟨(R u96 Z1446 96),Z4743,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),(R Z5671 u100 100),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3235,Z6738,Z3235,Z3235⟩⟩,⟨⟨(R u74 Z595 74),Z4223,(R Z7525 u82 82),(R u74 Z595 74)⟩,⟨(R u96 Z1644 96),(R Z5005 u29 29),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z5955,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,Z6891,Z3451,Z3451⟩⟩,⟨⟨Z992,Z4398,(R Z7693 u89 89),Z992⟩,⟨(R u101 Z1951 101),Z5178,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2867,Z6266,Z2867,Z2867⟩,⟨Z3653,Z7035,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3866,(R Z7311 u82 82),(R u1 Z195 1)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z4622,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2170,Z5453,Z2170,Z2170⟩,⟨Z3108,Z6566,Z3108,Z3108⟩⟩,⟨⟨Z401,Z4074,(R (R Z7420 u77 77) u83 83),Z401⟩,⟨(R u32 Z1531 32),(R Z4789 u100 100),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2319 u37 37),(R Z5724 u29 29),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6783 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z680,Z4258,(R Z7552 u82 82),Z680⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5043,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2646,Z6029,Z2646,Z2646⟩,⟨Z3495,(R Z6941 u77 77),Z3495,Z3495⟩⟩,⟨⟨(R (R u21 (R Z1063 u17 17) 21) u29 29),Z4446,(R Z7721 u89 89),(R (R u21 (R Z1063 u17 17) 21) u29 29)⟩,⟨Z1995,(R Z5247 u29 29),Z1995,Z1995⟩,⟨(R u113 Z2930 113),(R Z6313 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3699,(R Z7078 u77 77),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z270,Z3883,(R Z7330 u83 83),Z270⟩,⟨Z1370,Z4662,Z1370,Z1370⟩,⟨Z2204,Z5524,Z2204,Z2204⟩,⟨(R Z3155 u117 117),Z6640,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4126,(R Z7452 u77 77),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1572,(R Z4858 u29 29),Z1572,Z1572⟩,⟨(R u48 Z2364 48),(R Z5757 u100 100),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3333,(R Z6812 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z747,Z4311,(R Z7588 u83 83),Z747⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z5077 u29 29),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6100,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3524,(R Z6969 u83 83),Z3524,Z3524⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4507,Z7751,(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z2019 101),(R Z5271 u100 100),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R Z2993 u114 114),(R Z6362 u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3733,(R Z7098 u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z320,Z3983,Z7361,Z320⟩,⟨(R Z1411 u83 83),Z4702,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2235,(R Z5602 u29 29),Z2235,Z2235⟩,⟨Z3191,Z6692,Z3191,Z3191⟩⟩,⟨⟨Z548,Z4182,(R (R Z7496 u82 82) u83 83),Z548⟩,⟨(R u96 Z1608 96),Z4945,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),Z5813,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3395,Z6843,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4358,(R Z7618 u83 83),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1843,(R Z5144 u29 29),Z1843,Z1843⟩,⟨(R (R Z2813 u51 51) u53 53),Z6150,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3615,Z7002,Z3615,Z3615⟩⟩,⟨⟨Z1184,(R Z4539 u29 29),Z7777,Z1184⟩,⟨(R u112 Z2070 112),(R Z5374 u100 100),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3031,(R Z6422 u83 83),Z3031,Z3031⟩,⟨Z3774,Z7130,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3852,(R (R Z7294 u77 77) u83 83),Z152⟩,⟨(R u96 Z1232 96),(R Z4583 u100 100),Z7851,(R u96 Z1232 96)⟩,⟨Z2136,Z5407,Z2136,Z2136⟩,⟨Z3082,Z6534,Z3082,Z3082⟩⟩,⟨⟨Z378,Z4039,(R (R Z7402 u77 77) u82 82),Z378⟩,⟨(R u96 Z1456 96),Z4751,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z5704,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3252,Z6745,Z3252,Z3252⟩⟩,⟨⟨(R u74 Z606 74),Z4231,(R Z7532 u82 82),(R u74 Z606 74)⟩,⟨(R u96 Z1648 96),(R Z5011 u29 29),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R Z5974 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3456,Z6899,Z3456,Z3456⟩⟩,⟨⟨Z1005,Z4406,(R Z7699 u89 89),Z1005⟩,⟨(R u101 Z1956 101),Z5196,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2873,Z6278,Z2873,Z2873⟩,⟨Z3660,Z7058,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3871,(R Z7316 u82 82),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1312,Z4634,Z1312,Z1312⟩,⟨(R u74 Z2178 74),(R Z5462 u29 29),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),Z6576,(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4090,(R (R Z7435 u77 77) u89 89),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1535 32),Z4799,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u101 Z2338 101),(R Z5738 u29 29),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3318,(R (R Z6793 u82 82) u83 83),Z3318,Z3318⟩⟩,⟨⟨(R Z697 u10 10),(R Z4274 u100 100),(R Z7560 u82 82),(R Z697 u10 10)⟩,⟨Z1727,Z5058,Z1727,Z1727⟩,⟨Z2672,(R Z6046 u82 82),Z2672,Z2672⟩,⟨Z3501,(R Z6949 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),Z4466,(R Z7729 u89 89),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,⟨(R Z2000 u37 37),(R (R Z5258 u29 29) u100 100),(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z2958,(R Z6326 u77 77),Z2958,Z2958⟩,⟨Z3706,(R (R Z7084 u82 82) u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z289,Z3907,(R Z7346 u89 89),Z289⟩,⟨Z1374,Z4671,Z1374,Z1374⟩,⟨Z2211,(R Z5538 u29 29),Z2211,Z2211⟩,⟨Z3163,Z6650,Z3163,Z3163⟩⟩,⟨⟨Z518,(R Z4146 u29 29),(R Z7469 u77 77),Z518⟩,⟨(R u32 Z1580 32),(R Z4864 u100 100),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),(R Z5764 u100 100),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,(R Z6816 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R Z771 u77 77),(R Z4326 u29 29),(R Z7595 u83 83),(R Z771 u77 77)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z5082,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨Z2780,(R Z6110 u77 77),Z2780,Z2780⟩,⟨Z3553,(R Z6986 u89 89),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z4515 u29 29) u100 100),Z7755,(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2035 48),Z5321,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2998 u114 114),(R Z6382 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3758,(R Z7104 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3998,Z7367,(R Z326 u3 3)⟩,⟨(R u32 Z1418 32),Z4714,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2240 u111 111),(R (R Z5653 u29 29) u100 100),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3205,Z6704,Z3205,Z3205⟩⟩,⟨⟨(R Z560 u67 67),Z4198,(R (R Z7500 u82 82) u83 83),(R Z560 u67 67)⟩,⟨(R u32 Z1630 32),Z4959,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2410 48),Z5819,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3427,Z6863,Z3427,Z3427⟩⟩,⟨⟨Z900,Z4367,(R Z7623 u83 83),Z900⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z5149 u100 100),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2833,Z6158,Z2833,Z2833⟩,⟨Z3619,Z7016,Z3619,Z3619⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z4547 u29 29),Z7782,(R (R Z1197 u83 83) u85 85)⟩,⟨Z2083,(R Z5381 u100 100),Z2083,Z2083⟩,⟨Z3038,(R Z6434 u83 83),Z3038,Z3038⟩,⟨Z3817,Z7135,Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7154,(R u1 Z14 1)⟩,⟨(R u32 Z1203 32),(R Z4559 u100 100),Z7791,(R u32 Z1203 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5389,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3050 u115 115),(R Z6505 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4014,Z7384,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z4723,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z5661 u29 29),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z6720 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z586 u10 10),(R Z4210 u29 29),(R (R Z7517 u82 82) u89 89),(R Z586 u10 10)⟩,⟨(R u32 Z1636 32),(R Z4980 u29 29),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2460 48),Z5857,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3434,Z6870,Z3434,Z3434⟩⟩,⟨⟨Z941,(R Z4382 u100 100),(R Z7630 u83 83),Z941⟩,⟨Z1941,Z5158,Z1941,Z1941⟩,⟨Z2840,(R Z6242 u83 83),Z2840,Z2840⟩,⟨Z3642,Z7022,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3858,(R Z7303 u77 77),(R Z163 u3 3)⟩,⟨(R u96 Z1242 96),Z4602,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2158 u10 10),Z5434,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3094,Z6546,Z3094,Z3094⟩⟩,⟨⟨Z385,Z4050,(R (R Z7409 u77 77) u82 82),Z385⟩,⟨(R (R Z1514 u85 85) u89 89),Z4768,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2301,(R (R Z5712 u29 29) u100 100),Z2301,Z2301⟩,⟨(R Z3262 u111 111),Z6769,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z633,Z4242,(R Z7537 u82 82),Z633⟩,⟨(R u96 Z1653 96),(R Z5017 u100 100),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),Z5994,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3464,Z6930,Z3464,Z3464⟩⟩,⟨⟨Z1035,Z4419,(R Z7704 u89 89),Z1035⟩,⟨Z1962,Z5213,Z1962,Z1962⟩,⟨Z2887,Z6286,Z2887,Z2887⟩,⟨Z3680,Z7066,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z259,Z3876,(R Z7322 u83 83),Z259⟩,⟨(R u74 Z1349 74),Z4643,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2193,Z5480,Z2193,Z2193⟩,⟨Z3138,Z6594,Z3138,Z3138⟩⟩,⟨⟨(R u74 Z489 74),Z4110,(R (R Z7443 u77 77) u89 89),(R u74 Z489 74)⟩,⟨(R u96 Z1556 96),(R Z4827 u29 29),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R Z5746 u29 29),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3323,(R Z6800 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z735,Z4290,(R (R Z7578 u83 83) u89 89),Z735⟩,⟨(R Z1737 u50 50),Z5064,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R Z2679 u100 100) u115 115),Z6066,(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,⟨Z3510,(R Z6955 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u21 Z1101 21),Z4482,Z7737,(R u21 Z1101 21)⟩,⟨(R u101 Z2006 101),(R Z5263 u29 29),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2973,(R Z6338 u77 77),Z2973,Z2973⟩,⟨Z3715,(R Z7090 u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3951,(R Z7351 u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨Z1385,Z4686,Z1385,Z1385⟩,⟨Z2219,(R Z5544 u100 100),Z2219,Z2219⟩,⟨Z3179,Z6668,Z3179,Z3179⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4158,(R Z7482 u77 77),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R Z4910 u29 29),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),(R Z5776 u100 100),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,(R Z6834 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4338,(R Z7602 u83 83),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z5137,Z1822,Z1822⟩,⟨(R Z2786 u114 114),Z6130,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3561,Z6994,Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1152 21),(R Z4526 u29 29),Z7763,(R u21 Z1152 21)⟩,⟨(R u48 Z2045 48),(R Z5352 u29 29),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R Z6393 u82 82),Z3018,Z3018⟩,⟨Z3763,(R Z7121 u89 89),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3828,Z7159,(R u1 Z36 1)⟩,⟨(R u32 Z1212 32),(R Z4567 u100 100),Z7823,(R u32 Z1212 32)⟩,⟨Z2125,Z5398,Z2125,Z2125⟩,⟨Z3055,(R Z6518 u89 89),Z3055,Z3055⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4026,Z7392,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),Z4733,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),(R Z5667 u100 100),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3229,(R Z6734 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R Z591 u10 10),Z4218,(R (R Z7521 u82 82) u89 89),(R Z591 u10 10)⟩,⟨(R u32 Z1640 32),Z4997,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2466 48),Z5943,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,(R Z6887 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4391,(R Z7690 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1946 u37 37),Z5173,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2864,Z6255,Z2864,Z2864⟩,⟨Z3649,Z7029,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3862,(R (R Z7307 u82 82) u83 83),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1250,Z4614,Z1250,Z1250⟩,⟨(R u74 Z2166 74),Z5441,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3103,Z6558,Z3103,Z3103⟩⟩,⟨⟨Z392,Z4062,(R (R Z7414 u77 77) u83 83),Z392⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z4774 u100 100),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2311,(R (R Z5716 u29 29) u100 100),Z2311,Z2311⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6775,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z644 u9 9) u29 29),Z4250,(R Z7549 u82 82),(R (R Z644 u9 9) u29 29)⟩,⟨(R u96 Z1657 96),Z5036,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z6018,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3489,(R (R Z6935 u77 77) u89 89),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4434,(R Z7716 u89 89),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1970,(R Z5225 u100 100),Z1970,Z1970⟩,⟨(R u113 Z2921 113),(R (R Z6298 u77 77) u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3686,(R (R Z7071 u77 77) u89 89),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z264,Z3880,(R Z7327 u83 83),Z264⟩,⟨Z1362,Z4651,Z1362,Z1362⟩,⟨Z2200,Z5496,Z2200,Z2200⟩,⟨Z3150,Z6632,Z3150,Z3150⟩⟩,⟨⟨(R u74 Z504 74),Z4119,(R Z7449 u77 77),(R u74 Z504 74)⟩,⟨(R u96 Z1560 96),(R Z4854 u29 29),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R Z5750 u29 29),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3327,(R (R Z6807 u83 83) u89 89),Z3327,Z3327⟩⟩,⟨⟨Z739,Z4303,(R (R Z7584 u83 83) u89 89),Z739⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5069,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2750,Z6084,Z2750,Z2750⟩,⟨Z3519,(R Z6965 u83 83),Z3519,Z3519⟩⟩,⟨⟨Z1114,Z4498,Z7748,Z1114⟩,⟨Z2013,(R Z5267 u29 29),Z2013,Z2013⟩,⟨Z2985,(R (R Z6352 u82 82) u83 83),Z2985,Z2985⟩,⟨Z3721,(R Z7094 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z309,Z3978,Z7358,Z309⟩,⟨(R (R Z1408 u83 83) u89 89),Z4694,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2229,(R Z5587 u29 29),Z2229,Z2229⟩,⟨Z3184,Z6682,Z3184,Z3184⟩⟩,⟨⟨Z541,Z4174,(R (R Z7492 u82 82) u83 83),Z541⟩,⟨(R u96 Z1605 96),Z4929,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),Z5797,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3392,Z6839,Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4351,(R Z7614 u83 83),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1839,(R Z5141 u29 29),Z1839,Z1839⟩,⟨Z2797,Z6142,Z2797,Z2797⟩,⟨Z3572,Z6998,Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1164 21),(R Z4534 u29 29),Z7767,(R u21 Z1164 21)⟩,⟨(R u112 Z2058 112),Z5360,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3026,(R (R Z6406 u83 83) u89 89),Z3026,Z3026⟩,⟨Z3769,(R Z7126 u89 89),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3832,Z7167,(R u1 Z42 1)⟩,⟨(R u32 Z1219 32),(R Z4578 u100 100),Z7838,(R u32 Z1219 32)⟩,⟨(R Z2133 u97 97),Z5404,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3078,(R Z6528 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z372,Z4034,Z7397,Z372⟩,⟨(R u96 Z1450 96),Z4744,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z5679,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3236,Z6739,Z3236,Z3236⟩⟩,⟨⟨Z600,Z4226,(R Z7526 u82 82),Z600⟩,⟨(R u96 Z1645 96),(R Z5006 u29 29),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),Z5958,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,Z6895,Z3452,Z3452⟩⟩,⟨⟨Z993,Z4399,(R Z7695 u89 89),Z993⟩,⟨(R u101 Z1953 101),Z5179,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z2869,Z6270,Z2869,Z2869⟩,⟨Z3654,(R Z7053 u77 77),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3868,(R Z7313 u82 82),(R u1 Z199 1)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z4626,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R u74 Z2171 74),(R (R Z5454 u29 29) u100 100),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6567,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z403,(R Z4078 u29 29),(R (R Z7421 u77 77) u83 83),Z403⟩,⟨(R u32 Z1532 32),Z4791,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2326 101),(R Z5727 u29 29),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6784 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z693 u10 10),Z4262,(R Z7553 u82 82),(R Z693 u10 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5052,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6030,Z2647,Z2647⟩,⟨Z3496,(R Z6944 u77 77),Z3496,Z3496⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),Z4454,(R Z7722 u89 89),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨Z1996,(R Z5248 u100 100),Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R Z6314 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3701,(R Z7079 u77 77),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z272,Z3884,(R Z7331 u83 83),Z272⟩,⟨Z1371,Z4663,Z1371,Z1371⟩,⟨Z2205,Z5525,Z2205,Z2205⟩,⟨(R Z3156 u117 117),Z6644,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4130,(R Z7454 u77 77),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1577 32),(R Z4860 u100 100),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),(R Z5759 u100 100),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3335,(R Z6813 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z748,Z4314,(R Z7590 u83 83),Z748⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5078 u100 100),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2774,Z6105,Z2774,Z2774⟩,⟨Z3525,(R Z6982 u89 89),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4510,Z7752,(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2028 u111 111),(R Z5273 u100 100),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2994 u114 114),(R Z6368 u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3735,(R Z7100 u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3986,Z7363,(R Z321 u3 3)⟩,⟨(R (R Z1412 u83 83) u89 89),Z4707,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2236 u111 111),(R Z5603 u29 29),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3193,Z6696,Z3193,Z3193⟩⟩,⟨⟨Z550,Z4186,(R (R Z7497 u82 82) u83 83),Z550⟩,⟨Z1624,Z4946,Z1624,Z1624⟩,⟨(R u48 Z2407 48),Z5814,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,Z6844,Z3397,Z3397⟩⟩,⟨⟨Z894,Z4362,(R Z7619 u83 83),Z894⟩,⟨Z1844,(R Z5145 u29 29),Z1844,Z1844⟩,⟨Z2821,Z6152,Z2821,Z2821⟩,⟨Z3616,Z7004,Z3616,Z3616⟩⟩,⟨⟨Z1194,(R Z4542 u29 29),Z7778,Z1194⟩,⟨(R u112 Z2071 112),(R Z5376 u100 100),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,(R Z6425 u83 83),Z3032,Z3032⟩,⟨Z3794,Z7131,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3853,(R (R Z7296 u77 77) u89 89),Z158⟩,⟨(R u96 Z1235 96),(R Z4586 u100 100),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2138,Z5411,Z2138,Z2138⟩,⟨Z3086,Z6535,Z3086,Z3086⟩⟩,⟨⟨Z379,Z4042,(R (R Z7404 u77 77) u82 82),Z379⟩,⟨(R u96 Z1457 96),Z4752,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z5706,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3255,(R Z6764 u77 77),Z3255,Z3255⟩⟩,⟨⟨Z616,Z4234,(R Z7533 u82 82),Z616⟩,⟨(R u96 Z1649 96),(R Z5013 u100 100),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R Z5977 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3458,(R Z6917 u77 77),Z3458,Z3458⟩⟩,⟨⟨Z1008,Z4410,(R Z7700 u89 89),Z1008⟩,⟨(R u101 Z1957 101),(R Z5197 u29 29),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2876,Z6281,Z2876,Z2876⟩,⟨Z3672,Z7059,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3872,(R Z7317 u82 82),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1314,Z4635,Z1314,Z1314⟩,⟨(R u74 Z2180 74),(R Z5463 u29 29),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3132,Z6578,Z3132,Z3132⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4091,(R (R Z7437 u77 77) u89 89),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1546 96),(R Z4802 u29 29),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z5742 u29 29),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3319,(R (R Z6795 u82 82) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z714 74),(R Z4275 u100 100),(R Z7561 u82 82),(R u74 Z714 74)⟩,⟨Z1730,Z5059,Z1730,Z1730⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z6048 u82 82),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3503,(R Z6950 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z1095,(R Z4470 u29 29),(R Z7730 u89 89),Z1095⟩,⟨(R Z2001 u37 37),(R Z5259 u29 29),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2959,(R Z6330 u77 77),Z2959,Z2959⟩,⟨Z3707,(R Z7085 u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z293,Z3915,(R Z7347 u89 89),Z293⟩,⟨Z1375,Z4674,Z1375,Z1375⟩,⟨Z2212,(R Z5539 u29 29),Z2212,Z2212⟩,⟨Z3165,Z6652,Z3165,Z3165⟩⟩,⟨⟨Z519,(R Z4147 u29 29),(R Z7470 u77 77),Z519⟩,⟨(R u32 Z1581 32),Z4885,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),(R Z5768 u100 100),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,(R Z6829 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R Z4327 u29 29),(R Z7596 u83 83),(R (R Z772 u77 77) u111 111)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z5086,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6116 u82 82),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3555,(R Z6987 u89 89),Z3555,Z3555⟩⟩,⟨⟨(R Z1147 u82 82),(R Z4518 u29 29),Z7757,(R Z1147 u82 82)⟩,⟨(R u48 Z2038 48),Z5331,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,(R Z6384 u82 82),Z2999,Z2999⟩,⟨Z3759,(R Z7105 u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z334,Z4002,Z7368,Z334⟩,⟨(R u32 Z1419 32),Z4715,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2241 u111 111),(R Z5654 u29 29),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3206,Z6708,Z3206,Z3206⟩⟩,⟨⟨(R Z562 u67 67),Z4199,(R (R Z7512 u82 82) u89 89),(R Z562 u67 67)⟩,⟨(R u32 Z1631 32),Z4960,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2411 48),Z5833,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3428,Z6865,Z3428,Z3428⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4370,(R Z7625 u83 83),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z5150 u100 100),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6162,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3620,Z7017,Z3620,Z3620⟩⟩,⟨⟨(R Z1198 u85 85),(R Z4550 u29 29),Z7783,(R Z1198 u85 85)⟩,⟨Z2084,Z5382,Z2084,Z2084⟩,⟨Z3044,(R Z6446 u83 83),Z3044,Z3044⟩,⟨Z3820,Z7136,Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3825,Z7155,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1206 32),(R Z4562 u100 100),Z7792,(R u32 Z1206 32)⟩,⟨Z2110,Z5393,Z2110,Z2110⟩,⟨(R Z3051 u115 115),(R Z6506 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4018,Z7386,(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z4726,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R Z5662 u29 29),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3222,Z6725,Z3222,Z3222⟩⟩,⟨⟨(R Z587 u10 10),(R Z4211 u29 29),(R (R Z7518 u82 82) u89 89),(R Z587 u10 10)⟩,⟨(R u32 Z1637 32),Z4982,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2461 48),Z5858,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,Z6871,Z3436,Z3436⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4386,(R Z7631 u83 83),(R (R Z958 u17 17) u51 51)⟩,⟨Z1942,Z5160,Z1942,Z1942⟩,⟨Z2841,(R Z6243 u83 83),Z2841,Z2841⟩,⟨Z3644,Z7025,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z184,Z3859,(R Z7304 u77 77),Z184⟩,⟨(R u96 Z1244 96),Z4606,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2159 u10 10),Z5437,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3099,Z6549,Z3099,Z3099⟩⟩,⟨⟨Z386,Z4054,(R (R Z7410 u77 77) u82 82),Z386⟩,⟨(R (R Z1515 u77 77) u89 89),Z4769,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2302,(R (R Z5713 u29 29) u100 100),Z2302,Z2302⟩,⟨Z3264,Z6770,Z3264,Z3264⟩⟩,⟨⟨(R (R Z639 u9 9) u29 29),Z4243,(R Z7538 u82 82),(R (R Z639 u9 9) u29 29)⟩,⟨(R u96 Z1654 96),(R Z5019 u100 100),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),Z6005,(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3465,Z6931,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4422,(R Z7712 u89 89),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1963,Z5216,Z1963,Z1963⟩,⟨Z2890,Z6287,Z2890,Z2890⟩,⟨Z3682,Z7067,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z261,Z3877,(R Z7323 u83 83),Z261⟩,⟨(R u74 Z1352 74),Z4646,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2197,Z5488,Z2197,Z2197⟩,⟨Z3141,Z6597,Z3141,Z3141⟩⟩,⟨⟨(R u74 Z497 74),Z4111,(R Z7444 u77 77),(R u74 Z497 74)⟩,⟨(R u96 Z1557 96),Z4848,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z5747 u29 29),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3324,(R Z6802 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z736,Z4298,(R (R Z7579 u83 83) u89 89),Z736⟩,⟨(R (R (R Z1759 u97 97) u100 100) u114 114),Z5065,(R (R (R Z1759 u97 97) u100 100) u114 114),(R (R (R Z1759 u97 97) u100 100) u114 114)⟩,⟨Z2734,Z6073,Z2734,Z2734⟩,⟨Z3514,(R Z6956 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R u21 Z1102 21),Z4486,Z7738,(R u21 Z1102 21)⟩,⟨(R u101 Z2007 101),(R Z5264 u29 29),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2978,(R Z6344 u77 77),Z2978,Z2978⟩,⟨Z3716,(R Z7091 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3963,(R Z7352 u89 89),(R Z299 u66 66)⟩,⟨Z1396,Z4687,Z1396,Z1396⟩,⟨Z2223,(R Z5547 u100 100),Z2223,Z2223⟩,⟨Z3180,Z6672,Z3180,Z3180⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4162,(R Z7484 u77 77),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),Z4914,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),(R Z5784 u100 100),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3386,(R Z6835 u89 89),Z3386,Z3386⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4339,(R Z7603 u83 83),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1826,(R (R Z5138 u29 29) u100 100),Z1826,Z1826⟩,⟨Z2787,Z6133,Z2787,Z2787⟩,⟨Z3564,Z6995,Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1160 21),(R Z4527 u29 29),Z7764,(R u21 Z1160 21)⟩,⟨(R u48 Z2047 48),(R Z5353 u100 100),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6396 u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3764,(R Z7122 u89 89),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3829,Z7160,(R u1 Z38 1)⟩,⟨(R u32 Z1215 32),(R Z4570 u100 100),Z7825,(R u32 Z1215 32)⟩,⟨Z2128,Z5401,Z2128,Z2128⟩,⟨Z3056,(R Z6520 u89 89),Z3056,Z3056⟩⟩,⟨⟨Z353,Z4027,Z7393,Z353⟩,⟨(R u96 Z1444 96),(R Z4740 u29 29),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),(R Z5668 u100 100),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3233,(R Z6735 u83 83),Z3233,Z3233⟩⟩,⟨⟨(R u74 Z593 74),Z4219,(R Z7522 u82 82),(R u74 Z593 74)⟩,⟨(R u32 Z1642 32),Z5001,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2467 48),Z5951,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3446,(R Z6888 u83 83),Z3446,Z3446⟩⟩,⟨⟨Z989,Z4394,(R Z7691 u89 89),Z989⟩,⟨(R Z1948 u37 37),Z5174,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2865,Z6258,Z2865,Z2865⟩,⟨Z3651,Z7032,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3863,(R (R Z7309 u82 82) u89 89),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z4618,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨Z2168,Z5447,Z2168,Z2168⟩,⟨Z3104,Z6561,Z3104,Z3104⟩⟩,⟨⟨Z395,Z4066,(R (R Z7416 u77 77) u83 83),Z395⟩,⟨Z1519,Z4775,Z1519,Z1519⟩,⟨Z2314,(R Z5719 u29 29),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6777,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z4251,(R Z7550 u82 82),Z671⟩,⟨(R u96 Z1658 96),Z5038,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2628,Z6022,Z2628,Z2628⟩,⟨Z3491,(R Z6937 u77 77),Z3491,Z3491⟩⟩,⟨⟨(R Z1041 u82 82),Z4438,(R Z7717 u89 89),(R Z1041 u82 82)⟩,⟨Z1976,Z5228,Z1976,Z1976⟩,⟨(R u113 Z2924 113),(R (R Z6306 u77 77) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3688,(R Z7072 u77 77),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z267,Z3881,(R Z7328 u83 83),Z267⟩,⟨Z1363,Z4658,Z1363,Z1363⟩,⟨Z2202,Z5498,Z2202,Z2202⟩,⟨(R Z3152 u117 117),Z6636,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4122,(R Z7450 u77 77),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1561 96),(R Z4855 u29 29),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R Z5751 u29 29),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3328,(R Z6808 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z740,Z4306,(R (R Z7586 u83 83) u89 89),Z740⟩,⟨Z1765,Z5070,Z1765,Z1765⟩,⟨Z2754,Z6090,Z2754,Z2754⟩,⟨Z3521,(R Z6966 u83 83),Z3521,Z3521⟩⟩,⟨⟨Z1137,Z4502,Z7749,Z1137⟩,⟨(R u101 Z2015 101),(R Z5269 u100 100),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2988,(R (R Z6358 u82 82) u89 89),Z2988,Z2988⟩,⟨Z3722,(R (R Z7096 u83 83) u89 89),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z310,Z3979,Z7359,Z310⟩,⟨(R Z1409 u89 89),Z4695,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2230,Z5597,Z2230,Z2230⟩,⟨Z3189,Z6684,Z3189,Z3189⟩⟩,⟨⟨Z544,Z4175,(R (R Z7494 u82 82) u83 83),Z544⟩,⟨(R u96 Z1606 96),Z4931,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),Z5800,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,Z6841,Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4354,(R Z7615 u83 83),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1840,(R Z5142 u29 29),Z1840,Z1840⟩,⟨Z2807,Z6144,Z2807,Z2807⟩,⟨Z3613,Z6999,Z3613,Z3613⟩⟩,⟨⟨Z1167,(R Z4535 u29 29),Z7768,Z1167⟩,⟨(R u112 Z2064 112),(R (R Z5363 u29 29) u100 100),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3028,(R Z6413 u83 83),Z3028,Z3028⟩,⟨Z3771,(R Z7127 u89 89),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3842,Z7168,(R u1 Z45 1)⟩,⟨(R u32 Z1221 32),(R Z4579 u100 100),Z7847,(R u32 Z1221 32)⟩,⟨(R Z2134 u97 97),Z5405,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3080,(R Z6532 u89 89),Z3080,Z3080⟩⟩,⟨⟨Z375,Z4035,(R (R (R Z7400 u77 77) u82 82) u89 89),Z375⟩,⟨(R u96 Z1451 96),Z4745,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),Z5692,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3248,Z6742,Z3248,Z3248⟩⟩,⟨⟨Z601,Z4227,(R Z7527 u82 82),Z601⟩,⟨(R u96 Z1646 96),(R Z5007 u29 29),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),Z5966,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3454,Z6896,Z3454,Z3454⟩⟩,⟨⟨Z996,Z4402,(R Z7696 u89 89),Z996⟩,⟨(R u101 Z1954 101),Z5181,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2870,Z6272,Z2870,Z2870⟩,⟨Z3656,(R Z7054 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3869,(R Z7314 u82 82),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1307,Z4627,Z1307,Z1307⟩,⟨(R u74 Z2172 74),(R Z5455 u29 29),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),Z6568,(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z404,(R Z4082 u100 100),(R (R Z7422 u77 77) u83 83),Z404⟩,⟨(R u32 Z1533 32),Z4793,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,(R Z5733 u29 29),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6787 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z694 u10 10),Z4266,(R Z7555 u82 82),(R Z694 u10 10)⟩,⟨Z1723,Z5055,Z1723,Z1723⟩,⟨Z2648,Z6038,Z2648,Z2648⟩,⟨Z3498,(R (R Z6946 u82 82) u83 83),Z3498,Z3498⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4458,(R Z7726 u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z1998 u37 37),Z5250,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨(R u113 Z2936 113),(R Z6322 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3703,(R Z7080 u77 77),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z287,Z3885,(R Z7343 u89 89),Z287⟩,⟨Z1372,Z4666,Z1372,Z1372⟩,⟨Z2209,(R Z5534 u29 29),Z2209,Z2209⟩,⟨(R Z3157 u117 117),Z6646,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4134,(R Z7455 u77 77),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1578 32),(R Z4861 u100 100),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),(R Z5760 u100 100),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3337,(R Z6814 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z749,Z4315,(R Z7591 u83 83),Z749⟩,⟨(R (R Z1791 u3 3) u51 51),Z5080,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2775,Z6106,Z2775,Z2775⟩,⟨Z3536,(R Z6983 u89 89),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4511,Z7753,(R (R Z1144 u82 82) u85 85)⟩,⟨Z2030,Z5279,Z2030,Z2030⟩,⟨(R Z2996 u114 114),(R Z6373 u82 82),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3741,(R Z7101 u83 83),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3990,Z7364,(R Z322 u3 3)⟩,⟨Z1413,Z4710,Z1413,Z1413⟩,⟨(R Z2237 u111 111),(R Z5607 u29 29),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3201,Z6700,Z3201,Z3201⟩⟩,⟨⟨Z557,Z4190,(R (R Z7498 u82 82) u83 83),Z557⟩,⟨(R u32 Z1628 32),Z4954,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),Z5815,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3399,Z6850,Z3399,Z3399⟩⟩,⟨⟨Z895,Z4363,(R Z7621 u83 83),Z895⟩,⟨(R u101 Z1899 101),(R Z5146 u29 29),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2822,Z6153,Z2822,Z2822⟩,⟨Z3617,Z7005,Z3617,Z3617⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z4543 u29 29),Z7779,(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2076 112),(R Z5378 u100 100),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,(R Z6429 u83 83),Z3035,Z3035⟩,⟨Z3810,Z7133,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3854,(R Z7297 u77 77),Z159⟩,⟨(R u96 Z1236 96),(R Z4587 u100 100),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2141,Z5413,Z2141,Z2141⟩,⟨Z3087,Z6541,Z3087,Z3087⟩⟩,⟨⟨Z380,Z4043,(R (R Z7406 u77 77) u82 82),Z380⟩,⟨(R u96 Z1458 96),(R Z4757 u29 29),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z5707,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3258 u111 111),(R Z6765 u82 82),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z620,Z4235,(R Z7534 u82 82),Z620⟩,⟨(R u96 Z1650 96),(R Z5014 u100 100),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),(R Z5979 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3460,(R Z6918 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z1014,Z4414,(R Z7701 u89 89),Z1014⟩,⟨(R u101 Z1958 101),Z5202,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2878,Z6282,Z2878,Z2878⟩,⟨Z3674,Z7061,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z247,Z3873,(R Z7318 u82 82),Z247⟩,⟨Z1316,Z4638,Z1316,Z1316⟩,⟨(R u74 Z2182 74),(R Z5464 u100 100),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3134,Z6582,Z3134,Z3134⟩⟩,⟨⟨(R u65 Z447 65),Z4094,(R (R Z7439 u77 77) u89 89),(R u65 Z447 65)⟩,⟨(R u96 Z1547 96),Z4814,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,(R Z5743 u29 29),Z2348,Z2348⟩,⟨Z3320,(R Z6796 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z715 74),Z4278,(R Z7562 u82 82),(R u74 Z715 74)⟩,⟨(R Z1733 u50 50),Z5060,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6050 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3505,(R Z6952 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u21 Z1096 21),(R Z4471 u29 29),Z7734,(R u21 Z1096 21)⟩,⟨Z2002,(R Z5260 u29 29),Z2002,Z2002⟩,⟨Z2962,(R Z6332 u77 77),Z2962,Z2962⟩,⟨Z3708,(R Z7086 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3919,(R Z7348 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨Z1376,Z4678,Z1376,Z1376⟩,⟨Z2214,(R Z5540 u29 29),Z2214,Z2214⟩,⟨Z3166,Z6656,Z3166,Z3166⟩⟩,⟨⟨Z522,(R Z4150 u100 100),(R Z7472 u77 77),Z522⟩,⟨(R u32 Z1582 32),Z4889,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),(R Z5770 u100 100),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,(R Z6830 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z4330 u100 100),(R Z7598 u83 83),(R (R Z773 u77 77) u111 111)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z5091 u29 29),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6118 u83 83),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3557,(R Z6990 u89 89),Z3557,Z3557⟩⟩,⟨⟨Z1148,(R Z4519 u29 29),Z7759,Z1148⟩,⟨(R u48 Z2039 48),Z5333,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R Z6386 u82 82),Z3005,Z3005⟩,⟨Z3760,(R Z7106 u83 83),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z335,(R Z4006 u29 29),Z7369,Z335⟩,⟨(R u32 Z1420 32),Z4718,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R Z5656 u29 29),Z2242,Z2242⟩,⟨Z3207,Z6712,Z3207,Z3207⟩⟩,⟨⟨(R Z563 u67 67),Z4202,(R (R Z7513 u82 82) u89 89),(R Z563 u67 67)⟩,⟨(R u32 Z1632 32),(R Z4968 u29 29),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2456 48),Z5839,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3430,Z6866,Z3430,Z3430⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4374,(R Z7627 u83 83),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z5151 u100 100),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6164,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3632,Z7018,Z3632,Z3632⟩⟩,⟨⟨(R Z1199 u83 83),(R Z4551 u29 29),Z7784,(R Z1199 u83 83)⟩,⟨(R Z2105 u9 9),Z5383,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z3046 u115 115),(R Z6448 u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3821,Z7138,Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37172 ok37172)
