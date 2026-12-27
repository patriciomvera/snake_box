import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s32297 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 810727102260609040) (lf 548875) (lf 548875)) (node (lf 3288719399) (lf 6198817661073102192664) (lf 3288719399) (lf 3288719399)) (node (lf 14966972559) (lf 882794047717539862) (lf 14966972559) (lf 14966972559)) (node (lf 1684412239320891446) (lf 891790796242845710) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 918828892453707908) (lf 819744752982736926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968320663) (lf 6715371534432717832222) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 115459526115378) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105597) (lf 882787994900512790) (lf 2105597) (lf 2105597))) (node (node (lf 118209782145171) (lf 954858789453594670) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341815) (lf 9150485876150976970798) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 6124994647185017716744) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 891803990382395428) (lf 3260711) (lf 3260711))) (node (node (lf 270353) (lf 1144026466477916236) (lf 270353) (lf 270353)) (node (lf 1468216364308684866) (lf 882794046778015752) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 128108474212521) (lf 7748308127873434304524) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162467) (lf 1098987168514752562) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188989885655154697) (lf 1134986279256612880) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3288670225) (lf 6862963498122637312024) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 882794047985975322) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445145505848) (lf 1044913185855258638) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113261375783055) (lf 1134993975838007326) (lf 113261375783055) (lf 113261375783055)) (node (lf 8120639513) (lf 9150368779262130241576) (lf 8120639513) (lf 8120639513)) (node (lf 999917328870719638) (lf 1098986069875916868) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3482023) (lf 9002956946363166375958) (lf 3482023) (lf 3482023))) (node (node (lf 17044376608779) (lf 1080962877555081268) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819226783) (lf 8855274924974350483510) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 882780298319003656) (lf 778321) (lf 778321)) (node (lf 3326259) (lf 1098986069003108388) (lf 3326259) (lf 3326259))) (node (node (lf 100617059377319) (lf 1117010366271782998) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 76968230133772) (lf 48933166964745) (lf 48933166964745)) (node (lf 200119438377004) (lf 945832893064970252) (lf 200119438377004) (lf 200119438377004)) (node (lf 3539313) (lf 9224263857341322543172) (lf 3539313) (lf 3539313)))) (node (node (node (lf 900812294652559497) (lf 954852741401444376) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168229171789875) (lf 7822320290746845429784) (lf 168229171789875) (lf 168229171789875)) (node (lf 14430150867) (lf 107756703219745) (lf 14430150867) (lf 14430150867)) (node (lf 207816154374202) (lf 9002956941965119864846) (lf 207816154374202) (lf 207816154374202))) (node (node (lf 7674566190327676371080) (lf 1134999476013858856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 67623924949019) (lf 8855401018067335692328) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832787611) (lf 1157552661676752978) (lf 14832787611) (lf 14832787611)) (node (lf 3293461) (lf 1125984577425539098) (lf 3293461) (lf 3293461))) (node (node (lf 837756402579759250) (lf 918836589504331834) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548449) (lf 9150666026733141884986) (lf 1548449) (lf 1548449)) (node (lf 1892581) (lf 891787497708077064) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 891803990382493734) (lf 3293509) (lf 3293509))) (node (node (lf 89464347826477860678582280) (lf 6862873421732043227152) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044949476249747652) (lf 1157507577135939598) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577896691) (lf 1125976880844259340) (lf 16577896691) (lf 16577896691)) (node (lf 3219847) (lf 9224480049914646020200) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217805837) (lf 900805692213452828) (lf 42334217805837) (lf 42334217805837)) (node (lf 134153036562613) (lf 6715425576528734748700) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704470319301) (lf 891803990382395425) (lf 134704470319301) (lf 134704470319301)) (node (lf 2089087) (lf 9224065673668950442006) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 954857684640227372) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 7896125292435443646508) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 6124949611188743929864) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 9002893898167406329882) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614550798358) (lf 963880277192015939) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459208065542299714) (lf 9372026971011221946454) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1892551) (lf 9076842994153359736840) (lf 1892551) (lf 1892551)) (node (lf 3162451) (lf 9224263840848648126502) (lf 3162451) (lf 3162451))) (node (node (lf 163831125229578) (lf 9297870661063897497616) (lf 163831125229578) (lf 163831125229578)) (node (lf 121509793800333) (lf 945844441963970574) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028053) (lf 9002686725987477143566) (lf 139104933028053) (lf 139104933028053)) (lf 98966985793588)))) (node (node (node (node (lf 1335443) (lf 900799095143686160) (lf 1335443) (lf 1335443)) (node (lf 11879702671) (lf 6862900447727854010392) (lf 11879702671) (lf 11879702671)) (node (lf 13893165199) (lf 1157552657650221078) (lf 13893165199) (lf 13893165199)) (node (lf 136905775308983) (lf 1107963581577854990) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 43432789811215) (lf 900806791725080606) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107986675685179542) (lf 7527046288075924013086) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 103367511432038389123694614) (lf 134151224066098) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 1098960780235522070) (lf 3187075) (lf 3187075))) (node (node (lf 963870386017198226) (lf 1135002774548742190) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309039) (lf 9150666020136072118318) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 8559964864919107715080) (lf 1827031) (lf 1827031)) (node (lf 3522857) (lf 1107976775717404708) (lf 3522857) (lf 3522857))) (node (node (lf 1319057) (lf 1080977167783411779) (lf 1319057) (lf 1319057)) (node (lf 127007486189767) (lf 1044923633363648520) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835670185) (lf 693631310845132812) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309923) (lf 1098993765584617522) (lf 3309923) (lf 3309923)))) (node (node (node (lf 92918464454789) (lf 734173610880778264) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702697) (lf 9297933715856727310360) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 1157540563290570778) (lf 14027432137) (lf 14027432137)) (node (lf 136905775456441) (lf 7305793436785970806798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82208726765350394861289480) (lf 783718698635870248) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622839) (lf 7379517376979811090472) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 1126007669787672644) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 9076843001849941131286) (lf 3244301) (lf 3244301))) (node (node (lf 1270031589472165898) (lf 837769597188259894) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 516129) (lf 9298059833138968330294) (lf 516129) (lf 516129)) (node (lf 106390194915959185433296928) (lf 1098953083654012936) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3350935) (lf 1044943972181000228) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583082487970) (lf 1135039058432458864) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 99135164195684672269221896) (lf 88520081686540) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114456239) (lf 747674507313201164) (lf 17114456239) (lf 17114456239)) (node (lf 3342709) (lf 9076843027138708570180) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1812062219) (lf 1134996726496591896) (lf 1812062219) (lf 1812062219)) (node (lf 33538661834789) (lf 9372080980121890029592) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134419) (lf 141300532297764) (lf 14430134419) (lf 14430134419)) (node (lf 17114816699) (lf 9224416950041839468558) (lf 17114816699) (lf 17114816699))) (node (node (lf 10403111059) (lf 783720904101576748) (lf 10403111059) (lf 10403111059)) (node (lf 138001528610971) (lf 9372062974519473537064) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846151891) (lf 1157560358258262098) (lf 16846151891) (lf 16846151891)) (node (lf 3293463) (lf 7748380193164053757978) (lf 3293463) (lf 3293463))) (node (node (lf 6241361933) (lf 963872585778118714) (lf 6241361933) (lf 6241361933)) (node (lf 2105529) (lf 9150548940839411433544) (lf 2105529) (lf 2105529)) (node (lf 1892515) (lf 1107960283043086344) (lf 1892515) (lf 1892515)) (node (lf 3260743) (lf 1107976775717503014) (lf 3260743) (lf 3260743))) (node (node (lf 1044936280432255142) (lf 5829873768000938803216) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695949) (lf 78073982910478) (lf 1695949) (lf 1695949)) (node (lf 16577880275) (lf 7748524300655548481548) (lf 16577880275) (lf 16577880275)) (lf 3391869))) (node (node (node (lf 86321394720901) (lf 954852741669879836) (lf 86321394720901) (lf 86321394720901)) (node (lf 34638307680295) (lf 9150395794262824747036) (lf 34638307680295) (lf 34638307680295)) (node (lf 134155184283858) (lf 945847192018108454) (lf 134155184283858) (lf 134155184283858)) (node (lf 14093889002893308837950) (lf 891795194289356822) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 47832447049751) (lf 1116987276527599660) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 9298122878036193493036) (lf 8389107741) (lf 8389107741)) (node (lf 1810645) (lf 5682236760618164142088) (lf 1810645) (lf 1810645)) (node (lf 3440927) (lf 8560181047596826542106) (lf 3440927) (lf 3440927))) (node (node (lf 105014032031895) (lf 1135017068199903304) (lf 105014032031895) (lf 105014032031895)) (node (lf 125908377215173) (lf 9372081028500401651824) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 5682236762817187397644) (lf 15503777959) (lf 15503777959)) (node (lf 3342675) (lf 9224317884044176670758) (lf 3342675) (lf 3342675))) (node (node (lf 4094009381) (lf 7822230214356251344912) (lf 4094009381) (lf 4094009381)) (node (lf 1504246261309030414) (lf 1098966829294845966) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 134705544077493) (lf 6125012664882062114830) (lf 134705544077493) (lf 134705544077493)) (lf 117658683621443)))) (node (node (node (node (lf 13221601413) (lf 927820693310562320) (lf 13221601413) (lf 13221601413)) (node (lf 855780697969049742) (lf 8855148807692109463576) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 1157560354231730198) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957968363702) (lf 7305658328797149446158) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 43433863667727) (lf 954852741804097566) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 6862999530218191224862) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 141304022384690) (lf 135804116164807) (lf 135804116164807)) (node (lf 3252619) (lf 9002893895968383074326) (lf 3252619) (lf 3252619))) (node (node (lf 1677910025) (lf 837768497676632116) (lf 1677910025) (lf 1677910025)) (node (lf 8523341871) (lf 7896026217641687826484) (lf 8523341871) (lf 8523341871)) (node (lf 14967038159) (lf 693629112761401352) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 115454224252964) (lf 3260715) (lf 3260715))) (node (node (lf 160532187643941) (lf 1144027563506122819) (lf 160532187643941) (lf 160532187643941)) (node (lf 126457663258823) (lf 1125988426656464904) (lf 126457663258823) (lf 126457663258823)) (node (lf 9150634525732254580904) (lf 7748326142271943819276) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244397) (lf 1108013059601662002) (lf 3244397) (lf 3244397)))) (node (node (node (lf 92919001391241) (lf 810737553325326360) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686289) (lf 7379508360984463310872) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 1125988427864424474) (lf 14027399313) (lf 14027399313)) (node (lf 1153058410315284664) (lf 9076680867865308987406) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907429036952849055752) (lf 837761900606865448) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 7379535391378320605224) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 1044943976006484038) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 747682203089272858) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 927841589735833654) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 9298122883533751631926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826977) (lf 7231871349203642138632) (lf 1826977) (lf 1826977)) (node (lf 3473729) (lf 1044950569250865188) (lf 3473729) (lf 3473729))) (node (node (lf 26940786663461) (lf 1144050655733727352) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 945844441829752844) (lf 128106595147973) (lf 128106595147973)) (node (lf 139654084542638) (lf 9076545758776975998988) (lf 139654084542638) (lf 139654084542638)) (node (lf 3375481) (lf 9002956972751445442630) (lf 3375481) (lf 3375481)))) (node (node (node (lf 15944059559947) (lf 756694358065217564) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412517) (lf 7526983236581629083676) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 141302814277668) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615709) (lf 693636808403271702) (lf 8389615709) (lf 8389615709))) (node (node (lf 3557007385) (lf 819749701120606252) (lf 3557007385) (lf 3557007385)) (node (lf 1126004373065261210) (lf 8855256905078282829868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 2056403) (lf 1108013059601661985) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 891797393312727066) (lf 3490073) (lf 3490073))) (node (node (lf 846764701413228684) (lf 1135009371618508858) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445588753034933305504) (lf 9372062992111659581512) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15638241477) (lf 8560172030501967134728) (lf 15638241477) (lf 15638241477)) (node (lf 3424585) (lf 8560172046994641551398) (lf 3424585) (lf 3424585))) (node (node (lf 1044936280432255112) (lf 7822122127965194256400) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5167947789) (lf 88520215904270) (lf 5167947789) (lf 5167947789)) (node (lf 68727597867061) (lf 9002956940865608237068) (lf 68727597867061) (lf 68727597867061)) (lf 3506557))) (node (node (node (lf 95118293049477) (lf 1116982328255512604) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633258023) (lf 7896044218846057807900) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 1157552658723962918) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783935) (lf 1107967979624366102) (lf 17114783935) (lf 17114783935))) (node (node (lf 1252047979033116695) (lf 1144008871808360492) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058221) (lf 9372080991117006307372) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 7231763262812585050120) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 8560235090792355086362) (lf 3178789) (lf 3178789))) (node (node (lf 8191075032088930599054) (lf 927853684363739212) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026937276964864197) (lf 725157614459142152) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 62129453998121) (lf 7748272099076415275020) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473751) (lf 891820483057057842) (lf 3473751) (lf 3473751))) (node (node (lf 3020201997) (lf 7822320286348798918672) (lf 3020201997) (lf 3020201997)) (node (lf 1712335) (lf 1157562552718147598) (lf 1712335) (lf 1712335)) (node (lf 9150688575524852891828) (lf 7748326143371455447054) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 702640711203520528)))) (node (node (node (node (lf 40133852274697) (lf 1080953530431176720) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 6715371531134182948888) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 747686059164614682) (lf 5436448785) (lf 5436448785)) (node (lf 9372058511608756486326) (lf 9224119712466432475150) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 113811198713999) (lf 1080953531370700830) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 9372026940224896368670) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 945863684692525124) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 9002902903167637831702) (lf 3318163) (lf 3318163))) (node (node (lf 101165808427158) (lf 927840490224205876) (lf 101165808427158) (lf 101165808427158)) (node (lf 12819325087) (lf 9298113875234985246772) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 9002704737087451774984) (lf 14966972575) (lf 14966972575)) (node (lf 3195187) (lf 137447141163044) (lf 3195187) (lf 3195187))) (node (node (lf 1324087980348211239) (lf 1144030864524427348) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 48933166964805) (lf 725162012774154252) (lf 48933166964805) (lf 48933166964805)) (node (lf 8389533741) (lf 747674506507878412) (lf 8389533741) (lf 8389533741)) (node (lf 3441009) (lf 7748524331441874059332) (lf 3441009) (lf 3441009)))) (node (node (node (lf 756688309946753156) (lf 900809545872900120) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686353) (lf 7379517368183718068248) (lf 16174686353) (lf 16174686353)) (node (lf 1522263958689046594) (lf 91268122460196) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827377979451) (lf 9002902898769591320590) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114910844559503) (lf 954855490918711336) (lf 114910844559503) (lf 114910844559503)) (node (lf 1531963) (lf 7822320299542938452008) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1157560357452955718) (lf 5973286937) (lf 5973286937)) (node (lf 3490065) (lf 945840589646364698) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 1116992774085738550) (lf 12550643867) (lf 12550643867)) (node (lf 1564833) (lf 9372080996614564446262) (lf 1564833) (lf 1564833)) (node (lf 2105553) (lf 9002758780282980319240) (lf 2105553) (lf 2105553)) (node (lf 3178821) (lf 1108013059601661988) (lf 3178821) (lf 3178821))) (node (node (lf 57727112241161) (lf 5829855753602429288464) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 1107974028415385612) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145169) (lf 945832893065084940) (lf 16175145169) (lf 16175145169)) (node (lf 3473785) (lf 9224416980828165046342) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42334217674763) (lf 810737553593761820) (lf 42334217674763) (lf 42334217674763)) (node (lf 134153036562613) (lf 6641602571436743295004) (lf 134153036562613) (lf 134153036562613)) (node (lf 7852433491) (lf 137449758998564) (lf 7852433491) (lf 7852433491)) (node (lf 1153060609606975708) (lf 7305604289999667413014) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 151736094523416) (lf 918828892922937388) (lf 151736094523416) (lf 151736094523416)) (node (lf 4094124085) (lf 7896044227642150830124) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967398977690) (lf 1126034058066739316) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3277083) (lf 1107970178647736346) (lf 3277083) (lf 3277083))) (node (node (lf 990895282853224588) (lf 927851485340483656) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 9372081008709192351820) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 9224263824355973709832) (lf 16577798375) (lf 16577798375)) (node (lf 3359055) (lf 7748524314949199642662) (lf 3359055) (lf 3359055))) (node (node (lf 3959808011) (lf 7379409277394614468624) (lf 3959808011) (lf 3959808011)) (node (lf 14832738501) (lf 891790796242821134) (lf 14832738501) (lf 14832738501)) (node (lf 1675405039931916340) (lf 675618012786769934) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3441023))) (node (node (node (lf 774704907479523460) (lf 774708756708950046) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93696104730989123407757334) (lf 9298113862040845713436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 107762944606258) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056893) (lf 7748380190965030502422) (lf 1056893) (lf 1056893))) (node (node (lf 100615985504407) (lf 837765192699297838) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091053) (lf 7527109347266800336942) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 9002650693891923230728) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 9003056027753991962650) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 1080976068271767619) (lf 1318945) (lf 1318945)) (node (lf 1026937276964839556) (lf 88519813136392) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136905372803301) (lf 6124994649384040972300) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408225) (lf 1107993268392067122) (lf 3408225) (lf 3408225))) (node (node (lf 103365905588364) (lf 6346382606463792283672) (lf 103365905588364) (lf 103365905588364)) (node (lf 14966972615) (lf 747686058896179222) (lf 14966972615) (lf 14966972615)) (node (lf 69827109511255) (lf 9224065669270903930894) (lf 69827109511255) (lf 69827109511255)) (lf 774708755769425936))))) (node (node (node (node (node (lf 17314627594) (lf 819744752043212816) (lf 17314627594) (lf 17314627594)) (node (lf 3288719375) (lf 6346391613663047041048) (lf 3288719375) (lf 3288719375)) (node (lf 1695887) (lf 891801246972297238) (lf 1695887) (lf 1695887)) (node (lf 1684415537855774774) (lf 945833992576598030) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1171471) (lf 837759151492251678) (lf 1171471) (lf 1171471)) (node (lf 855785096552431766) (lf 7895963155152276619294) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103366625961301253300994070) (lf 141301337702450) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105593) (lf 891795194289471510) (lf 2105593) (lf 2105593))) (node (node (lf 118209782210711) (lf 963865988708352046) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341807) (lf 8855401021365870575662) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 675614714251886600) (lf 8523604047) (lf 8523604047)) (node (lf 3309863) (lf 945847186716147748) (lf 3309863) (lf 3309863))) (node (node (lf 1319071) (lf 963883580894396494) (lf 1319071) (lf 1319071)) (node (lf 1468220762355195970) (lf 891801246032773128) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136905372803273) (lf 8559964867118130970636) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195235) (lf 1107994367903711282) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1188989886728896521) (lf 1144003925214478352) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703081) (lf 7379472332187444281368) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 891801247240732698) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955257345633878072) (lf 1098956382189010958) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113261375897743) (lf 1144003926154002462) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416639157) (lf 7379508369780556333096) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 1107993271278157892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 9076743922658138800150) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 1116991674574110772) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 9150422830154240180278) (lf 17114325167) (lf 17114325167)) (node (lf 778273) (lf 891787497707962376) (lf 778273) (lf 778273)) (node (lf 3359031) (lf 1107993268392067108) (lf 3359031) (lf 3359031))) (node (node (lf 127005875314855) (lf 1135024764781297750) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 88520081571852) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114734799) (lf 1098955282677268492) (lf 17114734799) (lf 17114734799)) (node (lf 3178869) (lf 9002956971651933814852) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1006739467) (lf 963859940656201752) (lf 1006739467) (lf 1006739467)) (node (lf 168229171806259) (lf 7896107267041817853976) (lf 168229171806259) (lf 168229171806259)) (node (lf 118211795902611) (lf 107762944606244) (lf 118211795902611) (lf 118211795902611)) (node (lf 17114833147) (lf 9076743918260092289038) (lf 17114833147) (lf 17114833147))) (node (node (lf 7674638256168252850316) (lf 1134999473396146216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8254873627) (lf 9150548923247225389096) (lf 8254873627) (lf 8254873627)) (node (lf 2056413) (lf 1098993768604794962) (lf 2056413) (lf 2056413)) (node (lf 3326229) (lf 747682203894595610) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 927843788759089210) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 9372026955618059157562) (lf 2105533) (lf 2105533)) (node (lf 1990885) (lf 945830694041829384) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 945847186716246054) (lf 3342661) (lf 3342661))) (node (node (lf 128104447402121) (lf 7379382255796850196496) (lf 128104447402121) (lf 128104447402121)) (node (lf 936859236700815496) (lf 725164211931660302) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846332147) (lf 7305793435686459179020) (lf 16846332147) (lf 16846332147)) (lf 3244411))) (node (node (node (lf 9887652997286160605194) (lf 918823944650850332) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1499191) (lf 6862999529118679597084) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 891803996489564198) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093889002893577470014) (lf 747680004066017302) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 30238650343447) (lf 963864889196724268) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 9371864818334892130348) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 630578717978099720) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 9076680874462378754074) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550798350) (lf 1080973872671359048) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463588810818) (lf 9372081014206750490710) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1892519) (lf 9224416946743304585224) (lf 1892519) (lf 1892519)) (node (lf 3195219) (lf 8560235097389424853030) (lf 3195219) (lf 3195219))) (node (node (lf 1417261) (lf 6862963493724590800912) (lf 1417261) (lf 1417261)) (node (lf 990906280989720716) (lf 1157540562485264398) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139104933028021) (lf 9076473702282449567758) (lf 139104933028021) (lf 139104933028021)) (lf 100066497421366)))) (node (node (node (node (lf 10872832132) (lf 918823943845543952) (lf 10872832132) (lf 10872832132)) (node (lf 12819226791) (lf 7379409281792660979736) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1098966829831716886) (lf 1712209) (lf 1712209)) (node (lf 140204310192311) (lf 1125977980355772430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 43433863553039) (lf 918823944785068062) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651826838) (lf 6641611579735509680158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 135247849472033) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 1107967979624480790) (lf 3195139) (lf 3195139))) (node (node (lf 963870386419859607) (lf 1144009973803499566) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309023) (lf 9372062977818008420398) (lf 4228309023) (lf 4228309023)) (node (lf 1827023) (lf 9076473698983914684424) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 1125991174495322148) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 1117005968225271886) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 1157552656710696968) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 6125012663782550487052) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342691) (lf 1108000964973576242) (lf 3342691) (lf 3342691)))) (node (node (node (lf 110510650499205) (lf 756694357796782104) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702673) (lf 7379481339386699038744) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 1044923634571608090) (lf 16174948557) (lf 16174948557)) (node (lf 136905641238713) (lf 7748515294555805351950) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 82209907356971112272592904) (lf 810740302842593320) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622761) (lf 7896026211044618059816) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 1157562556342026308) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 9224416954439885979670) (lf 3293453) (lf 3293453))) (node (node (lf 1270046982634954762) (lf 837769590745808950) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 499761) (lf 7896161326730020814902) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 1107960283042971656) (lf 1827037) (lf 1827037)) (node (lf 3375425) (lf 1098987168514752548) (lf 3375425) (lf 3375425))) (node (node (lf 1035927981128999074) (lf 1135039055815114819) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485877768) (lf 882782497342234636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139654084739278) (lf 7231871351402665394188) (lf 139654084739278) (lf 139654084739278)) (node (lf 3211639) (lf 9224416979728653418564) (lf 3211639) (lf 3211639)))) (node (node (node (lf 122891) (lf 1144003925751349272) (lf 122891) (lf 122891)) (node (lf 4094074931) (lf 6346391615862070296604) (lf 4094074931) (lf 4094074931)) (node (lf 1089988771796639890) (lf 115459526115364) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1144052860663513274) (lf 9076897040647423164430) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14161207443) (lf 783720897659125804) (lf 14161207443) (lf 14161207443)) (node (lf 104466222637210) (lf 9372080988917983051816) (lf 104466222637210) (lf 104466222637210)) (node (lf 2056415) (lf 1126015366369067090) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 9076545766473557393434) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280076) (lf 963872580610580538) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 9298239987019668127816) (lf 1450145) (lf 1450145)) (node (lf 1990819) (lf 1125974681821003784) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 1125991174495420454) (lf 3293511) (lf 3293511))) (node (node (lf 1044931881915957384) (lf 6346382602065745772560) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1687756) (lf 141296773922830) (lf 1687756) (lf 1687756)) (node (lf 16846315731) (lf 8560181039900245147660) (lf 16846315731) (lf 16846315731)) (lf 3416479))) (node (node (node (lf 112709673787525) (lf 963859940924637212) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638307680279) (lf 7379517370382741323804) (lf 34638307680279) (lf 34638307680279)) (node (lf 134154714497220) (lf 1157540564095877158) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114816759) (lf 945838390623109142) (lf 17114816759) (lf 17114816759))) (node (node (lf 1252030385236410391) (lf 1135001675037114412) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107381) (lf 9371909854331165917228) (lf 12685107381) (lf 12685107381)) (node (lf 1810637) (lf 639585916293333000) (lf 1810637) (lf 1810637)) (node (lf 3473695) (lf 9002902905366661087258) (lf 3473695) (lf 3473695))) (node (node (lf 122606218076311) (lf 1135017065582231619) (lf 122606218076311) (lf 122606218076311)) (node (lf 117111478853765) (lf 9372081032898448162936) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 639588115316588556) (lf 1908841) (lf 1908841)) (node (lf 3473749) (lf 9003056034351061729318) (lf 3473749) (lf 3473749))) (node (node (lf 3020201997) (lf 7379517363785671557136) (lf 3020201997) (lf 3020201997)) (node (lf 1504253957957607438) (lf 1107974028549603342) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 9298276040563618513108) (lf 693632411296284686) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 139648916504643)))) (node (node (node (node (lf 107761535877253) (lf 954842291477438480) (lf 107761535877253) (lf 107761535877253)) (node (lf 1450033) (lf 9297870665461944008728) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 1125988427595989014) (lf 5436465169) (lf 5436465169)) (node (lf 9372063017957968232630) (lf 7748380186566983991310) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 9961593105864873598986) (lf 954849988058832926) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825655849) (lf 7379508364282998194206) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 891820483057057825) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 9224254824853300346902) (lf 3260675) (lf 3260675))) (node (node (lf 84628054252200188107210760) (lf 900818892459933748) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 7822257255745224917044) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 7231817306008113594376) (lf 17114587351) (lf 17114587351)) (node (lf 3309867) (lf 127550328553508) (lf 3309867) (lf 3309867))) (node (node (lf 160532187676709) (lf 963886879429279828) (lf 160532187676709) (lf 160532187676709)) (node (lf 126458200129735) (lf 1157562552315494408) (lf 126458200129735) (lf 126458200129735)) (node (lf 9150666052579047833768) (lf 8559982881516640485388) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3285391) (lf 1126027458379579442) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187435657) (lf 810731500307120152) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686381) (lf 7822230218754297856024) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 1157562553523453978) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315186360) (lf 9224254820455253835790) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 79724190736521) (lf 900812295390167080) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 8855274917277769089064) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 1157552660871446598) (lf 8120901717) (lf 8120901717)) (node (lf 3375377) (lf 84665751076890) (lf 3375377) (lf 3375377))) (node (node (lf 10671595675) (lf 954863187500105782) (lf 10671595675) (lf 10671595675)) (node (lf 1564861) (lf 9150666024534118629430) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 7305658325498614562824) (lf 1810641) (lf 1810641)) (node (lf 3506497) (lf 1098993765584617508) (lf 3506497) (lf 3506497))) (node (node (lf 22542605918217) (lf 1144052854756982908) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 1157540562351046668) (lf 110514274869385) (lf 110514274869385)) (node (lf 139653413453998) (lf 9224119711366920847372) (lf 139653413453998) (lf 139653413453998)) (node (lf 3408249) (lf 9224317901636362715206) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42332338626571) (lf 774708756574732316) (lf 42332338626571) (lf 42332338626571)) (node (lf 7852171315) (lf 6346436651858344083484) (lf 7852171315) (lf 7852171315)) (node (lf 6241820755) (lf 134151224066084) (lf 6241820755) (lf 6241820755)) (node (lf 114852675792889672658288700) (lf 6125012669280108625942) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5704491033) (lf 837764099630121004) (lf 5704491033) (lf 5704491033)) (node (lf 137451571470490) (lf 9371765739143089799212) (lf 137451571470490) (lf 137451571470490)) (node (lf 1728667) (lf 1157560359734657128) (lf 1728667) (lf 1728667)) (node (lf 3162395) (lf 945840589646479386) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489084556) (lf 1144016570873266234) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 565315) (lf 9372081006510169096264) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 9002893888271801679880) (lf 16443547845) (lf 16443547845)) (node (lf 3457353) (lf 9002893904764476096550) (lf 3457353) (lf 3457353))) (node (node (lf 3959808045) (lf 6346391609265000529936) (lf 3959808045) (lf 3959808045)) (node (lf 12249052440094493409292) (lf 141296774037518) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66528305913909) (lf 9076743917160580661260) (lf 66528305913909) (lf 66528305913909)) (lf 3359103))) (node (node (node (lf 112710479093893) (lf 1134996726765027356) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633258007) (lf 7527172387765978988572) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 1157560355305472038) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099733975230) (lf 747680004871340054) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421443301523) (lf 810743601377476654) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058205) (lf 7379508373079091216430) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 7305550239107557474312) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 9002956948562189631514) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843104918) (lf 954875282128011340) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 954875284611965060) (lf 725162012505718792) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66527500509225) (lf 9224011624975863758860) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490135) (lf 945863679390810162) (lf 3490135) (lf 3490135))) (node (node (lf 103365905588364) (lf 7896107262643771342864) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448519) (lf 725164212468531222) (lf 14027448519) (lf 14027448519)) (node (lf 9298262528114529304756) (lf 8559982882616152113166) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 734173610343907344)))) (node (node (node (node (lf 40134926016521) (lf 1116982327450206224) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 7379454317788934766616) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 1157516374034399258) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 882783596854001678) (lf 2039929) (lf 2039929))) (node (node (lf 113811198828687) (lf 1116982328389730334) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 9372080983420424912926) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 1044942876494856260) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326211) (lf 9076689879462610255894) (lf 3326211) (lf 3326211))) (node (node (lf 828750302635278472) (lf 954862087988478004) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292335) (lf 9298239976024551850036) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 9224065665972369047560) (lf 17114587295) (lf 17114587295)) (node (lf 3227955) (lf 891820483057057828) (lf 3227955) (lf 3227955))) (node (node (lf 161631296618535) (lf 1144030862041055299) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259987013) (lf 1157507577001721868) (lf 57729259987013) (lf 57729259987013)) (node (lf 7583932461) (lf 76969169682444) (lf 7583932461) (lf 7583932461)) (node (lf 3457393) (lf 8560181070686570725444) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900803498022609028) (lf 900803493190197272) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32439284441139) (lf 7896026202248525037592) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522263958689046594) (lf 3355738145) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 207816154382459) (lf 9076689875064563744782) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 97316510998665) (lf 963862690173468712) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341811) (lf 7896107275837910876200) (lf 4228341811) (lf 4228341811)) (node (lf 8120901657) (lf 1126008769299300422) (lf 8120901657) (lf 8120901657)) (node (lf 3522833) (lf 1044919782924910618) (lf 3522833) (lf 3522833))) (node (node (lf 10671579283) (lf 1135007172595253302) (lf 10671579283) (lf 10671579283)) (node (lf 2105535) (lf 8855337977568157040698) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 9076545756577952743432) (lf 1712289) (lf 1712289)) (node (lf 3195205) (lf 1126027458379579428) (lf 3195205) (lf 3195205))) (node (node (lf 57727112224777) (lf 6198790635077291409424) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 1125988426924900364) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145137) (lf 1044912086343630860) (lf 16175145137) (lf 16175145137)) (node (lf 3506553) (lf 9003056058540317540434) (lf 3506553) (lf 3506553)))) (node (node (node (lf 24740957921293) (lf 819744752848519196) (lf 24740957921293) (lf 24740957921293)) (node (lf 134153036562613) (lf 6862963500321660567580) (lf 134153036562613) (lf 134153036562613)) (node (lf 7852433477) (lf 141304022384676) (lf 7852433477) (lf 7852433477)) (node (lf 1153060609606975676) (lf 8559982887014198624278) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 151738242007064) (lf 918828887084392492) (lf 151738242007064) (lf 151738242007064)) (node (lf 4094124077) (lf 8855274919476792344620) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 1157562559563251828) (lf 1810525) (lf 1810525)) (node (lf 3293467) (lf 1125984577425653786) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 927851479636181059) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 9298239993616737894484) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 8560235080896750436360) (lf 15638257863) (lf 15638257863)) (node (lf 3440975) (lf 8560181054193896308774) (lf 3440975) (lf 3440975))) (node (node (lf 163831125229612) (lf 7526983229984559317008) (lf 163831125229612) (lf 163831125229612)) (node (lf 13758931085) (lf 891801246435426318) (lf 13758931085) (lf 13758931085)) (node (lf 1675407238955171892) (lf 7231799294908138962958) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3473791))) (node (node (node (lf 918820095555379332) (lf 783715955963707422) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101717107859607) (lf 9372026939125384740892) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 107760797122610) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056889) (lf 8560036930209727168534) (lf 1056889) (lf 1056889))) (node (node (lf 118208171548823) (lf 900815593925050414) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091037) (lf 8855274920576303972398) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 9224011622776840503304) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 9224416956638909235226) (lf 3326245) (lf 3326245))) (node (node (lf 270367) (lf 1117004868713644108) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 747672307484598280) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 675616913275142156) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440993) (lf 1126007667169984562) (lf 3440993) (lf 3440993))) (node (node (lf 12617883788) (lf 6641530511643681980440) (lf 12617883788) (lf 12617883788)) (node (lf 1695943) (lf 1157516373765963798) (lf 1695943) (lf 1695943)) (node (lf 69827109511223) (lf 747675606019506190) (lf 69827109511223) (lf 69827109511223)) (lf 774698305241579536))))) (node (node (node (node (node (lf 1204357) (lf 837759150552727568) (lf 1204357) (lf 1204357)) (node (lf 3154436111) (lf 6420178589958019465240) (lf 3154436111) (lf 3154436111)) (node (lf 14966972615) (lf 945844442500841494) (lf 14966972615) (lf 14966972615)) (node (lf 140204444672215) (lf 1044913185855143950) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 17043571204107) (lf 837756396606275614) (lf 17043571204107) (lf 17043571204107)) (node (lf 1107989974287311014) (lf 6862963501421172195358) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 103367511432038939215151126) (lf 127554154201138) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105585) (lf 945838390623223830) (lf 2105585) (lf 2105585))) (node (node (lf 819742003801809042) (lf 1080959579020197934) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341791) (lf 9150548926545760272430) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 7231799291609604079624) (lf 6375989279) (lf 6375989279)) (node (lf 3326247) (lf 1044926379994693668) (lf 3326247) (lf 3326247))) (node (node (lf 1319069) (lf 963883575726948419) (lf 1319069) (lf 1319069)) (node (lf 1468220762757849154) (lf 945844441561317384) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 136905372803241) (lf 9002686724887965515788) (lf 136905372803241) (lf 136905372803241)) (node (lf 3228003) (lf 1126008766681628722) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1188989886728962057) (lf 734172511369134104) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703057) (lf 7527046284777389129752) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 1157533966220705818) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554793) (lf 1107963581577969678) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187857) (lf 774711505823563816) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 7822230227550390878248) (lf 12416639145) (lf 12416639145)) (node (lf 1108003719927611542) (lf 1107993269130674244) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 9224317875248083648534) (lf 3178761) (lf 3178761))) (node (node (lf 32437673615371) (lf 1135006073083625524) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325151) (lf 8855337975369133785142) (lf 17114325151) (lf 17114325151)) (node (lf 1056861) (lf 945830694041714696) (lf 1056861) (lf 1056861)) (node (lf 3522871) (lf 1126007667169984548) (lf 3522871) (lf 3522871))) (node (node (lf 127005875364007) (lf 1144031964036055126) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 141296639705100) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114734767) (lf 1107962482066227212) (lf 17114734767) (lf 17114734767)) (node (lf 3277173) (lf 9076743947946906239044) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1812045835) (lf 1080953530968047640) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 7822338305145354944536) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 141300398063652) (lf 14295916691) (lf 14295916691)) (node (lf 140204713140411) (lf 9224317870850037137422) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 7674638256168252850312) (lf 1144006675268616232) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 94905178124558541550665754) (lf 9298239969427482083368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 1157559258746617938) (lf 1810587) (lf 1810587)) (node (lf 3211543) (lf 7231871359099246788634) (lf 3211543) (lf 3211543))) (node (node (lf 1946378253) (lf 927843783054745658) (lf 1946378253) (lf 1946378253)) (node (lf 1515697) (lf 9372062984415078187066) (lf 1515697) (lf 1515697)) (node (lf 1876131) (lf 1044909887320375304) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 1044926379994791974) (lf 3162439) (lf 3162439))) (node (node (lf 128104984289417) (lf 7822104113566684741648) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249747592) (lf 1157509776159227918) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443662547) (lf 7748515293456293724172) (lf 16443662547) (lf 16443662547)) (lf 3277179))) (node (node (node (lf 9887797121270329483274) (lf 918820090991370268) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 31339772796967) (lf 7379508363183486566428) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 891803994342080550) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 115457138711704186634616894) (lf 82466727821334) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47830836387863) (lf 1080958479508570156) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 8855401020266358947884) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 8559919828922833928200) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 9224254827052323602458) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614550765582) (lf 1080973869248479299) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857246274) (lf 9298276037806919712880) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 16577781959) (lf 9224470989938833129480) (lf 16577781959) (lf 16577781959)) (node (lf 3277139) (lf 9002956955159259398182) (lf 3277139) (lf 3277139))) (node (node (lf 3288703013) (lf 7379472327789397770256) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 1044923633766301710) (lf 1695823) (lf 1695823)) (node (lf 136905641074869) (lf 9224047654872394416142) (lf 136905641074869) (lf 136905641074869)) (lf 102265520676922)))) (node (node (node (node (lf 9463472261) (lf 918813493921603600) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 7526983234382605828120) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 1107967979624341526) (lf 5436465229) (lf 5436465229)) (node (lf 135805189939383) (lf 747675606824828942) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 43432789794827) (lf 927831144039825438) (lf 43432789794827) (lf 43432789794827)) (node (lf 1107989974220062870) (lf 6862972508620426952734) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068499) (lf 141303753916466) (lf 135804653068499) (lf 135804653068499)) (node (lf 3219847) (lf 1125982378402398230) (lf 3219847) (lf 3219847))) (node (node (lf 963870386419851410) (lf 819754099167117364) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341879) (lf 6863008549512073887796) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 693629111821877256) (lf 2089183) (lf 2089183)) (node (lf 3195179) (lf 107756703334436) (lf 3195179) (lf 3195179))) (node (node (lf 29140078370853) (lf 1135020366734786638) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575865450695) (lf 1098966828892192776) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052579048063144) (lf 693631311784656908) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178857) (lf 1126015363751493682) (lf 3178857) (lf 3178857)))) (node (node (node (lf 92919001325701) (lf 774708756306296856) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686383) (lf 6715425574329711493144) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 1098966830100152346) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315284712) (lf 8560172033800502018062) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 82209907429036952849072140) (lf 819747502097350696) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 8855256902879259574312) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 945864784204152902) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 9076897045045469675542) (lf 3326221) (lf 3326221))) (node (node (lf 1270046982769172490) (lf 900819991971561526) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 466977) (lf 8855401025763917086774) (lf 466977) (lf 466977)) (node (lf 1827025) (lf 1125974681820889096) (lf 1827025) (lf 1827025)) (node (lf 3408193) (lf 1107994367903711268) (lf 3408193) (lf 3408193))) (node (node (lf 1035927981531652258) (lf 1144046257687216240) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99135754527527676485861384) (lf 882794047046451212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139654084739246) (lf 7305658327697637818380) (lf 139654084739246) (lf 139654084739246)) (node (lf 3252619) (lf 9076897070334237114436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 221195) (lf 734173611149213724) (lf 221195) (lf 221195)) (node (lf 64325524299827) (lf 6862900449926877265948) (lf 64325524299827) (lf 64325524299827)) (node (lf 1744981) (lf 141301337702436) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 9224470993237368012814) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 810742501865848876) (lf 14161240211) (lf 14161240211)) (node (lf 137451705696443) (lf 7822230229749414133804) (lf 137451705696443) (lf 137451705696443)) (node (lf 1826971) (lf 1157562557281550418) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 9224119719063502241818) (lf 3424537) (lf 3424537))) (node (node (lf 103914386186381) (lf 1080966176089964602) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 9372026963314640552008) (lf 2105521) (lf 2105521)) (node (lf 133056343867554) (lf 7305793433487435923464) (lf 133056343867554) (lf 133056343867554)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663))) (node (node (lf 1044936279962468488) (lf 6641530507245635469328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 747686058359308302) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 9224263826554996965388) (lf 2007157) (lf 2007157)) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 963856087936163868) (lf 95118293082253) (lf 95118293082253)) (node (lf 65425170161715) (lf 7896026204447548293148) (lf 65425170161715) (lf 65425170161715)) (node (lf 134155184283844) (lf 1044926379994693665) (lf 134155184283844) (lf 134155184283844)) (node (lf 17114816703) (lf 1044917583901655062) (lf 17114816703) (lf 17114816703))) (node (node (lf 1252047977422454807) (lf 1135001672419401772) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107373) (lf 9372026947921477763116) (lf 12685107373) (lf 12685107373)) (node (lf 2072797) (lf 6124958618387998687240) (lf 2072797) (lf 2072797)) (node (lf 3490079) (lf 9076689881661633511450) (lf 3490079) (lf 3490079))) (node (node (lf 122606218043535) (lf 1144024267454660680) (lf 122606218043535) (lf 122606218043535)) (node (lf 125908377247941) (lf 725156514947497992) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 6124958620587021942796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359063) (lf 9076843010646034153510) (lf 3359063) (lf 3359063))) (node (node (lf 368677) (lf 7822257235954015617040) (lf 368677) (lf 368677)) (node (lf 12322848423588720590862) (lf 1157560353694859278) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9298276040563618513076) (lf 7231817309306648477710) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 734170311808974864)))) (node (node (node (node (lf 1122313) (lf 963859940119330832) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 9371657641756916432920) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 84664811528218) (lf 5436448841) (lf 5436448841)) (node (lf 9150697582724241866934) (lf 8560036925811680657422) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 96217938927759) (lf 963859941058854942) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 7822230222052832739358) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 891820489163980868) (lf 135804116164759) (lf 135804116164759)) (node (lf 3285391) (lf 7748524306153106620438) (lf 3285391) (lf 3285391))) (node (node (lf 101715094462601) (lf 900818886352986164) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325111) (lf 7896044232040197341236) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 7305604282303086018568) (lf 14967038111) (lf 14967038111)) (node (lf 3326251) (lf 134148203626532) (lf 3326251) (lf 3326251))) (node (node (lf 1368103) (lf 1080980469741125716) (lf 1368103) (lf 1368103)) (node (lf 126458200178887) (lf 725157614727577612) (lf 126458200178887) (lf 126458200178887)) (node (lf 9150666052578913616040) (lf 9002704739286475030540) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375473) (lf 1108019656671526962) (lf 3375473) (lf 3375473)))) (node (node (node (lf 110512261177481) (lf 819744752580083736) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653521) (lf 7896017195049270280216) (lf 11879653521) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 91262015537185) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153058410180968632) (lf 7748524301755060109326) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 114908697059469) (lf 918826693899681832) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622809) (lf 9150422822457658785832) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 1098987171535028294) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 882790193923653658) (lf 3440913) (lf 3440913))) (node (node (lf 102814874558611) (lf 963870386754863158) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564857) (lf 9298239977124063477814) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 7748380183268449107976) (lf 2105565) (lf 2105565)) (node (lf 3522881) (lf 1108000964973576228) (lf 3522881) (lf 3522881))) (node (node (lf 57727112241189) (lf 1144052852273938499) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 1044923633632083980) (lf 128107132035271) (lf 128107132035271)) (node (lf 1974385) (lf 882782497342373900) (lf 1974385) (lf 1974385)) (node (lf 3424633) (lf 9003056051943247773766) (lf 3424633) (lf 3424633)))) (node (node (node (lf 24740957888523) (lf 774704902311346204) (lf 24740957888523) (lf 24740957888523)) (node (lf 7852171301) (lf 6641584557038233780252) (lf 7852171301) (lf 7852171301)) (node (lf 64327135158341) (lf 141303619682340) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245789) (lf 693636809342795798) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5704687641) (lf 837764093187670060) (lf 5704687641) (lf 5704687641)) (node (lf 137451705688218) (lf 7379535393577343860780) (lf 137451705688218) (lf 137451705688218)) (node (lf 16846053531) (lf 1157562558757945448) (lf 16846053531) (lf 16846053531)) (node (lf 3195163) (lf 1044919782925025306) (lf 3195163) (lf 3195163))) (node (node (lf 990895282853224602) (lf 1144016568389754938) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 581699) (lf 9298113888429124780108) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 7748524298456525225992) (lf 134155989721284) (lf 134155989721284)) (node (lf 3539273) (lf 9076680881059448520742) (lf 3539273) (lf 3539273))) (node (node (lf 3154485259) (lf 6420178585559972954128) (lf 3154485259) (lf 3154485259)) (node (lf 14027432133) (lf 882794047180668942) (lf 14027432133) (lf 14027432133)) (node (lf 68727329169461) (lf 9076842996352382992396) (lf 68727329169461) (lf 68727329169461)) (lf 3383707))) (node (node (node (lf 112711552835717) (lf 1144003926019784732) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 7822338307344378200092) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 1125991177113255974) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105473) (lf 7231871356900223533078) (lf 2105473) (lf 2105473))) (node (node (lf 100615582834835) (lf 819750800632234030) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 7748272096877392019464) (lf 16980353229) (lf 16980353229)) (node (lf 3227941) (lf 9076743924857162055706) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843104910) (lf 963882481382768716) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026932878649892996) (lf 725164211529007112) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1621357445551554600) (lf 5682272791614206427148) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3318163) (lf 1044942872669356082) (lf 3318163) (lf 3318163))) (node (node (lf 12617908397) (lf 9372080975723843518480) (lf 12617908397) (lf 12617908397)) (node (lf 114912858267791) (lf 82465788272662) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040562678857908) (lf 9002704740385986658318) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 711647910458277904)))) (node (node (node (node (lf 40134926082057) (lf 1116971880478695440) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 7895963151853741735960) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 88521021210650) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393833) (lf 891790796242960398) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95668115996815) (lf 1116979577060089886) (lf 95668115996815) (lf 95668115996815)) (node (lf 8120639541) (lf 7379481348182792060968) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 1044942874347372612) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 9224263832052555104278) (lf 3350935) (lf 3350935))) (node (node (lf 101165808427144) (lf 954862082686738484) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819292319) (lf 9372026952319524274228) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 747672307484622856) (lf 778333) (lf 778333)) (node (lf 3277107) (lf 945863679390810148) (lf 3277107) (lf 3277107))) (node (node (lf 161631833489447) (lf 1080981569252753494) (lf 161631833489447) (lf 161631833489447)) (node (lf 40136939708425) (lf 725164211797442572) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389238829) (lf 882782497342259212) (lf 8389238829) (lf 8389238829)) (node (lf 3482023) (lf 9002902928456405270596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294115631236) (lf 918823944382414872) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1378133375436881971) (lf 7379535382582227583000) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 185823102918722) (lf 10804936740) (lf 185823102918722) (lf 185823102918722)) (node (lf 1702429936701104186) (lf 9224263827654508593166) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 114908697043081) (lf 1080956280485314600) (lf 114908697043081) (lf 114908697043081)) (node (lf 3959840795) (lf 9298059825442386935848) (lf 3959840795) (lf 3959840795)) (node (lf 1810643) (lf 1157562556476244038) (lf 1810643) (lf 1810643)) (node (lf 3178773) (lf 1098962979258662938) (lf 3178773) (lf 3178773))) (node (node (lf 12550660251) (lf 1144014371850010678) (lf 12550660251) (lf 12550660251)) (node (lf 1548473) (lf 9150485882748046737466) (lf 1548473) (lf 1548473)) (node (lf 1153043565163184288) (lf 9224119709167897591816) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3227973) (lf 1126035154961088548) (lf 3227973) (lf 3227973))) (node (node (lf 89462576903014139050622984) (lf 6346364587667236257808) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128106595131529) (lf 1157562552583929868) (lf 128106595131529) (lf 128106595131529)) (node (lf 16174948529) (lf 1098955282677383180) (lf 16174948529) (lf 16174948529)) (node (lf 3539321) (lf 9076843034835289964626) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42333143965709) (lf 837759151358033948) (lf 42333143965709) (lf 42333143965709)) (node (lf 16376070325) (lf 7379472334386467536924) (lf 16376070325) (lf 16376070325)) (node (lf 102762974726248130400632900) (lf 141298384650278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153060609606779068) (lf 9002704744784033169430) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 151738242203672) (lf 927836092177694764) (lf 151738242203672) (lf 151738242203672)) (node (lf 4094124061) (lf 9297996777246626889772) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 1157562559697469558) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 7305793443383040573466) (lf 3391773) (lf 3391773))) (node (node (lf 17044242358287) (lf 954873083104755784) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953868503918762827842) (lf 9372081013107238862932) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 15638257831) (lf 9002956938666584981512) (lf 15638257831) (lf 15638257831)) (node (lf 3457359) (lf 9002902911963730853926) (lf 3457359) (lf 3457359))) (node (node (lf 163830319906826) (lf 7895918111459421437968) (lf 163830319906826) (lf 163830319906826)) (node (lf 14832738445) (lf 891790800202547214) (lf 14832738445) (lf 14832738445)) (node (lf 139104933028083) (lf 7305586271203111387150) (lf 139104933028083) (lf 139104933028083)) (lf 3506559))) (node (node (node (lf 918828891648401540) (lf 783713201077731358) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669463) (lf 9372080982320913285148) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907527) (lf 108862456250418) (lf 65427317907527) (lf 65427317907527)) (node (lf 1056881) (lf 9076545764274534137878) (lf 1056881) (lf 1056881))) (node (node (lf 118209782161559) (lf 918829992434565166) (lf 118209782161559) (lf 118209782161559)) (node (lf 9298010295745849426076) (lf 9297996778346138517550) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376054863) (lf 5682272789415183171592) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 91262820859940) (lf 3162407) (lf 3162407))) (node (node (lf 270365) (lf 1135019267223158860) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 747686057956655112) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 7231799293808627335180) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473761) (lf 945864778902454322) (lf 3473761) (lf 3473761))) (node (node (lf 103365905588364) (lf 6862891440528599253016) (lf 103365905588364) (lf 103365905588364)) (node (lf 13893165199) (lf 88520752775190) (lf 13893165199) (lf 13893165199)) (node (lf 66528440148023) (lf 78068681310222) (lf 66528440148023) (lf 66528440148023)) (lf 783715955024183312))))) (node (node (node (node (node (lf 1335429) (lf 900809545336029200) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 6641539518842936737816) (lf 11879702695) (lf 11879702695)) (node (lf 122609439662223) (lf 1044923634303172630) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672183) (lf 1098956382188896270) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 25840603766799) (lf 900809546275553310) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974287310998) (lf 7379472335485979164702) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215052822) (lf 141302814277682) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 1044917583901769750) (lf 3162371) (lf 3162371))) (node (node (lf 963857191877664914) (lf 1116988376039227438) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341883) (lf 9371909855430677545006) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 7305586267904576503816) (lf 8523603999) (lf 8523603999)) (node (lf 3424553) (lf 1098969576328445988) (lf 3424553) (lf 3424553))) (node (node (lf 1319065) (lf 1080977171206242382) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 1044909887320236040) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789159081) (lf 9076473701182937939980) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260771) (lf 1044950569250865202) (lf 3260771) (lf 3260771)))) (node (node (node (lf 84122371432581) (lf 702645109250031640) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702701) (lf 8855211858086892765208) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 945844442769276954) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554745) (lf 1125977980355887118) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9346855575561) (lf 783718705078321192) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639129) (lf 6863008542915004121128) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553853078) (lf 1157560357318737988) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 9003056025554968707094) (lf 3211529) (lf 3211529))) (node (node (lf 10404224882845128286218) (lf 1144013272338382900) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516145) (lf 9150485880549023481910) (lf 516145) (lf 516145)) (node (lf 663585) (lf 1044909887320260616) (lf 663585) (lf 663585)) (node (lf 3391803) (lf 945864778902454308) (lf 3391803) (lf 3391803))) (node (node (lf 819750800968704162) (lf 1117024659922944112) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 99135754527527676485877828) (lf 747686058225090572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16174932143) (lf 1125976880844144652) (lf 16174932143) (lf 16174932143)) (node (lf 3309941) (lf 9224317900536851087428) (lf 3309941) (lf 3309941)))) (node (node (node (lf 106507) (lf 1116982327987077144) (lf 106507) (lf 106507)) (node (lf 31339638579237) (lf 9372026936926361485336) (lf 31339638579237) (lf 31339638579237)) (node (lf 133604958691475) (lf 108862456250404) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980598971) (lf 9076842997451894620174) (lf 16980598971) (lf 16980598971))) (node (node (lf 7674638256168252833928) (lf 1144006672785104936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 138001394393243) (lf 9372026945722454507560) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827027) (lf 1108000967859552338) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 7305658335394219212826) (lf 3277079) (lf 3277079))) (node (node (lf 51129237069837) (lf 954865386523361338) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 8855401035659521736776) (lf 1515681) (lf 1515681)) (node (lf 1990887) (lf 1098953083654127624) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 1098969576328544294) (lf 3211591) (lf 3211591))) (node (node (lf 828759099802173576) (lf 7895891089861657165840) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1044949476249731208) (lf 88520215789582) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16846348531) (lf 9002893890470824935436) (lf 16846348531) (lf 16846348531)) (lf 3309947))) (node (node (node (lf 9887797121271134789642) (lf 927831143905607708) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 65424767508519) (lf 7822230220953321111580) (lf 65424767508519) (lf 65424767508519)) (node (lf 120960574963908) (lf 1157533967026012198) (lf 120960574963908) (lf 120960574963908)) (node (lf 14093889002893577273406) (lf 882787994900398102) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 47832447000599) (lf 1080958476085649452) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 9150548925446248644652) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 5534662808028219293704) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 7748524308352129875994) (lf 3408159) (lf 3408159))) (node (node (lf 87421577519247) (lf 1117002669690388552) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747322053) (lf 9372063014101892137072) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 5534662810227242549260) (lf 16577781927) (lf 16577781927)) (node (lf 3293523) (lf 9076743931454231822374) (lf 3293523) (lf 3293523))) (node (node (lf 3288702989) (lf 7379508356586416799760) (lf 3288702989) (lf 3288702989)) (node (lf 1504253957957607494) (lf 1157552657113350158) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 139104664330421) (lf 693632410356760590) (lf 139104664330421) (lf 139104664330421)) (lf 116559171977283)))) (node (node (node (node (lf 13221568645) (lf 927831143100301328) (lf 13221568645) (lf 13221568645)) (node (lf 12819226767) (lf 7822131139562495524888) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 1107974029086474262) (lf 5436465225) (lf 5436465225)) (node (lf 9372063017957968363734) (lf 7231871352502177021966) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 43433863536651) (lf 927828389891956766) (lf 43433863536651) (lf 43433863536651)) (node (lf 1515577) (lf 6715425577628246376478) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 137449758998578) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 819754092724666420) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 7822239241346715402292) (lf 4228243487) (lf 4228243487)) (node (lf 1826975) (lf 6125012661583527231496) (lf 1826975) (lf 1826975)) (node (lf 3244331) (lf 108856349179940) (lf 3244331) (lf 3244331))) (node (node (lf 160531650773029) (lf 1144027565989544014) (lf 160531650773029) (lf 160531650773029)) (node (lf 117661570236615) (lf 1157560353292206088) (lf 117661570236615) (lf 117661570236615)) (node (lf 8855486620552901755048) (lf 7231817308207136849932) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178861) (lf 1099005860212703282) (lf 3178861) (lf 3178861)))) (node (node (node (lf 110511187370117) (lf 783715955561054232) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686313) (lf 6862999526919656341528) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 1157560354500165658) (lf 16174948553) (lf 16174948553)) (node (lf 9445854497302812360888) (lf 9002893891570336563214) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 82209907429036952849072136) (lf 819747495654899752) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 9150404808059149271080) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 1157540566243360838) (lf 5973401625) (lf 5973401625)) (node (lf 3211535) (lf 9224480004834669281302) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 918834390481076278) (lf 87421711769747) (lf 87421711769747)) (node (lf 401441) (lf 9150548930943806783542) (lf 401441) (lf 401441)) (node (lf 2105567) (lf 747672308289945608) (lf 2105567) (lf 2105567)) (node (lf 3440961) (lf 1126008766681628708) (lf 3440961) (lf 3440961))) (node (node (lf 1384489) (lf 1144046255204073539) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 891801246301208588) (lf 114912455614661) (lf 114912455614661)) (node (lf 131956832059566) (lf 7748380185467472363532) (lf 131956832059566) (lf 131956832059566)) (node (lf 3277175) (lf 8560235114981610897478) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1155085) (lf 711654507528044572) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 7379409283991684235292) (lf 3557187621) (lf 3557187621)) (node (lf 5973385299) (lf 127554154201124) (lf 5973385299) (lf 5973385299)) (node (lf 8389615733) (lf 9224480000436622770190) (lf 8389615733) (lf 8389615733))) (node (node (lf 115459056910483) (lf 810742495423397932) (lf 115459056910483) (lf 115459056910483)) (node (lf 1126004373065261210) (lf 7896026213243641315372) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16846151835) (lf 1157559260223012968) (lf 16846151835) (lf 16846151835)) (node (lf 3473689) (lf 882790193923768346) (lf 3473689) (lf 3473689))) (node (node (lf 121506572230797) (lf 1116994973108994106) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 9298276015816687157320) (lf 2105505) (lf 2105505)) (node (lf 16443580645) (lf 7748515291257270468616) (lf 16443580645) (lf 16443580645)) (node (lf 3375433) (lf 7748515307749944885286) (lf 3375433) (lf 3375433))) (node (node (lf 8560118009301034123400) (lf 7379400270195359711248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6241755205) (lf 1157516373229092878) (lf 6241755205) (lf 6241755205)) (node (lf 68727597867093) (lf 8560235083095773691916) (lf 68727597867093) (lf 68727597867093)) (lf 3473789))) (node (node (node (lf 112710479126669) (lf 1080953531236483100) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 7822257242551085383708) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1044926383820439590) (lf 1761367) (lf 1761367)) (node (lf 17114783967) (lf 1098960780235407382) (lf 17114783967) (lf 17114783967))) (node (node (lf 1252047979033067543) (lf 1144008874291871788) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107357) (lf 9298276000423524368428) (lf 12685107357) (lf 12685107357)) (node (lf 1810589) (lf 639585917232857096) (lf 1810589) (lf 1810589)) (node (lf 3522847) (lf 9224263834251578359834) (lf 3522847) (lf 3522847))) (node (node (lf 7010483411371519295630) (lf 1144024264971190339) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747289221) (lf 630578723279699976) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 639588116256112652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424599) (lf 9076897053841562697766) (lf 3424599) (lf 3424599))) (node (node (lf 368653) (lf 7527172381168909221904) (lf 368653) (lf 368653)) (node (lf 14027448519) (lf 1125988427059118094) (lf 14027448519) (lf 14027448519)) (node (lf 9298276040563618382004) (lf 7305604285601620901902) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 734172510832263184)))) (node (node (node (node (lf 22541666230281) (lf 963849490866397200) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 6641584554839210524696) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 88521021095962) (lf 7583965261) (lf 7583965261)) (node (lf 9372063017957162926262) (lf 9002758783581515202574) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 113810124972175) (lf 963857187447791646) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 7896017198347805163550) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 891820487016497220) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293443) (lf 8560181045397803286550) (lf 3293443) (lf 3293443))) (node (node (lf 87971199107208) (lf 918833290969448500) (lf 87971199107208) (lf 87971199107208)) (node (lf 12819325103) (lf 7822338320538517733428) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 8559982879317617229832) (lf 17114587343) (lf 17114587343)) (node (lf 3162419) (lf 135247849472036) (lf 3162419) (lf 3162419))) (node (node (lf 30239724216359) (lf 1135023665269669972) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 1157503178955145228) (lf 1646665) (lf 1646665)) (node (lf 8389533773) (lf 9224065668171392303116) (lf 8389533773) (lf 8389533773)) (node (lf 3408241) (lf 1126034055449444402) (lf 3408241) (lf 3408241)))) (node (node (node (lf 110512261243017) (lf 837759151089598488) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 9150395792063801491480) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 91270269943844) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 8560181040999756775438) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059465) (lf 927833893154439208) (lf 114908697059465) (lf 114908697059465)) (node (lf 9150418326558640242840) (lf 9371783751342576058408) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 1107994370789785670) (lf 8120901705) (lf 8120901705)) (node (lf 3457297) (lf 891797393312612378) (lf 3457297) (lf 3457297))) (node (node (lf 10537361555) (lf 1080963977066709046) (lf 10537361555) (lf 10537361555)) (node (lf 1564849) (lf 9372026953419035902006) (lf 1564849) (lf 1564849)) (node (lf 1810593) (lf 8560036922513145774088) (lf 1810593) (lf 1810593)) (node (lf 3547567) (lf 1126015363751493668) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663433) (lf 5756068777307456864272) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 1098966829160628236) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380161131920359472) (lf 891789696731332620) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3449251) (lf 9076843028238220197958) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143932939) (lf 783715955829489692) (lf 42333143932939) (lf 42333143932939)) (node (lf 12617973941) (lf 7379454319987958022172) (lf 12617973941) (lf 12617973941)) (node (lf 5704933445) (lf 141303753916452) (lf 5704933445) (lf 5704933445)) (node (lf 139105067245757) (lf 7231817313704694988822) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5704687645) (lf 900814494413422636) (lf 5704687645) (lf 5704687645)) (node (lf 1548349) (lf 7527109346167288709164) (lf 1548349) (lf 1548349)) (node (lf 2056347) (lf 1108019659557224564) (lf 2056347) (lf 2056347)) (node (lf 3244315) (lf 1098962979258777626) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939724) (lf 918844286085726280) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 9372026965513663807564) (lf 680003) (lf 680003)) (node (lf 1908967) (lf 8560181037701221892104) (lf 1908967) (lf 1908967)) (node (lf 3391821) (lf 9224254833649393369126) (lf 3391821) (lf 3391821))) (node (node (lf 3959791627) (lf 6862900443329807499280) (lf 3959791627) (lf 3959791627)) (node (lf 14027432077) (lf 1157532865903755278) (lf 14027432077) (lf 14027432077)) (node (lf 1675407239156768852) (lf 675618011847245838) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3408255))) (node (node (node (lf 112711552966797) (lf 756694358199435294) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 9298077833243826683932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 1157562554328760358) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056895) (lf 7305658333195195957270) (lf 1056895) (lf 1056895))) (node (node (lf 118207768879251) (lf 837765199141748782) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992669) (lf 9150404811357684154414) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 8559928836122088685576) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 9224317877447106904090) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627843072142) (lf 1080976071694614604) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026937276696404100) (lf 74769206878216) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 128108608430249) (lf 675616912335618060) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375457) (lf 1098986069003108402) (lf 3375457) (lf 3375457))) (node (node (lf 11812577420) (lf 5829873772398985314328) (lf 11812577420) (lf 11812577420)) (node (lf 14027448463) (lf 88520752660502) (lf 14027448463) (lf 14027448463)) (node (lf 2023543) (lf 9076491716680959082510) (lf 2023543) (lf 2023543)) (lf 756694357259911184)))) (node (node (node (node (lf 1188972293469110281) (lf 1134996725959720976) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3288702993) (lf 6641602569237720039448) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 141297579343898) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 945833992576712718) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113260302041231) (lf 1134996726899245086) (lf 113260302041231) (lf 113260302041231)) (node (lf 8120639529) (lf 8855220874082240544808) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 1098986072023400516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3449251) (lf 8560235088593331830806) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 963869287243235380) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 9372080995515052818484) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 74770146426888) (lf 778329) (lf 778329)) (node (lf 3309875) (lf 1044942872669356068) (lf 3309875) (lf 3309875))) (node (node (lf 161631833538599) (lf 1080981565829988419) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535120453641) (lf 1157509776025010188) (lf 44535120453641) (lf 44535120453641)) (node (lf 200118633070636) (lf 891789696731217932) (lf 200118633070636) (lf 200118633070636)) (node (lf 3506545) (lf 9076689904751377694788) (lf 3506545) (lf 3506545)))) (node (node (node (lf 900812294652502148) (lf 927831143637172248) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 168228903354419) (lf 7527172385566955733016) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823237136450) (lf 17247387684) (lf 185823237136450) (lf 185823237136450)) (node (lf 207816020156474) (lf 8560235084195285319694) (lf 207816020156474) (lf 207816020156474))) (node (node (lf 114910844559497) (lf 1116985077504344104) (lf 114910844559497) (lf 114910844559497)) (node (lf 8254873651) (lf 9371846801737359360040) (lf 8254873651) (lf 8254873651)) (node (lf 16846135507) (lf 1044950573076250706) (lf 16846135507) (lf 16846135507)) (node (lf 3277077) (lf 1107970178647621658) (lf 3277077) (lf 3277077))) (node (node (lf 12550627475) (lf 900822190994817082) (lf 12550627475) (lf 12550627475)) (node (lf 1548465) (lf 7822338323837052616762) (lf 1548465) (lf 1548465)) (node (lf 2900034) (lf 882780298319118344) (lf 2900034) (lf 2900034)) (node (lf 3260741) (lf 882796790993535014) (lf 3260741) (lf 3260741))) (node (node (lf 89464347826477860678582308) (lf 6420151563962208682000) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128107132035209) (lf 725162012908371982) (lf 128107132035209) (lf 128107132035209)) (node (lf 1153054011328954544) (lf 1107962482066341900) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3187075) (lf 9224416987425234813010) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217707533) (lf 900809546141335580) (lf 42334217707533) (lf 42334217707533)) (node (lf 16376103093) (lf 7379481341585722294300) (lf 16376103093) (lf 16376103093)) (node (lf 134705007206611) (lf 882796797234806822) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153060609204125884) (lf 9076491721079005593622) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 151738242203676) (lf 954857689941966892) (lf 151738242203676) (lf 151738242203676)) (node (lf 8389107771) (lf 7527172396562072010796) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 630578717038575624) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 7748515301152875118618) (lf 3440925) (lf 3440925))) (node (node (lf 52228882915343) (lf 963880282359513160) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953868503918762827842) (lf 9150666042126304673878) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 2023655) (lf 9003056017858387312648) (lf 2023655) (lf 2023655)) (node (lf 3539279) (lf 9076689888258703278118) (lf 3539279) (lf 3539279))) (node (node (lf 163831125213194) (lf 8855148803294062952464) (lf 163831125213194) (lf 163831125213194)) (node (lf 114912724033677) (lf 1157533965415399438) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104933028069) (lf 7748308128972945932302) (lf 139104933028069) (lf 139104933028069)) (lf 3539327))) (node (node (node (lf 918828892453732493) (lf 810737553727979550) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322647) (lf 6420223629252828135454) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 141300532297778) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105599) (lf 9224119716864478986262) (lf 2105599) (lf 2105599))) (node (node (lf 100615985488019) (lf 927837191689322542) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 8855337970971087274030) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 675614713312362504) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 882796790993436708) (lf 3211559) (lf 3211559))) (node (node (lf 270361) (lf 1135019264605519939) (lf 270361) (lf 270361)) (node (lf 12027664488512367419458) (lf 88519813251080) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136904835899561) (lf 7305586270103599759372) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 1044943972181000242) (lf 3514795) (lf 3514795))) (node (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 1827023) (lf 141297310908438) (lf 1827023) (lf 1827023)) (node (lf 69826975031351) (lf 882783596853886990) (lf 69826975031351) (lf 69826975031351)) (lf 810737552788455440))))))
set_option maxRecDepth 524288 in
private def p32297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ee34186810cfe170430786110bda11bc13182450876436e811823ea1ab1a0c34085450a9617b25abc6850d0219fc5ab90d516d12b1e2b98ac6a1a72b2c2b690d2957f15bc55f50d98942183a86bc6830d0219fc5b585fd16c543562cd8af096af1a1433f8b56a1a700745c55011991a40446394b578b2e16745764ae38cfe1a145ab868116b216648588ae2a1a30d241a18256a19f0ef41ba50cda14a0642865c6850d0615740e1858ca1931a8c35d50c79fb614fa862c6830d0214d42f685ef0b8a119a861c539069e0d3401a80c6a183155c2c650bf84d2416285ec73906c942ee3c0853e8f371a843cd50b9869a0d0c005800d03f9165634286830b1a00dc2c545938b2a15042c950b78c460eb43a9c7b90beb1e743a945ef8bea150c2f750b5801a002a859c34d06920722384c6a30e112cde065800a95a719fc3428b370d022ce456990b1869a0d0c0fa50af8d061a041a483430aa6095c2fa50ad8192002a855c34d068607f2569c59915a542a67f88744a14f089420f80b08f931f2c3e4435d86ba1d0c37d8192a14b1be43a0c7750e81428e1b087398a7e1ce4850c7bf0f01427e29a834f06860562346c34306761a34167509d857e40923b2c43f0d27000c3b287930d25426e2af85aaa13315841ca47058a72004400683c68047008c37e86a58f7e1a9234cc7050d320e0a84bc26f19894256066800aa12709540c945178cfe145c29e50918b0a18d283cc61720f1423e33f85ac826b04d4005508d830a0552845c5290cca1f4c3bb5089830a421e09b8154a10706142779082a10b0614177831506a13f1e1a283351f8d420e285853ca103108c285907b0a7916fe342842f0b7d41fe297853106a141f634285bea0f713a427583788e5b1cb41984fcf8a7e3f3c0ee5079838e07442ae81aca0e741cc19846178316071a309c6130a8e185a83bc5c70c1d40860d082828d8b4084362469f8d3e1ed236ec5290dba1f2c3bc4077830a13dc03b8156a0eb0cc482e90738e561f4e3ea87d2a0e31f0436246d78f5a1b5a622cc4518860d42837c55106ed2e8e5d28ba306a141b611782f103e5316662c8c5b06a141ae2e3854c82df060c0b750698306061c5005067862a0b2a832c7930e21046e0c3811aa0c7157c2a646698cee13fc33450618cd6157c30c505f8cee140c334505d8cee19a282dc7cb0db9416633e85b720af0cc43cd879d0e6141563d687c28edb1f543b650538f2a1d663ea87588f1f1efc3c75051a052066a3c1c7830a7d2ad62af86149567124430a46c78f261b1a558c6850d062ad4558856d1565412e37f83808e971dd43a55047809a406c7f1469d8e0a10fc34e8768a06f012c10281e0a04f402437e4fcd9ff21b5a347c68f1f992d7e342868316bd1c5634e8714a0371a5c38950198d3a1c123a3c705070a1a6634e874c8d1b065434286830d0219fc34c85c70abe192c80d85ab0c1e184415c83e508de098c1fd90190486409438c8caf0d1a0d543a38384a033320c63f86d586ae411a34cc6810cfe0d0c19d86990a86409a357c15d025a024c36a87c10d5d1a6619d86850d0219fc1a18699206d331680c819e994f066c37fc74b0eea1c0a34cc3e52096065419d8349050a1a1434184d108060fec1e4905106aa1a646178bed00921a2c346874707020e5c37f8cd3171f155c2c546ff872e0e6c1d18ca7171e003c1ba469986aa1a14340867f04e21bfc3468719048608fc15c864b0a8e170c2d681ff033e1c0c34c874b070a11dc1298cc48dff0d5434286830dfe1d1c0ce8385070206bc23b8397166616546605051995e32e46128bdf00920af41ab900f0d2b1c7434a904f8d26000a826c00f00152cce34286830ae215cc599504986ae41225afc5710ae62d7a825c6810cfe0d0c19d904b1906172c813504b991a412c34286810cfe0d0c19d9037a06e16aa825c35707ca0fec63f904988ee411e1c2843f208b1d1c3e08762a0870d94344c7390d121a1e34380028e1f1ce43df87168d231c3c0c786910de941061ab845520591bee34e86faa07f00441ed8378a07b07d4040443d86ae10f281dcff10ec140e61a4834304b53f9e0018fe703251b4e02281450256037c36986bd8f7e1af281bc547204d40d60228145025540ce138903188ee4092817c3570ba2173c120902308791d9e3ba87668f0f1e1c29f502d8a7e10f43c3c78720571e4c3b250298a7e1bfc3e08782a04f0b2c325502586ae10fc12190238ece1dd438f50218f821c6280fc2711ffb14fc7fe8242a03b0044005501b8d0619fc1a4833b0c1e184424a8282a0331bfc34687190485405e0a280dea02b3f2438c50138d1a1bfc0ce501184de3042807c271048540363c3853ea0171c5c804c7bf0de1401e80190059ffa14fa801c251048140061298fff8a7e09047fec7871ff71e4c38e4ff98f5a1a3a7fbc1e31feb3f440ef4b0b8bfe2c2a7f9c68f00053fc63df87389fdf02cc0504fed833e3f767ee86fe9fd714fc3c486978d321a5c0014fe980063f9e37887bf0d0d3f960a280669fc701340f04fe1870a3f7e3a38fdd8d1a1a2e34580029fb71e0c7ecc7c10e8d3f5e29f8fcf03c13f563d6870e9fa71a443c2c7850a7d3f4629f8fcf8e1e1eb43c24fcd809a000a7e5c70d1f931f0437f443986ae10e27e3c18b04213f1620d82230ae216da7e1c1a10391) (ReplayFast.packedGroup 6 0xf4c5ae86b90ada15bc5a98acb078a00dc52480d50b291ae633f868107a62d743418b6b005a1ae466743d387a600b4340867f0d062dac4d980710a6a15b45a9836b0016111423446d180e21a0433f868316d61b445a9856d07a51b461d986810cfe1a0c5b58071069a0d240e88acb0ade0f4a35dc02d0d0219fc1a7853506920d0c130811d08da2c7c52480d516b90f4e0168ccf18a21a0433f834906860f4a35cc3490686174c2ca467587b601ea309c6bb0e6e1d520aac02d0d0219fc4d9834f0a6a0d241a1811d02aa292400580cd08d2096c5ae80d5163d16561308b1e87a7098412a8b1e86df1e7c145c77f0d7100be112841f015900b6382856b148e1734340867f0d062dac3428675069e14d4297834906860cec1b78015219600bc1db875702b229f40be802d14920a8425d86230f6a1eec3db877f0d6a1b4408980e107a6430c2c68559094e0a2c81743d382fa005403886810cfe0d341a189f5044a107c309402d8d0219fc29a834f0e0a0dbc01783bd005a291c34189b3069204642ca854707a617aa3abc70506de00bc00a856b0d0219fc0388675009e1d5c524803313ea0604112841f01621ae43bf879f0b6d1d5e027836f002a1c142b585cd0d0219fc3418b6b00e219d40bf82a10976188c3da87b70d6a1d5c85389f48eaf1a0433f868316d612ec150836f002a05fc2e687050ad619d431187bb0efe1b4408980e1005e0edc5238685069e14bc19d80b3006a05dc2c68a9b0ab203942538b62805f291c38286830d0a2e3a016c36f002a1c142b585cd0d0219fc3418b6b136601c43428675069e14d41a18005001a056453e817d005e2d4c2c9841b096e00b40148a4913ea0a8411286230f6a1edc35a80b100b642e4578402f8d0219fc1a18535069e00340ac8a7d02fa0054382856b0b9a1a0c5b580710cea0d34017802b149227d415084bb044a107c31187b50f6e1ad4309c0b100b607f4578436f948e0d241a1836f15310f4e59b846686df1a0433f868316d60d3c1a4811d149212ec15085cd0e0a15ac33a86230f761dfc368817f0c2603840898b8b0f661f2c3ab85390a6a0d341a1835918660dbc1b38b5907a605640638a7d13ea034400b8b1f159641b43ea43d380e2105c340867f13660d3c29a8343009e42b40aa8a7d09ca0f4a1b7c6810cfe2e2c619834f069204745248613148e14d41a18b5d06f2034c53e815501920dba619c36b215d184e5c587050c260ec452390d12189184e5c586810cfe0d3c1a4811d149214e41e18b430c253046341867f0ab2183a309c52f09421a0c33f861316ae17043074b578d0219fc1a4833b16ad2e2e34183490e0a291c342834d0b26162c2ae81c68e0b1a0433f868316d626cc038834f0a6a0d241a18c1102aa0564619811d14921c145a9856d1716006408889f5181201a485647058d0219fc1a783430a6a30440ac815513661c145a64c33868614d41a78c1102b20554340867f136600345a64c118d0219fc60890d1163d3046340867f14fa291c2e6868316d601c433a834f0692091414e90c506b20344524811d002a30cc6088b529867106c2b684b7216d304652390c50d021a0c2f7836721621f52523c6810cfe291c8588af096af0a1c8174a478cfe1a045ab85e9163e153c6088c33148e154c4d9834f0a6a0d0c84790ab212a0552847c6810cfe1a0c5b58539069a0d240e883c715962afc84750ab9822153c61981e300f21a0433f8a7d16ae17a458f868316d601c48558b530ada31440c680d1159600c452450ab8a9e1a0433f868316d601c401a8b57159617a42b78b1f211f06346284c118aa642ac60887d498671a0433f868316d601c41a683490e0a43840068b53149207448694b5786860d24340868318652ce60f68c50948f154c34086830a6a0d241a184671865184e34186810cfe14bc2508a471672184c5ab502f96ae2ce2664c5c10a9e15642a645778aee153260fc493020d0dbe341868106920d0c60f800b06de30ce12b85ee983f0d241a1825721a9304629c853507c52d0e2a98b4296af1a0433f90d716ae2d8a5b4c7d10dc71dfc3714b678b8215325b0c3b3007d2d5e0738c10968b154c2a6435d86a60d72377cb4505860af464846a38d461bba5a2cc33057e307a55bc0710d0619fc5a2856f156d2c7616181de95db31c46698271190d29ee1d9803a948f0d2419d82830ace0a1a07bc44108cd01c603886850cfe0d341a48343067607f457680f703da2e8a07bc67f0d0a01c41a1834d03fa07bc57640718cfe1a1407b8a4721a22c7453d8535069e0d0c0aa867f0d0a01c44d68b4d826e002a5a1c6830d0211842e285ea95c70cc4089872f0d9b1edc36640718cfe1a140384a9984ae431253dc0d114f501ce397833080e30d0c1a48257163a03dc52380d114f601c403987d596ae2b8a346c685211d03de5a687d501c21a1433f868116d21a0c5b3867501e6437c07b80f50196032454c8a7b16c22b4c30984ad0bfa0a5c1858c2f19923234091902f1686187c34687258f7a09e435187248fab4384342867f135a002a391c7d50e4543861a78349001a047286fc535069e0d0c5a680c902a92d361a7834902311b7636e814a958f1eec3bf86d0957f1a1433f8abf0ada2b1a55fc6850cfe2afc5a646b78dca1dda350c6a10d6d43763ca86e58faa1b923d5c7c10f55)) (q (ReplayFast.packedGroup 6 0x62c0d4465f8d02197a31ac6830c6906ae0c581aa835b062c0d646338d0618ca318c6830c6118be341862e8c5b1a0c3164171830605c20bac18302e919ce33f86728cbb1a0432e465b8d02196a32cc6810cb11ed60c487b48d73061c35c407785ee01da576c1c10e5f0cc439787078f6e1c1a3c0c2430e3a077a39bc53f16021e02395c72b06611cd619887370e692b2e12181e10e3b419438e4ac982ce027a55bc561081310241ca4ab1816601f2557c0b301390f4e1aa83d295430f6c0fe4a9d9fb21bca54cc61105024362523cbed09022f02223c6810cfe111a3eac00d21590e067ef83808d3b14e41b483c080e30d541ab8cae80d315842b180690ad642cc03840938092024a038c56300e21584034c34d067601a404182110d0a19fc1a485570abe16c434e8c71164632cc576828507ca1d1c23787d480e301c434ec34d067601a404182110d0a19fc2af85b118e632345828aa1040a337415f8aae80e315845238aa100e2134c377407180d2020c2b585f715422c14564833b06920a141a682110d062adc54c8a9d0d3a2ac458385fb00e215c459e4ac98bee0cec1a48285148e151c34286830d0219fc1a180cb019a2b24165864b0dde2b2a583c20518ed0d3e1a78539069a031400680c2957f18743004abb8eba1e743b84aa189a2291a3d7c7930f5d1f163c987c4948f15842b1855f148d2a763418a9c948f0cec1a482850a5e127c03480830a8e1a0433f834d0422291c582864b15422b0c55f82050faa2abc15f8c8c954319fc2a3868100d2020c582864b069a0cec108855706920a14297849f15422c8c59290b306760d241428abb160e2b240648a98960f1a143418b06964b14d429784d8960b0d0c19d8b03859a2bfe26b82ca958732f45618cdc957f2afc6394aa18aae1a1433f87d50b6232e46398cd307ca2c0a54fcfd1206d2a7654f8aff154215b454e4b0386aa1a143418b03160a0e142b78ca6957f319c23b8c6a95771a0c55f8aba964708146384ac388ee333255fc683157e2d7c5614b2186aa0e0255dcabf169215bc55d4b1f83261bc629f90a10de11d1e1aa874696130d54825819e96031efc378818e8f873f4c3e14a9f8d0a1a0c54f40698abe158c0344abf8d0a2afa560c47915a501a603485610aae19fc2a386810c960ae4297834906860cec14282cb027a04fc26a8a992166127c560869d021a2b265968bfb202209cc62e4ac1990e32cc6698aed20623302038c0710d0a1a0c54d863915622d042b98b3a95371a14341868115352afe5608b5f168d01c6341867f00e22afc564857116a12bfe2b7857116012bf60888a1a953f2c2454f857315fd2bee2408ad295f3098c7fe4ad386aa3f82557c6850d022bf457d83c90b2e2be2556d05307d501a60348aae954f0d5423b87878f0e10fa34ec6850d062ab45998b250ade2c9a034c4030ac615842af855706860cec1668b1f09a62c84034869d17f631dc6398c6718ba09cc569469d8aae158c2af856116420cec1a48285165a2a9c34e8cbd057e31fa34ec5570ac6157c2b08b210d0a19fc2d881ff0d3a2b4e2af85610a5e127c2b1833b06920a143408ad3154e0afc31c8c8d190611dc598469d86aa33746488ccd04e211dc34e819e964333546698cb315da321c66082bf20612c7e2b1833b0abe0d241428343059a1a1433f85b103fe15842ab85350a5e13643778b1f154e2cbc60d8c671fc60d547e84aa78ac6155c342868316422c8c2b790b3154d2cde01a809e965f15842af85630aae2cb406590b315322ac40da8c5704e230fa596d01104e209d45ff4b1f98e22bb46628c86955f158c2b0855f0aae2f9c58f8bde955b1a143418aad155e15b45544b1f86aa2f3c5f68bf10d0a1a0c1a4834306760b345e9828504e20afc5908b2315a615bc2b685f907a52c2e814819c960f2cb4555856f165d2bde15f909695931a0c33f8abf15912bd61378ffc80d3059c04f80c90a9214d41a1800b028201a40ac47d58d0619fc3ea8af70bf617e457a4af78cfe1a0c3ea8ad30bfa2c1a578c16701452b2e5908b230ade2a9a3a3c747033d2b0e2b68ac28f171e2c29f4a9b96ca2b142b98b4a9533152429c83c1209a0f1253ec54100220dd252dc1df06ae3f424f1cad714b601744f14a49840a3f3a358c53f1fb60e02049c15d0126000c7fc86b0948f1a1433f834d067616c42d58563042127d611880c28fab2bdc5858b048f7709c415f819f1f96076a3dac433047203123d9c2fb0cb91d5e00681528e0b10a4275853c8b6f19f42db46d18862030a0acc18502b11aee0078551219d1ae607e82a702311ade28884230a791a662c185850079165629486b702c90556258835b0751049e0018fcd024d00b62ca81550d0219fc4d9834f0a6a0d0c005802d210e29f20aac155001a1aea2cac6810cfe427c0168a7c888f171c325402d82aa00b4340867f0a6a0d241a1846d16ba035c2ca415582aa00b4340867f069e14d41a48343001e00440ac8261023a29f458f80d114910556340867f1366055400543d38d3206720aac3d30d0219fc1a783490d720ef408e8a49088e2d74069815514f9111e016853508d2111c22180cb18222d5a35cc3d30aa200b4340867f0d0a1a0c1a7853506920ddc2c584690ab2110c0658b57023229221e9c02d0d0219fc3418b6b00e214e41a483430da2) (ReplayFast.packedGroup 6 0xd3e3468b07226a134c1a6834303ea100c1a7853506864234040434f8a6a0d341a1834f211a1abe0fa807e8d1b2c1c89a84d307ca2b6c26883430676291c168868d03fe1bbc1a6834303f214e404180c30a6a055c56c86af13c62e7a56cc34d068607e45cd89e383de278a357c0490d5d291e2698b0715b61344297834d06860cec16881f9226e100c1fd8bc517be2fc45cb84a70586291c0f78ad8a26f01a433f86850b5a1a0c034867f0a86184413184d109a61bbc58381ff08062f140268acb17a544d61e48b06a2673fc41b24adb95b62c1a56ec3db07952b6e065854500160d0c19d84d1059a1a14340834d09a60f2437781f522662b6c56b859715b944ce1a1834d03ea14d45d2908d00fe100c1a751318072160401d512f83ea01e2896c44d06c544ae15f8ffc8f5b09cc3d65129842216b2837c34d06920d0c19d81ed18b12e960f681ef17491b760be82e700c21b722d0d06f0b41449e3bd90baa24b06d40cd512384aa0642890c3611fe21c2a88fd10b0481409e0da818f204e066a88ec3570f09446e7f88362a23301a4342867f069a0cec10884030b552bfe0f18b1e888f0d0c19d8aff088d1ac61cd86b0a22f01a4342867f07f616aa88ac0490d2d444e39c8362a22303fc0b946918d22077a887c7c90e6510ee2f5844d08752cbe0218b2ea21b0afc0238780a217408c21e5013a0261bca884cfdd0339441e02386968fb71e6c3ed5105997a32ac1cd8cd4a08b11bc8224c51869a0d241a1833b18a231141cd8c48a207011c0ee473783d61cda851c39b214544061908174a1ff00dc158811c97af2f545eb853ca1fb0e5c2c750fb863643e61538284a1ef028c04f90f58456031a5a5c1ff16952be60ff81d315f1302623b8384980f30246038350a1e7098c0d54af995f206b2878c275033943be237844d089543b61f28384a1d70bac16546d984e6090a094d04f0db204a2874c1730145439e2b0839097672ecc5d88350a1cb30a46138350a1c709c411f50e1885641f286fc49f020d436e70d839d19dd43661ce8d16a1af11dc1c150d5a0e6199a7e9c3bd1fa51c3e3878240a1a73fa40c750d18b4e164a867c2a90c61432e859807aa18b0fcc1da8390a14b42940c750c38dea3f540ef428d8e3a0902144c28d066a0a2285cc2bd201d42de1cd8360a1670bdc0fa50af83fe067a855c46f07052d7623083768c0709d40cf860303fe2d72853c1b9033942862a9846106f1340e1388d02a13f163c2c582b30c61424621183c0a11f072401c5087836a3392264c4bf099214f2837c78f217541b62a98374a0cb07bc6cd50538d120d82825c39706e141163a58382a0633fec121502f844e07d2814c459087140862e190118a9e1532805c27319651ab635687429ff3003c1d983769fc30ebc1c84fdf8ab60ec41c84fdb8366063a7e9c00f20dd334e2ad8cd29f9b0f940ad80a29f8b08140cf4d158eba14a2669c3b10725333e8638382998309440c94cb98aa21532659c251047d32be1538106994f0e5c22683768c0318042b9819c990f08140ee4c7783da064a639c0b3007931c61d1838298d7098c0d781aa98cf0e9468a4c5d8c3a17623d2c7a50a7d30ce8228438983703bc608c6c7209d2ffe34b871f047d2f3e3cd85b6858f0b1c5e74bfb847e035421c4be784a608fa5e7c2c906a12f0627c82fb02b12e3e3bd871697170f841bc4b6b83da2d425b1c377072e0e0a5b0c39d07052d7e23b847b1cd12d5e2128b5696bb19842d94b5988ae3c825abc23720f92d4e22b836496a306ec0c74b4b84c606b25a4c1af031d2d1e3b386f8968b08340d44b27849e2c9a5a0c45904a62cf686d8438966706b40d581ff035e2cca59dc1af007d2cce34881dc966307fc2da85ae965f029c7f986a900c91f2e34b86f90e261f2a596c251164f08fc592d00b03252c8e15e87808f97063c0ee87c1835e07fc0d447bf8b862d123dbc24f1fcd1eb63c187ab0c011e963b384388f471a2c3cecfd907051e4e11f86c58d8a03ba3c8c357163d1e361ab8fea88770d5c21d4155882a05523bfc00f16c11dd634190908ee70a94810436586a60d92311c67b0c45188633d8620829705f40a546658cee1992333c6770ccd198e33b86628153060405440ab830202aa1afc35306bd0d8e1a9836286c30d4c1b0461f8cf6187a1bfc35506fd0e0e1aa83828163060405840ad830202b2089c17f0225194e33c86528e531dfc3b946ed8efe1bb2001c72900051c8639487208d871ca436146ad8e521ab236dc7750db51b263ba86c88d831dd436046ab8eea1aaa3aec79d0eb91dbe3db876e8ea31edc3a847278f961c9a3c4c7930f491b663c986d88d7f1e4c35f477d8f5a1e42354c7ad0d511a9e3e086a68ef71efc3d147798f7e1e3229fc7890a7d14a63be85288eef1dec29447338ef214a2398c7770a510cc639983308d371cc419840038d36000a583c68500d219fc2d5443f86ae10fa0b0c17b02c1058e0bd8162815f0604057438586aa0e120b2c17b02c91d5e0c287568f671a043d949f5831227d2368c1890da119d60088674805f0604017468d80d21a32063c189018d03060c480c0818b062406240c38312030a0a9c18502a505460c2815082af06140ab4177830605da0b9c18302e52c1633e8fc4823b061c08e4117830e045a08cc1870231069e0c581a68353))) (q (q (ReplayFast.packedGroup 6 0x95c5514ab9800a0d1c0c181850a6e0d2c0c38c5f1702310c0e381b314ae286c08880d318022ae407b810680a706240c2805300ae273a89bc3a507362e0a840c4272101356e6a78d5b0736355289ac3530d2d27762778158938f0edc1c841fb93ba038c4e341f783ee0cfc0fd512d844a107c2db511d810e0c3c0b251198542187a88bc51b02ed29f61ed8a7ca20b115421c903ba0760d8a876c3fd07952d162b18b44a19b10cc01e50b188060f2a852c4790871422e22d836301ba42263618742878f0f1c1c95085864a146c0ba4b578ac62d5a841c5d11d1142061158099018541be22a8beca0c70c7c33950498b5640e62d98fcf845a41f266ece7301923b0a66dc391072a33562848350999b14548804cbd8ac216ba655c4f702b132461d283608c7b193c31e4c8d8ac608340d64c839efe0e747ba4c7f89e2097a62dc6350c21315e1ce836098ab15a40d64c5182220092397c72f037931361778139211931261ec825e988b0c74081851502ed30fe28c851b0b6530be11782ed04b930a62ae8590984b051460c4bed97da0d92344c5650d1130263b48bf18096000a5f6d03b08792f8e23c86d497bf0b340a04bd3879a01ea5e5c56907212f162af866b0c1d2d5e2d685b316ae06a23bec0b3001a1df45dec07b174b0bdc8464b9f8c12433a5cdc55720412e4e06584950b92112a5b5c7090e6a09a40df472d86020a443964b4381f20462583c513063e182c3394a5585f219724f2c2b50239235646a805d00c2279246aca5d00be273a2bbc5810aed1e1e00681588e0b047435d86b789d211b2344c49d07291a1650b8aa501a6295233fc5490a8a163229ec5c720c51326040807b04620312223c3dd079500b601684c8858f00b41634351805a1c121a6c02d0d6d0d0e016908085ab00b484142d3805a421212fc02d0a790976016835080e30b4c19982d480d3097c19e825c805b00b458383e50806445c0388357088e1e0c7ec806917be30245f6406980e200b42238b0707ca445c025806918fe41246464069805a19fc34280690b5a07fc0388357088e1e147ea81e109ae445c15e8787185e11dc6124071805a134403486850cfe320c03887851faa2c1c2d6840303fe2f8c02581e1057a135c6144071805a134488b807086771a241b1402d867600b415f86850cfe01a42d681ff160e100c88b8c7f17a60d5402587851faa07740f68c3e86771a1433f80690b5a07fc583840306761e147ea81db03c207b40258bca86770d0c1a681f5222e0cec1aa8c4903da0b3446a4aeb86ce0f2a573c3cd15870f941e547a7849e2c7a341c0430d2d1a063b387a68bdf064c297cb47087910ee8668362805b00b403486850d06445c65e83550f161bec21d852f19a910ee21d9117197a0d5429f874b0f161bec2f78681072e2c1c1f28b208d0300b41ba800f18b62dac5c945ef8876445c65e83550f161c5403486850cfe0f6c5de804703de07740ff85ac8877445c65e83550f161bec2f7843b19a917be01680690d0a1a0c297c58d035e2e6a21dccab222e32f41aa843b19b614fc3a0839b08b60d8a21dd117197a0d545cf853f0e8210ec5a191050d0232aa21dc343069a07d48379117197a0d5429f87670f161c846488ccd0d0619fc2978ac3087617bc24f8cdd15ce17ec5754681805a1a0c34085c5225a17aa561cccd08762b0a5cfc6830d0a01a4016858d035e445c65e83550f161bec5cdcc5b20de063a5cbc3db0d7517be3418681087217bc11f4b6586a63faa5adc5070626422a5a7c3130ccd2ce61298538966b11bc5a04b298fa6199a58dc54b027a192a577c0b300751b8635086e095d30a8425d862115c316dc3cd87b895b706e40cd443b805a01a434186810b8210ea56cd0551faa077c2ce863e958b0b0c0f04aab8b6e0dbc0574a8183da063a50cca811556039450c4abd84de08fa558c39716412a6e38a81de95333fa47ed4a4783da2cca4f1c49d05091df60068ab08c27184c1d5469d88aa0d8a29cd00d0a6b3fec11f434f8e820d8a016d0b1222e00b21a4d0a506c500b6523802d0d0a19fc03485ad0b56100c5ef804b03fe0d5c3c28fd503ba07b4624402d80d21a1433f85ad148e0d3c2a191190a6a00b41a484770ef90d263428a4706ae01a433f87831fb243b42d5402d8a5e0d3c2a191190a6a127c0ff802d148e01a4342867f0b56100c1a4847717da012c0ee8fd5223a291a1a4c67f00d21a142d58ae50b2e0f24570402d80d21a1433f85ad0d021a141a4868315de00b45238357069e150c034867f0a5e07fc88c8535093e2ba42fc85ab0806278c5f643498a722ce42a8854f069114d603486830cfe14bc54c43498a6a0d3c2328a4700d21a14340867f069a0d241a1833b03da315462285ab08aa2d6c2cd83c916a914e62a2854300d21a1433f853506861a742d69119174a14e41ed80110102422400545398ad614e41e08a9b03da314254dc02d00d21a0c340867f169e15bc55e81a10c222b64594469d80d21a1433f85ad0d021a0c3428b650ad6150c29c911915b6068454d8ac507821a742a98b5b20722c6c0c685d318a92b6e34086830d0a2d9401680690cfe184459a8ad98bf61df2523c34f222e19fc03486850b56100c5f185ad03fe01c44f181ed1899278e0258fce8efb07b462b46ef8efa167a2f7c245089a17ba346c3551fd5) (ReplayFast.packedGroup 6 0x9bc81249e78312060c04f40538312061402989ef00a229ca4ecc6ff1641273e0c4818307fa027a4e1cbe109a62f0a48ac39700751d16327845b04aa176a39dc04b0e7601340238745068e0d041a583391766134c5ce474586820d2c0fa87449077308c1ce8b748e8b06240c1818514ae01fa39dcbe109a601345e146e1849e1b0e59282408bd30e7401245a1849e285a1a7c183030e032c60f433b8c4a17b2092c64f0b4103de0c48183013900960c481850a6e061c0028a1b024a003401289cf1386034c06889f113ce11b42f285e901ee06240c189d9030e270c0c289cf068e0d041a58339020e27cc0728bf716e630048a381af037606cc6038c2917f108f6283831302c507ee174865280eb100c04f4025824a286c00285310312060c0c2853b0a6e061c0fd89ff141608f40428121004a2f5c6108a31013e300426983fd193232542508479148500960c3818303f6282c0c289ff1436049411e8121004a305c03a8a4108ae134c62540758a6e0cea012c187030607ec505818513fe286c092823d0242003429b802516ea01d4520833b89a6119a03ac45709a62e12012c187030607ec505818513fe286c092823d024202141a38341122a0d8c39d87430d4e1b0c01280dd04420b8c0c68a2300ea28fc272841902961b84056423d800a003411e8187030a27fc41d834f01ae0cea352c6a50d0d0d3e1a38341030e1d1211ec18710762e04621834f05721a5c38f86870d4a00940d781b30376317c64d855d0356098c63c824f047928c60c3818513fe0d1c0c18341020e03dc520891581ae1d1612b8a30869f061c0c18a0b030a27fc0a08a3d024630820fdc125001a286c00281fb069e2e040888c010e8a24541278c78922b061c0c1810504c60d1c1a08c7904ae24545ff4745800a061c0c1834f143604940068b8102223004082801703f614c41a38189068214ec29b8ab918f2095c1278a93154602140d0809d17ad0d3e0928189030a001400681fb069e034406983630e861bec0c981e300fe1d1400b83530312060c5f88b7114af0f2404f4a4f8a9e18942c8434f800a04940068745002e07ec1a3818506820d3c5bf474583f60d1c0c1818506820d2c0c39147149e295c0e387450342041453580e304ae06145328a2b849e2ff23a2c1850306293c0fd834703120d0404e8a5f010e2f441a7c257049e29920fdc3470312060c0c2834b030e2de4088801717ee04140fd8a4f14ae071c0d0809d069e297a0fdc18703062de40888bf7020a005c1a38189069603440fd8aa31526071c0d0809d15e60d3e0438bc683f70d1c1a08256824b286c1a38189030606141a0834b06722eb4515812513b2293c51c9140824b28ac50d8bad06a600141a38189030606141a0834b067207ec15c914b0282273c5ce8a39024a451434341fb9456286c5d68189030a1d144e781fb01a62ea460d834f0e3d1d165158a1b175a0d1c1a0834b0672450c51c8745174e2aa489d82630332451437e4745945628e450d8bad068e06241a0834b0672061c3a28b6d00822e8c8a39139034244ea3a2c7451456286c5d68353000a060c0c3913f022207ec5cc911b020e1c7c2379148a29b1a541214745945606240c287491ff61d1451c89cf03f6452c88d47458e8a28ac50d8bad068e0d041a58339228b40c45d1511b98362ea2818cff120120d8c06a81909837034411e4a398312061c0d7801700822db2515ca1b175a0d4c0028189030606140c389c313fe282c55481fb228628e451581a520620a045cc8c1b08de0e4c5d7847917621724225844d228a446c3a25145964206240c183e50112027c5ca4c1b983603bc04286c7172a1d248a25031830e06144ff81831416452c0fd8a39175200141a38339050e041c23790251762124c5d7838320621d228a5c0050306061415c812302822e720fdcaa9000a14c40c48183030e098c0828b99229606bc02081ab16da159c2b48bb9094e2ebc24081fb002e290a8a5c005030e060c13181051732286c5d68353068e06241a0834b06722e8c8a389c3141603a452180f71482035c0c886f30df23f648a4c697010a45145ca514781a6034421d51458312060c04f83e506fe0ff45d751438312060c8a34aa98312061c8a180411436004a07bc53701ed27ae0c48187155228e400b89eaa2872e9c0028183030e450c1318105173209bc5d45143835e06240c181872286270c5059145228f07fc043809d1729451650d8bad068e0d041a583391746066438186fd0e8240241b180d70321450e0d78a1b175a0d1c1a0834b0672450606980d108762e8a89fc015068e06240c2834b030e273c4ff801714ae44e489d913d8342071a89dc187030a27fc0c18a4f000a041453580e3173144e60c28183149e062489c89ce943700141a38189030606141a58187001e00445b68a1b139e293c4ff8111002e2e6452b8105038e068489cc09d2276297a50dc00f00222db489c81af143544e6007801116da00141a3818903060d041a58187227204440688b99020a095c4f38a931546071c0d0809d15e644ee0438b94a273004489d4a1b8022286c89c913b86720d2c1a383411746061c12b8ba9049e28c289cc34703120d04068801704ae279a50dc3470682061c50d4ab9868e06141a0834b0672061c55c80111746071c5b68ba70366295c50dca1b01a2)) (q (ReplayFast.packedGroup 6 0xf2a725c45b1c9545e61a9863b1c96467c720853f0e8245e41b18481073a378467c90bd81962a8e2a290b48e8b0f2c1f28aa28c7709543a245d78b26381c2eb845b1c020d4c1fd83cb079a42f22ebce092342380c22d835323461344705864f201a1e243e285d70bf218ea8d1c3530a7e45e63a5874122f1468622a919f88ee45ea8cec45b1c2d466e30d8bc4a32f1e2c37d9122a3170edc1c94abd84a22af2706c49d07251d161a9900d0f161cec3c486fb0bb616740c94695a29e1e2a2c9d1930b26462c34a87451c1a465c2688e3507f61a246ef919983da09bc5965197a316383412891970e8e462472251979c7a462615f8b8a9c1b38e43a38e408e8b387c3a38e1c8d2b38443a38e128b27464c1a98e0d0b2613447208e031c3e135c6f8804d057a1a54801459386a6164c7118e071c9a1e2c37d871503da0afc1a9818f03b6065c8954593a32e0d642aa874504a2116c1a991890b260f2a8cbc3531bfa382c15f90009c1b0d4c6fd8e171c1a384c2688e19057e401a8cac45b1c45164e1f285430a8240343c5853f0f121bec3a585d903220e14590861b035e11bc1cb860f0b46164a3a2c3531c46389c80687890e89464e22b86d4a3230f7412f46818d0217628c7c47922f54636160911ea31738043a38e02a3130f3439d5187964a1da28c2c69703da1be4849518387962fb61e68beca0df41bc1e5474787f61d1a8c0c0df2126050c0f18080a2ff0f348bec39720a545ee21c87630ec23f647f8917986ca2b9c1c2506f879a41ba5b5c29316d5455e1ab87a4a0a70d4c8294ae382fe2b8a5adc17b16b51b7627286dca2970c048ab4c498302452a396c2d90e590ebe1d78c48a2ef0d4c7f95165884245928a7c35500052bbe0068aee83f712ec8a741cd89ce07ea0e5c1cd068a072a88cc4bb22312d0e1538b42a0c307bc88145c78b8e41825e2c5c7178943162b090c48eeb0acc3ba477386361dca5ebc31d17ad45d62b48394938f156c4e34a39864a28e288bc325222d45ce2b48392a2e30ad431a516f856a046252ac4f514a91ece27c87b2a2db0f341e54c3388aa435c23b8c32a2d70ac408c5169831615a42a65167849e06428b2c53308460dd41b9855308d1458e09b8674a2c30cdc1a28282a2bf116436a515d8ace0a040d6515b896e15b43105159844e08428abc2d905221a6a0d0c229063606841085155868a0cfc12b4723a16a030a13cc11304f21c8c36551538a820f541ba915188460f2a8a7c2a10c41452e16d821f0e692b8e25d82a115c5452680b86bd0d0d451e0c18187000a041a8a2c5670a99450e3c28fd5183532e62ab8cb89077308429d883b22830f0c012513f83fe0272130c347068209825a7c507169d44ee02781fca273013c0584c078a620ce46648c0684ef1cac3918276a25f1a8434d511b86820d2c0fa508f87b6004456e834306e940b623b9028999f035c1b24c6d89de42325acc45916b12e962778ba498531a4c21e4c1f83d6063a1e3caf3078d306e0258c86970f0d541cd8cce96f7306c5c381b516f5306e0d981bb18d9303e0998150980f2e6c3394bd7820614540b94ba38092000a231c46304bd2e2e0f686c296db426466a90e6964b01340014af38726108c1ca4ab987660e4a554c1f711b128e628d8672943f00445c54a1b88ae10f23a3c49121311cee1a990bc8dab0d5c8164059800a01ea029c73b086e14dc50d83e50792287c02c844d00a610f43b18fd908d2119c2a9836b95620dd2029c73b14360f2450f80590a6e10dc22683e5068e0d041a58339000a001c51c86d506d6003c2348053154611e451e8b7319920e8c60346d58e7614dc21b846700b3287c1bd8a1b07920f9439d83470312060c0c2853b0696061c02c8675008e1d1c1b983790aa20f1436a846f08f211dc5cc8bb902160a04847474780b206240c28675147e00140238189030a016433a8a1f06f6286c1f2873b086e14c40c18187013a07fc5548107020a11bc24f826305021d1c5d34aa9808e06240c280590cea287c50d83e50e762f8c5cc4a398306061c51c810680b31cec50d83c9143e011c1f28347031206141a0834b06721b542378479155201ec5d18bad1752095c22b805895530dec0c1853b030e00140838b99180200341e18b73073a014a551cc33070928e623786d4943f2a8c5548a3e8bdf06140c38a1f01a6296202cc43d0ec23fc48048189030e093c1b285ef06c628cc4f4819100b20e5c51c4aa9939e2902551ca1b07921abe0c4818506820d2c35745ef849e17ba4f1c34703060ce40c3810513c6041a549ca93008601245ce4a93972a01145e14a5f8cd6426a520c047175d286e0c48183013e286a511c00d0075286e025873b07960f340c48185147e19d45118a1b17ca000485d900d1fe240ac1b0843f073611bc84c8bda80a7014c0124a1b9436297c5204a6b808e2e6252fc007146306240c28341069644ba50dc5571462290481085370a621cec21b8a1b09b1285e0c4818506820d2c50b4a57830a060c26b8a4382820d0419c82cc946328c4520c1890306027c51fc04700962e5251ec47708f2303a518c3cb079a1cec0c48183030a19d404f8a2320de012c5f44a238a6214ec29b804b17ad286e0c4818503060d041a58339059a050450bc005225d27fe0c1818701920a0408249f388f209bc5a049f188f2) (ReplayFast.packedGroup 6 0xed471483db026d15ee2bd85530a9e1ac409b83cd142e1df47178e1b1c5a33c4715824f0376032c0c88ddb238e1bca717c57b0d6238fc09b4b5386aa428a3bec55316a637fa2bdc0f3026e0f6c3be857b09a2474a2bdc3b501e604dc1ed8e2f06aa10dc22c857b0192473a3bec3b501e604dc1ed8dff1c5e095470d91891c6504de00283cb0efa109c06284c9067e04dc63646b181e61ac450b83550aa638e407986b11c7f285c1e6835521460d542a780050a8a38fc84a91b31be52d4e1aa854f2146381250bc3cd06aa154c50b8dff1c36093c8ce4a1786aa1ce45a946b186aa03cc2a98a170d6238e66ff8e2b1c360334268824f1bda38cc3d3c2c11ffd1ac650b83cb0efa109c0c483e501e6153c3d386b0978f40248b347a78a160d5400282d504be020425e81e30f4e387a358c3550d6238125dec1ed049e0d5458f4a1781e6153c2a983cb142e1df42138355000a0b5404081e323262ef23bec0050efa2e9603e8ba500f52ef63d38e1a942f37fc702874588ae40ea079c0f30e8a02cc50b877c95ff094c06e4a17879204ec04f477d800a04dc03d474581e6032406687450efa38e471a91bf076a0f6c714477d81e6033406480050af62b748b191650312142c262825e8af7474c1da87451c3638bc6ed845908f242945a0876704de2ef470740f381e615ec7008e3917b60ed471483db08ea46fc71a40f38efa03cc1e491bc8af715ec1aa8005178e388c8e88add07b6285c57f847595ba142c0028474a3a315ec8e980cb23a1474e1da8e2aa3a315ec5e380cf076a386c6f68e2f06aa134471982c1200d2f1e0028e03178e131c23ac4bd08ea097a2bdc437019e03cc1da80050af6388c1aa91d115ba0f6c57fd16505aa2bfc04051d1886e033c07983551c5e11648e7d131185147260f68b26a26301346f640f381661df42aa9131030e03cc04f840117d544c600291308efb02cc00291c90ef92d1e5a39122a36f0e7422a91b695df02cc0028aeea1170e748454aef95de47368b5803ca113095422d80dd21120d928e3c6a7238d3f3e2a0850f0a1a028c7e785aaa32301348c846ef8dde1cf28e5c45b0bb709542ed51c989de01ea81cc5410cd640e452f51c7874606ec62851c588f20e128e1c04d0d29470683e85ae8aab0f6c2aa51bf88b210f43b086bd201246060028255230146e622b91b8a37b3fbc059809f0a1e0c861908172a307115c8c151bb88062b728dcc403230546de1b190a9236b11e41c151b3964a1e2a8a7c04d229d1d161da8e071bfe380c7008dd707b611e422c8744a36308c40fa407980f201f427b908ca0ff41fc25050bd938e070c0d481ab173e42f28d7cbeb04be0fbc1e551ad846608e403e51ab8796142427584d8a35300141db803ea34f0bc40fa51a583da01347f351a3830a062403c51a18a8a002a5e6c2eb04b11ea6327863e8bb7193c2ed8bcd0f51444e1a99112a33b42ec805d00918ed2a7654e8b2088ff150c2a08bdc876b01a41da43cf873a10ea1dac3cf08fe0ed25dece230a821be438f8bbd2015465602682bd1fe946461ce90529667013415e81ed1666098c3c05179857a2e2a867c31504b92fae1eb919088ff11fc8ca8e2317d511d61eb83cb084e11d25f5c353163314e41318bea962b18743d6460385de42321dacb150c060f3c1ac855516da388c1a9900d0f161cec7fd86fb079a402c0c981af07692c563018b19079d2c462a0820b035a0c7c2d94a8f96222a3c0728a2c95232c5454880e5145d2a5e2878170946b45e454b80e314692c6658c90cea32f0a9c08c517981d2039c50350d180f60bdc03e46b78d6e112a58cce2306b21adc25e84c71631433e1ac855506a615047038e011bfa094c86782630356070c675839d2225433e1a9853897d3045c5194b1989a2467c31d825f16322fa43278bee9c830c840bb4beb8a8206ac0d786f103210ed60f18e230a8206a472083b522ea462c57982d500fe124e11580c4876b078c2a081ab219e06a418d8493050e0d1485e8bcb138e0ed45f580c500fe13cc27c8b190b3a2c5a711c255049e388a85ec38721a1402e0c8916704aa388a5f5c4930916097c5f58be9177e402c5e84e418a861504248917322ea15f42c0860f0b5206a21aec1ed06b914d60c885350ded18ee27686588c07180c36a863b1c8140ee50d839b2075392e3b3843c971f2e3c2ed4bdd8cd618425ecc6f90e3e2ef40c84bcd8df631da5dec1af21e608fa5b6cbc70f5d1e960e1803e8c0715ec70145d78a861504140866b035618442bf8593856618d22bdd15f1c0d11fe22d8e0688eb2ef403e444788ee455a1e7c603079e111c1fd83cb16da116c5f4444788b638e21e7c6030bae164c1ac8353179a1e9423784471c9638e42bd83cf1bba42f467981b3232d0f3e13a847f08ea2f645ee83530a7e1e2c39d874120320d8c0ce8415036606d41d585f5079e14a2725c54107f60e522bdc6d51c69111e8cf854117d638ec1fd8447071a15542bd825f1c2314342d547a58f4a0d4c3c5873b079a0f2c26983fb1bde0d4c59247a58f4a38d46f0cbe10f5d1e961a987a4979b2f3470887af87f62db41e546038bae164c8bc919d08ae11342a18e4b08b63904301846f0902112c0658de08c0739041a98541201a14fc3c587af0e9640641c2838307ca0e7467c90bd0c0637828cfc3f107ae)))) (q (q (q (ReplayFast.packedGroup 6 0x39740f582bd0dc11bde5618695199e07ac6ae80cd0196093c0c986f90dee1d047fd8241057a1c3c8ff4d5d83d6093c0c986f90dee1d047fd8241057a1c3c75080c91de5333e56180f306aa333c06680cb23ba35d2667c0f30d2a2b0c1aa8d81019247746c84ac38d2a03cc1aa8ac3199e356c5de804d2309356e12a8cc0999f2b0c34a80f306aa150466791eb008e46cc34b86f90e26307c0d781b51ab603348488553231e3d1a6adc3550d2a2b0c66780f323d646cc02386970df2307c0da81af0e2615048fb90610aa607fc0d48f64999f0d546ad804703d633041aa8ff30d52000c3a183d1199d356e561869501e60d545de8dbd164a153c8ef8dba999f333c0334ac3958609448ce4cc1808e3742561c0f306aa04dc0668ac30f6e0d549008d931b2a154c6c74ac395860d543dbc04703d61eda561c137019a03cc660873907361c0c561900b1ab9330690083550d2e01346ca854f198104de34a80f306aa04dc8d28dc4826f1a541aa9203008e1a5c37c8d5b0a9e04da901c69501e6457c39c92018df246e272ece5d0aa6395a8ffce5d0a9e396a8fece8501923b4a8fdcf890aa63dca750cea10a9e3a7a8fccdb9019635ea848c3550d2a46cc2b5837b000a3b3c02281451fe61a1c0f886a92012063c5a8806700c606bc69f83cd014a42428fbc6951ee542461e59091007946ce8fb85530aa247e40668ed523663e3a8fcd1f70aa23e1a8fbcf73019a3b3c7ba80450a9e1a1c7bb9009229d46ce12a91b2a3e314640b951e5a01606d45e3cbc70df946ce0228dd183e23f9a6e2cdd10aa637126adc3550d0e3fc47f986a906b20dec00283d103e2414c62b8065031e0e5c8f28d5a9de73bc42a78ef2a2bf37442a78dce80af095422d80df00ae0d925decd8d019a36e234ac695177a46cc2a986f1a2be3c5234ad193177a03cc34a835503da1bc4849469586aa47ac0238694a3db36142a98d7ca3d736d42a98dbc95db085c57651d7836a307a8d9d193177a03cc1aa8db5234b011c7f5518f835207fc8305149808a09548a4516d9d12032476b514f83e2424a883c0470d192ef68a79107177a0d540238abd231e45b28c8c6bd0e2d45b60238abd06aa4644064915f008e3af415e916ca323457c737518f808e154c73381ef01921e1475a8fd5207545b60f78ff4a29f441c023835508ae30a2883cbbd01e60d548838d9d0aa6368c29f84591c95441e079835508ae463c6bb80c91b1240560268c288f871f0c3d44fa380721b4401f4ee5846641f276fc04300051b0e12882bd03d61b0a71fc40322d9364e02686969abb46fc6c54cc186aa441c6c94c0988b2429256cc1f119812af623c8e3e8f832c140e087090f411c3e1e890b68af7011434b4555957a405480540f381e6154c2a891d10aa904de8dc8f3281e704dc07983550af603348d98ece8af704dc0798c091ee504de07983550af604dc387804d057a1e9e34b871f23e11c3e0669001057e134477241378af60334079813706aa46cc770457b81e604dc60483551f461e2c2bd914f1dbd15ee1aa9001057e135c7d3455586f615542bd435d8e3e0902079c7c106ba032c066870f026e0dec1aa80f30af60f3456c845b2086013472a8eb30f4e344256cced72322351a3e0c35d0e1e04dc1aa804b209e1afc34b87130df23fcc06687c108b6410c1e684d123023c6475982c315b11f0602585411e2a07b460d818f03ba1f047a3435d9aba1c3c09b8c0906f603cc2bd8f891e22350c1e6825508b60e741ae4d5d981204dc3878f8906aa012c34b86f91e2207b48494ac3809a0d545928ac29a330d543bec53f0e730e6c3a5874123ad1c3e09b837b23a215ec07983cd0e7203340658d1923d6116c129877d06ca0af43874d199a323af48c88d289a330d5412791a523ee346239cc13706f647442bd83cd01e630241aa8d5d23d61ce48f651eb84a20d548f587430df61c840c9900303ae000a6aecf331aba47de62b874323eb1bec8dc51f3857a47c61298240a3df1a5c8df5097840a425a809d01322cd1df6728877d1a1947b6604837b0af603cc1e68c571a4947ae22d8364a3d31bec8b351e7879a4602558c39b20a504de1bd91d1026e2ac42bd51e5835e029401e519d86aa46728f1c04b23c307b47f34ac3a0a61d341e68ac31641477e1cd874d0e86475e5908ae7216d30268b18c0888eb1d2c23a51c386aa4452604d1d7019230241aa91c323663ad28e1d1d7019230241aa8bbd23863b3a8eec1ed2329476e77282bd1ef5476615e824f1715475e8eb916387b62b741f29162a3af302421b80cf09ae42547338e811d2647561279188a12b0d5484a51d186aa473e0258feaa38f0d5429f51bf849e15045ec51b9849e31da8b1c355000a1e0c36a8fd908eb113423a500b836a402a851c1ad054a06a284ac53f08f21d9c21f5023a04610fa715c3e5238930261bd83551c56302450d508b8cd616b281dc2bd03bd402e137819c9f9f043c0774e3f86aa1d9271cc769087d33c66788eb29c5f15048244e2ba37204da6f7c39b1a4d33c60648e649563153c1eb840313ce3f3c5f54a179e2606e477e47a784aa1df6088908a8af742c409b447595620dca09bc57b1c3a380409b8e35049e03346f78bdb09a211d471e8e2906a61e9a09bc57b1c3a380409b85531c52286c358c24f20161d8209bc57b01e6) (ReplayFast.packedGroup 6 0x372524c56514914816004906aa4071db42434a9f857e2a7a900c0090a7947fe29b84d89c5f1594717518d84a646328fdc721057e09028d3c231234d2b160268ac4a3f309cc8a44b2383da013459151e384a246223a9c0490ea547862f582f504ad38be0648e2e81e31b1c07851dd9d7e03247384d2d857e34b28c2c5c12309474e82e91b382ca465635187dea30b18942f85181939e3354876414f829e13228bfc009199145de312860ea2bf15841fd91f9072245fc1e546558be217b432a84669b27090c6c9871ea2bb0afc7664f87855e18ca57cc78b0e2a2be2717ce2f22ba3e1c3448519220145362e4854ca293397c1378eca9fdb193412285f29fa33f548bb4e4b84de3fb202bc0f300ae46547e890ff08ae45248a680c91c963b428a6d14901e6015c8ca8fd121fe115c7258e82a29303cc8ca8fd12292032475b514981e6015c8ca8e68a1ff43fc06480cb1dcd43fe72c80cd1d293f460798fd1232a015c74180cb23263df27fac2531e553f467e891d901963fd480ac457202940e638b877b18b940561a990149feb03cc8ca8f269fa3465402b80f323b239a27c3c6891c5e026c8ae4e2f8502127470681ab21fe042a1dac26f17fd015e1da8057232603cc1a991951e4e033475b8f0f009a0af458cc26f22991f2e1d29052876b1f2c1da805701e62c646fd91ed1e012c6602b80f316323c3c8ee8dfc9633033402b80f306a62c647e88eb69633033402b835323ba3f446f347cb876a012c1a980570f963fcc36b8b1902ba38bc61e87ae9c5f0af40964b19819a305c3d747cb8096033402b835301e63adc78782bd0ea705747f986d70259110e02e8a66875718843a983aa887738bc81c851309450ed61da80572326312c3d743b5a32603cc02b8f2681bf07b40ee40578f96015c06f804d08b60d4c8a4845b04aa0d4c002869700061a1c82186f90e861af41e6912306c603748c081af072e043c088803f19c5037e02b87cb0b9a464c07080f30a82095422d806916323fd40ca80df019a0ed424884431db20a2413a8b0e876b0e4c1cb843b036606d4688918b1f0d037e06f80f3076a2c627fac0f32326015c58c8ff522be03340259204a2bf3fd4079919300ae2c647a1804b23093fd68c980570f96037e22d825506a61a5c3438fe720861be435e83cd01be46040308bbc96333b440668f7c876b012c2e6835922bd015e3e591d3019a396c58c8ff504a246cc3608741226a17348f680570769474e8c987cb16323fd41ac85cd23a6457e8f6804722bd474e3e5825106a647828dfc11101b9457e8e98d709feb396c128919301e63fd4773918909a23bba7fac25101e603349004b1984a20d4c8f147cba32a1f2c8df8b1906a603840798f8123f6387402681ed1fea3d042a7811f22bd1f2e8ca91bf0f9547ee7c0854f1efd47e602987aea37f476458c515f841a100c5ab8b110146402e28681729bc3125c203839496332c646f0900b01e647ec768500ba3ca03cc80591f90a9e30b43d7500b9dd6153c8f28ee89bc3033458c919301e637848ff8f7c9bc303348c980f3000a09bc6f0824f164e08fc0f181f10e323f24805915f23461eba6f0cfb10a9e47947d74b19963203cc6f080cd1d8e30643d74de1a32603cc7ac8c690f5d2c666f08b1906a6480c02591bea40b47b46f55203a3da2f0c3d751bf8d2e46fc8fdcc1d0f5d2c661a980f31da2093c58c4de1a32603348fd804b1bc203340798f7d049e48068c491fd89ae3eca8c2cc81230a387a6f0d1dd1bc147ee8c983530d2e47ec06691fd23ff32043d751fd86a647ba8fdc0cd01e646fc7be51f998561eba8fbc33703e9292624b8405880a0e521dac3b51ad11f2e0f6835301e615043e5804b14923d02377c6ef06c947b62a08cdaa0df100c83751eb8996130c8d7519586b2465285ed0bd231547a615f8242a3bf0c6c10847ad8c3a11ec3d64cdba1da0ff44e78cdaa3bb273c8c24e4b9c9648028d9c6f918ed425e15e9096a33b08146624fd19fa2150457cc2bd158e2be47f14d159a2a0f9a8cac00507f61ebc1e585370a7628c41f147cb83da0d4c02587caa31f0d4c8e75185a1da0ff45e58cd522e9434e74080cb1ee5424622c843ca0770c640b94f879daa03347c34ff5836a434a779ce8101923b3a778d1fd019a032c72a4e519de203340658e509de33ae40648e6a9d433c740658e669d3f399c0648eb49d0f1d641f546958f1614e437d86949cbb47a43c54e5b83da1c726e8c65f0c951c7615e8ac70e3a400a3b5c5f50ed53716736854f1cdd36066c08eba9b2b01343464d818a9e3af26aecd5d019a032c72d4d5d9de2032474f4ac7809a40ea0fdc1fb158e044a6adc3551fe9333e1aa91948d2b31ac8b34137808e01346c640f38d1a1a54066813701e6011c0268d889587154c75a4695826e1a54079868d008e368239ec1ef03bd1b8622d90428d5b01246c8413781e61a5456186ad23f204dc1aa8d5a8d5b04dc56180f306aa094435680cd0196330412891791ae91ab609b825115861a540798355198209446c080c922f2364209bcac30d2a03cc09b91f9008e07ac37080cd01963954744854f0aa605147438e8107a21c3c35680668dc303cc34a8ac3026e47e48fd91fd0dc207ac02383d10e1e1cf437bc6a91fc91b867c4854f1f0d04de56180f30dee04dc06680cb23da)) (q (ReplayFast.packedGroup 6 0x2a07fc527065e0ca429185b70fb6199a015c02702fe05f40bd89f7063a00ac07f850f02ed03fe013817d02fe05ec4fb80ff104a498207fc17d02fe00340fb84f713f100ae0be817f004e06044db802b13f202cc27b402b82fa05fc0138181136e02cc0fb4027804e0c74015813101fe04bc0a641318262062c3ab8026826300ac013831d0e4604c409a815102ce0a0a09ac131065a09ec01582ef10fa0cb413d802702fe025438480070ead04c6196827b0056009c18e817f030204c419f82ef23be13cc061852d026605d2098c0270e460cb413d802b063a05fc0bc813104ba04d43c38cab09f221f411c84f7144a28a42cb8a2690fb05fc0c084f7137904d607a8135045608a401c47238056009c19e8c0e826304c40a8470981ea04d609a800a89e726fc4de81d313810cb601581f684f72d0c013416f83821c243de414da4d605ca05dc18b050500ae0138b43001a009c18e817f030200ac05980390fda002c07f812f02e614643b98fee8057009c18e8179005602ec0b7825d029a0686287817482df009c015925f00da00340bf816f025e03d40058fc7026905be05d800d063a05fc0b780ff04f6477c07a8723026b20b40e9882e81eb20dc005402b801a009c18e817f02f2060490c8039137a06844df81d324be2702013c17f004e05ec015832d001a20a45a6402b82f605fc013802b01ea13dc50140f585ee07ca015c18102f605fc01389b9067e08c41158a03140a074c50480f5001e00ac3c3887d1956282c2798a0d06b6283a07ac32d02f605fc01388290269009e4eb89d5004e03d4196817b09de056417b88791699275e07a84f693ab03d4153818102f6275c4ea89df05ee13dc4e949df82f606040bc81591956493427c89db13be165c4f049d781ea06040bd89dd05ee0bbc4e981d313ad03d619682a7001a06040bd80f50fe642b408c40f5865a0a9c5088a01029a05e405d82d304ba0c6c0bd800d054e046407a87d51106284e0e9887a940305ec43c8a0094230cb4153818102f601b43f98a018faa0462196c32d02fe06040bd9265001a02cc4dc8a01140f0a9c9334a01830205ec3f9800a93eb221c005487d975607ac62044f783da07bc5d0432d865a13dc01389f5054e05ec50380bb05a621f408c80f51106074c43c800a9107220c005487d89ee281c05d832d004e27d4153817b14260bcc43e8879140121f627b8a07065a009c05d8a1306660a9c169817b10fa28440eb8a8c94270a9c0bc817b04ba0c6c08c887b24d121f619684f70062009c50380bb02f6098c1998a1114fe21ec43e8a8b0016063407a8c1117e928461538a10940f05440a9833f0a66030a27bd265030205ec50389db09ee00344fa89d3065a0a9c03c860306660cfc4eb81d313aa284610892672451281e00689f5079a01f24fac32d054e06040bd82f713ea1fcc0a8800d140349a408c432d82fe06040bd89b9065a27d617b806d13ea14cc0ab432d830205ec0bf89b9065e0cb4194852302f2005450190671412074c50281a1063608ac1088a01032a30ec12e82fb05e6284c503818d037a1c1c60a87d90586199c2cc8a150b4a284261dc17b02fe280c1518a07031a305415e8c3a93eb01b44fa526b8a56054a391c0b301761c8a3abc31d0266143c27781730eae498290cc039054a4862391c31d02de05d407f852d0e4549a607a800aa4cf03d408c526589de054a931c2f304ad498607f800aa4330bdc12e822f2431497e098906785de419a90cc231007130466089218a4bb05fc0be818102f627dc01389c8a19f0a8c867428d857a0a34563525b86ae1a5a903c45904a6481c5f346018f563f247ec847704e2180486b518d88b24632905c3d124152a3e2ad854c946b28d454752598aa20ee42c7525789d2143412f4b5f96be11e47964f659eca3d3c22c8f529ecb116c22b8f64a4ab41ec26c52538b6616c42ab907ca3e302748f880a0a4a30b6414c872aa49f0cfc846524d863608b412e524b823a0412924cbc50a7a171c15485510c69491e274850904bd49069208376a48b25f4554859912ed490e1758256a48333541bc523f922624641be891e98ff0ddc63f8374a47b07c446b509f8a8a152484f523b87b60dd2813c1ed204d346e15f8d1aa4730d4c911523786aa1a5a3b2c3570ec90e061aa838096b719dc5ad51458316451219dc54f067529ee0078a7aa317156c8c54e0d8aca3832639c00d18e546be26691aea46b08140258e4aa35f13148d7523383fe3f5a918c2ed059548be2b283fb0cd61ebc2d983390696084284cc3fb213142f62ae90bca04315740c59020838715740e181aaa45b0fec8c1522b8a221862914c18b00150cee2e0833aa2f711dc22b917aa44f3a640648eeaa44b3a5c0648ee8959b3f647e48b21159a066a0d3d00904c6069c0c7522384de1e0c7f58ffd1f9207660ec819ea4431564835521f873606d41e9521d82fa05fc06d521b9d6e0324734521982f605fc0755217872e46d290ac47708712d9e2af8b669fdb05b404f47c59ff61f147f68240834f06bc0d34fed9fda18fa8a2c5c122892c760268b1ca1fb08d40624acd835e43f22f7c5ef1599484e12b82af0bd548461528284a41f17cc2748466967b09cc23d8b3ca41b398c0648eb097db115c5f690eca417011c8215209822203ba5f4c0e1002a04445f45207a322) (ReplayFast.packedGroup 6 0x1da4390823f057a094c61641a5868e0d041a5833904861c7c36d8767004a309c81a8bb2804b10fc21e847708b2335a009c0dd06f6004c0648a0d002603244f18183030e004c064810504c627fc2e080dd06aa27346348a01170a312c0d980532211004e30e8013004a061c0c181a5020a154c90041a58a760d2c0d283c720fa009414080130aa6187406e81890306061429d834b0672061c2ac86250f7e48141c5810704220e5c30586751526494c1f28380878f06240c189e70b4e02720d2c075004a0a0430e834b0672157c335912882032dc41d18be4804b004c06e837b034a062c2b187008027187406e837b0202283429d80dd06f60f1c1e0861d02020d1c0c481830696061c082828107a607240208915234206240c38041004a013c00943d38306061c30e8101020a041c30682810a7603741bd83c707820d1c0c4818506820d2c19c906b000e0b2c0e4803b122a27d441c893f10be201c459801702462dd21e3c61d0202060c0c381050502061c0c1861d0202041c237810504c618942ac854f0b8603741bd853b20d6001c1c583c314020f4c81282bd18310e2e003834703120d2c0c3803b0c2e1642080c0dd06f603cc0809021034a156490241a58a620d1c0c18339030e127c142810a8203037407980050b860dec29883470312060c29d8187078200ec48a89f7093e18cc085865504c6091411f87190e3e3f643a08101232632fc85b870f079a01645d841019932435c65140dd868e0d2c0808a0b0012032430e81a501ba15944ef849d0f7e0e2c0e48625180e41da1c5c565000a06240c3803922fe0f1a06ec1a501ba282c8c980c902020d1c0c18339030e283c142810b23260d5c5078a1108de002400283ed0e020e2c1bb844d0872288e3b4805300050fb68c98a0f068e0ce4142853708ce328c62f8a0504e20d1c1a0825707d928461a38339050a0d0429b855308ce328c62f8257140a09c41f64a0f8c3a00242b487bf18422ccc62141a59416032430e80dd23260024002810106ae0d1c0c481830a760ce40c38c23192a154c3808a0f0216284414281a30aba069401c809d078a2f6c5d183770ed22856226843c9423154c29e4a0f8aa614c429e849e941b14c40c1818721bd282e06e8a098306061c083846f13f528161278c42939b060c0c380c9020a041c131846f087e060c0c287690e42090c15c81408203040445789cc93f7014c3b249cd819203740c18187020a041c131846f204608fa080c0dd0202308c616845906ae273c2918c288203037408088af84a6093c629410186820d1c12d853708d206240c2834b030e040422b8459193e32d453d8b8d115e27ec4e6801700321a1453283b103a122be0c48185028a19d45db4101830606145338a950246447a06ec34703060d0429b8187195a03740808263020a03248af861d193222bc661846904b61eae12987aa93d706240c280a7028a27323d5cc27030a0d0419c818705960af45178b1301a6298a080c10122be32621b1cc99068e06240c283410a6e061c661846504b62f9c129845b0e3e299c4f48a330e820d941b1805d072e00645d88a23170904060c380dd13be060c080810708de1eac45789e38c3a060c0c28a42915f15a40c587be8f57331c2b48347198618c45f387190e2e1eac8048abf197e0ec42a88591189606bc891410181ba15a40c580c902021c063df861d8a6247fa080c0dd13be331c1a38185068214dc0c38cc308d2096c3188be704a61c5c3bd83ed0202334c65f861d18ba29a40698a3687db06140c3870081bb0d1c0c18185068214dc19c818713c631a400280c922be309c64c8a05198e0a14138810b07da0374661846904b6094c380cb0f145a034c53040dd98d209c40c3818914f62e142a98377089a03740d7819d0e023fec85c40dd93d6280c11f87190e3e3f24360819d003a03721f6cc69030e062453d8b85068e060c1a583b107da0e1c65f809f0372429c5f088af222a1c0a502c1870312457c64c8a7b170a31a40c18e0d093a0ec40858cbf04c6429c3808ffb047e280e1278c4a94030d1c0c18341030e0414083826305021824237849d18d232b40e78c991896095c90f86550a9e32fa1e9c189030e00e401d81af072e0f4a0e7c189030e003c01c803b077a073a4fbc00901e614f24f0c20520a1277e0c181871c5e127408349d788f212046634915922a13dc64a49d58a760f140c38c7d16fe32141d181b915f9245627b8c9b07462e020e7c34703120d2c0c381af039e24541e949c39f963f124dfc183030a0d0419c80cd09aa2f7a43ec53b22d221f202cc189030a01624dec1c70b1d26de12a81bb0d0921f62ae83c48fb70d041a58aa08dc30d4c370478786a606240c390530d0e0e5c8048b4900811d5e0dd81b9186d1c967e88b1c8e472ea45cc8b9d057a1d4a384c3cd20a5184e02986970e26184c60c8b1d18e9184e0298613190e2fba309cb1d2286270a293d01b1639148e026804b178501d60c4818300e913de89b8b89073a32c2279c7250c410fb61d983b1039d0cbe2788468865b1af48df43298aba06b213dc2c3057e3aca0b8c31d021205c20bcc5030cee089483a4177821205ca0a8cab50ce505361568118826b119c8368468805712dc00d85730c2602ba013c02b1686009a098c37d07d9009e0bd817d004e00ac92e884d140e))) (q (q (ReplayFast.packedGroup 6 0x19c1e6834706820de41b88bf7001e095c5b9887d049e0f1c5fc46d3802630141ab826118161aa42a9805300ce0f344e78c030796413c00183e520561d3421e8b21089a412a2e1c01304c2302c2e285c313c51aa6009837f1732019c221c3d118010f4e041801317320d041a5833903162fdc0f98bf9042207ac10288c886ff014c03383cd002606240c2807f0cea2fdc0f18c0106a628ac7f3406780260f4c535801307a62e641bf8bbf00ce30041a98443165e2dcc3c386d28887004c1e9844280cf004c1e98b990da607ac00983d3173206143d38bf3028a019c3548ff310aa1f6c43247a7802609846058553137e1e9c5b388018012295a3d3c01306fe2efc1e98b990312061c602835700062cbc5b98a7b1806235471c46d380262fda1bfc0130312060c04e81ff10020f4c1bf8b98801b003451843d3802606140c486751802013c51883d31806273c5df804b07f645f48734685800e468a221c1ef17310dfe34b871320c109861bf85cd04c10dfe0098bf700261a145cc87a70da60dfc2e681850a6e11b412a844313891a161bf87a7079a004c3428bbf0da630042e681890306061429b807f08da078c4e28bf704aa424c54a86f9010a44d23d3c6d300260dfc60085cd0a6e061c23689c506ca446c3a186fb0f4e2e648d1800d17ee2dcc12a9123002e28ca3d3c01306fe30043428bbf06a63b7a342c685137e1e9a48ec185030e2c5c53a80d114891e9e1bf80131802464c602468580260dfc60086850f4e2fcc02286e08f4f004c1bf8c0107a21a12369c01306fe116c600468580260dfc5cc89cf180628c41e9c01317323004006810b16e50dfe009837f0d0a2e621bfc013139630141bf8045137e2fca1bfc01306fe11344e58c0513be0f4c22287a717e6247436947a7830606140a043d380260f4c5df88010f4d2736009818514c613445fe82c1182520060098355139e300a1e9c01313a2004c1e98bfc8d0f453c0f590c287a7020c1e9837f089a004c4e58c05031206140c3880116e629ec6018355139a004c34386970d7a1c7c80b824113d22fca400c01301060f4c4e58c0503121a145cc80a713d620045f986970e3e09044f4c4d5057e304a1e9c013177e06240c2804313990dfe1bf8013139630140c38bfd04a60f4c4f480d3123a28ba4f4c18514c624760098bfd137e0af45f943d386820ce41e947a780261e9a1bfc013139630144ef891d17fa27a415c824106fe1c7a4f4c183152a061453380131626048c5f980cd0281277e00989d184a62ff23d3c2b90f4e2ff24e2c189030a061c4f489d101a227124e5c01317fa004c22c85370b9a10dc2348253030a299c0c489e9139601444e6c6751731272e22c8357185107f60c4818506820d2c33a81fc9387004c6108bd50ea630024ddc189030e2e045ea8c9b18be2eb405381b9022226ea48ac3470696072246ac013147a275c60247ab82421a5a3d1d0092245008e0d9802303391d5e027853b00224502384c1b303211bfe0cf86ff07051a4e1aa8fdd033518368c98c808bd306240c2800d00f50d3e00783bd0c1906966118145175d037606e875718dd0096631802516f903760d981b9189d018e4e190368027004c0648a568027014c0098189030a0374640835700c619d463c8a31228e11bc22b81a38d2610e2085c53b06f617a2031c01301ba3204031919318f1018e0098ba9183a037464083570a6214dc26c80530312061c0f7810b18fa273c53d8bd116fe029c7f986a9028a018a085c013187a004c5d4834106720b2c1a581f306f6004c60e8347031206141a0853b030e095c0a28a591396214c4fc825519121c042e1810b16fe006400b870914a615dc1e2410b86f614c41a3818903060d2c0c3800f007218342bb81c9034a068c24f810a81bb004c06e8ba900260d3c63e8c1d09a2323c1618355183a1c3e02986d7a06a1b5c7f947098306061456a8a870246297206ec013069e31f406e870916fd17a61e185e88e13014c3428c79073a1c2435746858312061433a40dd80260d3c63e80cb00a6060c0c3800d020e18342378397079d004e06e8013069e032c0c18187020a098c4df8c231646311a306c189030e00ea305c189030a235453989ef00b62b7a1c0c4d30701127610885b287db093c29a43d3937e0b2a1e7c3550f45037606e80130196060c0c3810504c60e061b1871f06aa0dfe029869686c708fc12184d1049e073e1a3834106960ce462c82c1182d03764df8012804b0e8c637401380260dfc661825306820d1c12d853708d2037401281a518d2060c0c383cf07020324083810508de098c0e7836287030dfc29b801308d20d041a3825b07010f3e62583c7170906964ff81a50c390f1e1a381850696061c0ca81b3038e1a121c5c455079d0dfe01280dd1412002406480f30a7a1872140d06b0c3906960c1818703160a042b3810501e641aa012c01301ba0dec29881830a6e061c24f91470216098c50680c901e611a40d283e50716464c1e38cd7193e11dc1bb839706fe1d248158024878f0e2c5f3871f0ece00921c5c341068e096c29b846907031eac66141a5802603741bd8187030614c424f810b141a03241318189013e06946138be119862f9c8e1871e834b03741bd8187030614c424f810b141a03241319147002600941c081890682069488d80788703) (ReplayFast.packedGroup 6 0x1fc0338347030a14dc19c818723260a34130846700aa0a1c4eb8cc704e629b451d80d316550156006807f232626fc0028a31176214dc233828d00b2446c1e68347030a0d046648a0304b6330c2f786e108b60154533410b94ae003207bd15f00fd003607b81cf00b201fc88d8353079a14ec29b83e30d0a0034821810b16ea1b8422b87cb185a309c615854f0b8a2a3a085c07f00b203dc0e783cd20a60d4c345907102161f2c1cb8067022207840ae812883c30e5c03381890306061c07689b908de006c1c9917320d2156c48a4129939e01645f2855b07920e42085c059079a073c03f911b0a7614dc1f18353001a03dc4e79043089a1a2c83891a3000a019c5b886e108ae05740948b8d170a034c2e280ed08de112a07bc1cf00b201fc88d8353079a004c298853b0a6e0f8c0278685001a468c002875709ee03dc0859043089a115c22d8b8503c22e3207bc00500fe0d4c02c83cd002614c45c18c4701ee410c2268457195a07862e2844b1992129a0e7c04d039e011c5ce41cf809a446c027800d234620ec4e7852281ef01fc02c83cd00ce04440859089196901fe0e78bd5139e078403f8c99137e308402984d101ee1a5c65481ff0e262b120e7c07f1932019c04189bf1842057416889c309a2073a168c07f193226fc0c18341067213440e782d1110901fe029878c80b3019c02c833b09ae308403f81e3078e2f540248443175a17a426883cb18862e0464c83e524b60d5c37c809321262d441028c9f1936408462f444380fe0d041a5913a878f0cec02c83c700cd01fe19d805909ae3084033807f02ba2f541e3c9cf13ce134464a83e517c6326203fc33b0312061403f82cf175904a609480668677019c1a0834b0676013c1e3844302ba07e4167444380b2134402c84d7078e0cec0218353068e0d041a5833921ca000c3b4844308ae10e2221c06708de11e484c8c22878f0cec02c84d700ce0d1c1a0834b06720f1c5e189cf008e13446118abd21c90f1e02c84d1078e42c45f043c787960fec03383c708f242c45ed43c7867601143b2433b80b21abc26b8b9d00ce0d1c1a0834b0672013419d8b95139e279c2688baf07ca2b045d9433b89ae2e741a9834706820d2c19c8ba30ed2134450d8bb2859f0b3c0c48183030a0cec528805b13b50cee0c48183030a018402f89c8859f06240c181851512292c02e89d284c332b44df8c2283c30d541a98c94839f30841618ca8825305740944059868e0d0429b8339059a0784130825b08da01640e7833b030a061c1c482cf185a051453789fd01aa298a167c389059d0cee0c28c9f1842094c1c4814514c5073e02c826103c206240c281cf193e2eb4610807f03c61c7462141cf80b2078429b846d06820d1c12d826106720b340e7833b176d073e1a9853708da014c0c4818500fe078c34b86f90e26073c6168b1d19b1073e129845b2126073c589437f80261c8c5ca405980b2295a19dc33b1775098602c8a5703c214dc2368341068e096c63c8c8908b624746478339059a307422182c306fd01660f0834106720b341a3805904c20334224844504b60f1c2938c89191e2ea460e845b05860dfc59f452780ce060c0c38389115e2a421e3c341068e098412d8339059a112406680670306061c63c8c9f0712094c548426186820ce416683470a6e1194146825b078e327c6548c99057e116413043c7a326330c665833b857e0b3e22d826184a62c4a0f0c34106720b341a3834b03c2278c02c828d04c22ecc8c98bac84c3014c13081e3059e464c8af8ccb195a0afc6ad42cf9952326415f8a5a84c30b3c65482bf04c10b3e8c98ccb057e0b3a146c60d18f107860f08a57078e110c0298189030a0e241468b9d184201fc1a98ff6851b06240c2833b175a01fc0f18a0505190cee0338189030a0d4c19d8bbb001a01ec5c8810b19761d4c4e78bee8677019c2e28189030a149c0f1807f0b863f8c0ff86a90e3e1f1c8f486d90482190431f826304de2ee412286610c9a2e9c2b3833b18aa18645da8baf08de2e1a354c0532269170e1a980532035149e1a980530a4d110e0298189030a31e46478ba9183a01fc0f18724878f0d0419c82cd00a60f1c63c8c8f183a0d4c16186d6878f0e241e38c21009e0d041a581f9059d0f1e1c483c7195209840f18b1d07a71c4c36d9034878f0e241a9870e859f0f440f78ad684c3019c0298183030e07bc3c08a8501c628820f0c0cd03c2015c63c8c21188628148bc41e1801217142a68445019a016400285c500a6004c0c4818307960b3c1308ba9173a2eec15e87c50e461c445ca913f03c109862e2800500b20f2c167834106720b3422480cd00ce060c0c28187078e323c60e8145058609821e3c445019a17140298389078e1f14388873c878f0e2402986d718610e2615e82bf18610dfe0c4818513da017453742cf80ce06240c3835506a632544e7838922d2156c48a803b137509864fe8a4d01ca29c2033c01300ce0f3416780591732110c00982611816019c1e682cf000a4284602855306f2113421e801304c2302c03383cd059e00148508c0506ae288a167c01306fe2e641a3834106722ff41e389bf09a22fcc1678bf704ae051412789cc878f170c009826118161aa41bf8053180a0d5c3698bbf07a6413c81583c714ae1c021e3ca1500262ff41308c0b0aa6)) (q (ReplayFast.packedGroup 6 0x450c70d42f9800e13e4040807b05f246c222fc8df01ae214a221c4eb02aa14cc295854b000e151428b84ef00f6020411881f505da117c12a854509d240fc2618f771f2e12f42628f8909ee115c221451784aa0554299852b0a96151428b845f8be6069422f920e8a2f001c2a28dbd03da13a4554837907a23dda27bc24f1dad04ae38986db025513d612782551f1d128e17c8463846607d2221c2c3128d0f3e00382ed03ee46c403d43c780f607da1dac1550a9615142f9800703160de42608f6482ab13ac0aa42f196d207320aac3cf09da0bc4299800701020f1c46c88eb10a6055402e87f90b2e239411c83b482ab0bc427683c711d60f3c42982e90886234c27488df11b2151400380810a9601a42f582af0b9a14cc26d84630c6e192c0e687cd0fa21d44371814b0246034c43c859722aa20b4472907d22de047407d85830b46005447188d711ba0df40aa4463898a11262248dc1057a365a224c2c3057e36321e3c44305e213b400383cf01021124439897d12a2018426284c308c60b0c1e3446383da3622224c4430b3a25041e784ed000e0bc404084490b3225dc2d281d311f911262a5864b0b3a25044c0863903de0f1a221c2eb09da13a42a58545242601a21e7c54b09da13a42a280690bd60abc93143c783da369a1dac8d900ba1fe485880c2875f00dc30b438d80b6017446c42f180d20bc427a84f907190bc617884e90a961514909438d83ee001c03d91a701010e2631b82cc870321cc2ce886286330c64875437f9a6e35841388d4486d715ac0c5802716f630d40dc8b7686c70a7c2b7862086bf089405743518a16019a009c107002604321a7c1eb03250d3638c876317f50d2e27c82fb21190d1e1a18d1f04a634a21a1c24f04aa351a1a0c42106770ee41ba433984c647a2168cef7057e3b4a167c39b06bd0b1e006844a851b108c2178a5e8503467c2618066801b00349204261801a31fa12fc00d24990976006925684b7003492341fd801a433a0f0c00d235d074600691ea839f00345f541c3801a1eba0d2c00d08c50626006908e830f003466a4185801a30ba0c1c00d075d00b6006802c827f00341634129801a0d42085c00d06990406006834281bb003428b4067801a097a02cc00d04b901561ea83ca80a70034923838e8083070c50387a4804b19dc186807280270a9c08e400d801a06140c48675004a004c4df805309ae010402c82bf1995014e012805306aa1a5c389806700a901fe2a9914480cf014c39e4055804a01545d8805980ce11e44fd404180a6019c6408479008101564df8012804b014c012805518fa009402a807f0006016203fc013023e0d5c13040598ed2009402a8013023e098421e802500aa019c009811f04c211ec65b8357001a116465a855300b20ed48a28c6280b3009402a824f188d01564e7846f001a14ec1a583390ac20fec1c69175076208448e040258026047c0128261001a06140c4867514821d92012c025001a06140c48675139e28fc00989bf008100960068185031219d44e78a3f030e29ec00989bf00ce1d9452b802517c22ec4053811109ae04fc66582bf138101063b28c80804b1d945c24013801a06140c4867500b2015401280130a6201042538067030606140c381a5104e213c072886c80ab0154020800d030a062433a8059175e01147f540599b2a01560068185031219d45ce804700821a346114041804a0034009853100aa010403f8cd2808315840c3800d031229ec1a3834b03a2015419c8013004a0a1c29881ab00b2010403fc4d10945015619c8025001a14c429d834b0ce615841fd85ab1fbe41f2020c0550082019a02cc0dd17122de40da8b7c80ab019c0c181871431010602080e901ce41a2020c0670306061c50e80e3150500960068189030a01542a2855300a6016401280f30892492433a9099175e31f46238cb507121a1a012c059004a00340208075801e48a202cc34b0a76003402a855120fa154c2a280130a62187452f924907f61282020c025001a01542a88347069607445a285530c6a150c2a08067031206140298059089618541b6836904c619d40fe917300820d5434b837f0e3e0b3c305810102ba0d8c60e4059801a01542a98551088201d42488025068e0d2c0e8854100b101d61a3834b03a20d0412c8185030e2dfc61e8c85136e322202cc00d030a062433a8059188e32d461186c3175d01668798380808332d46238c7d19622e0c12881bb0a69009602980550a8200342a883470aa618d42a1801306720a0c30a846f0696072429d907d00ce14c429b847f09b212440128cb5188e31f46318555196100960338189030e0d541e78ad3072e0f9402085af004a07fc72589d480ab003400983470312061419c8055050619d402c84370b92157c268854d025201d43a381a480eb0d2c19c80750422004c19c805306aa000c3a68347050604a4003800d030a062433a81830a760d2c04e837f00fe16bc83e834f20f2042c309412980ce060c0c2818710b62094071884c82170624612805b0fee03de40181970ff901fe1f283c906d50166009834706720154141861d00260d1c1a0834b0672171c83f89cf245d01560c58567229a0a02006c0551002003202ac05500a600344df811f00fe01641e6919301ee09845588cbe80ab042c0098531001a26fc07b84a1023e) (q (ReplayFast.packedGroup 6 0x1cbc138824f1a551cbe0c5824f1a39105e36f806f0c4e18ac00385450a920acc15782a90722105c1bb870f089a1e9c49688b30e8e1cbc1bf87a5036a347a3d3c7a7003a1ebe00c87f68f4f15241c8872f0f4a35246a084471a851e963c3824f1a4634ac6938d2504e211dc300834c8f0f2434455837f04e206d4695472f8a920e440c58d3b1a66111c69a44178a920e4436f806f0c4e18ac15982af0552105c3978757115a1fdc3c0c0190ea60dfc1278d3f073635021bfc18b06fd1cbe0c5890d11561d1c39187530eee1cbc69b4777836a34c41cd8d328eaf1d1c391824f0ea7348c6f78d20882f01bc31582b3055e0aa449688b312261d1c20b893f04761c7638e8d1e882f0abc489833d066a0b2c16687530bc2105a3a9c1550a9615142f984d508cd1d3645b88b306fa22ea3a3c017003a201a391c7230e4a1c72397c2711ac11c760c5871c8e4b320c1d183a51ee11c8e68f8f0f07463c4a38ecd2f036a3512388cd2d1a3d1c3e003854516b91c060918e548ddf229c0c688c88dc322b400e892c8dbf0f2c216862b02aa019c286842d0da3152482446a982aa019c2a486a88d9720fc41a80090a920e540848843078a20e41be8f2d1cd209cc78746c38a2a127a357c8ad01ce22ea342c8dd06fa238a20bc0d512b91036206893501c62252206c0e501ce2202202c85f10d60df4433406f8c4e18ac0aa8009000e062c15982a9056a0a3c19e8345002a00e401f843100ce13ec03785e1080a0f041b384610d0a042428586af081a268c42488c101ce12bc2938113032e1b2c48486e51f8e0254041889f06160592206c007007e00e419e8345082e103441e85970b3a16fc0fa8a26882f25d419e83450b2e16742df81f515c910360bf801503160a3c19e834501ce12bc29381130d9a103427184e7116a218c0cb89dd11fa02cc7e3440d8cf21ddc2df840d12e210444bb440d881a105c4c346af925e24ec2cb859d0b7e07d4568440582aa001c01f80390862019c202877f08cd1aa628990488a4f39dc73e84771cf1050e0aa806707821014233406f82aa0ad400382b3007e00e421880670c56152c2a2818b055e0aa4147833d068a0cd42f9852700de0de435480b31f8e1abc0a186c30da2243447987e1115621640cb806d1e7e23340e98ffe8da31b4436cc0d510691b4636880d50da720ac0cb882e8da3062c77f824f1e7d050e003814320791b0e003803f0072152436188f310b201b446681d312220b3432285bf0b591b0e00380390d86035441546c38316035441a8825105e065c036882d031a115c78146af800e00e400a818b1266246c45c8841120205fc10b819706120344434806d11be06341708c390e5d1aa631582b5000e0acc01f803908621514157806f06f20f041a290ed0da101be19e806f19561a1a037c007007201bc343c68712361a2e42080d110d11a1e34384c110b11a1e06984c110611a1628a8105094918fe15d85070c7d170e0c582a50b8519d60c592108c7f0af415f861d82c2465433246138a02141c4d2460d8ba60a7430f460b862a43e22f7c2bd1de917a615385c3863e0a1229dc069247d14de49a837d125914ce11482108a6305542a4839321ce14441f980668a5700240c5810721f60432293c54b0012148e284844a891739c400381e303d601f46c344058a92122c202451783661a4a27cc18b002a006400b8913115616240e544f78316072c0aa800700620ac40e48067045e108403e44ef831600540d981cb1155130606b80d5104912fe00383d70796109c03d44638a96151403482ad23c1117e2a28549085210ac2c54443917a22fc2b688b287bb08bc30b42f993160df44b3417182e205d20aac4e902a908ce51c8325092a05ca0aac4ed05f208cc0aa854b0a8a17cc27783dd0886117c23183b5143e07da231c2f909de08cc1ee80d7098212fc038827b10b9110e17c84ef07ba035c275838087bb08cc2a581550a8a17cc221899708c607bc2ce83dd1b45118e46f84f70b6a0be40aa800709de152c2a285f30466110c43480d110821f9c0c58f0703ee118c8a18a1f067a381c790811d0dde02cc5e944f7932e26542cc88df0b2e07dc1eec3dd12e5110e0aa823309ee152c2a285f30886287c1da84f9128e1314261827a89f3001c22184ef09d60f3c04044f785f208cc26084bf00e209ec4a885d5128d110e27784f7088607dc0f788de89ef0be42ea80d710e5110e17c823304a6366a17cc4ed02aa13a448d854b0a8a17cc119800705f2110c83d84bf0769136e0f78d888887055448d854b0a8a17cc0388233000e151483d84c107690be60aa800709d2246c2a585450be608cc488907b076a12fc260827b84f60be21dacb591e3a116c79942f99e320af4760423389d2110c0aa81ed119a07dc11983dd122d08ce2a2844302aa13b40f688cd03ee287c48d854b0be6013c49282f90a66136c0c583cd0b2e2484119907d03ea15ac16b82f705da216448882bd057e052c36f86e30ea21f440e685cf12461dd42c188ab12260d6c2588415075a06cc1da8ec48887093c17cc2f909da110a17cc15505f207b446683dd03ed0be60aa84f705f207dc0f688cc89ef055448b80070a8a24942cb859d1242233411981f703ea0cf417b885900f613a483d891b02aa23340fb87e10316034c418811d016600cc489835b1e7e) (ReplayFast.packedGroup 6 0x5542a482af05520ad41a2883109f200743ff8913018a019c357856b0d6a160c49046b589f62464418890d0a9216d411184110f96247c07385af0106025443f85b7061643740b246af8c5a37841e2426b81ba0abc15a826b0f6a20c427c801d0ffe10c4489426b84d612e621683ca84d70ad415782b30fb61abc4188827122612e448c82a9121a102c06e806f051e1ffc40082211f8e020c3f080af0c5a1c7435986b5051617dc3e986cd0f3e044c582826b1242417c2d28926904f0ad415782b30fb61abc41882a9121a102c06e806f00121524218842f0ffe248411088010fce16ac2b5862d0c0a042448f80e70f0120063ff8919031623cc0508197011633b23f3cfc701062aaa3edc007007210c401f47b58f4e0ad415482b301ba1ed4037818b067a0cd43f0862d028608ec3ed47e18a8a15242dc858e8fb71f6c00e8747127e10cc52f82cc8fb70024003883901ea006c16687ed0866297a3e6c83f003a25623e2c42b07951ed641a86e1002e10c440146a98a9216e42d7462b9a5e34e41288d1c82b315242dc85aa81bb01bc15982af05520ad4455862b0c5a037435482b301ba18ac037862d02b20ad441582af11560aa445681550012019c3e285830f6a1f2e2a487c78a2616aa3e2c0070f5f00fc1a340dd8c560abc15988ab00de15142a482a9056a037421184250b1e18b2315c2b302aa001c15a862b0f5e00fc21880670a1a055431582b5000e0acc3d7803f0862019c154854b0a92142430c47af82b20abc15988ab0d5f01bc1a3462b8566056415788ab00de001c15a8039068d09de3fb8007007222dc41588ad0012041443b809f01c60224673415985660ad4415817f055e22ac15488ad051e0cf419a81590c561ebc2fb86290f8a10c421787f7117a089433e909b0c0a1abc3e388b104760c0416c82768f8f192416647c5905618ac29688ad0a96002400385450a920e4445980190fee10b41ba8725047622c416582cd0c9204f426a8619020a12823d7c2b3056a20ac0ac862b00de15142a4862d0f4e163c45984330f5d1aa6354856b0a5a20ac0bf88ad0012152419e8335218a16e42d784a7117a427c7e381050cfa10c40b387f70596089489688b10f36452a354c56b116e102c2a488bb09fa16e42d788bd213e3f1c21880830fee2ab48964159855e0acc45582b510560aa4456806f02aa002403381590d521ed608488bb0d5e034c2ff850d11891e9674184771d091aa603781590c5a0acc15a82a9055e22ac06e815500ce13ec41588ad0a921454289887701c60c2c35488b30dbf160c2d546a990ee22dc00a85450a920e5c00c840f0b1e1fdc3da808302ca1bac3ae83ea82b30ad415482b302aa019c27d8015105622b41a285f70c52056424b86050a2a0f14462887711660c3407180190fee031404191d282b30554033854b0a92143430c40dd82aa019c2a5854901ba48ac41588ad02aa002403380dd0a3214444628105081a22ec2ff80d39d1639c41288eac80df055415982b501a60564415806f06a218ae21384230c4f1fdc277c019116501be15982b502b21b7c069806f0c4e0554154862b09de019a315c82b115a002428c8511020a103445d85ff1a1513be0ac82b301a60cf41a28425084207d4203c8b5117a166c45241598dbe034c03786270c560acc15782a9056a0d142778407084e108c21281590e8e1aa43a3871d125a24dc2b8824f1a4d1e1e139826f1a75101e0aa800900ce14642888105080e20d4414884301d2105a203c15500ce144428c840d082e1e0400b86e110060f1420380c48f03062c3c08d08882f062c20b837f0f0333fc0da8d00882f062c0a184171cc61d5e0dd8e7a882f06cc20b44ef82aa00240c5890d10621d5c03385190a22041451a891f0bfe39f473884ef1a151d5e2138423084a1d1c489878112411b7e069806f0c4e18ac15982af05520ad436f8787084e108c21281590eae1d1c48989210f0224323c3c15506a11d5e06984230a621d5a3c0c57106fd1d5e315806f056a0aa415782b30c4e034c36f875702b3034c2108427056a056441e47578c4e034c2a28423000e10841ba842700de18ac15487470d521d5c49646df82aa001c2a288ad105622ac46280dd084e108c1f984210fee22cc1ba87808d9f11042f94417837209c479c4143942e06cc0dd8f4481a70ad419e834501a6105c0a146cb803620e220bc2b3056a034c41582af10621b7c3f68159107a0aa441a806f0c4e18ac20b86a98e5e1c7220bc18d003620e421486a90d95056615a82af10620554003833d068a0f3420b85e1108207d403e81590981105e19e8345109216740a1c1f51059034e037862b05660abc19e8345082e034c0a181f3114a1e9445a86cf0bc2167446041438566034c36f841700de18ac2a481430f0e22d20a1c007067a0d141e687c481a7034c20b86df00de18ac00382af05520cf41a28335002e200c0a187a50f8b07d403e47a58a921e1e21483c50d520e520a1c7ff031607cc3fc818d142e08ec581880481a7105c36f806f0c4e18ac15982af05520a3c19e81430bc2034c367c8ab01ab035445c40d38e3a034c39780d51265034e38e8155031624343ff89190f0e246c20982211a7612d413980d30226216436781590d4244e20a1c54b0a8a17cc3d2846102861e9e21483ca8f4b055457584668e5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc11c821301c2055403384fb094601cc47788c51216208c42582e1031a0a640c08b43013a228c187911d010e1b945e4872a80e719dc83e823704720cfc10980e102aa019c27d82630946001c05486ef1192240c45389010ffa20bc17084a9053206045a1811d10f6005401e8313072e0cc403983890e521c1c0b28487037a022458440a98cee41f411c833f042603840aa806709f6128c18889e71686047400a802701520a641c4841905c241d220cc879223a1fe21c4c2990cee1b9437692510fba265c332838911a502a611b8239067e084c45289e90fee21dc37580870d4202bc0548419009e016c45a8cab10a127a611c82370fee447443b49e780120554033854913c730fc08349df804a062c8b780bb22c220c4425882d05fe0c6c18e81c90cee0b844178829105608540bd905d053241ca2eec0250c6503de07b85dd20f90e963348753074a0e7479446699a423c7c0dc8efe8bbf0d541a98f1a8bbb157c1a286328af319dc86a42b5856a18ca07bc0f7068a177431a40f78bbe03dc2bc853c8cb70c34334462f831a0ed22f1cda3049e36f22efc5dd20fa0cfc32d45dd81ee177c5b340f78bc603dc31785dd0a99276e33b8307165249422f1c5df0af20d1431742af855e178c12c49d786261992178c2f105d12756265812884c3061c284801107be09824e9c52d094127461ea8066939f0d5c85d43ef87de01524e6d12718b91b5e02286d68d9f171432386ce939745540fe42e58aca0b924b9c4230862027a1a0c55107260e441a0855112e51a9635280209393279430a4909884e24224e2ca5f0b6608b48ef49c3a0e23f3a105c20b16ae0c7c0d649c199ea405467445cb8b96155c2a649bf8a1e26ec26c809b09d60f2a4ddc50f220126e61ca8af30a1626de27480668e5b0b6411d872d0e4e0b124d6cf6503660ed24cbc21d05c20cc20c2c317030907f617581fc9317142c210806692e7144413049718ab245da1fcc49907f20e3a4a3c2532072438a4a0c23f232246fa020c3bd001e0104914491d86660cfc1084915897a019a484c0990925237e11481c7066a084246ac569035522be1d18a9d16a121f63b787d890db21b41cd90d890db319c774486996c242a462b484f8e961d045908ae706c1210605b809e907b0c9480546d389fe1b4a20fc4ff083d04c620781308f97174c3e5416f8ade05bc1b1483b8a0e02448e948278562071a174c4e705d2052a400c30b0a0a05923f3c3230ce51f6e13890128f9b396475b8ee91da24794763436fa25a0dbc15947cb853a188a382c70522e11ed622084688f5f2d9c33947478a1e019a2bcc57920f9199e3ee86668dc30c140b146d38bf21992365c5e10c61136e0f684da8d5f021c10c80ae8c1b12cc306462d856a046a315c0f9201513c627886298852019a20fc5ff0cc904c627e813086bf181431842b3883e0d7a154c1ed03de367a06ec355218e435a037c275090203ba012c0250a1600940aa82b305520ad406e88350c521b8403746298846019a037c2af0552037448682b500de001c15987ae81bb009406e806f02aa15142a482b3055e0ad4033840b084e108c21287db0b1e09ac1a387ff124218a42b889128c5308840c58d370fce065c479426b8e8e1b2c3f641bf83161e1c38e4025804a09ac03781550c5a019c07b85490cde16aa07bc34520f90096012826b00de055400382b3055e0aa415a862900ce1ad407b81bf0b0600fc2da8347121916d62da8d031a1506fe13581be8383088c10e88e481ef15ac01280dd00de001c0c582b3055e0aa415a828f01ee2434498862b007e160c49b82230822070438387990b6d03de07b826b02aa019c3148025000e0acc15482b5068a1abc01f8583037f05540df80668d6b0024082851502111abe004818b018a34bc3c38d0102da041207bc26b02aa019c314802501ba01bc003818b05660abc15482b5007203dc697862b121a20043c38fc71fda340207bc26b02aa019c07b850f013d16d60c5878704ea352207bc0dd05523f1c07b82a901ba3f1c2da82b50566001c01c802500de0abc357890d11ea022c67c8ceb04a233ba357c347100116d6498819711fd13e63698834804b09ac06e806f02aa152415a801500ce009427c87ed003620e42da85830d5e152404f851b0b551abe2a48fc70b5d13e6135815500ce009427c801501ba01bc2a482a9056a1d1c2da86290b061f1c00b88030012042440a80e701a617fc28688228b6b18b41e282e5892e0e52012c0250b6a06fe2a48e10804b0d141358015018a13e406e806f0316152415482b5004a18b40a186af0bee1f340df801d20fa258a0dfc0830012001c19e8335106a211411d87b501ea212c28782cb061a417c414811f0fba1bb411e402589f60d141358015018a020c27c80dd00de055415482b5051e0cf42b586b5106a20fc42287b5109619dc186850f105205ec32f81f5109220b4172818d043a009439587070fa61b940df905f04ea059235ac629068a09ac00a80c509f2037403782b305520ad40bf801d0d6a160c37087cb01ce038c4af8515110d1f2e3da896d061a19dc27d87cb0a1e028a3e5c08302aa0024003828f067a0d1404a89f50cbe07d40b2896911ae1b94172821d0e551ed628d85a501451ad600489370f9604244ce80e701a617fc28689ac89f3005413580dd00de) (ReplayFast.packedGroup 6 0xdae14482850a560ccc19b887b03ea074c43c4027804e0c560aa82fb8a1608761f88066804f15242a58619004e0c6c2d940ff869621d2040c8f3114e0c54111821d120a128c4644027804e191c2a49077004a152c30c85f7031618dc05d80e1010203fc30984cf05f50c5647b9251114d0bee4a9887505f6297c251825f05df23bc11cc1d3121503fe2a49077004e0abc012854b0c3217dc00480070c6e220c44a88a3109a21fc18384ff05f6199402c87d301fe21dc1178229142621e207fc2130cee0c1c928818106d603fc3f98239113102062a4854b0c3241dc01280bb004e191c31b85f701c2020400481070a9241dc2a58619031615244f280330731020604089a51146254c4c7896d0a020c14091837d09560584243876f0dd10206040841505de24fc18a8886882b22544a4831582460f3a177c009000e12ac1778883111a0c1c1be84a90cc90bbe25583cf13ae048c3ec89430ede0df424340278a9241dc012854b0c3217dc0aa86370c960c5405d80e1004e262c177850313aa020428e841512d2268c44f898d09560df425489d68a3b21344358081080a217c4eb84ab0951140e09c89ec81031474040441585de0554013898b0bee18dc27389d5082a020629084ff0a0602044af44158a9241dc2a5864b0c320c5401280bb004e05544c589d509ce05f4177867701c217dc0c58637082a133e18989d70fba1bb40b280831389105644a888d082a221a177c54902aa152c83b8619004a192c18a80bb004e262c1ca80e10bee269445189b3131e14040bd8679099e0b2c17582ef124e21d4273841512da10a401680d713320d9c232897107811056255837d081e1052267c67902aa262c4c784cf027204a4033887512da102c27384ab06fa10569018730879f184c189861c875b166c2ce89a88103260c446898f09562d6a013c54920ee00942a5864b0c320c5400480bb020e009c5c980810e090b4e2dc89808103152c32585490c320c5426a82cb067e41dc00480250176041c016818b12e2072404089e483fb1ff404488fe8103001c14690cd1301009e2a490770a96192c30c8315004a02ec0138009020e062c040897103fa0b4c165833f130241f421284330733027c4e242d382aa001c2678067051a04d20fec54b0a8a272c2f94081804a152c325863503fa2f34040833f1302160c4ae891305de035c42f4081804a18d402c85bb010107f60aa84688103009431a81550a8a15241658059099e0204033858f038b0efc4f24081804a18d40e289e4804f001c2a2839706ea152483b80250a96192c30c8315079e17dc0aa8637004e27ac312887300b20b4c0fe898105ae02043ba85b90732245c016841506b61394232889116b62662013c0070a8a0e5c1ba854920ee00942a5864b0c320c541e780090176041c0aa86370fae18d4439805903fa0b5c4c087750b72245c033802d09f611944f782d302aa119420a80250c6a15ac27289e5002a009c1d685f50c5e19dc294462f918a2664477862f124d27be25884ab132526060aa818b0a92422c52f82111117142c1fb806690e715142a485bb0b1e08a484547d78a9241dc012854b0c96186418a83cf017603842fb87d6879f48c409c83ce8faf17342a5864b0c6e222c30987d710e612ac4d1859d11c51f5e4c0897d06262d3c3eb87dd0f921bb40e6816110c6047c4f6c2ef059521ce0aa8873189a1392445c879113e167444549eb8a9241dc2a58619004a192c18a85f7000e062c31b89eb00b2072416981fd05ae0bb4040891709ca0e6443988790b3a227a439c41516b623bc2ce89b2873315241cb8393073212ac15488e289cb138c2728872922f222c4c088b5122e23640bd861306260a6410e857893d7152483b80090a961864012864b062a02ec0838007072e055419f82cb099e019c2de908b045608a401e89e493d319f433d89a693cf062c1d289e7037606cc7a849e783161ddc6a849e386460c5c32547778eee1d4a3e0c7c11c25277e18a8284878b13f43e483c49233056c237840d01d220d2331c5072366198a1e2c18109560f12425c4eb10771424033482388f609d449a47c19bd2405470747479cae1b5c6be4733a2de1d1c08647298cd235440da8d308e0f2e3c12046ef83de35aa32dc2bd04a22e3c801462784a6178a2ebc60720c504ae58e82c3025514be29790928ad315c43e044f9a2a606941bc40f78a5a03da1d8c5690351037e02580de86830ec41a04321813e0c8405044e18bae14f226fc1bb09e912a63ec876f090d10662ff865a878b1074399438986fa022471d433186fa103c1f3431186220cc426f84e114ed0cc61888a7509ce2d52188c4dd09c6139453c42f5812a3332039c073055f0bd415740f787fe4122039c0f700e600940aa86330cde019a13fc15504ef1434033407381ee01cc2a4854b0bba09dc30c810f03160554004806720fa08b44f1916084ef055403385110da106f6087862704ed01ce07b85dd02aa06f48b8916f00ce126c03941bd81ee17740c580250152128c418882d1056063483e822d047206f430480730c6906f60038039105605542a5818b0a92186427c8d1d00ce09ac24b83c4815308dc0e440738a92152c2ee86190bee128c01281550bc2019c27d89df01c209fc83e822d00e6249c41888f316860c4443f883b0a162462039d07d045a)) (q (ReplayFast.packedGroup 6 0x34c4d284d1062619dc3f4861301c63a1407f844d09ae10e48c38e5481ff062c73984d11d0a39943f4817b000e15144c984b503da238c3c1878b01ba07dc7ec8715072e48ec1c28c1b1d02103c228859481a704644214081830a009c004808101a6043474580ff01d214847c1823d009a05741238e24849310cc2d5424782aa2b4c1f283cb013e132c121c42d00cd08f60698081004e00240868e8b081a061407f80e91086184c31b89a513ae1f74376823d0106062c7a4820512063f1c08c40ff8102009c00480d3021a3a2c49a80ff1db213547c584790a423e0a07fc027030a02040698009021a3a2c07f8637127a24d408f813910b6191c290893b1f06139c23c847316b63e2c205802c8273055430140ff926a152c32589290a423e0c23c8f8b09aa3b64091834b10b5034e013808103163d240c2854b001218dc14480e10a56041c1538399050a192c17f80d3023e0b24091852b01c2062c7a4861301fe275c3ee86ed02ca08141a5885681a7062c0048289020e0a9c142833305fe0e640708613079e05844a986e704ae1c9c49382d9058902060c28027001202040698249048e0ae4004854b0896184c0c58637051204e449e893513ae1f743768243047a0bac23c8521233a3d7a175c18b233a3d9a121c637031604e415c80090a96112c2a4815d04863d9c7218cc5059707fc15ac4030b65090e02682b90486496c38f4249804e02040048263021a062c004854b08960dac12484d722910926026878c81a700242a5808108960614013818b0c6e034c131830b021a0dac26b8357229206c473e82cb057a013491941b181d20af44a440d38a960024040844b004e135c06983570bde1f92069c4d7030a009c0c5863701a63b2c0d89235040a0f3c72f852b121506c62a584d7004e0024040844b1dea062c76581850c26152431b8df719b63bb40d886e10dda1f744eb893d051214ac101c403014506c64a989f1079d034e15e8d9281030614309854b001218dc06981b10c960924086893d126a275c3ee87df0fa61bb4494863f1232053448682d9062619dc0bd82bd047a020c08c828f05623f1c39a8203010109262a581b10c96034c2268185004e00240c58637051203842958107054e0a1436582ff06660cdc12482b505970af4164c95311ee081433142b583163c2415e81f503da234a124c61302f6062c1e78161134a242c4a989b10dd21b9433d84ad0d3e1dbc242843d0ed21c8411f82d9053a1cac30f820104a23c220d8c027001206c4123c463021906c615c80d3030a184c0bd8027031618dc144893d126a19dc18989d70fba1f7c37681391232053448681b1047a4674041818b1e123b2c123824905921cd41098203042223d20d8c0d3004e062c1448185126a24640a6890d0a3a009c026818b05121f8c58c41398c26062c144893d13ae1f7437683131cfa0f3c0b2811f0106081415a88f481a7061401380090316098c185810d036226940748e7d04ca0b2c069811f027223bc0f68e708273062c73e82ed24620cd419b831703e6242c0cb8205118a378c557861681a70ae44d2844d0c26397c0b084d50dce1ba475187c90d3e034c2e681390bc20bac4d841398c6e26cc09c81cd10e9034e069911e8597152c32589530476133c49341b1889a184c2a5818b0c6e275c3ec869f059639f473883cf0362099431f864b1292193432d8ead0bc2253c175c4ad0c3d0b2e0c580e301d209bc4218f09029a093c48f41b18c26275c3ee86ed0616062c73e8e71079e059408f8083040a06c415a824f11e50ad60c58317123a0b2a0d8c2eb05960cd412b4185804e062c31b8895114612a41448881061a17fc20f87d90d9a0ad420a8185105210342578295022639f473881b3049e21dc43f82ab2485061601388a309520ad420a88950c6e062c1448881061a107c3ef85ff0cee053443f85bb03160a244408291181a39f473882490e6a08040f281b110f621e443b82b1030916ee44a818b051222042ff826f0a3b093c7844415912a062c14488810bfe3a2c2908f8308f2134420a42b5912a18dc4518027031612a41448881061a107c3ef85ff056a224433b854b0012001c32588830a3a1034414814d10fe0b64148823b19163d2478b8735042607940d8887910ee128c4138031113208943f9452182aa15241a8caf306a20e5228ec009000e220c0c5828911023a2c11d887f099f179c03444a9804e152c00480070a9214ac086810710f60a9c1cc864b1106074c43c8307894616b215ac2b5060d118e6578398882b2254004818b021a22042ff8f8b06d73d9c1378ea2860f228c44a80270a960024325889f060e00941cc810d110217fc1b585cd0baa2f3443f436b889a152c2a2836b248617ca1ccc18b13bd0c1e44f844d112a152c0048545031617ac44d85cf0bf20c1c1b5860b02190dae7ca818b1ede0a24756826f11010c1e004818b020e20a4144840d1d590ad6004854b089a112c44a88a3004e001c0c586370c8e220c18382b5113617e436987d90d3e183443f836b020e20a4144840d22321164751436b889a118a15ac8a30012001c3238883112a009c0c58025056a17fc1b58880856b0abc43f8009000e191c441854b089a112c44a802707320434440823b1d163e2c206847910523e0c15a918b0c590e6600480070c8e220c01280270316) (ReplayFast.packedGroup 6 0x46c1a2833d055a3f1c0df80e905db23d448681f511a2063478482051c1106fe0c5888110f606fc0cb8f0903763db20b0c0810246152411e8af3004e004c0038545031625cc1628bc507ee08242d28289013e162c11c80b7085a046c0e58375067a07d40a682ed01d2221c0b0887885db062c49688d102c307b41d2414d915a03a443b40818246099c11e80130a8a062c2a4808112e60b145e283f70b4a027c2c580b71d52074c0e584428103048c133823d0026062c040832304222f142d48229045639c473e8de301c63aa40da8877116e02243fb40818102048c1338549047a2bcc013818b05d60a247458e711d3639f46f182dd009623d447b887b120e0c2c14b823b057a1404256851711e60584374814d0d9a044c41742eb8cd6004a16ec18b1cfa08146f142c9885a0dd2162c09d084e028a15cc4ad0956259a091c0130012048a02ac155000e119c8b2805484cf004c004818b0bee099c08685e9020d099e26885f703160a242a4823d15e6009c009827f04ce220415c82c508ee0b2449882dd013e02d415482df83ee234216ec18b1bba081404488f510060c8c16dc22b04210b260c582890b52109c47a809d040a3772162c18b04fe0a2474a82c5125a0df449885a9084e23d404e82051bbd0b1644089730862108c1628dde85731f8c2a4823d15e60ae401342c59006022449842b9904612049118f7c84ff149c13f8f5f08f23d9a13fc47b09023d62133c27104ea1e9211ec27f00250806127890c83a7062c3c0820103a508e648c840d105108060d9875683a7062c3c08e63037239b20c2c5450a9617c40038377031606141da83a512b906162a2854b0be2001c1bb81851226137c1a341858a8a152c2f8872313ce093c48d892308b6115c2b98fba804f004c0048027024704340c5831f020e0a9c08cc66b0509038e2a285490b2210bc33f40d38316034c0dc81bb1bf5034e0c58e0503663852013c0130cd6009c04089490012062c144893501c6268406981190476247c15e803924c6050208cc08101c62684009864301a625244d182df0cf214840c58289126a2254182817b1d1639947398e8304ce0464091886b03a60614372872b0426079485988e283a7062c041820512060c8c2d482110456260c0448814830b01340c58289126a22544008ad28233135c72a40d383160a2406940e38102004c0c286430c36062c14489351292152c2a289a301c6247c2f6823b0ba20462071c89503160a2449a80e3029a210a0c2c0270102252444a80130012190c0c281d324c60504380886a83a7268c30d854b0a8a074c48f418583160a2449a8949112a002411d891f24c6050443581230073394c1388e5e804f22540408949060a05ec009854b000e15142a48345067a0a3c01289a1030a210c013891f05460aac49a840d0c2a22ec10a820105ba0b6c16f886b11c6268c0f9806d094600e42c68416842b085c11189030b4a2672100c4bb0cf61cd457187bd002a105c2b580690b9a188a013c0130316009c1228185108600944d080811292004c2a58545126a103411d86431346074e2f69082830b00944d080811292004c2a585450316152415382ad126a185448f823b0c86268c2f685d11d1204667a382751f29034e206916f108502063248012804f19ac14440138a9600240c580270102004c06989a502320a2449a827104e617ec4d08025030a247c157864b05722f342f2844b1cf2408c120418583160a2449a827304e2080208cc18501a6269418980130c26009c004863701c2043408382a70732074c4a440ff92a617e44a740d38026020401380d301fe062c1448257048e08542ff8239004a055408c8c4d106a034442d42398bfe095c12380252486243210ac18b0512095c12380250a96002449e827104e608544938bcd0bca112c2908526842b062c100c24f1cc503fe04080270316034c1448257048e004c2a5864b055e03fc49e89530476249a07fc081004e062c069828904ae091c2a5864b055e17fc07f85e122de062c14489330db2243207fc0250c61034e0098081030a184c013854b0012062c31b80e10a56043408382a707320a1432582ff06660cdc0fa80d301fe080415781d31221080607f817b03a623dc469821505c22d3c2bc87dd05321bb4458911d0c2e00c440241d3857a0584376866681ff0bbc4a940d3858a034c2fc823912a5034e4a781d3120d00b61278ff48027009c0c2817b0c26020406980ff047a14ac0048107021a098c153839903160a141998337040211dc0fa82c50012001c0f681ef1e22366c26a802d00f202f400942c591de17e447442018a96192c23b83550012062c31b82af0d96112c0fa8f111e8607b447788d31192233410089db161508f623b848109a23a1207fc0d30102061401381550a9208f41a880fe84af17e42fe893c848f26c42ff893881ff062c1448e8301fe246449e85f922de24e211ec0270012062c295810d020e0a9c1428333066e1484787823d03ea07b4464423d83163d042a48205056a3872069c081004e152c004854901a608f4295810d020e240c15383990c9625240e9830711c508f60aa818b0a920a2449a835101ff062c74182751e81034e0c28081004e00240c580d30a5604340838903054e0e64142894906660cdc0e981f511c5034e4d2818b051224d42fd89a1004a))) (q (q (ReplayFast.packedGroup 6 0xcf41a28155038a165c0fa865f11d5071619e834503ea23920bec1550cbe0eb20bbc8e50b2e23aa09fc02700260c9409a8077067a0d1409f81f50ff104fe40c833d02aa166432f881e826b10cc1334123902a1fe4407880701570df415440778c86009c012852d00260c942a580090a8a17b42f582a3055a05dc26a8054804f14b400983250012062c31b8285026a16e413381e70b9a009c842817701060fdc05c80590102195c0e2856b0a92102c0aa8545031610a42c781c7002a048c03b8153009e04fc1b780ab133a261c4b186b30eb204c209fc819103e16643fc4123824604fc40c87ef103e203c403867d02fa139c0e684fd0956443a09fc36f10de26a44c3896309ce073433c83c4804f004c09a83250b72099c0c585490a8a04fc210842908be16bc2c782290422059c013413f802604d419285b904ce001c09f829300b20a7617b83c68527089c11786a908461f8209fc013026604fa0e2c1c5086904fe009813503ce17341928643027d09b62dc85450a9243042c5822908461aa20f3c5b90a8a1524318909f2182020421182290b5d04fe2dc811f0026099c2b5840b0c6e085409f81e70702214a0f3c2f1039a0e343e78bcf103104fe08f85b90ad618dc109832b00b204fc04082fd0c62179418886530f9e1f443cd86e304da0ba41c681e70ff109b6437912d0fdd099e2a4842704b202542d74215935225f42cd88ea831b0c0439641358316004c19282850012001c10a9117021204d4219842f015200f408e41358012062c0098325050a085488b8109210a135408f86330a922bcc20589e904ce09640c68937134e206414b85fd095a04d42d4821122b2261c11488e509fa22f41368963085225dc36e813310dd09b6256837d003615cc1d541358c66269c0c585490b5e24142118963026a22f40cb85731ed904d62108977000e108c2a28375134e14b40aa854b0316072427b822f22aa04d432a88e51242265402f85d30bc5063612c863303160a142a4818d1272206c14f85af120e1084211829d12ce09b445f822f039109b61128197052609b214fc81b000e062c2d4821122b208a445f829d0852259c17c803d0ae2006c6ab429d91d2166c4bd42598316152421382db0b5d0636319818b0a9206342b7856d04b2110c0e4822f0452235c2d784210b36255a12cc18b0a92108c21485af0422456411488a50b3622d20c6c63313d2062c142840b000e15142a482dd1006060489687990f361a7c0c685af0842108c1ba892f125a096414e829f121a22b48aa81c884b312b40aa86230c421734232893309ba0d6c294847d1f350636256818b042224748ac822911a222b414f83630c46173412c890d031a3cc423b8f2885bb12b40c582970bfa391c7b68621040a1ee43cd912d0b6e1ff4109821084cf27a40048013222e04240c589351342267414b82671176072c0e4822f006e00c4109822911c645544af88151206247c2b68181225a0c24170905684cf0a5c4ce840b0a9215bc11185b704ce16bc4818423084e065c4af881504db006c2b442678f42004c192818b0422456411588e3102a099c4a483011891099e322859913450856319818b00260c94142854915e6102c04183f70172072402c82d703fa169404a8267126a268445d899d102a0a5c10a856f05d6060413642678816062c13382ef1272269c40d82930446060416e831f04db41641b7826d02850b7616e831f8ae21e9c4b3430784d244ba16ec18b05b90bbe205831f05de24c41838986863f0a7c0c58803103217f42b7822319a23db485f8f9085df102c1e5842905de24b44b183078bfa0baa177c22106fa00aa175c18b0ade0b767b68f3903660dba133c8ad117e22dc45e85fd04ce10a445a85970c862302133c8b308860df47db423d802a0dba0fec3f70a92028421985ae81730fdc10480b90141048e4ce8815134644b443587970f920732040c5b90a8a062c2a490c10b160efc0e34027800e15140c585490b1e071c8b7803a8027062c2a48013004e08f457982670246020401282eb051218cc0fe916f047107f674d82ef058a378c16e887b060e109421981fc860f062c73e8e710a8a152417f83e50842108c2138acd0916163c3798b4885ff15242d742ef864616a417687a70fc10bb60c58229038e210410842b9857221ec04587f28573024404487fc837f10943e24161804a062c0b0416f88660094003818b029a1a6405441618b0a02a20a6c007086610bc01e4081802619ac0b080810246099c2a4823d15e6009c009818b051208e40a682b10236005401b803102de03a44968803037e10941c48930837f24b449c8545031615242c58937039215b41148f6d1c8e081447a416f857215140c585491102226c443829702de162c44c856d05de3db20b7c40b03161094054888d0ad60df41d5414d83160a24071814d037e0054176888111360a5c25682ff10f6065c10b816f1eda22642b9842f110d0bfe14b818b064608442d28213113215bc0b782ef84de3e42176c015031603a449c84ad05da0bbc47a8323042216a42d2822b126224dc401856f01120dba177c01503fe0bbc16b80bf800e152433680590b7a02fc2d7842300790bbe10b830f053e19ec0bd840b0d361cd435087bd0d5e0d8c4018433126d0bb60c58345067a0ab47e382ec837f062c144814d01c6) (ReplayFast.packedGroup 6 0x192c84280b102aa019c2d281fc816315142a4858f038218147c340558d0e04f40588007051a00ec08185450316152402a81c1004a26f431a4055802614540aa8067027a02c4003828d0076040c2a58545031615240e080250bc2071c2c786330c0a192c3678054827b004c28a8155037e019a058c0190026145419b817502aa02e4033407783160aac8aa81c680330a34003803b031604f401280b100321fb4412883100ee078c02d818d04d620ac0b081c7067e1a1c0e6831080ef00640fb882c80330a3409e80b10026040c00c813f163601dc2f0868680ef0094003803b0a8a152431a807709460f742c74077800e00ec46b88cd00ee0d1a09fc013051a181429884d10d8502c60098515055e2c6c26a86050a62127a00cc51502aa019c2058025000e00ec0bf80191226243442c87ff06560a5402d8b6f01610066003803b03f6006442f805b100d006628a815500ce078c09f842108560b8414d817f06fe07e400c805b05d60c1c397886710de09a4138860502f221d20fdc00700760d440c6801903f303443f7418d85d6093c66f413d851a001c01d810305be0b9c1cc82ab06d6040c14682df05ce001c01d8399055604f4423887101a2248a09ec103051a001c01d8637023e0e2416f82e707320a3c155818b039615ac11b833d03f2099c1bf817f0cf607ec1d587ed1062087c0c6813d106d0eae00c87ef01a21ffa1bfc83510b6034448641fb860e0bac25b867b02fe07ec3f68825083a02c2183c18b1a3a07ac67042eb9a3e07ac67141fb84de09c40fd42e7800e00ec0bf88bf115a22cc41587f710a219ec1508019083a02c40fb88a48163062c173821f00b602c4670830719c50b7e1468007007615142a481af04d6164417582df06fe15cc42f880700b607dc46b437f903621c402d81f711d10b7e1468007007615142a481af0b2209ac17581031a4e07ac16f828d000e00ec2a28549035e164413581030a962f741bf4389851a040c0e0c18b000e00ec2a285490b16072c0fb81c1116620ac45287f70886214400c805b19c907060fb85450a92162c003803b031609ac0e0871d05d60e2416e8d3703de23a446b88e511a2106c1388ae885d7062c175428d8026055408585150f4e019a081c0130a2a05540c5810305120eac14680668757004c081851502aa3114033814309a212820a1c54907ea0e4200dc185028622aa009c1550036004c03343a5805a3e0412a8f0e873315140c585490c2e072c11b858a8657005400e801911561ffc11a86168287062c0e58069000e15141bb8347028600b41cc895d065622e21ccc18b076a26b427a838d874622ca1c4c825105a016c3f6417f830205fc3f640138a1e004a18fc31f070309ac3fb84ef10550dae41c891306a3034442f432b831600741d284df10610c7e2a285490b220d1c49188ab1226244438e8573057a345a0a1c18b0e4a050c4594311908a20b42cc88488613130434542f9919a24842cc892485e3055403342ef8c4e178c12a8d9a804f001c01d854915e6062c071802704d60bae670908719bd006e0df801a85d310941e540ab815620fa0e2c33323ed04fe0e2813f11b1095e099908c8037006c2a483f10b55091e12b82471341095e12b89a50bf624d216ec2dd134e15c44b342dd8ade15cc4b142ad8ade2ba2055c843107202ac41642938d0a235a133c853119a0344416413f838a04fc429421583da36820e2c21500b6071210ac7ef00be218a0e6c1550bc2197a00dc66b0035071609f880a82ef0eb40bb413f871a01843fc40778ff200644164031831608d401881c68057214c20282a8804f22ec45288b7015622ca00dc1bf004e009400d833d068a00ac0fa88e88057009c012801b134e04fc0098325026a166c4bd82670852117c8968967015a2c14221401b827e0604013802513d2004c1928135067a0d142058155000e00ac3cf879b0516006c1e681cd01060fdc1568077095a135432181f500fa055c27282dc80ef009c09f802b0f3e0a2c00d81cd01060ab400983f7079a1e6c01289e9064a04d403b833d068a102c0038293042a013c03e802f03c6071210ac3cd030205540f9865f042a138c16ec52909fa23744c3805f005d0ab619e8345133a00bc027805f03e6238a149c155095a12cc2348992839b006c1e6802b0f321a7c0098325026a01dc0138025068a15245798155000e15140c59085042213542d784230b160dd40568465007a01a40e68185095a22ea0e6c5450a92162c03481851156110c3e588b8803700ac09f802700260c9409a833d068a099c00d81f511b1006e3cf828b0f2a1d64012840b0a921084214845f0b5e3f1c041801b015a0a7c45d40ad800e062c0e6401b867a0d1411080ad015e013c00d81f311ad099e3cf828b027e01dc013833d0a922bcc205821f04ce108421485af1f8e020c056804f00b60a4a14fc8b7026222ca149c0130552303c202426782aa25dc32f817d8b3225f2015c13f00ee009c19e834502aa00ac4ce912d0ada257c0fa865f0852238c1d68974805704fc0098325026a01dc013833d068a05f401581f511ca236489684290ada235a015c33d02aa087c015912d0b3215b432f897d085225a2015c0250816001c0c5854912ee1084214845f0b5e261c4b18fc706fa020c01588bd039b0ac401d81ca82fb009c03b833d02fa)) (q (ReplayFast.packedGroup 6 0x1a9c0798005022203bc07682630f3a0e5c1bb807b089a036c8df8563035606bc00f80a5010a014404f80d480f703cc002923a80ef1d8c7ec8e2a80df1d8c7ec8e2b003a1da41ab80030ec63f6423c8c7120e21a9c8c9811101de03b40378077011a471203bc76308f23f646388761201200548c98e2d0aba37fc03b91b921b501be131809f014a007c0d781ab0aba159c7d482731ee9008610680a2803b00843b4835700061d8c7ec847918e241c48c98437022203bc03d844d08a61164227801d1ea23d948c980091e7e09cc6648f54803b1d8c8388479022203bc076830b02f61da41ab80031fb231c43b086bd01e6464c1c1806f04de0e141cf801d0a0a023c12280d90242058c37280a8811f05ec3b4919306ae023c39886e5164a058a047cc9d194a4614650407b8ec641c408880ef01da0c2c0bd8fd90ec21af407980db237e0484148808f070609bc1c283a1073e0074282816300f61b940a480a998f61cc2047c0091e7e094c1398f5316ce3d52010c7631fb200848e2407b8ec21af43b18fc920e21a9c08880db237e487407682e302c61b9c372905b0296149439581b70336086400f401d9f9241c4046808f01da00740cd40218ed20d5c00184790ec641c4353811101de03b4282808d00f60fac1cf8413004101ee18587610d7a1d8c7ec80f3000a1d7c35181630242036c2268b6280ef0444353907118a231ac077401b83d21cd2009c13d00260f2a00cc87911ba02243fc4013803202fc00940198026055441d813d0f4e062c09e852d14be006c041801902323f1c2a485ab0cda0a14054801300120e440a68174803702a403d801302aa001c2a285490036042c2888067084e1094210807d007a163c1ba83f307ee034c03b401b80260f2c00d80bf8856212a00dc3cb079a02a400d8019002611bc0aa85450a9202fc52f85ab00ce19b4214842d072205342c78179093e177438781c119ee38dc4348e2c81a707b437740778316229446b807701a61dda09ec013020b055408241198a9216bc21981328153004c0aa80a9020b144410e40ad857a3f5a054c0ad0032004c0aa883b0a9216ac2d98155031607140ac8fc7015102b600c801302aa00240c585130cda19ac2e18067015a08a42d4821105da25cc0a182b1020a129a056c1550026144c033818b0a9204642d786a9085e10cc05680a8823305540098513043903566b5824f1add006e00981550a92006c08c813d0a260354033823707e216ba08cc01b003208a408c80d58036006400981550a2619b433580d500cd04f600d80190233046409e81550a92019c0e28185031605f20e2c3f7049205e20bec3170a65046609e801b0032004c0aa818b00ce0714199833f067a035416981c881ab19d40aa800903160464158810501aa14c425341198316079c0e4401b80d2006a06ac10b017a019c253809f085e084465e401b827a004c00d8155021601ec00c818b0a92019c2148973085e16bc48e865f02ee23640be89768037055400d81cc817f14443e3401b817e0d1419b801b00320024296814d2496035205fc155017e0464199833d027a019c08e814d800e00f40a680b704b104660aa811900b207343368549038a0c5c0c2c5ad084a16ca08cc01b017e04640098531003218dc19a8025022a07e40c284d1093d07160aa81c4830b15142a4859101c214c40aa818b0a22144c24785b308d2061410888ad10ee22fc4628083061a17ec3314119802614c408c802503f204f425341f98a9615245ee40bf803602fc0048019020a046609e80d5802605542a585490a62019c25387e10cd6316a05fc025056d006e00980070a8a15245cf85910a6202fc199866d063616b42d9842504b61ae4343803f18da135400d40bf802605543da800700261ae401f85450a922e7c2c880bf1156035441540bf80261ae429881550316061434384d50696423405f833d023107162a58dd0831b141c0b240bd8862019a03dc1f700f6063405e81f8831b07dc03d81c51212063405a81f982aa073609e8066838b07dc03d81c50032004c0e3c155058a028c2888066838b01b411884bf0189070616e8442831b152c0c5854922b2278c33684a30b5505e6445809e80f707dc0aa8007027a019c03d842b235a432a03dc155027a019c00c818b0a92071403d8421013e45642d740bf8a96140c325407b803207dc09e800700f60bdc0fa8227045e0d140e2815500ce004c004818b0a9216bc2d6908b07e602fc1428175a496129a09fc2dd00ed04f6284801282730d1408e413385722234407808711fd01de0698cf68033135c009813300ee00642a482f5210a16ca099c019002614540aa842700cd040e22c845b1ee502c60c582da812f15242d940778032025c009851502aa12e4033401980260a3400c80fb22d6001c01e811680ab1814253401980aa0064179815504ad015600c813300320d2c00c828d000e00ec009851502aa152c2a2818b0266015403380770bda009409c864b210a181405c8633038e1f8203bc13300260554003854502a611b4130837480ab001c01d801302aa152c2a2818b0be64234301833f067a192c0e3835f063d0066003801900f6004c28a81ce803301541468007007601dc08185450a92006415781c10b22455487082e920f9006600985150032015418c828d000e00ec03b81030a96) (q (ReplayFast.packedGroup 6 0x1984335863d1e5d036602b80f30386008406685531e5609bc5f387191f92067c0ff80f300ae070c75b80e1044e425c700409384c6098202bc1c3004203cc02b81ed0aa63e0412a80930f223df2049c1c3004203cc02b81ed0aa63e0484986f51faa03347688b1d09a23e1202bc0930386036402b81e10aaa094407981ed1cb62c7c1ab90fe81b3015c0f08e5b03c2094401085530aa203cc2a081fb244a357422c80690d6240a4237839315720da40e580d9154a03240d98d1681b300842a9855103f601a40f08d5d08b203cc91282510a82072c68481b322ce2a9437c83690ece03641c941fba332078601085530aa203cc2a081e11ed63ed40fd8ef901923a9c27a826f047e1c641f69071035e06cc6af8ab90efe11bc7e741fb8042154c2a884f522f1078602b80210aa603cc8ec91e50386489a02bc09300ad04f622c90290bb211bc8cd4093a37240240f68b2704c608cc00090ba80af00842a9855101e6070c7ae86b121223d6406680cb23b21f32010c05701e6008406581e104b6024c0fd91e504ce07ec0f082490042033409e40d988de40a2010c02103f607840e180d883f7015c079821e804307840fd826904b20d5c02b80f303863c6c010823123ca082c0248236841706d4105426980ae03cc133c1c31e99098622c85c708fe11bc30d86812051096e02b80f303863a3a0fdc1fb07f6078407980571f323c6c01082310096099a0fdc05701e6150413081ff03f63e641ab826901c2096c11b42698a8216cc58881ad2146078433080f300ae098c143866b1f420afc8f4871b20aa1902133c35723dd098612c8357004208c402b80f303f6012c78d901b01bd096e57c81e084b3015c079825783863e62124c5411665082e7f4916681b3082c04980d8848b2d1c848423780ae03cc74780c91db900868f6805701e6008478d42278a82100c051883d0b65008602b80f3046e3b740648e8f044e024c8f28f4d080604ec0104237a3b20782119c541148d08c60798057045f070c714422780ae03cc8f68f70843f070c78d41e18386015c0798f708323070c7b8413d80ae03cc0e18edc81d707b409e40d98a9e015c0798e8f1f3a032407540938416153c02b80f30322033404980d91f3a03ae72d8edc81b30364075838703f503ae02b81910416024c06c83b70a82150c2be80090aee03ac07081170a9e01a40f08d53049e044411f8833200907860f08541072a015c0c8820b012603641db85430afa00242bb80eb01c2045c2a78069019a0944596821f0512243c51a8bff0a3240ec0eb8b0c843f15042a180570322082c06c857d001215dc075809319661c5c80483b7165a078c0f08395019a038400288d507620c6c4848287067a01e48a78e5b1b1d07862a0839500ae0644105809301b20edc2a1857d001215dc07580e1022e153c03480cd0c1e07842d483b083c3153c02b81e1043e354c08881b30b41087e02b82510a6a06cc68982510a9e015c29a81b3044d07862a780571d8a396c7a940eb84c609bc13988d515663d5206cc20b0322024c2a780cd00ae15041c9846f0922036407581e104e6396c77141e18416064404980570a9e15041c9846f0922036407580cd19661c64838854f00ae48241138d1281d7354c7d6811104e6093c3c940d9832215041c984910416024c2a78057217a014406c823080a309bc02840d98a820e4c2378cb3045e0fb2049c54f00d2033402b80f30a82001478d8f211d6a094c0498eff04de2f9c38c871f20e23f2406c839308de12440f080ef1e4634840878b3b21e1036636080e1076e348408b8111106603ac3d580d88127015c2a78f2104a6033475a80f31e3601a407085430a82002485e8d21022e044441981e1072a0e4c1f28577076207fc04991ed1bfd0786088846f09223c8c13986c517cd0646105854f00ae0644790825300ae0644105821f04de3bfc0798f1b0a9e42f469082331e421164034846b17d10646119821f04de098c105854f00ae03cc2a081911f3a3d4c523804d008e3b840f08dc68323015c07982510322396c5c582bf1dba135c7d0419184a20d5c02b81911cb6330476281e11b550646128854111aa06bc2c0839308de064437c8767205108ce10f827304de098c105805701e6150c2a08f991e9e3e9446a83290afe160430885a91795087e8e4821e8463153c02b80f31f3a462c12783ed08de08fc117c1af0e32270c8d442279cb6354a04ec15b0139087e105854f00ae3c7410f8d211e420ed41298940843f015c2a78f2101e63c6c59a918a8433413c35f91be8417015c07981c31f3507ee2a083910a820e540c383ca834709440d141f9863a44420f4c37d09560ea20f3c2292279073615f864f0e0d06de1cd82cf21de0e0a0d1c1bb0321063614a827882930d5c3d64039829200e2095c04d025506162b1820a82fb0a644cb417588b2251a029c3fd00a5052e0708b5e829303848fc408184da02020a1c4fd066104f622c852e8243146c119411989960a02076c3130319036e2e0897081ab0c7431540a9802248ea047c4eb131502362b28de0810b0d4c08886a480f70d4c905407786ae068a037c55b0681007600280a3013e007416490f480a309cc7aa40038ec641c423c800302b60444076401f8862030200ec97321ed000e037801d00ee1da41ab80030ec611e43b086bd20e2) (ReplayFast.packedGroup 6 0x40964035806a00de007800103f60dd201ac143000242c41ab83551c6a1aec1dd815b0042154c1b48fb10536019c27684c509863ecc32788c3041600d401b859302e2021a0adc3bb001e050c00081ff06f2097408085b282870004858835706aa050a0a3c001001e070c1ab8355028e15041ba83bb050e42c40a1c5630285051e0e181ff035e06a4000835706aa42c409681439eb2081471a412d85ea0f2a095c2712219031e00985ca812307ac095408785ce021c1704029853a07d2006c235085a01ac01480c6800300041e4825709a2134c17e8353025a0034140807106a60d5444288f9128a0244117400d825a0f24006825709a2134c17e8353028601c414080e1210a051c495831d0341051e1ab835512aa25144a585ff09fa106443e8488828704b412b84d3152d04b600083c9014210b40f44001801a095c26884d305fa0d4c1aa814703863b747d08143000210b487a809500d63dc416082b302be252c3f2888501d2002c0658e8e8003050c17e83c904ae13441a9835503863e842698edd03fe00047b882c1013e056c56287130db604b2159c4d109a601c20a1c2fd0386051c0a184290785050e12b84c7028e057417e835303860d547148d4d001a0f2412b84d322020ca40e78dc30286029c255880882bb10b42494143801a0f2417e835303860d547148329028e353412b84d31dba0d5c6e180a7101220443fa84fd02ba120c3b8875d0285051e0a3842903d30a1c12b414784ae051c143415f83fe0004565414786a60d5417e800d07920e3c12b84d11f42134c76e8c9719260054205852d085610b48cf8dc302be051c28f83e70ebe43240f484ab12ca202415980830112440444441e9933e205c0f482b2828f0d4c1aa814712c20ea43a7875907d207a604191010651051e1a9835509fa0bcc1f38651028e1d6c3a881e912d61ecc430415f86a60d5c1aa898512b6262440884ab07521d3c3aa876d21920acc0419101111e057c0ae848283d3103c0f4425784ae0bf60e182fc8653205c4c28089112d060e0c1838e86430c8415e82c31f090c8676882bf1ddd0bf617e831f87aa0a1a17ec3db06ae0d546e481ef05f90c66000835706aa077c56382bf23fa3b9a17ec3db06aa0d5c6e48f7d079a0bf47738311899a0b4a17ec00106222b1a095c14502550bde28d87ae80eb0d5c1aa81b503763d6403a8d54801b070c05f835506a60c640068fa105ee198417e884b07e2426c2d585b11f3e158c0ff8f4d0f763dc217bc31905ee070c1a9835506ae3e640068fa10a260bf41e68001039e370c2698edd163a0c46188871285ef0bf418c800d06a60d5c1aa87eb11e229544da82f7135e10ac77281c30aae3e847cc864f1f3a171480842f7801a0bf44788a55136a0c641a9835503863e84328864f06ae3e6417b88c70792061c220899112de266c208857109620e9c3b5845c85fb070c18c835306aa0bf2150c1f705410bde105828707e20bdc1e5831987aa212a18bc59711cd08560f7821486231aac7f2420b83860d541ab8f2703860d541ab800d1f6606bc1ab835504160afc7be430181e6407217bc1c306a60d540068fa1035e0bdc76e82c31e36082e000820a85fb07b478d42f786a60d541ab84d31f310bd61f8828685c30b8444942f386aa3452173c2e710250bae0c581ca85d3081481342e7903a173c41042e1913a173c450400d83860032162c3ef07fa336c876918100a6142426b8add0a820b147fc82da85bf125c033400d89a20d4c1ab83551f3200340088dc91e4e07c426184d705c23b9a006c4c3001a0084173400d86aa0d5c1a98f9905be1ed400642e78026002a172c3bb00cd0b8e002802106ed095e1a9835706aa095a170c15303ee051442a42df89a2004c1a9835706aa070c7cc87bf0abe142424f42db8642031c87a833721d10b4e1ec89d080bf06d43ed405d80be016c02e88da80bf219402f8854859f45441b842c989d643b2162c3f913a103768ab8ca701b9099e394866904ce06ec7a842b986ae411a0ead0512176075458042b787c60f2a136c3d104d90a8603482fc8537143407b426195b62cc413042918ce61272146c1ef158d0a1e26389148503476c13cc2c3057e3b3a136d12120c109ae025913084d3012c0268de684cf06cc3344261837215d212dcd35202a343a12cc391072a1264314424983de07b46ce40658e261c2c355878f00ca0dbc2cf41138542044a11bc377065e0dd2119c2291f8508c68da8ca72149089e858840309d62bc4051816d09b1082e0f6869083f71514010800a80ef116403b4063857e018a0f3c4771c710786009853c83130e7434e41858bb20c0414b84f282eb07ac54c41738a2a03ec0b9413d854a079a079c021031103be0808adc81b3008481f8add09d21004033409380420014172907b00cd015e364802d869a03ba010c0f30386008402b80d91cd2032c793921b0aa63cac787918d1e5e00b41ab85511e5215040498af91e01024e1ab81751672024c79640d9838603cc02b8f0f01e6070c010805701b23c9c2a98f2b0aa23ca40a48f2d027a094c22c8261039a3cba09ec02100ae03cc2a982631e5600b422c8be7039a1c7c38b8f2f0ece1dec09e40d980ae0084079855303863cac07085510a82033475b80d91e02061415e91f30e363f5482a8fe303fe428c0d68b57050e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4a07bc40d04de08e451d40ab80c2062c3e08e312472378a015c0190026009c0aa84d90a9214340c588df0b650066009802702aa136428683cb000e00fc00c815d012d0066003803f0026009c8d5800902aa136428781070a920e542868545070200ac2c8858f004a03dc05580a903ee0064069829319e500660fb8549072a152c0c581330032247412f82a9060e18642da80d881ef15241ca801300e2152c0c589c104b604cc48e825f0c3216d449480d9064100ae009802702aa00ac26c40ab80c2004c0c582811a9a34c468289f11a9d00ae286854901ed009e1e5801300e20554003854503161524263806705a604a40e7842b085a0e4401d8153004e1104015858f07020c240558753020a0a0413388b0820b01848bc886c8157004c038893f02e21c42015c0070076062c085402782aa054c03381f70a920e44215854b0012112c05586b70056009c2f085e50209042e17588df0d5104160fb80d105f1009e0fb842d0a920e440918007007610ac0c5845f0396009c1c081c100b60a4c6ab40d98a6e24c2030c1550a9201840ff8315079616bc2d9842b04ed01ce2a285490b16001c0c5803b039607041c08d4480c3004c038807300c2142406c83cb039e056a06cc10500c3055417d801300e201cc08580d90a4215241e580610852068436f83c083430f6c0adc1f711a607b4832406180e6004c03889430796252429080610a96002449f837d1da22b1438987410ece056c22582b91ef9056e1e6844d087a0d947be831f1ee1042e290801300e201cc4a488f702aa152c004850d0b5213641e58943089613c449f81cf06fa0aa407fc1f711a50366009807100e6252447b81550a9600242a28549129e036428685a90b4a13641e583951286253422584f1127e162c1be856d1efd0366009807100e6252403081550a96152430780ff1db22b1438687131f921d0417d818b1e923c5c4a4854907960e544a183cd1f060df40cd9125127e0d840d98f911ef235241b38fd280e701842a5818b0a92042c0f4831507960684287820b00e6183c2958289048e07ea039c3cb034214b4030801302aa062c012822f045a095c06c80730c7619743d9862506660a1410e40d98a920e54009807102b6036212bc5830b7d056e0098321048618e40ad89a2848726941be896c845f15242d5421d804a055400482af0d961ccc343420b8a920c5408585b283f70b0c76c41f582aa08720f4c1550a1208740aa85090216019c0e6c549030f0f2c0afc42b0b55042e03a8061002605542a58009000e15142a4850d09b2073422082c704f2042c1e5818707220c840f487e7018218140b8845f0736057a0f4c0610a960554009850d09b200242a28007039a1104163827902160f2c09080a3058637ac121813282170554009850d09b211041e485a9021623f4480835b11f5073600081550026143426c80610a96002400385450316152422589b9064206841e583e50b5207341ba88fb04f20e6c1618ed51d86019c2128acd0f05073621189b68343004c2a4815509b200242a5844b13720c8403a83c909e2073c0b8844903ee07c434241718026073c22481f72479057e03082c31da9056e009807112a225a41be832081b3250c4c78639131901d6009827a80c3004c0308dc100ea3e3400080131e3207b40c58f4b01b2450c71340d982aa222c1e580a7898e073a03ac00100263c640f680611b823b6c026818b1e96450c54c8e271a9602cc000801303163d2c78c81ed2286389c026925b0e2607740ff8403014101860098edb00ea3dec0538001000e15141ba801300c201340c58f4b1e322a646a583bd1f263fa48eb40a78026018476d804d079a021e37b80010d1d01d6000801300c23b6c02683d10dee3fca030c1eb1e3100de1d189d915b500d60008fea803f07c45934001800200dc0fb4001810e070c1aa8357006e372403a80351782007c00080610b4e0f2a01ac001006901d6000801f006e42041e5401f810e070c1aa8357006e372400f8f2703e207dc4654037a33e00dc26684c500cd00de043835306aa0d5c0e18f9900222b7401b81fb020100de043835306aa0d5c0e18f9915ba3c9c00090b10022007c0a183750aa23ebc0538075006e242487e88a8818317242918914814f00445d240618002018405385990b3a25e2053c00112fe166c4d5406985820902030c00111da0c5c46d405d81b2407201ac05d101a1fc403087fa803f007c1a981c306aa00040ff8f71216238a401a8563035206b42ef81af04c60fb201ac2051e99007e00081c3006a42c40af80690aa60dc481f82cf07960a1c285801f06ae0d5471a8d551b92029c16a80670fe213140ad4069838600d40af81ff0182000425e81710022134c0a98355055207dc470885501ae01a44674171897a0dcc1bc85410a86008422584c70216019c21785ae8183057c1aa835700023c9c0f68d5521620f2c1f880c1207e15447d78b510dea3f5418c8f7c81830d541ab8f2703da355471a8dc903ee030405387fa82bf0004858835706aa057c2308e35040a3d640c585630f7e3ecc7be91d51e4d057e1ab835502be135c2688ee71f623df41ab83551cb63c9a0afc00106ae0d540af812d1f61057e000812d06ae0d547be8fb323c63c9a0adc1451dcd051e12981cc828700140108374806b051c0e18035010f) (ReplayFast.packedGroup 6 0x9b4224404f8032055404f806708621f8201cc01b00c20af401c402f8032080c00c81fd02aa152461f8066803700640aa806d00b619bc058806d00b619c4337801300e2006c00c808302aa152c2d485a5041225340458151004a02ac04a8067100a02f4458802f0ae21e9c49f402f80c2004c038801b12520064104806d00b619c4337854b01160544012805905ae16944a6867d0156025c04a88050302020c05e88b1225a1e7c3d0828b16d600bc02781eb01fd02f60c581c90c2e15ac11e40ab802601c402d85a91286022c4a484fd00da19bc00d89290032020c0aa8009000e220c18580e902ca1bac3ae8131018624fa045c01300e2016c2d489430b4a2534208806d0cde006c49485f70032020c0aa8009000e18144a782970116220c04f8505017a24fc8ad8e870f61022e009805b0b5204848d5405b802601c400d892900da17dc00c854b0012001c2a489530c32184433b808b061a009447b8209041e016416b805b012a05cc04d880501ea250c2d5905f02c222c40bf82950fbe088439a405b802601c44a9808b11ee006c2a5806d0a92186400c815502f2071404c8067091a46aa00dc06d0bee00640418061002601c400480070316016c193801b129e02ac5838bd712a6220c045850711ee417410787d90fba1a7c37680ed01c20a0c15382a301ea24441299118803701b400980710c0e006c4a940ab80b601b400980710a96152430d860f015616a42d188f704362532055c06d0a92152c30d860f0ce2016c00c801300e2062c05580890506028c15285a51162088c4a640ab802601c44a1806d0a92152c30d860f0cde2524256805b0bee0064041815501c209f4055893f017e025c061c97300cd02fe109818b0a9223dc2d782171162161c0e440978032004c03885a5012a2534112880480b701b42fb801300e20024003809712a6181c4a7805b01aa20f407a827d017e16a42d28943129a1044574856b0ade08cc45840bf80da19bc00c8155016102ae27e837d02622aec243405b802601c4036809712a6181c4a78b07129212b400c86710cde0554004805b0176041c05580b183fa019a055c06d0bee006400980710b5216944a1809f129a00c420888b106c615bc570405b8012004c0388007110601b404b89530c0e253c33d8b07129217dc00c808300c20a3c15382a3054a03d402d8911116202ac18788f70b5216944a1894d08220ab2055c50102f60594372824b0e55025e03685f70032020c030801300e2152c0048007031615243308677011623dc107801b129e183c5eb888302f6141c189905d0fb21f743e9869f0dda03b40708283051e0a9c151872b01ea24441269118803700640098071011623dc107806d0bee020c0048007004a182405d894901c213fc00d816d11060c4c8e9401b8cc200640aa85490036222c1e5815f050d022e33080190a920b2a036c019002615240368a39056a05540458067002601b451c801901360732045c50f00db004c038806d12a6022c28687e68117080c00c406d8032080c004801300e2001c44180190106062c045809712520a2407080ed0dd21b3437683130cee05ec18d852b04120a1433a80fd067a009415188b101ea253c48884bb022605f4068801711a62174402806d03e5025e00980710cc200640aa85490bfe25240e2883a81170004004801300e2001c44183130a0e00640418061031641743ee86ed01da058c0708289125206c40269233038d02260c582890a96152441e831d0c1e0094141405b8012001c07a894901ca220a01cc0610026062c8ae4019807207d400c401b82aa006c033403987fe006200dc01302aa14b426c40198796006c00985490032212c1788395098e143428783210072025c2d9403980c2004c038854b0012062c2a48619021a00ac02d8935007206c444a405b80c2004c23c82bd05a100661e5801b0032004c0aa818b0a9214b41eb842b085a10a426c81f708920e4419082ff123a3f1c4dd85ab02ae1f9c19182ed029a046c24a8123080a016c149401b802601c44a183cb003623dc04580ab05e20f5c04480fe8157006c2a4850d0b6502260f18549072a0f2c1eb842d08520224091408b90960f5c21681f7100a234c044c08b01a5006e1e5801300e2250c0c58549123a40bc46980890b5602fc00d40898012004c03880071376220c2868323016220140e7808901a5006e00980711292002400389bb110605ec0c5891d205e234c030854b0a92254c04b8677062624a430c810d01d217fc20c8e7d1ce21f7c0f282650035025e0c58549123a3f1c12f85aa804f062c013402b80c20af40308013057e3982013d16123bd0066030801300e205542a580090316152401384d9235614342878395020e025c30c801904fe252449a82bd0071006604b80190026009c8d5800902aa1364287810700c203dc01540978026009c8d5800902aa136428781070a9214340c5916123be16ca015c0010a92004c8d5815509b21434030854b0316025c0ff891d1f8e16ac116825f04ae18641238e5f1bc6012405640198026009c0aa84d90a9214342d583cb000e00ac01d81550026009c26c852d003208d406183db035e46ac004850f020e15241ca850d0a96062c36885850c1e16cc14481ff048e02ac0828f551ece405476541058012041c0c5828900c203dc72f8e9b0092)) (q (ReplayFast.packedGroup 6 0x2a02000c00103a9001e00382f6822b00044e6405d800e0172089c0010f6d043600383008217000439b410780024692082c00113c103fe0008e5c81fb000410c40fb800205d207cc001162902b600080ac81ef001c27040f580021b5a076c0010e8d03a600087c281cf001c65c40e580023f5a071c00720990376003924881b700042bd40d980021a0a06ac00115e9034600392208187000458c40bf800e2d9a05ec00115f102ee00091428173000454f40b380022ce2058c0011fcd02be0008cc081570004592409f80022e8a04dc001024902660038b9a812f001c3ea409580022fc2045c00721590226000904e810300043c5407d8002403203ac001217501ce000878480e3000429f406d80021e0a031c0070f7d01860008b1e80b7000409340598002400202ac0072039002e003800a809f00047fe403f8002407a01ec0070a9900ee0008696807300048034033865a1d82018c47701b900be00091ce805300049114027873a30ca012c0010d29008e0038cc88033000429c4017800244aa009c0011586070c75b85cd0efa3602004d0b5000f00c401783150f8a0c542a485af000e0bac1148617004a00bc18a845f0795001e18a802f0972002408b83150a9216ac2d78323001200bc296818b002e390401391590026001c41581bd0852101a009c549062a16bc004802f0a5a39041c08429009d001e0c583150a9216ac2d78323002e456448e802f0026055400380230031005e0178315002e0f2c214838100330c542a485ab0032002400985450316163c0e9871d0052358c57b8d368053152418a8391001200bc296801305ba00a402a85d7108a24dc073899c8053152418a8391001200bc296801305ba15c402a85d7107224b4073895e802f00bc05c8083062a15242d580090a5a102c45e87f7044a005c1b780af0d661d6401484290722070414f8055117500a60148406802f22f40178381085222d42cd80170053001c0144031801200bc003803f085210b48e6803a803307fc01783150a9206fc2d74009862a00bc3e2831500120f2a00bc82d0ff2005c4524009862a004c017852d0a9216ac2d78031003200240038545031610a42168ac90076237c2c783810072042413185d7038201cc0198d3700c6358a01cc001005e10b40188429062a006456485490b5e062c003803b11be0e042a2858f0b56004c29687e70c0a07040398cf71a6e2a7c6b14031805e0c540038549006200e408a803f085210ac216803d0b5616bc19182ec809f0c5400c80130012001c0c585490b5616bc48e8323059a45640a0807d13b900e601783150f8a00e201fc315079500e60178315003200e425c8ac880730c542a485af1f8e0472019c1c1062a15241ca813f0e9a38da018c033027200cc2a480fb01f2152c4e4801902ce00c2019c0fb003205a407c8167006615240178315030d00ce18a8549005e14b400981550a96001c0c5815102de04d42d7891d04224564114814d004710a403e865d004500c618a80190026062c2a4816b02d20a42017c15500ce133400c402383ee008a015c00120a1008e0bb9244803707ac8864019803200bc00d8099013605540bc401b805e006c00980070a8a062c2a4804f00460e44190802b063600cc0308031093603f433a8285007e009402d8591074601b2018c02f0032013c019816d013e08ac015831b0036004c2a4802307220c8403a803900e2055400481070a560a9c337803100b21d340da81b300da016c06d80b30cb2054c1504061803200ac027803302da0384131801b002615240118391064213ec01781ff0072020c44389590dfe0c140b2846f0dda14ac3ee85f70cde417c1214033805e00ac18d801b002615240118391064201d401c80070a8a02ec3b98025054e00fc2c8805b00da06cc1c6402b8072006c009854900460e44190804f00c200cc015826f0a120362019c013009e0064004816d021a123c8d54023809e01d401c801b003201840098397004606d40d9806d00b60ef44e3828106420204131826f005605b435a8033013d020601c802f03fe067c42787028047013c0178019004602043b9813d02da2cda040c023005e08a4040804f00ea00e400d80610d6a00ac137808905560802044c0750036008c01782290102013c35a802b0072018413781ff03321bf441a83970026062c30b81c9077a40c4140408185620eba011c04f0072006c00c808300c2002445b808910ee0c14011826304de09c4400802b0dda04343ee851320be2312011c019009e022404f80a501020f2c1cb8075005e07fc01c801b002605540048549115a022c015825906421bfc011846f00b600cc083408b805e07fc01c801b0026152c0c5854901c20a2405d8199149219bc01287030642411430740898072006c00c806102da1454015808904de22b2040c02f041e0062027c075005e07fc01c8061009e01b40da8bc7224901d603a801a80db006c0308013057a0afc77d405b8036018400982bd1a35013e0178019041e07fc01c801b00c2004c0aa804f035e019c0ac90c50ce60c840cd87030e96016c30385890c4a181406c823b0a75016e2dc80130a9615142a480810b160a941cb90ab02a1013e0aa804f004a038c033404f805e0064107820903fe006c0098155000e152402c804f012a019c2dc87e124b210a41cb828121a2) (ReplayFast.packedGroup 6 0x92057cf771b6a07ac0a84027805e02bc01385630102045c38a81af035207fc83080dd1add02c67118192815f02c40a6802702fa037406980af035e04ca058c02701ba05342b191d91ad2011c0ea80b1021237d206ec0f3001102be2b1800f035606a410391971f4501fe07b81e101ba274c25085110875009e0d684d3004e00bc05e8cef00fe068c70d407f804e00bc70f81ad017a01fc84a8dd880ff032402a81071add013e6a391cb1a95009e057802f035a02f401384d700fe068c0278e3280ff475467d4027805e009c03f810923aa391203fc027005e02f4084807f154e013c72740af89a606b2013c1ad09a602bc0d680bd005e135c0ca81fb021e009c8f18e44804f009c0fc410fa3c638ca013c39d04a20e2c0c48455236e009c88281bb0e861cfc23887210f12400c0c28cb2815f06b4269810f017a06b40fa84d703f6094409a80af231239240a78d7283f73934711918883eb135c0fa8cf903f3478c67d41f5809648dc37c81f504a231da0fac1271ac906b60d6815d005e37aa0f9c343032506b60a691d919d2058c6fa81ad009e37e20d6d0211be606ec08b416383da058a0a6c04b0ac605320b8cdf1008a35c205ec17103863c3c05e8f2f1c020afc02580e5011207fc7fd8563035905c60e18171005e38720b8c1c3017a043c8ea8e3c82bf3ecc8c98fa0829f00442a88237207e0ee40a78468827f012c0934069830201a205ec13f017a05c209fc0bd038604fc0af84d11ef904fe0e180bd02123e040f68150817b070c05e81e51c0102f60e1810f0ac602f426b8eb6821f07b4025813e8213158c03140b183d602c207ec25308b22f9c8148aff01fa098c237810f021239c20f4ce1f2326386a03bc46f00ed010e02186ac8237046c648404f857e07b4040871503b607fc02741e5a3ea0202006c00d041a158c6468403014604ec61f81f8834f0afc0cd404f80ea069c02741df808e077a078c48115f63f34078419b808e066a0efc1eb025107560398fd503da045c0d781a903fe440c22481da801b48a42b18403041a003485841d3898a0ada050c04715790036050800d0351074626c852d080243da029c3ef098a0b7a00ec3fd00a6043400e41159c0e381408a8e0880a7014c01080e280a70ecc7fc83ef00a506c60d88af0839f0f7c19d41cd873a01b47ec838321de444a0d1c39d0345072e02580471ad5023e216808f159106b619c81ac83930afc0bd41c7808e1cf206cc0d900e105ee023817a82af011c0ab4059857e01620e2d1fb0101070613791b508f200b20abc15720c106fe0ab8b1c837b036c0f78713163903666b58047246d027e787809f01b2464c78640d99e263bf406c8021037a02fc37840d9810240644e7877901b237f4553840301c63c5c68f855f0746098206cc07101b201546cd41bd80e205cc78b409f9e22027c78980710e723c3204fc0710102027c6fe91bb09a6366c06d8eb2813f134c04f8eb28373467c14341b780e21d2c3a081b6836343d456441a3909e01c20a7c01107c2053a0a6c24f029906860178e1a822b116408a419b83d6077a08ac253022900ee026803a81e303c4044419983da2c720bfc17f010100ae0dc802a831f0afc15e8e608317075c01a418784de005a0c1c24f00d106067fd807c82ff1c5458e403f857e00fa081c35902050076010801c82df060472840f78ace03da0b5c3d5059d001e192800682cb150427c40ad809a02b20acc3f51fc100b63a48fd90d8e00b20a1cdb5001234fa08cc1b50001042e0da810a820b155c01e41038206115c7c440fb808e03ea080c44b08de2d82054c559149d00de2688119006e02a408084d71d71040601b80a90202368402382bd042a05640ef4101815200dc78840a989ae134405440df808e35d2054c0df0152057401b811302de364206fc4d709a2057401b8ed2815313440ae803702b6135c6f8405d8366000401a403789ae05fc0ae843701be00dc8c9805d1d6900de06f817f02ba379c0e18eb702022b740b283e51d7602a401080091a1a081401b410181be05748c98eb481bf05fc21b80df00ba0412054c011020202a2082c17f01be132c261814302ca05740c18add07ca061c0d9810502d637ca0c3cce905d2345a0c1c0ef00c605940e88ee91dd606d412240df82fe05bc06f40ff836a03fa06fc15d232609ac06f8dec82ff135c0ae817f020e36220c0d1931d3d05fe26b815d09b6041c6c6824f00c105f606480e282f707bc0944177838639a20a1c3db028505d620191bc82e71d9c23b843e82e3070c787416f82de0f2c26581ce82df130c445416b83da22ba062c4c3018a2e9202ec01115ba459402e414385ca02a40a18aa2818b132492780c482d31d2c3b39215194e435a06fc03b0e26037a0b3c4cb05920ff487682c50305037e10280de82cb00441ed8add0aa204041ba416384a201820b0c1b5026704cc0c7415fa3263dc2077c54114fa0044077415d809a00d20adc1ed0175056606d871282af00ec389415584e600620a0c2bf0282005a07bc06301ed054e139804e82a30954030414d80762f620a0cb4b01c902c612880b0804b093c012413f849e02c209ec1ed016104e62a980be826b068c099c6fb010104c60f6812995360202093c24f024b0afc091c03b06b9048638a8080823b093c11f411b9fe201d208bc0752012))) (q (q (ReplayFast.packedGroup 6 0x184039808301fe011c6ea4083849e438c0b9871e80e7018402f803f0036155c039847704e2020c01b909d1e75020e01f806100e6006c02f84770c021d8c21f407380da157c07781071b490186027803e80bf01b401f85610abe151c01b80ef00be3cb40578f2f1b3e09c4154910c80bf01b401f856101de157c01b855700be3edc7dc8dcb03d604ac027405f80da00fc2b080ef0552058201fc06d0ac2158c02f803f01de36b40f88061049e3d0202fc01b154e157c2b1806d01de041c6d8403f8ac6157c78485611e022a9c00dc56300da006c01a804701de36ba00dc01b006e01b42b0855f0a8e02bc79a803f1e6d006e02785570abe01b40778073006e09c402f8fbf0036373a02fc55f00da03bc02f807380e6374a036c55f0106024404d806d00fe3c8a04dc0910106157c2ab8fa9006e026c7d540918106157c2ab9193006e02447df8fbd013700fc0274091810601fc2ab91931e62158468c8f2680db020c2b0807d00da01047fd8fc904e2403c0ec80348107020c048855f0ac6026c5538f5481370244041917b0abe158c2ab87451ed9024604185610ac6464c7a640838ac63d3c2b08f590aae3d8c0178e1321620f345a9406b80d62b2203fc119006901ce089804e80ab070c73b404f838601060209193009e3df4020805500fe17140828f7f023201ca03fcf81006e472c7c2407396ca010202acf0f009f010402a804f00e601fc1ac802f03d101fe5b28001035e01fc038808318e60e5c427408380ba020c6a18457021d01fe0838b651b7204640008dbb035e115c8898447072e02a46df4073808201cc269804b16c901ce053804116ca134c09b404b809601346f5406583660e747ed83490de611347ec8100809f0154020804f03da01ca027c04f02060422027c06500ea402403886c1010200dc027805d00fe00240558ed708b6479c07e407f81563442027c0cd0012068c027407380ea402405d80b080cb019426981071b7a41046dc4065826e2d9202ac19500aa027c082854f017e171478b8aa71e21015602c8f1500e6415401b90b11e320f3404d818b0f51010602081a1005e010470e8059022e441c02e81b51ade33bc5cb8e208083010402a80a1024201947b88091009a3bcc0238db500ba01fc69f4091806e024414081308123047c07d4065816e039c6a08065008e04646db8b971efd019607381ed006e3e1404191bb216236dc1e6810b00ca02440788ed0816f00dc05e811f009a033c11381ed03fe02da05ec035017a032409b81191daa01745cb8d10817b46ec05e40f1880607b409d80f103b90486050803700aa01047b98f8d03da05fc01a804723762ef207dcabd1de503c60ff80a2814301540208f111e1a3c3c01b91bb1e32366c02381ef157a06fc67840558142015402e81070285039e07d91bb1b6d01560718055020e017467140bda12a041c6bd40a180823c447868f0f006e038c8dd80f71b36028473240b78242077203fc00100da06bc7ec921718e5010621b8041016e033405e8f791ee2434c767804d00fd02f60108005088a131c07340b7817a009c78685c5020a029c7ba810b1b69029e05390b080cf019c05b817880ff09d491b807f01e102f605e8f0d1eee020437d812d028606cc891412da29e3c3205ec0e3025a02f400880b4825b00dc78c91bb1b36134c0de8eb2817b020437d80bd03d63f6c0f940bd99c60bbc38440af832a02f2020c0af0082008405f404180823c3401b812d002a050c269828103bd04b60dc8f0d1a7e03ec6da41058a9e0412057c041015e03340ae8ece815f01040998009015e04b2099c0411e1a3ddc69f807503661e8a096c0371e4a3c8485883cd0492026a020c03d0042010208ac2bf1d55021e0228086821f1cec1e690b10daa387a05ac4d307b60a1c05a8ba4821338fc39d40f781ee42c411384eb137e0742019c45900663022073c2d306f1022e15e80e6803b002c00e808b02da495207bc40301ee42c2049c3fd0126002a07ec07508b644ca07bc1b1085a2b22073c04d024500f62e4855f007903760048d5681b3012c0238d668087010c0b840d580da01f48158fd90461024e1f7809281a73c0c062c00d004901fe38190ae80b300bc02c8025006e37ea02cc02f1c1601fc70180590b8a00946fd81c31c02009c6fe8dff057e020406a87151bae071c0658d6b039a00246754059805e382c0178e07005e01646fe407f805e01fc8c98dfe80ff00bc0628e0100fe0362062c02f16d903060e18f00817b039c04f407f80220f6c56e83e500e211d436a40418b92157c01e804101820f54096404186da04b2013c55308c205ac1434025817a009401391d11bf9009e017802500fe382c02084d3005e009401391931c0501fe017802500fe1344701407f89ae009c0178025202a379a020c0250ac609a40a04027805e00940138e0b1bfe158c0a0810d0395009e01780251bfe02f41bd810909a2380c013804100fe0452013c025017a13440178e030212381c0ca80c5039648dc38f91f3004d01fe084804100fd031600883db233e135c06240899b4a072479e4027811240ac35f8027205a11645f38c0904a640a457f8263048211bc23882bb0b8e06348ee80fc804f135c75e4025805e009406980271c4e03742698dea81bb0134161813081a71344013c02f004a009c0f440258ac6) (ReplayFast.packedGroup 6 0x7e014804e803b02e4027400b8022073a002c00b0007070c0018005008200740628f5a803b0014020803d0042031400e8f61057e00cc7af801f017e027a00fc03d23c6007a00ec041000a00d48c980c51e9a00f421b801d00420784048802c806700f40a9801c805b027c0a48f5e803f00140208019818a3c02002c01d007a00148f28041038600dc0c38f2e800b00f402080030386007c794400380860014016806f0032031401e8035086e00740708049013e000c13f804504a62d0401987868007000c01080d0808b007400c80c500860014016806f1a6604440018637006a00f47af804500bd010e0168005006a0074021802d1fa61134001800500de0064062803d006a00740108f010092027c1288b3d01a23d7a024c099000701440248005005a01bc00c80c5006a0074780800300950146024802d0032031401a8437003a038468e86bb0622033a025c01d006a11e421f4049800a00b40378019018a00f402491d51ec1012600c80c5009601446d98047009101468ea803c809700b48b18034809300f4127813c805b00d48c980c5003200f477f91d5006a464c0628019007a00740108f5703c2026402880b3013d006601e801d04de00d402d847900321c0c7e480568033016c031801d006a00f44f9919300963c8402c826f08f200b41c283e503820e5c21b80e1019e01241bd80c5033e06740ff81af014602a40978289094a006406b8a6c80c700f401a801d04de11e4811811c80b7012c01e801d04de472401a9193043d012e025801f0079012e01e8035009600740e0800500de038402c805b1a460ef457781071b3d016e002806f007a00d4025801d038209bc0108111240e3cac04c8f2f00b602fc0a5405b807a0074137920920e21c648f4404b806a10dc00e80e1019e0014037803d04de00841cb82e306ea113402483d5009608fc1d284cd0349012e1cb803505c611348854049803a02bc01a4045807a093c1d280991e5d010e01080d4807b00d48c9803d0322010600e9095006900f602780c501e600ee0838da8806b00d402780350052007201ac0c50082007401a803b007a033401080431a3a011478580c703c23c14784848101422e1c04f80271dfd011602c8eb1003a0384160817501ea3662021c041006a00ec01e8043008a0124013809f019a008481f84d1089a051c7664049800a1a3402480b5007d011601e8027013e094c04580cd016e1a32021c041006a00ec021804b007a0e7400e80cd1d6201646cc8045028a0af4056808500b607fc052809c809700f41ce801d019a03840028eb100b201340568ccf010a07fc0f180a500f20ccc8f8404380763bfa020c035007600f402080cd1b2a3b0a020c035019a1a34006804a807b0314060403b818a00d401e8071019a00ec761403d806a033401091d9049e00f40218eca806b00d4027801d006a09bc8e4801d006a00dc020403581a600d40628f43049e008402181e11ecd00d606980c51e86093c01a404382aa0072020c1871e6d00d60e28f68803f093c00cc01d04de006200ec03500c6007c06480cb003a3b4c75c803723aa3bda00ec035003a018c00f80cb0082434c7508037049e01a47d34041a2be00d4020915f006a0074031801f01963654793803701de057a01ac01f01960314031801d0162032476491d901a5007600f80cb003a018c06980c5003e032c031801d01923b248ec8f42803b007402081e5003e032c0318e5100b242c48dd83cd1b420854043401d803e018c06580c901e600740218034803b032c010800502ce0072031c0c500ea020c03181e519b9018e04180752326031403180f30175018e04180752326031405e80c500ea07b400291d91b5203ac04f81df05863d2c0318087079a132c0b2408380ea464c062920d1dfa016477f82bd237636641e9828c80eb057403a801f0192032c0308059006e089c8dd81ff02ae362203ac04f2326007c064815d03ca3ad2018c1ff01c9007e06280750386020c0788021000a007c7458e831d12009c0188e84803f01d407880f3003e027c6bc8e63004e02040488715034e39fa00fc083006e007c73891d51d5d007e0788093004e03cc0e1827101b635fc00f8e6881b700dc03880f1004200140b48ea523aa39aa049c07503ca39ba03ac093018a036c03a900901e203cc07d8271016503ee6bc8ad91cc5036e04181e51ce1024e0e18e83238e03c40798d7b03863a0c0418e8b004200140b480db1de1020e0418093018a398a049c083018a0794739408381e200140418059012646ec73480f9a20e35da041c037004202fc01e80cf023e0794742916d01063a32078c0f11d02031473a8e67049e00dc0e28e9281e3057407880f9019a134473040f9a3263a9401b80c501f103c60ae80f102dd03e672980cd1cf103c68c991d51de103be0c0818281cf02dc01a40bd9dfe02ee8ec8f3e816f011c6c540b19e86464c79f40af88f2455a050c48101f1027e78381e51e8d026e017803e80bf11ec02f40918036018a041c4590bb500fe041803f021a383a041c1071ad900fe01f91931c2501ce03991d900b101ce0278025007d01b601280591c2e01860f2804e80bf09cc3c9403f80b2134470c80810e2a134c0cc8de88037155c00d803f00be01840398083049e00dc2af80ff1f8204942af806d01de155c00d803f00be)) (q (ReplayFast.packedGroup 5 0x20404a8025020e009a001c00d03ca3d0a000c0c50002041c00a4001818a0004001802909ae05747634003801a031400080031e9a464c7ac4003818a000400c81ed02fe3b1c0628001003207b40018d33022e05440dd809f099a3d6c2a9800a802b00046d6400ba07e002c0d2400180060054000800d1e4e01f4083902b1b3e46ec50d8f1a8003017401b80011ab1005601b80151ab20074679401580ba0162001c017005a00dc00a804f005e3ca40018038805f003403f8059006a3c6c20191831e4d00b6062802d006a3d32016c00d005e3d6200bc0c5006a0054004803b009e00342b58f5918c231946d68f4d1e02011c22b80170e8200b41b2403b801a031401a803b1eb200bc7a6403b801a002401a803700723c9c78d8d9f08ae01ea01cc10723aa3732017c009018a115c016873a804f46ec6d440178e261be460f834f0336012414c82d906062bb2006c03b002e013c0b1800d007200bc036400d805e1714013803b007a005c0278001001a07b401c803700e638cc6fc8107008235cc04b8cfa807b00e401d8037002e070c01e80011c7900f601d815b002d00ee06280390135005e01c8058800307b402782bf024e005c04080010e2a065c0ed40398072018401e803b014e020426980ab1b1100f601c80a7020e00dc6d3403b807207240274039814e00ec05380c5007236648ea80c500ad00e60bd80a7018a0af415f8039018a039a01dc0c500750096012803e80731354014400d818a003401c803d1b32072402b403da3aa015a01cc4d10052029c01f813f00b1003600f800d009a00e401e802f0346339a01ec039009600e4013810d01b200f415f8129024601640f582511b0900f601c802f00a100e6006804d007a13442698055031e016c74880391ccd016e263840309a642c402691bb07aa0b6a02ac1a3010202ac67e403d8b8a134408290b1014e0f342698055001a1714013803d050203b202acd83022a077c736400d809a070c683800d1d32009c2e28e8f020a3a5c02a8ddd21620f3408d40558386003474c8027231e3a3a006c1c300b60154006802f1bb9016e0e1803700bd01360e1805b00c617140828e9709a605dc0628e5903da015415e804d036a1a42031c05b03863a6426981771cb6396202fce9d23c605da02dc0810012134c34680ab01bd015e268802880a313446f2404b805e376a024c1eb03b901160278f3e8087013c77e400380060372020c00300c900f600181b6806b000c0714033a082027c5538f49004634647a2402d87a236b2014c029020e36ca014c02903863d82014c0291eae00240d18d3c805346ec04d4021808e04a2004c0030011) (q (ReplayFast.packedGroup 4 0x7940004003809e03140018001801a001c02c800b000a004400780370012000407b80128013001c002800f002201640048565011a056420483fd002d004e00f80f88017001400380c5002236640238019001a001c06280111b32011c005809f01a6016403b8ab68017001c09c8009802a001c01a800d0016001c062805900120dec01b91bb01ee07dc14484a50112004c79b81c91b41004e138847720662b3c0eb876480170034062800901a63c240f380ab00b2001c06291bb001636640e48f0a801303140214007800e031477f800d2326034a003c00d000e3c7400681c30002004c00481a31a49004e006804f006e3cdc15f80591b42011c0618e6b0062089a003c04f000e00dc79282bf002634840048d9d04920082009c00d000e013c01b8f25057e01640e1800113e240cc0748e671e463c84113802303fe00ac78f4007809e016400980372472001c00d8bed0001006e0068059080642c400d800500d603da00dc1a319fd001e006804f247200dc02c801300122fb4000801b080642c4266906f098a34640e9842b011e019c2d58dc5000e39ba009d22d0002057402780371d820afc82090331d7a3afc00980be80331a3400040178d12014c16d401583860002001c1c30005002e26b8eb0800707940058045000200cc001400b83ca) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32297 : (runProg 6 (evenMask 217) (s32297,get4 s32297 0) p32297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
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
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h54 h57 h67 h69 h74 h82 h85 h89 h101 h108 h109 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u45 := (R u109 Z2295 109)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s32297 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3999,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u21 Z1149 21),Z4921,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z2018 101),Z6254,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7086 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4206,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1406,Z5196,Z1406,Z1406⟩,⟨Z2209,(R Z6506 u89 89),Z2209,Z2209⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7343 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z554,Z4394,Z554,Z554⟩,⟨(R u32 Z1573 32),Z5548,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),Z6766,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3503,(R Z7492 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4618,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5990,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2670,Z6925,Z2670,Z2670⟩,⟨Z3765,(R Z7702 u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4043,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z4955,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z6310,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3077,(R Z7122 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4247,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),Z5337,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2237 u108 108),Z6559,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3335,Z7380,Z3335,Z3335⟩⟩,⟨⟨Z620,Z4454,Z620,Z620⟩,⟨(R u96 Z1606 96),Z5659,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z6796 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3561,(R Z7528 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z967,Z4682,Z967,Z967⟩,⟨Z1827,(R Z6045 u82 82),Z1827,Z1827⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R Z6952 u82 82),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,⟨Z3832,Z7740,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4094,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5014,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u109 Z2110 109),(R Z6361 u82 82),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z3131 u45 45) u53 53) u57 57),Z7155,(R (R (R Z3131 u45 45) u53 53) u57 57),(R (R (R Z3131 u45 45) u53 53) u57 57)⟩⟩,⟨⟨Z401,Z4306,Z401,Z401⟩,⟨Z1485,Z5404,Z1485,Z1485⟩,⟨(R u109 Z2328 109),Z6632,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3418,(R Z7410 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z665 u69 69),Z4518,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1650 96),Z5747,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2506 113),(R Z6830 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3639,(R Z7579 u89 89),Z3639,Z3639⟩⟩,⟨⟨Z1014,Z4740,Z1014,Z1014⟩,⟨(R Z1865 u108 108),Z6108,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2921 113),(R Z6991 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3868,Z7842,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z267,Z4151,Z267,Z267⟩,⟨(R (R Z1359 u74 74) u82 82),Z5115,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2170,Z6413,Z2170,Z2170⟩,⟨Z3211,Z7306,Z3211,Z3211⟩⟩,⟨⟨Z512,Z4343,Z512,Z512⟩,⟨(R u32 Z1530 32),Z5475,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),Z6718,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3455,Z7450,Z3455,Z3455⟩⟩,⟨⟨Z747,Z4567,Z747,Z747⟩,⟨(R (R Z1735 u2 2) u50 50),Z5859,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6872,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3697,Z7604,Z3697,Z3697⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4782,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1968,Z6142,Z1968,Z1968⟩,⟨Z2984,Z7065,Z2984,Z2984⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u119 Z1184 119),Z4926,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2022 119),Z6272,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3035,(R Z7093 u82 82),Z3035,Z3035⟩⟩,⟨⟨Z309,Z4215,Z309,Z309⟩,⟨(R Z1410 u89 89),Z5213,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2215,(R Z6522 u89 89),Z2215,Z2215⟩,⟨Z3318,(R Z7350 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u67 67),Z4414,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1577 32),Z5581,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 (R u109 Z2428 109) 112),Z6773,(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,⟨Z3515,(R Z7499 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4635,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1797,Z6006,Z1797,Z1797⟩,⟨Z2674,(R Z6932 u82 82),Z2674,Z2674⟩,⟨Z3773,(R Z7715 u89 89),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z179,Z4054,Z179,Z179⟩,⟨(R u96 Z1232 96),Z4964,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z6324,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3087,Z7128,Z3087,Z3087⟩⟩,⟨⟨Z374,Z4259,Z374,Z374⟩,⟨(R u96 Z1446 96),Z5353,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6566,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3375,Z7386,Z3375,Z3375⟩⟩,⟨⟨(R (R Z640 u9 9) u45 45),Z4470,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,⟨(R u32 Z1630 32),Z5670,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2471 48),(R Z6803 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3613,(R Z7533 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z985 u67 67),Z4714,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1840,(R Z6058 u89 89),Z1840,Z1840⟩,⟨(R u119 Z2833 119),(R Z6960 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3849,Z7757,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4114,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1312,Z5056,Z1312,Z1312⟩,⟨(R u109 Z2122 109),(R Z6368 u82 82),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 Z3147 109),Z7162,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z443 65),Z4314,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1508,Z5416,Z1508,Z1508⟩,⟨(R u109 Z2333 109),Z6648,(R u109 Z2333 109),(R u109 Z2333 109)⟩,⟨Z3428,Z7416,Z3428,Z3428⟩⟩,⟨⟨(R u10 Z689 10),Z4530,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u96 Z1654 96),Z5776,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2514 113),(R Z6837 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3647,(R Z7586 u89 89),Z3647,Z3647⟩⟩,⟨⟨(R Z1037 u82 82),Z4751,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u109 (R u101 Z1899 101) 109),(R Z6115 u82 82),(R u109 (R u101 Z1899 101) 109),(R u109 (R u101 Z1899 101) 109)⟩,⟨(R u113 Z2933 113),Z7002,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3874⟩⟩,⟨⟨⟨Z284,Z4162,Z284,Z284⟩,⟨Z1371,Z5124,Z1371,Z1371⟩,⟨(R (R Z2185 u74 74) u108 108),Z6422,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R Z3236 u55 55),(R Z7311 u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z531,Z4358,Z531,Z531⟩,⟨(R u32 Z1535 32),Z5497,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 (R u109 Z2375 109) 112),Z6733,(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨Z3463,Z7455,Z3463,Z3463⟩⟩,⟨⟨Z762,Z4582,Z762,Z762⟩,⟨Z1752,Z5871,Z1752,Z1752⟩,⟨(R u113 Z2617 113),Z6886,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3706,Z7617,Z3706,Z3706⟩⟩,⟨⟨(R u21 Z1100 21),Z4831,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z2000 u37 37) u55 55),Z6158,(R (R Z2000 u37 37) u55 55),(R (R Z2000 u37 37) u55 55)⟩,⟨Z2992,Z7069,Z2992,Z2992⟩,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4019,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1195 u85 85),Z4933,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),Z6288,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3047,Z7098,Z3047,Z3047⟩⟩,⟨⟨Z320,Z4226,Z320,Z320⟩,⟨(R u32 Z1414 32),Z5236,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,(R Z6532 u89 89),Z2229,Z2229⟩,⟨Z3322,Z7359,Z3322,Z3322⟩⟩,⟨⟨(R u10 Z567 10),Z4426,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1581 32),Z5592,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2432 112),(R Z6782 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3522,(R (R Z7515 u82 82) u89 89),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4647,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6026,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2678,Z6939,Z2678,Z2678⟩,⟨Z3813,(R Z7721 u89 89),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z184,Z4070,Z184,Z184⟩,⟨(R u96 Z1241 96),Z4981,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z6346,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3101 u108 108),Z7135,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z379,Z4270,Z379,Z379⟩,⟨(R u96 Z1456 96),Z5363,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6578,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3385,(R Z7398 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z647,Z4482,Z647,Z647⟩,⟨(R u32 Z1642 32),Z5696,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2476 112),Z6808,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3617,(R Z7546 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z990,Z4726,Z990,Z990⟩,⟨Z1847,Z6074,Z1847,Z1847⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6969,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,⟨Z3858,Z7779,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z249,Z4126,Z249,Z249⟩,⟨Z1316,Z5064,Z1316,Z1316⟩,⟨Z2141,(R Z6380 u82 82),Z2141,Z2141⟩,⟨(R u54 Z3166 54),(R Z7293 u82 82),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u10 Z471 10),Z4322,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1516 u85 85),Z5450,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u109 (R u101 Z2338 101) 109),Z6665,(R u109 (R u101 Z2338 101) 109),(R u109 (R u101 Z2338 101) 109)⟩,⟨Z3437,(R Z7435 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R Z718 u74 74),Z4546,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1658 96),Z5787,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3654,Z7591,Z3654,Z3654⟩⟩,⟨⟨(R Z1041 u82 82),Z4761,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u54 Z1943 54),(R Z6126 u89 89),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2959,Z7019,Z2959,Z2959⟩,Z3878⟩⟩,⟨⟨⟨Z290,Z4178,Z290,Z290⟩,⟨Z1375,Z5142,Z1375,Z1375⟩,⟨Z2191,Z6428,Z2191,Z2191⟩,⟨(R u119 Z3255 119),(R Z7318 u82 82),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4367,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5508,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z6738,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3488,Z7468,Z3488,Z3488⟩⟩,⟨⟨Z772,Z4590,Z772,Z772⟩,⟨(R Z1759 u97 97),Z5958,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2647,Z6894,Z2647,Z2647⟩,⟨Z3721,(R Z7688 u89 89),Z3721,Z3721⟩⟩,⟨⟨(R u54 Z1114 54),Z4861,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u119 (R u101 Z2006 101) 119),Z6168,(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨Z2996,Z7075,Z2996,Z2996⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨Z159,Z4034,Z159,Z159⟩,⟨(R u32 Z1209 32),Z4940,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z6298,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3051,Z7106,Z3051,Z3051⟩⟩,⟨⟨Z336,Z4238,Z336,Z336⟩,⟨(R u32 Z1424 32),Z5309,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2233,Z6542,Z2233,Z2233⟩,⟨Z3326,Z7367,Z3326,Z3326⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4438,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u96 Z1601 96),Z5636,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),Z6790,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3555,(R (R Z7521 u82 82) u89 89),Z3555,Z3555⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4670,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1820,Z6038,Z1820,Z1820⟩,⟨(R u54 Z2749 54),(R Z6946 u82 82),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3828,Z7734,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4082,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1247 96),Z4992,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2105 u9 9) u45 45),(R Z6351 u82 82),(R (R Z2105 u9 9) u45 45),(R (R Z2105 u9 9) u45 45)⟩,⟨Z3109,Z7142,Z3109,Z3109⟩⟩,⟨⟨Z389,Z4286,Z389,Z389⟩,⟨Z1466,Z5375,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6596,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3397,(R Z7404 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u109 Z654 109),Z4502,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u96 Z1646 96),Z5707,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2484 112),Z6815,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3632,(R Z7555 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z999,Z4734,Z999,Z999⟩,⟨Z1856,Z6094,Z1856,Z1856⟩,⟨(R u119 Z2872 119),(R Z6985 u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3862,Z7786,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z257,Z4138,Z257,Z257⟩,⟨(R (R Z1355 u82 82) u89 89),Z5089,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u10 Z2146 10),(R Z6398 u82 82),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z3205 u118 118),Z7298,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4334,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1520 32),Z5458,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u109 Z2344 109),Z6706,(R u109 Z2344 109),(R u109 Z2344 109)⟩,⟨Z3446,(R Z7442 u89 89),Z3446,Z3446⟩⟩,⟨⟨(R Z723 u74 74),Z4558,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1712,Z5816,Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z6855,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3680,Z7598,Z3680,Z3680⟩⟩,⟨⟨(R u21 Z1056 21),Z4774,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u101 Z1955 101),Z6133,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7057 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3883⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4194,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1385,Z5176,Z1385,Z1385⟩,⟨Z2204,(R Z6494 u89 89),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7325,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z544,Z4379,Z544,Z544⟩,⟨(R u96 Z1560 96),Z5533,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),Z6745,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3495,Z7476,Z3495,Z3495⟩⟩,⟨⟨Z777,Z4607,Z777,Z777⟩,⟨(R Z1763 u97 97),(R Z5974 u82 82),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2665,Z6919,Z2665,Z2665⟩,⟨Z3759,(R Z7695 u89 89),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4906,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z2014 101),Z6242,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3005,Z7081,Z3005,Z3005⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4002,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1151 21),Z4922,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u119 (R u101 Z2019 101) 119),Z6258,(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7088 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z300,Z4210,Z300,Z300⟩,⟨(R Z1407 u89 89),Z5202,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2211,(R Z6508 u89 89),Z2211,Z2211⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7344 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z557,Z4398,Z557,Z557⟩,⟨(R u32 Z1574 32),Z5573,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),(R Z6768 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3505,(R Z7494 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4626,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5994,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2671,Z6926,Z2671,Z2671⟩,⟨Z3767,(R Z7703 u89 89),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4046,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),Z4956,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z6314,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3078,(R Z7125 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4250,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),Z5342,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2238 u108 108),Z6562,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,Z7381,Z3339,Z3339⟩⟩,⟨⟨Z621,Z4458,Z621,Z621⟩,⟨(R u96 Z1607 96),Z5660,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2460 48),(R Z6797 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3572,(R Z7529 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z971,Z4686,Z971,Z971⟩,⟨Z1828,(R Z6046 u82 82),Z1828,Z1828⟩,⟨(R u119 Z2821 119),(R Z6956 u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3842,Z7751,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4098,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5015,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2113,(R Z6362 u82 82),Z2113,Z2113⟩,⟨(R u109 Z3134 109),Z7156,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z403,Z4307,Z403,Z403⟩,⟨(R u21 Z1486 21),Z5405,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u109 (R u101 Z2329 101) 109),Z6642,(R u109 (R u101 Z2329 101) 109),(R u109 (R u101 Z2329 101) 109)⟩,⟨Z3420,(R Z7412 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z671,Z4522,Z671,Z671⟩,⟨(R u96 Z1651 96),Z5749,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2508 113),(R Z6832 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3641,(R Z7581 u89 89),Z3641,Z3641⟩⟩,⟨⟨Z1025,Z4741,Z1025,Z1025⟩,⟨(R Z1866 u108 108),Z6110,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2924 113),Z6992,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3869⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4154,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1360,Z5116,Z1360,Z1360⟩,⟨Z2179,Z6414,Z2179,Z2179⟩,⟨(R Z3233 u55 55),(R Z7307 u82 82),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z518,Z4346,Z518,Z518⟩,⟨(R u32 Z1531 32),Z5480,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),(R Z6720 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3456,Z7451,Z3456,Z3456⟩⟩,⟨⟨Z748,Z4574,Z748,Z748⟩,⟨(R (R Z1736 u2 2) u50 50),Z5862,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6873,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3699,Z7612,Z3699,Z3699⟩⟩,⟨⟨Z1095,Z4802,Z1095,Z1095⟩,⟨(R Z1976 u118 118),Z6144,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2985,Z7066,Z2985,Z2985⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4014,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u119 Z1192 119),Z4927,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2030,Z6282,Z2030,Z2030⟩,⟨Z3044,(R Z7094 u82 82),Z3044,Z3044⟩⟩,⟨⟨Z310,Z4218,Z310,Z310⟩,⟨Z1411,Z5222,Z1411,Z1411⟩,⟨Z2226,(R Z6525 u89 89),Z2226,Z2226⟩,⟨Z3319,(R Z7351 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z563 u67 67),Z4418,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1578 32),Z5585,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 (R u109 Z2429 109) 112),Z6777,(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,⟨Z3517,(R Z7500 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4638,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,Z6008,Z1799,Z1799⟩,⟨Z2675,Z6933,Z2675,Z2675⟩,⟨Z3774,(R Z7716 u89 89),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z180,Z4058,Z180,Z180⟩,⟨(R u96 Z1235 96),Z4969,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z6326,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3093,Z7130,Z3093,Z3093⟩⟩,⟨⟨Z375,Z4262,Z375,Z375⟩,⟨(R u96 Z1450 96),Z5357,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6568,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3378,Z7387,Z3378,Z3378⟩⟩,⟨⟨(R (R Z643 u9 9) u45 45),Z4471,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,⟨(R u32 Z1633 32),Z5687,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),(R Z6804 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3614,(R Z7536 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R Z986 u67 67),Z4715,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1843,Z6061,Z1843,Z1843⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6961,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,⟨Z3852,Z7758,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4118,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u10 Z1313 10),Z5058,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R Z2133 u97 97),(R Z6374 u82 82),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3153 u117 117),Z7170,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u65 Z447 65),Z4315,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5417,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u109 (R u101 Z2335 101) 109),Z6650,(R u109 (R u101 Z2335 101) 109),(R u109 (R u101 Z2335 101) 109)⟩,⟨Z3432,Z7421,Z3432,Z3432⟩⟩,⟨⟨Z695,Z4531,Z695,Z695⟩,⟨(R u96 Z1655 96),Z5784,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2519 113),(R Z6838 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,(R Z7587 u89 89),Z3649,Z3649⟩⟩,⟨⟨(R Z1038 u82 82),Z4753,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R Z6116 u82 82),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u113 Z2936 113),Z7003,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3875⟩⟩,⟨⟨⟨Z286,Z4166,Z286,Z286⟩,⟨Z1372,Z5128,Z1372,Z1372⟩,⟨(R (R Z2186 u74 74) u108 108),Z6424,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u119 Z3248 119),(R Z7313 u82 82),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4362,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5498,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 (R u109 Z2376 109) 112),(R Z6734 u82 82),(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3464,Z7458,Z3464,Z3464⟩⟩,⟨⟨Z763,Z4583,Z763,Z763⟩,⟨Z1753,Z5872,Z1753,Z1753⟩,⟨Z2628,(R Z6887 u82 82),Z2628,Z2628⟩,⟨Z3712,Z7620,Z3712,Z3712⟩⟩,⟨⟨(R u21 Z1101 21),Z4839,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6162,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2993,(R Z7071 u89 89),Z2993,Z2993⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4023,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1201,Z4935,Z1201,Z1201⟩,⟨(R u48 Z2039 48),Z6290,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3048,Z7100,Z3048,Z3048⟩⟩,⟨⟨(R Z326 u3 3),Z4227,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1418 32),Z5237,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2230,Z6533,Z2230,Z2230⟩,⟨Z3323,Z7361,Z3323,Z3323⟩⟩,⟨⟨Z590,Z4430,Z590,Z590⟩,⟨(R u32 Z1582 32),Z5601,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2433 112),Z6783,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3524,(R (R Z7516 u82 82) u89 89),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4650,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6028,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2679,Z6940,Z2679,Z2679⟩,⟨Z3823,(R Z7722 u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z185,Z4071,Z185,Z185⟩,⟨(R u96 Z1242 96),Z4984,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z6348,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3103 u108 108),Z7136,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z380,Z4274,Z380,Z380⟩,⟨(R u96 Z1457 96),Z5369,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z6580,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3392,(R (R Z7400 u82 82) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u109 Z648 109),Z4486,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u96 Z1643 96),Z5702,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),Z6809,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3618,(R Z7549 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z992,Z4730,Z992,Z992⟩,⟨Z1848,Z6076,Z1848,Z1848⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6970,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,⟨Z3859,Z7781,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z251,Z4130,Z251,Z251⟩,⟨(R u10 Z1317 10),Z5073,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u10 Z2143 10),(R Z6390 u82 82),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3181,Z7294,Z3181,Z3181⟩⟩,⟨⟨(R u10 Z472 10),Z4326,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5453,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u109 (R u101 Z2339 101) 109),Z6668,(R u109 (R u101 Z2339 101) 109),(R u109 (R u101 Z2339 101) 109)⟩,⟨Z3441,(R Z7437 u89 89),Z3441,Z3441⟩⟩,⟨⟨(R Z719 u74 74),Z4550,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5788,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z6845,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3656,Z7594,Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1044 21),Z4769,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1946 u37 37),(R Z6128 u89 89),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2962,Z7020,Z2962,Z2962⟩,Z3880⟩⟩,⟨⟨⟨Z291,Z4182,Z291,Z291⟩,⟨Z1376,Z5148,Z1376,Z1376⟩,⟨Z2198,Z6444,Z2198,Z2198⟩,⟨Z3260,(R Z7321 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z539,Z4370,Z539,Z539⟩,⟨(R u96 Z1557 96),Z5511,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),Z6739,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3489,Z7471,Z3489,Z3489⟩⟩,⟨⟨Z773,Z4594,Z773,Z773⟩,⟨(R Z1760 u97 97),Z5966,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2648,Z6900,Z2648,Z2648⟩,⟨Z3722,(R Z7690 u89 89),Z3722,Z3722⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4862,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u119 Z2009 119),Z6234,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2997,Z7076,Z2997,Z2997⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨Z160,Z4038,Z160,Z160⟩,⟨(R u32 Z1210 32),Z4942,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z6300,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,(R Z7118 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z346,Z4242,Z346,Z346⟩,⟨(R u32 Z1425 32),Z5312,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,Z6546,Z2234,Z2234⟩,⟨Z3327,Z7368,Z3327,Z3327⟩⟩,⟨⟨(R Z616 u108 108),Z4442,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u96 Z1603 96),Z5648,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),Z6792,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3557,(R Z7522 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4671,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1821,Z6040,Z1821,Z1821⟩,⟨(R u54 Z2750 54),(R (R Z6948 u82 82) u89 89),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3829,Z7735,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4083,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1255,Z4996,Z1255,Z1255⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6357 u82 82) u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R (R Z3126 u45 45) u53 53) u57 57),Z7143,(R (R (R Z3126 u45 45) u53 53) u57 57),(R (R (R Z3126 u45 45) u53 53) u57 57)⟩⟩,⟨⟨Z391,Z4290,Z391,Z391⟩,⟨(R u21 Z1477 21),Z5376,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2261 48),Z6598,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3399,(R Z7405 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u109 Z657 109),Z4506,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u96 Z1647 96),Z5713,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),Z6816,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3633,(R Z7556 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z1005,Z4735,Z1005,Z1005⟩,⟨Z1857,Z6098,Z1857,Z1857⟩,⟨(R u119 Z2873 119),(R Z6986 u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3863,Z7820,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z261,Z4142,Z261,Z261⟩,⟨(R (R Z1356 u74 74) u89 89),Z5091,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u10 Z2156 10),(R Z6400 u82 82),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R Z3206 u118 118),Z7301,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4335,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1521 32),Z5460,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2348,Z6708,Z2348,Z2348⟩,⟨Z3447,(R Z7443 u89 89),Z3447,Z3447⟩⟩,⟨⟨Z724,Z4559,Z724,Z724⟩,⟨Z1723,Z5848,Z1723,Z1723⟩,⟨(R u113 Z2604 113),Z6863,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3683,Z7599,Z3683,Z3683⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4775,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u101 Z1957 101),Z6134,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7058,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3884⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4198,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1394,Z5189,Z1394,Z1394⟩,⟨Z2205,(R Z6495 u89 89),Z2205,Z2205⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7326,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z545,Z4382,Z545,Z545⟩,⟨(R u96 Z1561 96),Z5538,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2401,Z6747,Z2401,Z2401⟩,⟨Z3496,Z7478,Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4610,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z5977,Z1765,Z1765⟩,⟨Z2666,(R Z6921 u89 89),Z2666,Z2666⟩,⟨Z3760,(R Z7696 u89 89),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4908,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u119 (R u101 Z2015 101) 119),Z6244,(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨Z3006,(R Z7082 u82 82),Z3006,Z3006⟩,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1160 21),Z4923,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u119 Z2020 119),Z6266,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3031,(R Z7089 u82 82),Z3031,Z3031⟩⟩,⟨⟨Z302,Z4211,Z302,Z302⟩,⟨(R Z1408 u89 89),Z5211,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2212,(R Z6510 u89 89),Z2212,Z2212⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7346 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z559 u67 67),Z4406,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1575 32),Z5574,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),Z6769,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3506,(R Z7495 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4627,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6002,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2672,Z6929,Z2672,Z2672⟩,⟨Z3769,(R Z7704 u89 89),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4050,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),Z4957,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z6316,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3080,(R Z7126 u89 89),Z3080,Z3080⟩⟩,⟨⟨Z353,Z4254,Z353,Z353⟩,⟨(R u96 Z1444 96),Z5345,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2239 u108 108),Z6563,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,Z7382,Z3351,Z3351⟩⟩,⟨⟨Z632,Z4462,Z632,Z632⟩,⟨(R u96 Z1608 96),Z5668,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2463 48),(R Z6799 u82 82),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3579,(R Z7530 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z980,Z4690,Z980,Z980⟩,⟨Z1834,(R Z6048 u82 82),Z1834,Z1834⟩,⟨(R u119 Z2822 119),(R Z6957 u82 82),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3847,Z7752,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4106,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1307,Z5022,Z1307,Z1307⟩,⟨(R u109 Z2116 109),(R Z6364 u82 82),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3135,Z7157,Z3135,Z3135⟩⟩,⟨⟨Z404,Z4310,Z404,Z404⟩,⟨Z1489,Z5413,Z1489,Z1489⟩,⟨(R u109 (R u101 Z2330 101) 109),Z6644,(R u109 (R u101 Z2330 101) 109),(R u109 (R u101 Z2330 101) 109)⟩,⟨Z3424,Z7413,Z3424,Z3424⟩⟩,⟨⟨(R u10 Z676 10),Z4523,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1652 96),Z5751,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2510 113),(R Z6833 u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3642,(R Z7582 u89 89),Z3642,Z3642⟩⟩,⟨⟨Z1034,Z4744,Z1034,Z1034⟩,⟨(R Z1869 u108 108),Z6112,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2927 113),Z6994,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3870⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4155,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1362,Z5117,Z1362,Z1362⟩,⟨(R Z2183 u108 108),Z6415,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3234,(R (R Z7309 u82 82) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z519,Z4354,Z519,Z519⟩,⟨(R u32 Z1532 32),Z5495,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),Z6725,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3460,Z7452,Z3460,Z3460⟩⟩,⟨⟨Z749,Z4575,Z749,Z749⟩,⟨(R (R Z1737 u2 2) u50 50),Z5869,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u113 Z2615 113),Z6882,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3703,Z7615,Z3703,Z3703⟩⟩,⟨⟨(R u21 Z1096 21),Z4803,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1977,Z6146,Z1977,Z1977⟩,⟨Z2988,Z7067,Z2988,Z2988⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u119 Z1193 119),Z4928,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2032 48),Z6285,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3045,(R Z7096 u89 89),Z3045,Z3045⟩⟩,⟨⟨Z315,Z4222,Z315,Z315⟩,⟨(R Z1412 u89 89),Z5224,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2227,(R Z6528 u89 89),Z2227,Z2227⟩,⟨Z3320,(R Z7352 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z564 u67 67),Z4422,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1579 32),Z5587,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 (R u109 Z2430 109) 112),(R Z6779 u82 82),(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,⟨Z3519,(R (R Z7512 u82 82) u89 89),Z3519,Z3519⟩⟩,⟨⟨Z894,Z4642,Z894,Z894⟩,⟨(R Z1812 u97 97),Z6018,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2676,(R Z6935 u89 89),Z2676,Z2676⟩,⟨Z3793,(R Z7717 u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z181,Z4062,Z181,Z181⟩,⟨(R u96 Z1236 96),Z4979,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z6338,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3099 u108 108),Z7131,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z377,Z4266,Z377,Z377⟩,⟨(R u96 Z1451 96),Z5359,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6574,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3380,Z7395,Z3380,Z3380⟩⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z4474,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,⟨(R u32 Z1637 32),Z5694,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2474 112),(R Z6805 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3615,(R Z7537 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R Z988 u67 67),Z4718,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1844,Z6062,Z1844,Z1844⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6962,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,⟨Z3854,Z7766,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4122,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1314,Z5062,Z1314,Z1314⟩,⟨Z2136,(R Z6376 u82 82),Z2136,Z2136⟩,⟨Z3158,Z7171,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z450 65),Z4318,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5436,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u109 (R u101 Z2336 101) 109),Z6652,(R u109 (R u101 Z2336 101) 109),(R u109 (R u101 Z2336 101) 109)⟩,⟨Z3434,Z7422,Z3434,Z3434⟩⟩,⟨⟨Z705,Z4538,Z705,Z705⟩,⟨(R u96 Z1656 96),Z5785,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u117 117),Z6839,(R (R u113 (R Z2521 u97 97) 113) u117 117),(R (R u113 (R Z2521 u97 97) 113) u117 117)⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩,⟨⟨(R Z1039 u82 82),Z4755,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1924,Z6118,Z1924,Z1924⟩,⟨Z2946,Z7008,Z2946,Z2946⟩,Z3876⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,⟨Z1373,Z5132,Z1373,Z1373⟩,⟨(R (R Z2188 u74 74) u108 108),Z6425,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u119 Z3252 119),(R Z7314 u82 82),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4363,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5505,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 (R u109 Z2377 109) 112),Z6735,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3465,Z7459,Z3465,Z3465⟩⟩,⟨⟨Z768,Z4586,Z768,Z768⟩,⟨Z1755,Z5954,Z1755,Z1755⟩,⟨Z2645,Z6888,Z2645,Z2645⟩,⟨Z3716,Z7621,Z3716,Z3716⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z4852,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z2002 u55 55),Z6164,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2994,Z7072,Z2994,Z2994⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨Z141,Z4026,Z141,Z141⟩,⟨(R u32 Z1203 32),Z4936,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),(R Z6293 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3049,Z7101,Z3049,Z3049⟩⟩,⟨⟨Z334,Z4230,Z334,Z334⟩,⟨(R u32 Z1419 32),Z5240,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,Z6534,Z2231,Z2231⟩,⟨Z3324,Z7363,Z3324,Z3324⟩⟩,⟨⟨Z599,Z4431,Z599,Z599⟩,⟨(R u96 Z1599 96),Z5602,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),Z6784,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3525,(R (R Z7519 u82 82) u89 89),Z3525,Z3525⟩⟩,⟨⟨Z936,Z4658,Z936,Z936⟩,⟨(R (R Z1817 u67 67) u97 97),Z6030,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2680,Z6943,Z2680,Z2680⟩,⟨Z3826,(R Z7730 u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z186,Z4074,Z186,Z186⟩,⟨(R u96 Z1244 96),Z4985,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2079,(R Z6349 u82 82),Z2079,Z2079⟩,⟨(R Z3104 u108 108),Z7138,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z383,Z4278,Z383,Z383⟩,⟨(R u96 Z1458 96),Z5370,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6590,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3394,(R Z7401 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z650,Z4490,Z650,Z650⟩,⟨(R u96 Z1644 96),Z5703,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2479 112),Z6811,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3619,(R Z7550 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z993,Z4731,Z993,Z993⟩,⟨Z1850,Z6078,Z1850,Z1850⟩,⟨Z2840,(R Z6982 u89 89),Z2840,Z2840⟩,⟨Z3860,Z7784,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z255,Z4131,Z255,Z255⟩,⟨(R u10 Z1327 10),Z5075,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2144,(R Z6392 u82 82),Z2144,Z2144⟩,⟨Z3190,(R Z7296 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u10 Z475 10),Z4327,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5454,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u109 Z2340 109),Z6672,(R u109 Z2340 109),(R u109 Z2340 109)⟩,⟨Z3443,(R Z7438 u89 89),Z3443,Z3443⟩⟩,⟨⟨(R Z720 u74 74),Z4551,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5800,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2574 u82 82) u118 118),Z6849,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3660,Z7595,Z3660,Z3660⟩⟩,⟨⟨(R u21 Z1045 21),Z4770,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u101 Z1951 101),Z6130,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2965,Z7025,Z2965,Z2965⟩,Z3881⟩⟩,⟨⟨⟨Z292,Z4186,Z292,Z292⟩,⟨Z1380,Z5158,Z1380,Z1380⟩,⟨Z2199,Z6446,Z2199,Z2199⟩,⟨Z3264,Z7322,Z3264,Z3264⟩⟩,⟨⟨Z541,Z4374,Z541,Z541⟩,⟨(R u96 Z1558 96),Z5526,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),Z6741,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3491,Z7472,Z3491,Z3491⟩⟩,⟨⟨Z774,Z4598,Z774,Z774⟩,⟨(R Z1761 u97 97),Z5970,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6917,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3756,(R Z7691 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4903,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2010,(R Z6237 u82 82),Z2010,Z2010⟩,⟨Z2998,Z7079,Z2998,Z2998⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨Z161,Z4039,Z161,Z161⟩,⟨(R u32 Z1212 32),Z4946,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R Z6306 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3054,(R Z7119 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4243,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1426 32),Z5330,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,Z6547,Z2235,Z2235⟩,⟨Z3328,Z7369,Z3328,Z3328⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4443,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u96 Z1604 96),Z5649,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R Z6793 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3559,(R Z7524 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4678,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z6042,Z1822,Z1822⟩,⟨(R u54 Z2754 54),(R Z6949 u82 82),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3830,Z7738,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4086,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5002,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R (R Z2108 u9 9) u45 45) u57 57),(R (R Z6358 u82 82) u89 89),(R (R (R Z2108 u9 9) u45 45) u57 57),(R (R (R Z2108 u9 9) u45 45) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7144,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z392,Z4298,Z392,Z392⟩,⟨(R u21 Z1483 21),Z5380,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u109 (R u101 Z2326 101) 109),Z6600,(R u109 (R u101 Z2326 101) 109),(R u109 (R u101 Z2326 101) 109)⟩,⟨Z3412,(R Z7408 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u109 Z660 109),Z4510,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u96 Z1648 96),Z5714,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 (R Z2487 u108 108) 112),Z6817,(R u112 (R Z2487 u108 108) 112),(R u112 (R Z2487 u108 108) 112)⟩,⟨Z3635,(R Z7566 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z1010,Z4736,Z1010,Z1010⟩,⟨Z1860,Z6100,Z1860,Z1860⟩,⟨(R u119 Z2876 119),(R Z6989 u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3864,Z7821,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z262,Z4146,Z262,Z262⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5092,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2157,(R Z6408 u89 89),Z2157,Z2157⟩,⟨(R Z3208 u118 118),Z7304,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4338,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1522 32),Z5462,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),Z6712,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3452,Z7444,Z3452,Z3452⟩⟩,⟨⟨Z735,Z4562,Z735,Z735⟩,⟨(R Z1733 u50 50),Z5852,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u113 Z2605 113),Z6866,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3684,Z7602,Z3684,Z3684⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4778,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u101 Z1959 101),Z6135,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2973,Z7059,Z2973,Z2973⟩,Z3885⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4199,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1396,Z5192,Z1396,Z1396⟩,⟨Z2206,(R Z6498 u89 89),Z2206,Z2206⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7330,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z548,Z4386,Z548,Z548⟩,⟨Z1570,Z5540,Z1570,Z1570⟩,⟨(R u48 Z2406 48),Z6764,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3498,(R (R Z7490 u82 82) u89 89),Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4614,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,Z5978,Z1770,Z1770⟩,⟨Z2668,Z6922,Z2668,Z2668⟩,⟨Z3761,(R Z7698 u89 89),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4910,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z2016 101),(R Z6250 u89 89),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3009,(R (R Z7084 u82 82) u89 89),Z3009,Z3009⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u119 Z1181 119),Z4924,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2021,Z6270,Z2021,Z2021⟩,⟨Z3032,(R Z7092 u82 82),Z3032,Z3032⟩⟩,⟨⟨Z308,Z4214,Z308,Z308⟩,⟨(R Z1409 u89 89),Z5212,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2214,(R Z6512 u89 89),Z2214,Z2214⟩,⟨Z3317,(R Z7347 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z560 u67 67),Z4410,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1576 32),Z5576,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),Z6770,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3510,(R Z7498 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4634,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z6005,Z1796,Z1796⟩,⟨Z2673,Z6930,Z2673,Z2673⟩,⟨Z3771,(R Z7712 u89 89),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z178,Z4051,Z178,Z178⟩,⟨(R u96 Z1229 96),Z4962,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z6322,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3082,(R Z7127 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z354,Z4258,Z354,Z354⟩,⟨(R u96 Z1445 96),Z5352,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2240 u108 108),Z6564,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,Z7385,Z3352,Z3352⟩⟩,⟨⟨(R Z639 u9 9),Z4466,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1629 32),Z5669,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2469 48),(R Z6800 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3591,(R Z7532 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R Z983 u67 67),Z4710,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1839,Z6050,Z1839,Z1839⟩,⟨(R u119 Z2823 119),(R Z6958 u82 82),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3848,Z7753,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4110,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1309,Z5053,Z1309,Z1309⟩,⟨Z2119,(R Z6366 u82 82),Z2119,Z2119⟩,⟨(R u109 Z3141 109),Z7161,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z405,Z4311,Z405,Z405⟩,⟨Z1502,Z5414,Z1502,Z1502⟩,⟨(R u109 (R u101 Z2332 101) 109),Z6646,(R u109 (R u101 Z2332 101) 109),(R u109 (R u101 Z2332 101) 109)⟩,⟨Z3427,Z7414,Z3427,Z3427⟩⟩,⟨⟨Z680,Z4526,Z680,Z680⟩,⟨(R u96 Z1653 96),Z5775,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2512 113),(R Z6836 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R Z7585 u89 89),Z3644,Z3644⟩⟩,⟨⟨(R Z1036 u82 82),Z4745,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1870 u108 108),(R Z6114 u82 82),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2930 113),Z6998,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3871⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4158,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1369,Z5120,Z1369,Z1369⟩,⟨(R (R Z2184 u74 74) u108 108),Z6416,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R Z3235 u55 55),(R Z7310 u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z522,Z4355,Z522,Z522⟩,⟨(R u32 Z1533 32),Z5496,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),Z6732,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3462,Z7454,Z3462,Z3462⟩⟩,⟨⟨Z761,Z4578,Z761,Z761⟩,⟨Z1749,Z5870,Z1749,Z1749⟩,⟨(R u113 Z2616 113),Z6885,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3704,Z7616,Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1098 21),Z4828,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1998 u37 37) u55 55),Z6148,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z2991,(R Z7068 u82 82),Z2991,Z2991⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 Z1194 119),Z4930,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2035 48),Z6286,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3046,Z7097,Z3046,Z3046⟩⟩,⟨⟨Z316,Z4223,Z316,Z316⟩,⟨Z1413,Z5235,Z1413,Z1413⟩,⟨Z2228,(R Z6530 u89 89),Z2228,Z2228⟩,⟨Z3321,Z7353,Z3321,Z3321⟩⟩,⟨⟨Z565,Z4423,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5591,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 (R u109 Z2431 109) 112),Z6780,(R u112 (R u109 Z2431 109) 112),(R u112 (R u109 Z2431 109) 112)⟩,⟨Z3521,(R (R Z7513 u82 82) u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4646,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6024,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2677,Z6936,Z2677,Z2677⟩,⟨Z3810,(R Z7720 u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z182,Z4066,Z182,Z182⟩,⟨(R u96 Z1238 96),Z4980,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z6344,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3100,Z7134,Z3100,Z3100⟩⟩,⟨⟨Z378,Z4267,Z378,Z378⟩,⟨(R u96 Z1452 96),Z5360,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6576,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3384,Z7397,Z3384,Z3384⟩⟩,⟨⟨Z645,Z4478,Z645,Z645⟩,⟨(R u32 Z1639 32),Z5695,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2475 112),(R Z6807 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3616,(R Z7538 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z989,Z4719,Z989,Z989⟩,⟨Z1845,Z6066,Z1845,Z1845⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6964,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,⟨Z3855,Z7776,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z247,Z4123,Z247,Z247⟩,⟨(R u10 Z1315 10),Z5063,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u10 Z2140 10),(R Z6378 u82 82),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u54 Z3163 54),Z7172,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4319,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1515 u89 89),Z5448,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u109 Z2337 109),Z6664,(R u109 Z2337 109),(R u109 Z2337 109)⟩,⟨Z3436,(R Z7434 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z706,Z4542,Z706,Z706⟩,⟨(R u96 Z1657 96),Z5786,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2550 113),Z6841,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3652,Z7590,Z3652,Z3652⟩⟩,⟨⟨Z1040,Z4758,Z1040,Z1040⟩,⟨(R u54 Z1941 54),Z6120,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2958,Z7016,Z2958,Z2958⟩,Z3877⟩⟩,⟨⟨⟨Z288,Z4174,Z288,Z288⟩,⟨Z1374,Z5141,Z1374,Z1374⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨(R u119 Z3254 119),(R Z7317 u82 82),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4366,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5506,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 (R u109 Z2378 109) 112),(R Z6737 u89 89),(R u112 (R u109 Z2378 109) 112),(R u112 (R u109 Z2378 109) 112)⟩,⟨Z3467,Z7460,Z3467,Z3467⟩⟩,⟨⟨Z771,Z4587,Z771,Z771⟩,⟨Z1756,Z5955,Z1756,Z1756⟩,⟨Z2646,(R Z6890 u89 89),Z2646,Z2646⟩,⟨Z3719,Z7630,Z3719,Z3719⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z4859,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u101 Z2004 101),Z6166,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2995,Z7073,Z2995,Z2995⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨Z158,Z4027,Z158,Z158⟩,⟨(R u32 Z1206 32),Z4939,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),(R Z6294 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3050,Z7104,Z3050,Z3050⟩⟩,⟨⟨Z335,Z4231,Z335,Z335⟩,⟨(R u32 Z1420 32),Z5241,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,Z6535,Z2232,Z2232⟩,⟨Z3325,Z7364,Z3325,Z3325⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4434,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u96 Z1600 96),Z5618,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),Z6787,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3553,(R (R Z7520 u82 82) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z941,Z4666,Z941,Z941⟩,⟨Z1818,Z6032,Z1818,Z1818⟩,⟨(R u54 Z2748 54),Z6945,(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3827,(R Z7731 u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z187,Z4078,Z187,Z187⟩,⟨(R u96 Z1245 96),Z4988,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,(R Z6350 u82 82),Z2083,Z2083⟩,⟨Z3105,Z7139,Z3105,Z3105⟩⟩,⟨⟨Z386,Z4282,Z386,Z386⟩,⟨Z1463,Z5372,Z1463,Z1463⟩,⟨(R u48 Z2259 48),Z6594,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3395,(R Z7402 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u109 Z651 109),Z4498,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u96 Z1645 96),Z5704,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2480 112),Z6812,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3620,(R Z7551 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z995,Z4733,Z995,Z995⟩,⟨Z1854,Z6090,Z1854,Z1854⟩,⟨(R Z2865 u55 55),(R Z6983 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3861,Z7785,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z256,Z4134,Z256,Z256⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5078,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u10 Z2145 10),(R Z6396 u82 82),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3191,Z7297,Z3191,Z3191⟩⟩,⟨⟨(R u10 Z478 10),Z4330,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1519,Z5455,Z1519,Z1519⟩,⟨(R u109 (R u101 Z2341 101) 109),Z6702,(R u109 (R u101 Z2341 101) 109),(R u109 (R u101 Z2341 101) 109)⟩,⟨Z3445,(R Z7441 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z721,Z4554,Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5813,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6850,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3672,Z7596,Z3672,Z3672⟩⟩,⟨⟨(R u21 Z1050 21),Z4773,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u101 Z1954 101),Z6132,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7054 u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3882⟩⟩,⟨⟨⟨Z293,Z4190,Z293,Z293⟩,⟨Z1383,Z5163,Z1383,Z1383⟩,⟨Z2203,Z6448,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7323,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z542,Z4378,Z542,Z542⟩,⟨(R u96 Z1559 96),Z5529,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),Z6742,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3493,Z7473,Z3493,Z3493⟩⟩,⟨⟨Z775,Z4606,Z775,Z775⟩,⟨(R Z1762 u97 97),(R Z5973 u82 82),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2664,(R Z6918 u82 82),Z2664,Z2664⟩,⟨Z3758,(R Z7694 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4904,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u119 Z2013 119),(R Z6238 u82 82),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2999,Z7080,Z2999,Z2999⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4042,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),Z4953,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z6308 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,(R Z7121 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4246,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1431 32),Z5336,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2236 u108 108),Z6558,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3333,Z7377,Z3333,Z3333⟩⟩,⟨⟨Z618,Z4446,Z618,Z618⟩,⟨(R u96 Z1605 96),Z5652,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3560,(R Z7525 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4679,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1825,Z6044,Z1825,Z1825⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z6950 u82 82),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,⟨Z3831,Z7739,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4090,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5012,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u45 45) u57 57),(R (R Z6360 u82 82) u89 89),(R (R (R Z2109 u9 9) u45 45) u57 57),(R (R (R Z2109 u9 9) u45 45) u57 57)⟩,⟨(R (R (R Z3130 u45 45) u53 53) u57 57),Z7152,(R (R (R Z3130 u45 45) u53 53) u57 57),(R (R (R Z3130 u45 45) u53 53) u57 57)⟩⟩,⟨⟨Z398,Z4302,Z398,Z398⟩,⟨(R u21 Z1484 21),Z5381,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u109 Z2327 109),Z6630,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3417,(R Z7409 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u109 Z663 109),Z4514,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u96 Z1649 96),Z5718,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6829 u89 89),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3637,(R Z7578 u89 89),Z3637,Z3637⟩⟩,⟨⟨Z1011,Z4737,Z1011,Z1011⟩,⟨Z1863,Z6106,Z1863,Z1863⟩,⟨(R Z2892 u118 118),(R Z6990 u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3866,Z7822,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z263,Z4150,Z263,Z263⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5105,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2168,Z6410,Z2168,Z2168⟩,⟨(R Z3210 u118 118),Z7305,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4342,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1523 32),Z5464,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),(R Z6717 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3454,Z7446,Z3454,Z3454⟩⟩,⟨⟨Z739,Z4566,Z739,Z739⟩,⟨(R Z1734 u2 2),Z5857,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6871,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3688,Z7603,Z3688,Z3688⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4780,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1963,Z6136,Z1963,Z1963⟩,⟨Z2983,Z7061,Z2983,Z2983⟩,Z3886⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4202,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1405,Z5194,Z1405,Z1405⟩,⟨Z2208,(R Z6500 u89 89),Z2208,Z2208⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7331,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z550,Z4390,Z550,Z550⟩,⟨Z1572,Z5547,Z1572,Z1572⟩,⟨(R u48 Z2407 48),(R Z6765 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3500,(R Z7491 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4615,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1787 u3 3),(R Z5986 u89 89),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2669,Z6923,Z2669,Z2669⟩,⟨Z3763,(R Z7699 u89 89),Z3763,Z3763⟩⟩,⟨⟨Z1148,Z4911,Z1148,Z1148⟩,⟨(R u119 (R u101 Z2017 101) 119),(R Z6252 u89 89),(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨Z3018,(R Z7085 u82 82),Z3018,Z3018⟩,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32297 ok32297)
