import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s40944 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3490077) (lf 7748380190965030502422) (lf 2113546)) (node (lf 1026919682631073957) (lf 7526983236581629083676) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377215173) (lf 9372081016405773746266) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445732885817342951584) (lf 6051207670890045292552) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828891648401540) (lf 3457353) (lf 9224119724561060380708) (lf 918828891648401540)) (node (lf 7315234853) (lf 7379472335485979164702) (lf 7315234853) (lf 7315234853)) (node (lf 14027448463) (lf 141296773791758) (lf 14027448463) (lf 14027448463)) (node (lf 17114456239) (lf 1098955282677137420) (lf 17114456239) (lf 17114456239))) (node (node (lf 1237015) (lf 3424633) (lf 1099005860212736104) (lf 1237015)) (node (lf 16443220149) (lf 8855274917277769089064) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 1157516373765963798) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 1098956382188765198) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 51129237069837) (lf 9297996761853464100880) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107757) (lf 9371900852629469298742) (lf 8389107757) (lf 8389107757)) (node (lf 16846119067) (lf 1044942874347372612) (lf 16846119067) (lf 16846119067)) (node (lf 17114783935) (lf 82470620020756) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1188989885655154697) (lf 3309863) (lf 1044917584170647574) (lf 1188989885655154697)) (node (lf 126456052383911) (lf 7379481341585722294300) (lf 126456052383911) (lf 126456052383911)) (node (lf 5436416069) (lf 1157503178686709768) (lf 5436416069) (lf 5436416069)) (node (lf 2023655) (lf 7231862342004387381256) (lf 2023655) (lf 2023655))) (node (node (lf 9961593105864873598986) (lf 3424597) (lf 1125990074984267812) (lf 9961593105864873598986)) (node (lf 11142112670088899641358) (lf 6863008537417445982238) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448465) (lf 1157552657113350158) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 7748326142271943819276) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 3539325) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292327) (lf 7896026213243641315372) (lf 12819292327) (lf 12819292327)) (node (lf 103367511432038939215151126) (lf 1157516374034399258) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 7748326143371455447054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696870935) (lf 9372080975723843518480) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 9371864826031473524794) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 1108000967859552338) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 90167201529876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294652559497) (lf 3359023) (lf 7231871359099246788634) (lf 900812294652559497)) (node (lf 101716168335525) (lf 7896044218846057807900) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035209) (lf 88519813726216) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 945830695786921992) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361882121) (lf 3195235) (lf 9224416963235979001894) (lf 44531361882121)) (node (lf 3288670225) (lf 8043681222930297585694) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954121427) (lf 88521021014036) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664576213) (lf 747674511205515276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 972878685320454280) (lf 6641530507245635469328) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3825541145) (lf 9150404811357684154414) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 1157562553523453978) (lf 8120901717) (lf 8120901717)) (node (lf 13946306040904549089338) (lf 8560036925811680657422) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 7010483411371519295630) (lf 7379472332187444281368) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516153) (lf 9150539933640156676168) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 630578715964833800) (lf 14967070927) (lf 14967070927)) (node (lf 3178765) (lf 1044950569250865172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9887652997286160605194) (lf 3522881) (lf 9076743924857162055706) (lf 9887652997286160605194)) (node (lf 8560118009301034123400) (lf 9298113862040845713436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162573) (lf 1157515273583230988) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930564993069) (lf 6124958620587021942796) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 1098986069003436100) (lf 7674638256168252850312)) (node (lf 102266796671122) (lf 9298275992726942973982) (lf 102266796671122) (lf 102266796671122)) (node (lf 64327135043605) (lf 141302814277652) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 9003056020057410568204) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 7379454313390888255504) (lf 87421711769747) (lf 87421711769747)) (node (lf 67624193450011) (lf 9371864822732938641460) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398278171) (lf 882796797234806822) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792886373586534460) (lf 1044913186124136462) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681447624741) (lf 9298059816646293913624) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515697) (lf 9372026966613175435342) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 639585921125171208) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 6125012669280108625942) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 11074084997) (lf 3490079) (lf 9224119716864478986262) (lf 11074084997)) (node (lf 1368103) (lf 8043492070646436053020) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 9372081032898448162936) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 675614718144200712) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3457357) (lf 9002893903664964468772) (lf 1171471)) (node (lf 97318390243469) (lf 8043555122140730982430) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972559) (lf 1157509776159227918) (lf 14966972559) (lf 14966972559)) (node (lf 139654084542638) (lf 6051207673089068548108) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 47832447049751) (lf 3539321) (lf 9224480049914646020200) (lf 47832447049751)) (node (lf 1098981675520925860) (lf 9298059825442386935848) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7986683991) (lf 1044923634303172630) (lf 7986683991) (lf 7986683991)) (node (lf 2039929) (lf 6051207674188580175886) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 7896107262643771342864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 9298122883533751631926) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 1098986072023400516) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 738675003700232212) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110510650499205) (lf 3506473) (lf 1098960780235997206) (lf 110510650499205)) (node (lf 31338833174565) (lf 7822230220953321111580) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047094345) (lf 1157507576733286408) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 7748380183268449107976) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198828687) (lf 3539287) (lf 8560172046994641551398) (lf 113811198828687)) (node (lf 105015105872015) (lf 9371765731446508404766) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 141296774512654) (lf 16174948553) (lf 16174948553)) (node (lf 2023667) (lf 9076491715581447454732) (lf 2023667) (lf 2023667))) (node (node (lf 963870386419859607) (lf 3441023) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16577388711) (lf 9371864818334892130348) (lf 16577388711) (lf 16577388711)) (node (lf 122609976631447) (lf 945844442769276954) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979499) (lf 9076491716680959082510) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 52231030431771) (lf 7895909108658213191704) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 8043744288718243676218) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 1157560359734657128) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 882796790993436692) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1812062219) (lf 3359031) (lf 9002758790178584969242) (lf 1812062219)) (node (lf 101716168335497) (lf 9297996768450533867548) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044949476249731208) (lf 1157560353292206088) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579048063176) (lf 1044909887589253128) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 82209907429036952849072140) (lf 3342691) (lf 9076897053841562697766) (lf 82209907429036952849072140)) (node (lf 11879702697) (lf 8043708244528061857822) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 141298250317844) (lf 1744981) (lf 1744981)) (node (lf 136905641205941) (lf 7748515293456293724172) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639145) (lf 8855337970971087274030) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 1157532867380150308) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663513274) (lf 9224119712466432475150) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 8191210140627843072142) (lf 9150395792063801491480) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499761) (lf 9150548940839411433544) (lf 499761) (lf 499761)) (node (lf 17114587351) (lf 8559919828922833928200) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 1126015363751493652) (lf 3244303) (lf 3244303)))) (node (node (node (lf 86321394720901) (lf 3227973) (lf 9076843004048964386842) (lf 86321394720901)) (node (lf 7181033517) (lf 9150566931048665137180) (lf 7181033517) (lf 7181033517)) (node (lf 100344827939109294114897932) (lf 945844441829752844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 639588120148426764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 3178869) (lf 9224471022924181962820) (lf 14161207443)) (node (lf 133053390700690) (lf 7379481348182792060968) (lf 133053390700690) (lf 133053390700690)) (node (lf 134704738771155) (lf 134149076582420) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975031351) (lf 1107962482066817036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194820755) (lf 7822194185559232315408) (lf 120407194820755) (lf 120407194820755)) (node (lf 16845873339) (lf 9298113875234985246772) (lf 16845873339) (lf 16845873339)) (node (lf 67626341195803) (lf 1044926383820439590) (lf 67626341195803) (lf 67626341195803)) (node (lf 1153060609606779068) (lf 1098956382189486094) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 160532187676709) (lf 9298113859841822457880) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105521) (lf 9298140914424935563348) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 675614712372822024) (lf 1827025) (lf 1827025)) (node (lf 3408153) (lf 693636813235109910) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 13221798021) (lf 3227941) (lf 9002893895968383074326) (lf 13221798021)) (node (lf 161631833489447) (lf 9371657643955939688476) (lf 161631833489447) (lf 161631833489447)) (node (lf 1026937276696404100) (lf 88520753422358) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638241445) (lf 7231817306008113594376) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789811215) (lf 3539279) (lf 945846088949710884) (lf 43432789811215)) (node (lf 96768634421388) (lf 8043564129339985739806) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965261) (lf 1157516373229092878) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132188794928) (lf 8559964867118130970636) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 87421443301523) (lf 3277179) (lf 9224480056511715786868) (lf 87421443301523)) (node (lf 34638307581975) (lf 8855401018067335692328) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 1098966829831716886) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445950943320) (lf 8559964868217642598414) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121508719730829) (lf 9371846788543219826704) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091061) (lf 9298239977124063477814) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1107993269130674244) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 1044919782924828692) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92919001391241) (lf 3244331) (lf 6125057707475405668378) (lf 92919001391241)) (node (lf 57727112241161) (lf 6863008536317934354460) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028745) (lf 747672307484598280) (lf 7047028745) (lf 7047028745)) (node (lf 1621361844068098120) (lf 9076545756577952743432) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 927837191354318991) (lf 3375457) (lf 9224254833649393369126) (lf 927837191354318991)) (node (lf 855780697969049742) (lf 7822257243650597011486) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 50033618231379) (lf 1107974028549603342) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 7748371178268217606156) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 6346364587667236257808) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 9150548925446248644652) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 1157552657918656538) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732002875) (lf 7748371179367729233934) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 86440483642843358226989070) (lf 7379409281792660979736) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 17114325179) (lf 9150566947541339553850) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 141303753916524) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 1098969576328445972) (lf 3482023) (lf 3482023)))) (node (node (node (lf 15944059559947) (lf 3391803) (lf 8560172040397571784730) (lf 15944059559947)) (node (lf 101716168319113) (lf 7896107269240841109532) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698537165) (lf 1157503178955145228) (lf 14698537165) (lf 14698537165)) (node (lf 9150666052579047833768) (lf 1098953083654602760) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 97316511015053) (lf 3342697) (lf 945863681135755332) (lf 97316511015053)) (node (lf 11879686289) (lf 8043735266125826129950) (lf 11879686289) (lf 11879686289)) (node (lf 51132995625029) (lf 107762944606228) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664330421) (lf 9076680866765797359628) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 32437673615371) (lf 6346391609265000529936) (lf 32437673615371) (lf 32437673615371)) (node (lf 12416622745) (lf 9371909855430677545006) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 1157552658589745188) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 9002893891570336563214) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 7379535382582227583000) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 9298276015816687157320) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 639585915219591176) (lf 17114587295) (lf 17114587295)) (node (lf 3440913) (lf 1126027458379579412) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112710479126669) (lf 3162439) (lf 1125984577426128922) (lf 112710479126669)) (node (lf 1342130966965370924) (lf 9298275991627431346204) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13758931085) (lf 88520082161676) (lf 13758931085) (lf 13758931085)) (node (lf 13429788191944845393964) (lf 675616911396077580) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 29139004497941) (lf 3342709) (lf 9076843034835289964626) (lf 29139004497941)) (node (lf 64325524299813) (lf 7822230227550390878248) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704738771141) (lf 137449758998548) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672215) (lf 675618010907705358) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983952629915) (lf 6862999522521609830416) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124085) (lf 9372080995515052818484) (lf 4094124085) (lf 4094124085)) (node (lf 14832853203) (lf 141298385125414) (lf 14832853203) (lf 14832853203)) (node (lf 14093889002893577470014) (lf 9224470993237368012814) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 125905692598437) (lf 9372080980121890029592) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 9372081013107238862932) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 882780298318872584) (lf 1810641) (lf 1810641)) (node (lf 3522841) (lf 6125057705276382412822) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 40133852274697) (lf 3162407) (lf 945838392368316438) (lf 40133852274697)) (node (lf 127005875364007) (lf 7379454319987958022172) (lf 127005875364007) (lf 127005875364007)) (node (lf 21878128712) (lf 137449759055994) (lf 21878128712) (lf 21878128712)) (node (lf 1099005867796758692) (lf 9002704737087451774984) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 43433863536651) (lf 3277139) (lf 1044925280752042020) (lf 43433863536651)) (node (lf 1433647) (lf 7379508364282998194206) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 1157532865903755278) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 9224047653772882788364) (lf 16174948529) (lf 16174948529))) (node (node (lf 118208171548823) (lf 3416479) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639143) (lf 9298275998224501112872) (lf 12416639143) (lf 12416639143)) (node (lf 7986733143) (lf 1157562553255018518) (lf 7986733143) (lf 7986733143)) (node (lf 113643749955257345633878072) (lf 9224047654872394416142) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117414157133615939724) (lf 9150548910053085855760) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 8043681238323460374586) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 1157552661676752978) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 747687700647411732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 756688309946753156) (lf 3375405) (lf 738675008532152346) (lf 756688309946753156)) (node (lf 57727112224777) (lf 9371765730346996776988) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 945844441561317384) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 882780301003620360) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854093) (lf 3490145) (lf 9076743931454231822374) (lf 26939175854093)) (node (lf 7583703087) (lf 9150422816960100646942) (lf 7583703087) (lf 7583703087)) (node (lf 185823505596499) (lf 88520752545812) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727329169461) (lf 9076536751577721241612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507017) (lf 7895891089861657165840) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120639543) (lf 9298276000423524368428) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 1157559254988521498) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 9076536752677232869390) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550765582) (lf 9297870665461944008728) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 9372026955618059157562) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 1126034058066739316) (lf 8523604047) (lf 8523604047)) (node (lf 3178761) (lf 107759387836436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 24740957921293) (lf 3408193) (lf 9224254827052323602458) (lf 24740957921293)) (node (lf 6789194545579406164104) (lf 8043708243428550230044) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1786060) (lf 1157507577001721868) (lf 1786060) (lf 1786060)) (node (lf 1007723) (lf 639588114242846732) (lf 1007723) (lf 1007723))) (node (node (lf 114908697043081) (lf 3342701) (lf 1044942872938086468) (lf 114908697043081)) (node (lf 12550856885) (lf 9298140884738121613342) (lf 12550856885) (lf 12550856885)) (node (lf 46734814781461) (lf 141301337702420) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618382004) (lf 9002956940865608237068) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10404224882845128286218) (lf 7895918111459421437968) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1531963) (lf 9372080992216517935150) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 1157560355171254308) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 945833994321805326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319065) (lf 7896107267041817853976) (lf 1319065) (lf 1319065)) (node (lf 1548473) (lf 9371900864724097204300) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 6124958618387998687240) (lf 761945) (lf 761945)) (node (lf 3178773) (lf 1108019656671526932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 112711552835717) (lf 3293511) (lf 8560036937906308562980) (lf 112711552835717)) (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 1107974028415385612) (lf 6375989263) (lf 6375989263)) (node (lf 16174932143) (lf 882782497342128140) (lf 16174932143) (lf 16174932143))) (node (node (lf 1243022086335823893) (lf 3309943) (lf 1126015363751706706) (lf 1243022086335823893)) (node (lf 93091568025198314593222676) (lf 9150404808059149271080) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716114) (lf 738672804677034006) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 135805995245751) (lf 882783596853755918) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15944730714125) (lf 9371765723749927010320) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 9150485880549023481910) (lf 4094074925) (lf 4094074925)) (node (lf 16846151899) (lf 1157562554328760358) (lf 16846151899) (lf 16846151899)) (node (lf 17114816759) (lf 747680004065902612) (lf 17114816759) (lf 17114816759))) (node (node (lf 125906229502117) (lf 6641539521041959993372) (lf 125906229502117) (lf 125906229502117)) (node (lf 178126521466949) (lf 9372026971011221946454) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105561) (lf 1098953083653881864) (lf 2105561) (lf 2105561)) (node (lf 3375389) (lf 738672809508896790) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1204357) (lf 3359007) (lf 747680008763654166) (lf 1204357)) (node (lf 1026915284316102788) (lf 7600770212876601507868) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111478853765) (lf 9298276037806919712880) (lf 117111478853765) (lf 117111478853765)) (node (lf 2900074) (lf 6124994647185017716744) (lf 2900074) (lf 2900074))) (node (node (lf 918828892453732493) (lf 3490121) (lf 7748515306650433257508) (lf 918828892453732493)) (node (lf 7315234829) (lf 7527046288075924013086) (lf 7315234829) (lf 7315234829)) (node (lf 1827023) (lf 725162012908371982) (lf 1827023) (lf 1827023)) (node (lf 139654084739278) (lf 1107962482066096140) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 30238650343447) (lf 3449251) (lf 1108013059601694824) (lf 30238650343447)) (node (lf 16443154597) (lf 9150422822457658785832) (lf 16443154597) (lf 16443154597)) (node (lf 5973401683) (lf 882794047717539862) (lf 5973401683) (lf 5973401683)) (node (lf 9150697582724241866934) (lf 1107963581577723918) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 9371783738148436525072) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107741) (lf 8043744286519220420662) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 1157552660737228868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 1098960780235292692) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188989886728896521) (lf 3326247) (lf 9003056025554968707094) (lf 1188989886728896521)) (node (lf 126456052433063) (lf 8043564128240474112028) (lf 126456052433063) (lf 126456052433063)) (node (lf 5973286981) (lf 88519813005320) (lf 5973286981) (lf 5973286981)) (node (lf 1892519) (lf 7748371176069194350600) (lf 1892519) (lf 1892519))) (node (node (lf 96217938927759) (lf 3539285) (lf 9076897052742051069988) (lf 96217938927759)) (node (lf 97318524477583) (lf 7379517371482252951582) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 78072573599758) (lf 14027432137) (lf 14027432137)) (node (lf 2007283) (lf 8559982881516640485388) (lf 2007283) (lf 2007283))) (node (node (lf 819742003801809042) (lf 3359103) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292311) (lf 9371765739143089799212) (lf 12819292311) (lf 12819292311)) (node (lf 135804250415315) (lf 882794047985975322) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 8559982882616152113166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 52228882915351) (lf 5829873772398985314328) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 8043708259921224646714) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 1157560358258262098) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 1098968476816801812) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006739467) (lf 3506479) (lf 7748380193164053757978) (lf 1006739467)) (node (lf 92919941079177) (lf 8043618171436002656284) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 141296371859464) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803241) (lf 9002956938666584981512) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44533509398537) (lf 3228003) (lf 1098969576329019430) (lf 44533509398537)) (node (lf 7583703081) (lf 9150485867354883948574) (lf 7583703081) (lf 7583703081)) (node (lf 1089988771796639890) (lf 84671052595220) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664576181) (lf 9002758782482003574796) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 6862891436130552741904) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 8043618181331607306286) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 747687708901818404) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 747675610717143054) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8191075032088930599054) (lf 7379481339386699038744) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516145) (lf 9298113886230101524552) (lf 516145) (lf 516145)) (node (lf 17114587355) (lf 5682227753418909384712) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 115455969345556) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9887797112474236461066) (lf 3547567) (lf 9224317877447106904090) (lf 9887797112474236461066)) (node (lf 8560118009301034107016) (lf 9298122869240100470812) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 747686058225090572) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 7231763265011608305676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 1107993268392394820) (lf 7674638256168252833928)) (node (lf 133053390700724) (lf 9372080983420424912926) (lf 133053390700724) (lf 133053390700724)) (node (lf 102762089264516544363790356) (lf 10805411860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827109511255) (lf 9076842996352382992396) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102814874558611) (lf 7822176171160722800656) (lf 102814874558611) (lf 102814874558611)) (node (lf 8254873627) (lf 7896161325630509187124) (lf 8254873627) (lf 8254873627)) (node (lf 67626206978075) (lf 882796795087323174) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067245757) (lf 9003056021156922195982) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1315079681447624741) (lf 9371846792941266337816) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515681) (lf 9372081009808703979598) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 9002650693891923230728) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277079) (lf 7231817313704694988822) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 13221568645) (lf 3522847) (lf 7748515298953851863062) (lf 13221568645)) (node (lf 30239724216359) (lf 8855148809891132719132) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276964864197) (lf 141296371245064) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16242229476) (lf 9076473698983914684424) (lf 16242229476) (lf 16242229476))) (node (node (lf 17043571204107) (lf 3490125) (lf 9076680879959936892964) (lf 17043571204107)) (node (lf 103915460010125) (lf 9150359766565317345310) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 738678859104550926) (lf 5436465225) (lf 5436465225)) (node (lf 139653413453998) (lf 6124994649384040972300) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1252047977422454807) (lf 3187075) (lf 1108019656671527020) (lf 1252047977422454807)) (node (lf 1499191) (lf 9371846801737359360040) (lf 1499191) (lf 1499191)) (node (lf 5973401623) (lf 1157552657650221078) (lf 5973401623) (lf 5973401623)) (node (lf 66528440393833) (lf 6124994650483552600078) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280076) (lf 8043681215233716191248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 9371909859828724056118) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 1098986069875916868) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 747682203089190932) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001325701) (lf 3522857) (lf 1107967979624955926) (lf 92919001325701)) (node (lf 22542605918217) (lf 8043591149838238384156) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416009) (lf 725164211529007112) (lf 5436416009) (lf 5436416009)) (node (lf 66528037642281) (lf 8560036922513145774088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95668115996815) (lf 3359067) (lf 882796793678037030) (lf 95668115996815)) (node (lf 12819226791) (lf 7379535385880762466334) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 1098966829294845966) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 9224065668171392303116) (lf 16846315731) (lf 16846315731))) (node (node (lf 963870386419851410) (lf 3473791) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16577388695) (lf 7896161321232462676012) (lf 16577388695) (lf 16577388695)) (node (lf 135804116164759) (lf 945840592800858138) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 9224065669270903930894) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696838159) (lf 8043483061248158040088) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325111) (lf 9298122885732774887482) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 1126027460996972648) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 945847186716147732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122891) (lf 3506487) (lf 9076545766473557393434) (lf 122891)) (node (lf 128104447402121) (lf 9371783744745506291740) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296242312) (lf 1125988426656464904) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9150666052579048063144) (lf 9003056017858387312648) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 82209907429036952849072136) (lf 3178857) (lf 9224471006431507546150) (lf 82209907429036952849072136)) (node (lf 11879702673) (lf 8855364983772758523934) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 91270269943828) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641074869) (lf 8560172032700990390284) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 32437539397643) (lf 8855139796094808195088) (lf 32437539397643) (lf 32437539397643)) (node (lf 12416639129) (lf 9150485876150976970798) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 945846092506480676) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 7748515294555805351950) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1318945) (lf 9297969744653746339864) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 9150566955237920948296) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 630578721870413832) (lf 14967038111) (lf 14967038111)) (node (lf 3293455) (lf 127550597431316) (lf 3293455) (lf 3293455)))) (node (node (node (lf 95117487743109) (lf 3260741) (lf 9224416956638909235226) (lf 95117487743109)) (node (lf 7181017099) (lf 9298140883638609985564) (lf 7181017099) (lf 7181017099)) (node (lf 14027432133) (lf 1157540562351046668) (lf 14027432133) (lf 14027432133)) (node (lf 13429788193594314408012) (lf 9002650696090946486284) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1269907) (lf 3195253) (lf 9224480030123436720196) (lf 1269907)) (node (lf 1482805) (lf 8855220874082240544808) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 141303619682324) (lf 121510330785989) (lf 121510330785989)) (node (lf 1684415537923154006) (lf 1125976880844734476) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 120409073901723) (lf 8043555114444149587984) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 9371900851529957670964) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694811) (lf 1157552658723962918) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609204125884) (lf 1107963581578444814) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1315079681447624741) (lf 8043744270026546003992) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 9298239993616737894484) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 693629111150739464) (lf 2105567) (lf 2105567)) (node (lf 3424537) (lf 9002704744784033169430) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 882795696314450053) (lf 3260709) (lf 9076680872263355498518) (lf 882795696314450053)) (node (lf 161631833538599) (lf 6346436651858344083484) (lf 161631833538599) (lf 161631833538599)) (node (lf 1026937276964839556) (lf 88521021857818) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443547845) (lf 7748326140072920563720) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3162451) (lf 9002956954059747770404) (lf 43433863553039)) (node (lf 103365905588364) (lf 8855220868584682405918) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448785) (lf 882783596853862414) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161131920359472) (lf 675616917167456268) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 100615582834835) (lf 3342715) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 9150548923247225389096) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667603) (lf 1107974029086474262) (lf 7986667603) (lf 7986667603)) (node (lf 113643749955258445950943288) (lf 675618016679084046) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 846764701413228684) (lf 9371864802941729341456) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12684992669) (lf 9372026953419035902006) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1157560357318737988) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 1098962979258581012) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110511187435657) (lf 3260715) (lf 7231862351899992031258) (lf 110511187435657)) (node (lf 26940786647049) (lf 7379517370382741323804) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 747672313591545864) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551554600) (lf 9224119709167897591816) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113261375897743) (lf 3408225) (lf 8560235097389424853030) (lf 113261375897743)) (node (lf 3288719405) (lf 7896044219945569435678) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157846528083) (lf 1157560353694859278) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867093) (lf 8560027917512914272268) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210772) (lf 6862873421732043227152) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076653869361651826838) (lf 9298122878036193493036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270019068054) (lf 88521021685786) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727731871803) (lf 8560027918612425900046) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664234464075638292494) (lf 7895918115857467949080) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 9298140900131284402234) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 137449758998636) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 1107976775717404692) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42332338626571) (lf 3522875) (lf 882790196608270362) (lf 42332338626571)) (node (lf 128104447385737) (lf 8043681221830785957916) (lf 128104447385737) (lf 128104447385737)) (node (lf 14631420108) (lf 88520081440780) (lf 14631420108) (lf 14631420108)) (node (lf 9150666052578913616040) (lf 1107960283043561480) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 97316511015049) (lf 3178861) (lf 9002956971651933814852) (lf 97316511015049)) (node (lf 16174686381) (lf 8043744273325080887326) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045651) (lf 107760797122580) (lf 64327672045651) (lf 64327672045651)) (node (lf 134705544077493) (lf 9224254819355742208012) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 50029859659787) (lf 6862900443329807499280) (lf 50029859659787) (lf 50029859659787)) (node (lf 16711622837) (lf 9150666020136072118318) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 141298250907684) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 9076680867865308987406) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270353) (lf 8043618169236979400728) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 9372062992111659581512) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 5534662808028219293704) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 134148204101652) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112711552868493) (lf 3211591) (lf 9224480007033692536858) (lf 112711552868493)) (node (lf 1342130966160048138) (lf 9372080982320913285148) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14832738445) (lf 141296640294924) (lf 14832738445) (lf 14832738445)) (node (lf 17114734823) (lf 693631310173995020) (lf 17114734823) (lf 17114734823))) (node (node (lf 46731190542357) (lf 3211639) (lf 9224416987425234813010) (lf 46731190542357)) (node (lf 64324987297813) (lf 7379517376979811090472) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 141304022384660) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672183) (lf 693632409685622798) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983818403986) (lf 7379508356586416799760) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124077) (lf 7896044233139708969014) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 1157559255793827878) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 9224480000436622770190) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517145063557) (lf 6198817663272125448220) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463857270853) (lf 9298140915524447191126) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105565) (lf 945830694041583624) (lf 2105565) (lf 2105565)) (node (lf 3244315) (lf 7231862349700968775702) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 40134926016521) (lf 3211559) (lf 9002956946363166375958) (lf 40134926016521)) (node (lf 100067236446375) (lf 8043537106642709839900) (lf 100067236446375) (lf 100067236446375)) (node (lf 21878194248) (lf 725156514947497992) (lf 21878194248) (lf 21878194248)) (node (lf 1908967) (lf 9076491713382424199176) (lf 1908967) (lf 1908967))) (node (node (lf 43433863667727) (lf 3293523) (lf 9076843009546522525732) (lf 43433863667727)) (node (lf 3288719399) (lf 7822230222052832739358) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 945844441963970574) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011328954544) (lf 6051225687487578062860) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 118209782161559) (lf 3441021) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639127) (lf 9372062974519473537064) (lf 12416639127) (lf 12416639127)) (node (lf 6376054807) (lf 738678859909857306) (lf 6376054807) (lf 6376054807)) (node (lf 136905775554793) (lf 6051225688587089690638) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990895282853224588) (lf 9298140877041540218896) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341807) (lf 8855337977568157040698) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 115459526328402) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 882795691481792532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900803498022609028) (lf 3391789) (lf 9002749782979330211866) (lf 900803498022609028)) (node (lf 89464347826477860678582280) (lf 7379535384781250838556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455598217) (lf 1157540562082611208) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803301) (lf 9002893888271801679880) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44531361898509) (lf 3514795) (lf 1044926380263669798) (lf 44531361898509)) (node (lf 3288703017) (lf 9297996769550045495326) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 82472029306900) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768852) (lf 7231871351402665394188) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 828750302635278472) (lf 9297843639466133225488) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639465) (lf 9372080991117006307372) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 1107974029354909722) (lf 8120901719) (lf 8120901719)) (node (lf 13946306041455445885018) (lf 9224110705267177717774) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 87421577519247) (lf 6641584554839210524696) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 9371864833728054919240) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 1157562559563251828) (lf 6375989279) (lf 6375989279)) (node (lf 3211529) (lf 1098986069003108372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42333143965709) (lf 3440961) (lf 8560235090792355086362) (lf 42333143965709)) (node (lf 8560118009301034123428) (lf 7896161312436369653788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1786062) (lf 725164211797442572) (lf 1786062) (lf 1786062)) (node (lf 68727060930667) (lf 5534662810227242549260) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114910844559497) (lf 3285391) (lf 9003056050843736145988) (lf 114910844559497)) (node (lf 12282405011) (lf 9371927861033094037534) (lf 12282405011) (lf 12282405011)) (node (lf 64327135158293) (lf 127550328414228) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150688575524852891828) (lf 9076743917160580661260) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10404368998033204142090) (lf 8043492064049366286352) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 67624059232283) (lf 9371765743541136310324) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564270233) (lf 1125990077601628196) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 9002956941965119864846) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319057) (lf 8043681219631762702360) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 9372026965513663807564) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 7231763262812585050120) (lf 761937) (lf 761937)) (node (lf 3277077) (lf 1126034055449444372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 112711552966797) (lf 3342663) (lf 747687705345048612) (lf 112711552966797)) (node (lf 7315267629) (lf 8043537107742221467678) (lf 7315267629) (lf 7315267629)) (node (lf 1504253957957607438) (lf 1125988426924900364) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 17114652879) (lf 945832893064839180) (lf 17114652879) (lf 17114652879))) (node (node (lf 1243039678521868309) (lf 3342711) (lf 9076897078030818508882) (lf 1243039678521868309)) (node (lf 12416622757) (lf 9371765736944066543656) (lf 12416622757) (lf 12416622757)) (node (lf 1098997070630109380) (lf 738678859641421846) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310192311) (lf 945833992576466958) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 33537051025429) (lf 7379535378184181071888) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 9298059833138968330294) (lf 4094074909) (lf 4094074909)) (node (lf 14967070875) (lf 945863684692525124) (lf 14967070875) (lf 14967070875)) (node (lf 17114816735) (lf 882787994900283412) (lf 17114816735) (lf 17114816735))) (node (node (lf 125905692565637) (lf 6715326497336932417564) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 9298276023513268551766) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 1107960283042840584) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 9002749780780306956310) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1196164) (lf 3408159) (lf 9002758787979561713686) (lf 1196164)) (node (lf 1026919682362613892) (lf 7822131141761518780444) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377247941) (lf 9372063014101892137072) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 7231799291609604079624) (lf 1892581) (lf 1892581))) (node (node (lf 918828892453707908) (lf 3539273) (lf 8560172045895129923620) (lf 918828892453707908)) (node (lf 59926403915789) (lf 7600833264370896437278) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972559) (lf 1157507577135939598) (lf 14966972559) (lf 14966972559)) (node (lf 139654084739246) (lf 1125976880844013580) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 47830836387863) (lf 3473785) (lf 1126027458379612264) (lf 47830836387863)) (node (lf 134702591025317) (lf 7822320299542938452008) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254355) (lf 945844442500841494) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372063017957162926262) (lf 1125977980355641358) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 51131384569877) (lf 7527172381168909221904) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107381) (lf 8855401025763917086774) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 107762944933956) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 1107967979624251412) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989886728962057) (lf 3424553) (lf 9076843001849941131286) (lf 1188989886728962057)) (node (lf 1384489) (lf 6862999529118679597084) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 141296371138568) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 9002749773083725561864) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 3359063) (lf 9224480012531250675748) (lf 113810124972175)) (node (lf 11879702695) (lf 8043600158137004769310) (lf 11879702695) (lf 11879702695)) (node (lf 16174948557) (lf 88520216379406) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 693631315676971020) (lf 16846348531) (lf 16846348531))) (node (node (lf 963857191877664914) (lf 3383707) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16577454263) (lf 8043618180232095678508) (lf 16577454263) (lf 16577454263)) (node (lf 119311441748119) (lf 882790198017556506) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854496202495295672) (lf 693632415188598798) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636696870927) (lf 6862891440528599253016) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 7896161328929044070458) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 141302814310504) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 1107975676205760532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1812045835) (lf 3391797) (lf 8560036932408750424090) (lf 1812045835)) (node (lf 128104447402149) (lf 8855274910680699322396) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874766045380) (lf 1098966828892192776) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 132506789159081) (lf 9076743914961557405704) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82208726765350394861289480) (lf 3260771) (lf 1107976775717978150) (lf 82208726765350394861289480)) (node (lf 7583703057) (lf 8043699237328807100446) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970819895442) (lf 141297579147284) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104933028053) (lf 9076545758776975998988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 17044376608779) (lf 7379400270195359711248) (lf 17044376608779) (lf 17044376608779)) (node (lf 8120639513) (lf 9297996778346138517550) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 1157516374705487908) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 9002758783581515202574) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8191210140627843104918) (lf 7379508360984463310872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1056831) (lf 8043744296414825070664) (lf 1056831) (lf 1056831)) (node (lf 14967070879) (lf 6124949611188743929864) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 1098993765584617492) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9887797121270329483274) (lf 3178821) (lf 1044919783193903130) (lf 9887797121270329483274)) (node (lf 3959808045) (lf 9371909845535072895004) (lf 3959808045) (lf 3959808045)) (node (lf 12249052440094493409292) (lf 882794047046451212) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727060930605) (lf 7748272099076415275020) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403111059) (lf 3506545) (lf 1126007667170312260) (lf 10403111059)) (node (lf 133053122248850) (lf 7379472340983537303592) (lf 133053122248850) (lf 133053122248850)) (node (lf 102762974726248130400518164) (lf 17247862804) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511223) (lf 9224416948942327840780) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407060603027) (lf 9150341744470226436112) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751533025091610) (lf 8855392017465150701620) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195859) (lf 945847192018108454) (lf 67626341195859) (lf 67626341195859)) (node (lf 1153060609606975676) (lf 9076842997451894620174) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 160531650773029) (lf 9371864807339775852568) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105529) (lf 9150548947436481200212) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 9076437670186895654920) (lf 1827037) (lf 1827037)) (node (lf 3293463) (lf 7748326147769501958166) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 11074117765) (lf 3178789) (lf 8560172038198548529174) (lf 11074117765)) (node (lf 1324087980348211239) (lf 9150296715071022415900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 954875284611965060) (lf 88520216551438) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443580645) (lf 6051225685288554807304) (lf 16443580645) (lf 16443580645))) (node (node (lf 25839664226315) (lf 3359055) (lf 9224254832549881741348) (lf 25839664226315)) (node (lf 846773498580074636) (lf 6862972508620426952734) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465169) (lf 1157515273717448718) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 7231799293808627335180) (lf 1974385) (lf 1974385))) (node (node (lf 1252047979033067543) (lf 3219847) (lf 1126034055449444460) (lf 1252047979033067543)) (node (lf 31339772698647) (lf 9371864816135868874792) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376054867) (lf 88520753250326) (lf 6376054867) (lf 6376054867)) (node (lf 66528440393817) (lf 7231799294908138962958) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85837127663781805736230924) (lf 9150485859658302554128) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 9371927874227233570870) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1157559257807093828) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 882790193923571732) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187370117) (lf 3162411) (lf 1125982378402873366) (lf 110511187370117)) (node (lf 57727112241189) (lf 9150395794262824747036) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047159881) (lf 1157509775756574728) (lf 7047159881) (lf 7047159881)) (node (lf 62129453998121) (lf 747672312182259720) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113260302041231) (lf 3539291) (lf 9002893904764476096550) (lf 113260302041231)) (node (lf 11745419407) (lf 7527109338470707314718) (lf 11745419407) (lf 11745419407)) (node (lf 16174948497) (lf 1157559254183215118) (lf 16174948497) (lf 16174948497)) (node (lf 2056435) (lf 6125057699778824273932) (lf 2056435) (lf 2056435))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 8043744281021662281772) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568621101266) (lf 1157540563290570778) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827377979451) (lf 6125057700878335901710) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882882575) (lf 6346391613663047041048) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 9371909862027747311674) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 1157562558757945448) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 1044926379994693652) (lf 3416479) (lf 3416479)))) (node (node (node (lf 221195) (lf 3522871) (lf 9224119719063502241818) (lf 221195)) (node (lf 97318121808009) (lf 7527172387765978988572) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044953874766045320) (lf 1157562552315494408) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8855486620552901755048) (lf 9076842994153359736840) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 82209907429036952849055752) (lf 3211625) (lf 9224480013630762303526) (lf 82209907429036952849055752)) (node (lf 16174686383) (lf 9298086841542593069086) (lf 16174686383) (lf 16174686383)) (node (lf 64327403610195) (lf 141298384551956) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664461525) (lf 882782500026875916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50029725442059) (lf 9150287701274697891856) (lf 50029725442059) (lf 50029725442059)) (node (lf 16711622839) (lf 8855401021365870575662) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 1157540563961659428) (lf 14564384969) (lf 14564384969)) (node (lf 1135045111048782010) (lf 8560172033800502018062) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 270367) (lf 7379517368183718068248) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 9298239987019668127816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 9076428662987640897544) (lf 17114587343) (lf 17114587343)) (node (lf 3375377) (lf 1099005860212703252) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112709673787525) (lf 3293509) (lf 1098962979259252762) (lf 112709673787525)) (node (lf 7181033483) (lf 9371927859933582409756) (lf 7181033483) (lf 7181033483)) (node (lf 14027432077) (lf 1044923633632083980) (lf 14027432077) (lf 14027432077)) (node (lf 13429788193594314407980) (lf 9076437672385918910476) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161240211) (lf 3277173) (lf 1044950569519480914) (lf 14161240211)) (node (lf 64325255864357) (lf 9150368779262130241576) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206611) (lf 135250735710228) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684412239320891446) (lf 9224470992137856385036) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 837756402579759250) (lf 9297933711458680799248) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856923) (lf 9298239976024551850036) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357961242) (lf 91266713174049) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 1125977980356362254) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 9150548914451132366872) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 9372026969911710318676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 738665108095533064) (lf 1826977) (lf 1826977)) (node (lf 3473689) (lf 9076491721079005593622) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1122313) (lf 3309861) (lf 9224254824853300346902) (lf 1122313)) (node (lf 100617059377319) (lf 6641584557038233780252) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167328840) (lf 141302814277665) (lf 179226167328840) (lf 179226167328840)) (node (lf 16443547813) (lf 8559982879317617229832) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 3195219) (lf 9076743930354720194596) (lf 25840603750411)) (node (lf 103365704188044) (lf 9297942726354516951070) (lf 103365704188044) (lf 103365704188044)) (node (lf 7583965257) (lf 882794047180668942) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279994892218925104) (lf 9002686724887965515788) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 118207768879251) (lf 3375485) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437260579666835849238) (lf 9298239969427482083368) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5839151127) (lf 1157560354231730198) (lf 5839151127) (lf 5839151127)) (node (lf 113643749955258445950812216) (lf 9002686725987477143566) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990879889489084556) (lf 9298113855443775946768) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091053) (lf 9372062982216054931510) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 1126007669787672644) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 1107970178647539732) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261177481) (lf 3309867) (lf 7748371185964799000602) (lf 110512261177481)) (node (lf 57727649128485) (lf 7896026204447548293148) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166948361) (lf 882794046778015752) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621361843598065704) (lf 7748515291257270468616) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1187857) (lf 3440993) (lf 945847188461338662) (lf 1187857)) (node (lf 3288719401) (lf 8043618172535514284062) (lf 3288719401) (lf 3288719401)) (node (lf 185823237144659) (lf 1125988427059118094) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867061) (lf 738667311950757900) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107210760) (lf 7379382255796850196496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655861) (lf 9371909854331165917228) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101206) (lf 141297579819034) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69827243630683) (lf 738668411462385678) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 86441664369572614550798358) (lf 8043492068447412797464) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 9371927876426256826426) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 141304022384748) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 945863679390810132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143932939) (lf 3350935) (lf 9002893898167406329882) (lf 42333143932939)) (node (lf 128104984289417) (lf 8043699236229295472668) (lf 128104984289417) (lf 128104984289417)) (node (lf 14631420108) (lf 141296639574028) (lf 14631420108) (lf 14631420108)) (node (lf 8255283307) (lf 1125974681821478920) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697059465) (lf 3244397) (lf 9076743947946906239044) (lf 114908697059465)) (node (lf 11879653521) (lf 8855419026968287068190) (lf 11879653521) (lf 11879653521)) (node (lf 51132995624981) (lf 141300398063636) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618513108) (lf 8560235083095773691916) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50031738740763) (lf 7379409277394614468624) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416524441) (lf 9372026949020989390894) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 1157559255659610148) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084797) (lf 9224254820455253835790) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319071) (lf 7527172385566955733016) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 9372081006510169096264) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 5682236760618164142088) (lf 778329) (lf 778329)) (node (lf 3490065) (lf 135247849947156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 95118293049477) (lf 3227975) (lf 7231871364596804927524) (lf 95118293049477)) (node (lf 1342130966965354506) (lf 6346436652957855711262) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 990906280989720716) (lf 1098966829160628236) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114734799) (lf 738667307118788620) (lf 17114734799) (lf 17114734799))) (node (node (lf 46732801155093) (lf 3252619) (lf 1098993765584830546) (lf 46732801155093)) (node (lf 11363716799950966136868) (lf 7896026211044618059816) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9003002018649834406084) (lf 725164212468531222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775308983) (lf 738668406630416398) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983952621714) (lf 7822230214356251344912) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124061) (lf 8043618185729653817398) (lf 4094124061) (lf 4094124061)) (node (lf 16846135515) (lf 1157560355305472038) (lf 16846135515) (lf 16846135515)) (node (lf 14093889002893577273406) (lf 693636807732150292) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 125905424130181) (lf 6346391615862070296604) (lf 125905424130181) (lf 125905424130181)) (node (lf 178125984563269) (lf 9371927891819419615318) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810593) (lf 1044909887320129544) (lf 1810593) (lf 1810593)) (node (lf 3277083) (lf 7748371183765775745046) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 40134926082057) (lf 3227943) (lf 9076743922658138800150) (lf 40134926082057)) (node (lf 1035927981531660455) (lf 8043555121041219354652) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 21878194254) (lf 1157502079175065608) (lf 21878194254) (lf 21878194254)) (node (lf 16577798375) (lf 9224065665972369047560) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593097067841052682) (lf 3342675) (lf 1098968476817391652) (lf 9961593097067841052682)) (node (lf 4228243495) (lf 8043591150937750011934) (lf 4228243495) (lf 4228243495)) (node (lf 14027448521) (lf 1157540562485264398) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 6125012663782550487052) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488019) (lf 3473789) (lf 100615985488019) (lf 100615985488019)) (node (lf 16577405111) (lf 9372080988917983051816) (lf 16577405111) (lf 16577405111)) (node (lf 65427317907479) (lf 1157515274522755098) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775456441) (lf 6125012664882062114830) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302559) (lf 9371927853336512643088) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9150485882748046737466) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 141301337915474) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 945846087204503572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294115631236) (lf 3457325) (lf 9076536759274302636058) (lf 900812294115631236)) (node (lf 89464347826477860678565896) (lf 7600896313666168111132) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502109321) (lf 1044923633363648520) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899561) (lf 9076680864566774104072) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 26939175854089) (lf 3539297) (lf 9003056034351061729318) (lf 26939175854089)) (node (lf 3288702993) (lf 9371783745845017919518) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 141297310679060) (lf 118211795902611) (lf 118211795902611)) (node (lf 1675405039931916340) (lf 7748380185467472363532) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 972878685320454294) (lf 5829873768000938803216) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 3825639449) (lf 7379508373079091216430) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 1157560354500165658) (lf 5973401625) (lf 5973401625)) (node (lf 13946306041455445884986) (lf 7231871352502177021966) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 105014031999119) (lf 7379454317788934766616) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 8855365006862502707272) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 1126035157578367094) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 1107993268392067092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42334217707533) (lf 3473729) (lf 945840591391571994) (lf 42334217707533)) (node (lf 8560081976655523119240) (lf 8043735265026314502172) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 1157509776025010188) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 5682236762817187397644) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7674566190327676371080) (lf 3408241) (lf 9076843027138708570180) (lf 7674566190327676371080)) (node (lf 12550840467) (lf 9298239963929923944478) (lf 12550840467) (lf 12550840467)) (node (lf 64327672045637) (lf 127554154201108) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298262528114529304756) (lf 9224317869750525509644) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10404369013426366930954) (lf 8855148803294062952464) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341787) (lf 8043618184630142189620) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 1157562554194542628) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 9076743918260092289038) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351717) (lf 8855337958876459368472) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 9372062994310682837068) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 7748272096877392019464) (lf 1056861) (lf 1056861)) (node (lf 3293461) (lf 1126035154961088532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 774704907479523460) (lf 3375433) (lf 9002758795676143108132) (lf 774704907479523460)) (node (lf 4094009381) (lf 9150341752166807830558) (lf 4094009381) (lf 4094009381)) (node (lf 1712335) (lf 1157562552583929868) (lf 1712335) (lf 1712335)) (node (lf 17114652847) (lf 1044912086343385100) (lf 17114652847) (lf 17114652847))) (node (node (lf 1243039680132481045) (lf 3375481) (lf 9224471030620763357266) (lf 1243039680132481045)) (node (lf 16443187381) (lf 7379535391378320605224) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269653364932) (lf 1157515274254319638) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372063017957968363734) (lf 1044913185855012878) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 51129237069845) (lf 7822257235954015617040) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107765) (lf 9371846809433940754486) (lf 8389107765) (lf 8389107765)) (node (lf 16846119123) (lf 1157540566109143108) (lf 16846119123) (lf 16846119123)) (node (lf 17114816703) (lf 945838390622994452) (lf 17114816703) (lf 17114816703))) (node (node (lf 125906229436549) (lf 6862900449926877265948) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 9372081014206750490710) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105553) (lf 1125974681820758024) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 9076536757075279380502) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 9463472261) (lf 3440927) (lf 9076545764274534137878) (lf 9463472261)) (node (lf 1026919682631049348) (lf 7895918118056491204636) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747289221) (lf 9372081028500401651824) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 8559964864919107715080) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980976582788) (lf 3391821) (lf 882795694166409252) (lf 7527046286980976582788)) (node (lf 90673421238059478307602444) (lf 7895981169550786134046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695887) (lf 725164211931660302) (lf 1695887) (lf 1695887)) (node (lf 131956832059566) (lf 5682272791614206427148) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 47832447000599) (lf 3506553) (lf 9076897090125446414440) (lf 47832447000599)) (node (lf 134702859460773) (lf 7896107275837910876200) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587159) (lf 1157540563022135318) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372058511608756486326) (lf 5682272792713718054926) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127537679366701088780) (lf 7822320286348798918672) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 9150548930943806783542) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 141300398391364) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 1125982378402168852) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92918464454789) (lf 3457321) (lf 9224416954439885979670) (lf 92918464454789)) (node (lf 26940786663461) (lf 7379508363183486566428) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899512329) (lf 725162012505718792) (lf 4899512329) (lf 4899512329)) (node (lf 1908841) (lf 7231871349203642138632) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3424599) (lf 7748515307749944885286) (lf 113811198713999)) (node (lf 11879702671) (lf 9297978755151535980574) (lf 11879702671) (lf 11879702671)) (node (lf 14027432081) (lf 78073983500302) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 9002704739286475030540) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386017198226) (lf 3408255) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12282290327) (lf 7896125292435443646508) (lf 12282290327) (lf 12282290327)) (node (lf 135804250415255) (lf 945840589646340122) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 9002704740385986658318) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 7379400274593406222360) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 8043735281518988918842) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1157559260223012968) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 1125990074983677972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106507) (lf 3424565) (lf 747682207786909722) (lf 106507)) (node (lf 97318121824393) (lf 9150422815860589019164) (lf 97318121824393) (lf 97318121824393)) (node (lf 972891882211803272) (lf 1157559253780561928) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 136904835670185) (lf 9224317867551502254088) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907356971112272592904) (lf 3309923) (lf 1125991174495895590) (lf 82209907356971112272592904)) (node (lf 11879702701) (lf 9371864810638310735902) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954113170) (lf 90170758299668) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104933028021) (lf 9224119711366920847372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673631771) (lf 7822122127965194256400) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 9371783754641110941742) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 882795697723179044) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663513306) (lf 9076545759876487626766) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 8191210140627843104910) (lf 7822230218754297856024) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499769) (lf 8855401035659521736776) (lf 499769) (lf 499769)) (node (lf 14967038159) (lf 7748263089678137262088) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 1108000964973576212) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9887797121271134789642) (lf 3195205) (lf 9003056027753991962650) (lf 9887797121271134789642)) (node (lf 3154485259) (lf 8855419025868775440412) (lf 3154485259) (lf 3154485259)) (node (lf 12249124504285802504204) (lf 1157532865769537548) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129722466349) (lf 8559928838321111941132) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237139) (lf 3539313) (lf 9076897070334237114436) (lf 1237139)) (node (lf 133053390684306) (lf 7895981175048344272936) (lf 133053390684306) (lf 133053390684306)) (node (lf 119311307530437) (lf 134148203487252) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440148023) (lf 1098955282677858316) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073885339) (lf 6862963493724590800912) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 9150539922645040398388) (lf 12685107355) (lf 12685107355)) (node (lf 52232909905947) (lf 1157540564095877158) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345000124) (lf 9224416950041839468558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 160532187643941) (lf 9150539907251877609496) (lf 160532187643941) (lf 160532187643941)) (node (lf 1450145) (lf 9298122900026426048596) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 9224011622776840503304) (lf 1827033) (lf 1827033)) (node (lf 3326231) (lf 8559982887014198624278) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 13221601413) (lf 3195173) (lf 882787997585014806) (lf 13221601413)) (node (lf 161631296618535) (lf 9297870667660967264284) (lf 161631296618535) (lf 161631296618535)) (node (lf 1026932878649892996) (lf 10805583892) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241477) (lf 6125012661583527231496) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 3457359) (lf 8560235096289913225252) (lf 25840603766799)) (node (lf 103365905588388) (lf 7379481342685233922078) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436448841) (lf 747686058359308302) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161132188991536) (lf 7748308127873434304524) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1252047979033116695) (lf 3244411) (lf 1126035154961088620) (lf 1252047979033116695)) (node (lf 65424767508503) (lf 9298113868637915480104) (lf 65424767508503) (lf 65424767508503)) (node (lf 65427317907539) (lf 141297311383574) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393785) (lf 7748308128972945932302) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506572230797) (lf 9298059812248247402512) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058205) (lf 9150666024534118629430) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1107993271278157892) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 945840589646282772) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261111941) (lf 3195179) (lf 9224470997635414523926) (lf 110512261111941)) (node (lf 26940786663433) (lf 9297969746852769595420) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286921) (lf 738678858701897736) (lf 5973286921) (lf 5973286921)) (node (lf 66527500509225) (lf 9002758780282980319240) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113261375783055) (lf 3318163) (lf 9076680881059448520742) (lf 113261375783055)) (node (lf 12819226767) (lf 7600896314765679738910) (lf 12819226767) (lf 12819226767)) (node (lf 1728595) (lf 1107963581577830414) (lf 1728595) (lf 1728595)) (node (lf 1990867) (lf 7231862344203410636812) (lf 1990867) (lf 1990867))) (node (node (lf 13745439023113) (lf 3539327) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 8855401020266358947884) (lf 135802505322647) (lf 135802505322647)) (node (lf 999917878962176150) (lf 1044923634571608090) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727732002907) (lf 7231862345302922264590) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 52231030431767) (lf 6862900447727854010392) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325087) (lf 8855419042361449857082) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 141303619682412) (lf 8523604059) (lf 8523604059)) (node (lf 3449251) (lf 91266713174036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 3359035) (lf 7748515301152875118618) (lf 1155085)) (node (lf 128104984289445) (lf 7822320292945868685340) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 725157614727577612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150634525732254580904) (lf 9224416946743304585224) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79724190736521) (lf 3309929) (lf 8560235113882099269700) (lf 79724190736521)) (node (lf 11879686313) (lf 7896161313535881281566) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369429) (lf 107756703195156) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 9002893890470824935436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 50031738724379) (lf 9297861653864642740240) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622761) (lf 9150548926545760272430) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 1044925284308811812) (lf 16711885015) (lf 16711885015)) (node (lf 1144052310303523002) (lf 882783599538503694) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 270365) (lf 9371765728147973521432) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 9372026963314640552008) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 9224002615577585745928) (lf 14966972575) (lf 14966972575)) (node (lf 3408145) (lf 1108013059601661972) (lf 3408145) (lf 3408145)))) (node (node (node (lf 95118293082253) (lf 3342661) (lf 1107970178648211482) (lf 95118293082253)) (node (lf 1342104577880981514) (lf 9372026939125384740892) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14832738501) (lf 1157552656979132428) (lf 14832738501) (lf 14832738501)) (node (lf 13429734148749316948012) (lf 9224011624975863758860) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1728659) (lf 3309941) (lf 9003056058540317540434) (lf 1728659)) (node (lf 64325255864341) (lf 7379508369780556333096) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 141303753916436) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537855774774) (lf 9224479999337111142412) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 981871590655615122) (lf 7379481334988652527632) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1126004373065261210) (lf 9372026952319524274228) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12765696389844770185242) (lf 91268123033638) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 14093889002893577470046) (lf 9076897040647423164430) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 95119098552453) (lf 9372026936926361485336) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 9298276022413756923988) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 747672307484491784) (lf 1810649) (lf 1810649)) (node (lf 3490073) (lf 9224065673668950442006) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 22541666230281) (lf 3326245) (lf 8560235088593331830806) (lf 22541666230281)) (node (lf 127005875314855) (lf 6862945485923151052828) (lf 127005875314855) (lf 127005875314855)) (node (lf 179226167328840) (lf 17247862817) (lf 179226167328840) (lf 179226167328840)) (node (lf 15369543845) (lf 693629116653715464) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 3227987) (lf 9224317882944665042980) (lf 43432789794827)) (node (lf 846773498580074636) (lf 6862999530218191224862) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416017) (lf 882783600947789838) (lf 5436416017) (lf 5436416017)) (node (lf 16175145169) (lf 9076473701182937939980) (lf 16175145169) (lf 16175145169))) (node (node (lf 100615985504407) (lf 3391869) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544570728470) (lf 9372026945722454507560) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65426781003799) (lf 1125988427595989014) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 9076473702282449567758) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282853224602) (lf 8043744265628499492880) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091037) (lf 9372080996614564446262) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1157562556342026308) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1125984577425457172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261243017) (lf 3326251) (lf 8560027925209495666714) (lf 110512261243017)) (node (lf 57728185999397) (lf 8043600157037493141532) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1157532865501102088) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 8560172030501967134728) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9346855575561) (lf 3473761) (lf 9002956955159259398182) (lf 9346855575561)) (node (lf 3288719377) (lf 8855274911780210950174) (lf 3288719377) (lf 3288719377)) (node (lf 185823505580115) (lf 1157562552718147598) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528305913909) (lf 9002749775282748817420) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107194376) (lf 7822104113566684741648) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 9372026947921477763116) (lf 3825655833) (lf 3825655833)) (node (lf 1108007568553951382) (lf 1098966830100152346) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69827243630651) (lf 9002749776382260445198) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 86441664369572614550798350) (lf 8855148807692109463576) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 9150666026733141884986) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 1157560360539963508) (lf 6376054815) (lf 6376054815)) (node (lf 3383707) (lf 1044942872669356052) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217674763) (lf 3375425) (lf 9076680874462378754074) (lf 42334217674763)) (node (lf 128105521160329) (lf 9371864809538799108124) (lf 128105521160329) (lf 128105521160329)) (node (lf 1687756) (lf 725162012774154252) (lf 1687756) (lf 1687756)) (node (lf 893035) (lf 9076897037348888281096) (lf 893035) (lf 893035))) (node (node (lf 97316510998665) (lf 3309933) (lf 9224317900536851087428) (lf 97316510998665)) (node (lf 16174686377) (lf 9150566932148176764958) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 115459526115348) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 945832894810177548) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50031738707979) (lf 7526983229984559317008) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622825) (lf 9372062977818008420398) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1107975679092113444) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019261) (lf 8560235084195285319694) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319069) (lf 7822320290746845429784) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 9298113888429124780108) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 6051171642093026263048) (lf 778321) (lf 778321)) (node (lf 3522833) (lf 137447141638164) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112710479093893) (lf 3260743) (lf 7748380198661611896868) (lf 112710479093893)) (node (lf 1342130966965370890) (lf 6862945487022662680606) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 1695823) (lf 1157559254048997388) (lf 1695823) (lf 1695823)) (node (lf 17114734767) (lf 747674506507747340) (lf 17114734767) (lf 17114734767))) (node (node (lf 46732801187861) (lf 3277175) (lf 1108000964973789266) (lf 46732801187861)) (node (lf 11363716799950966136852) (lf 8855256902879259574312) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 990910679573217476) (lf 1157509776696098838) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204310421719) (lf 747675606019375118) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286173) (lf 7379517363785671557136) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 8855337975369133785142) (lf 8389107771) (lf 8389107771)) (node (lf 14967070931) (lf 1125991177113255974) (lf 14967070931) (lf 14967070931)) (node (lf 14093889002893308837950) (lf 738672804676943892) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 99517413499013) (lf 6420178592157042720796) (lf 99517413499013) (lf 99517413499013)) (node (lf 178126521434181) (lf 9150666042126304673878) (lf 178126521434181) (lf 178126521434181)) (node (lf 1777873) (lf 74774038609928) (lf 1777873) (lf 1777873)) (node (lf 3293467) (lf 8560027923010472411158) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1188972293469110281) (lf 3260711) (lf 9224317875248083648534) (lf 1188972293469110281)) (node (lf 126455515512999) (lf 6862972507520915324956) (lf 126455515512999) (lf 126455515512999)) (node (lf 1646665) (lf 725157614459142152) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 6125057697579801018376) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593105863934074890) (lf 3391829) (lf 1107975676206350372) (lf 9961593105863934074890)) (node (lf 3154436111) (lf 8855247890182446678046) (lf 3154436111) (lf 3154436111)) (node (lf 16174948559) (lf 1044923633766301710) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 7231817308207136849932) (lf 16846332147) (lf 16846332147))) (node (node (lf 118208171532435) (lf 3506557) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 7822230229749414133804) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667543) (lf 747686059164614682) (lf 7986667543) (lf 7986667543)) (node (lf 9445854497302812360920) (lf 7231817309306648477710) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 17044242358287) (lf 9372026932528314974224) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 8043699252721969889338) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 1157559258746617938) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 1044925280483049492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294652502148) (lf 3506477) (lf 9224110711864247484442) (lf 900812294652502148)) (node (lf 97318121824421) (lf 7822257242551085383708) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595131529) (lf 1157552656710696968) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 8560235080896750436360) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898505) (lf 3162467) (lf 9076843010646034153510) (lf 44531361898505)) (node (lf 7583703085) (lf 7896107270340352737310) (lf 7583703085) (lf 7583703085)) (node (lf 120410819158163) (lf 84664610144276) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675407238955171892) (lf 8560036924712169029644) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7969822190145161576584) (lf 6346382602065745772560) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639541) (lf 7896026214343152943150) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 1125988427864424474) (lf 5973385289) (lf 5973385289)) (node (lf 13946297033705294348346) (lf 7748380186566983991310) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 122606218043535) (lf 7822176175558769311768) (lf 122606218043535) (lf 122606218043535)) (node (lf 516157) (lf 8855392028460266979400) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 5239505895649074839560) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 1126007667169984532) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217805837) (lf 3506497) (lf 9002956948562189631514) (lf 42334217805837)) (node (lf 8560118005452542083208) (lf 9150539909450900865052) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388872717) (lf 738678858970333196) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 6051171644292049518604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 9224416979728653418564) (lf 7674638256168252850316)) (node (lf 12550856851) (lf 9372026940224896368670) (lf 12550856851) (lf 12550856851)) (node (lf 64327672045589) (lf 127552006717460) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040562678857908) (lf 1044912086612508684) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404369013426501148682) (lf 9297870661063897497616) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8254906427) (lf 7822320306140008218676) (lf 8254906427) (lf 8254906427)) (node (lf 67626206978131) (lf 882796790993436705) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672121417788) (lf 9224317870850037137422) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078370853) (lf 9150485864056349065240) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105533) (lf 9372081008709192351820) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 8559928836122088685576) (lf 729169) (lf 729169)) (node (lf 3326229) (lf 6051225692985136201750) (lf 3326229) (lf 3326229)))) (node (node (node (lf 918820095555379332) (lf 3424585) (lf 9076545771971115532324) (lf 918820095555379332)) (node (lf 3020201997) (lf 6862963501421172195358) (lf 3020201997) (lf 3020201997)) (node (lf 14027448463) (lf 88520215658510) (lf 14027448463) (lf 14027448463)) (node (lf 15503843503) (lf 76973061865484) (lf 15503843503) (lf 15503843503))) (node (node (lf 1243039680132513813) (lf 3408249) (lf 9224480037820018114642) (lf 1243039680132513813)) (node (lf 12685058213) (lf 8043618178033072422952) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269854716100) (lf 747686058896179222) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372063017957968363702) (lf 78072573493262) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 33537051025421) (lf 8043618164838932889616) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 9371864823832450269238) (lf 4094009373) (lf 4094009373)) (node (lf 14698569883) (lf 1044942876494856260) (lf 14698569883) (lf 14698569883)) (node (lf 17114783967) (lf 1044917583901540372) (lf 17114783967) (lf 17114783967))) (node (node (lf 810742502202318980) (lf 7379409283991684235292) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 112713432342661) (lf 9372026973210245202010) (lf 112713432342661) (lf 112713432342661)) (node (lf 1712289) (lf 5682272789415183171592) (lf 1712289) (lf 1712289)) (node (lf 3473693) (lf 9224110709665224228886) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p40944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x273a92fc5fd07d60fa403980e2a4bb21bc8bf81e883c335446c1881703c1496e40a9259915e21b28d7d25916b5205e40b91af07f134e63c8878f172e1e4c5ca8b810d6634e48b1525983da0c2292bc7b50fe133be677870b19c149561fa92538c062194928c90b117d4936639827f1aa5458e3c783df0be60fac0cd8a3919d649348b180049a7331dc3c7924f1a7228e2927c5f307d60f7c0cd4d3981d634e40bc8ceaa2c71e3c2fc83eb07ca458c0048b81028203cc4e7524d98ee1e3c1f483df1aaa0a3413f8b22a4971ab41b680eb05d14926303914ca48f18548aac6a322a9491625c87a38002226446d87a2a4871884341524186da05b291fc1bb02dd48f68958896a47717f42fc800f000e113a3cbc001004a1ee43cb523990321ee648587b8a46f45bc109523580d2066a8d3c823234e106a919c0ed000948c617981e8a45f1e3c2e68600a45b1e2c29d85ab0bc548ae1e687172402216a90cc4a3243148a63c78684a44f0f5c2f581c682c7058c002522583ae065a911c5e30ee6248c4585221871e487e0eb8165032d48560eb859f242948760eb838907560fb290dc2c7052548661fd8446a42f21cc20d52158b821802909c55309f1484624e85c119921804228855308251a6e3ca84a90d35319e6328c6707d9483e2f585ed07d948363ca869a999316642cd8412998f332466383eca41721641e651218c064484139520985ce1abc35184f8a3fb47f41e6470583da098a380c7010c121c12903c6a905cd481635286fca4071ed445e52018f5e24020ccc1d70b5201ec0cc51ff9232227a45cc7b31172178a41fc5930cd20a1c234883f111722ec44551fd90ae248e49289228fc324343f051fb923221123f9c8f50fe535266a48d4707d947e63078410a3ef0dac356832105c547d61b5832123e71ab417451f18c8e1c928f7cc6118be0fb28f6c2cf071a47ae0f6828ca3d3356c6ae83eca3cf076409f85f907d947960c682f90ffa211e4818846a3c71a9430551e190020a1c3d9883e8277076409d4ccb999633341f651df8b4e1daa8eec6ad0c1504fe0ec813ea3b70eb41b741c183aa0ebc0e051d98c42182a40ec81d0a2323d43e445078a22141c2f151d78ef21884383484f924a213a8eac0ef1f391dde3c38776a3a71e242cb83cd031a21648e8c9190ff5473e3c68693079a2384471885ca39b1e243c6866ca397246446e51c9912e471e47a890ea38b185430551c38d52182a452c925114947063548702911b249444648d39216234a8dfd16f041d46f64608602a37703bc73d51b98c421c0a8d9c81f0fc7236c3f14d3d8be617ac07780eb0b0534d62fe85f3000a002c68ec00708e930b62b5919096070fa41ef8011001e0a5a580c7950f262c0c57e862916011e6e10487950f1e0fa41eb879b0d061a1424382b08f3b22bc43c479b8f221e3c35687490c0a186c3cd8d311a6a1e741128231045a30b468e8009040a0b740024d358cae34d23cec6210f3634f43c8878f0d5a1d1c3ca857d1a5a144c8dc882f0f3a206c439820f236610728dcc6210f3634f43c8878f0d5a1d1c2be8d2d0a261d241ac855d0f2a46dc64484870d120a6410787ab904612e43d5889ca36f012c14f8276a3670a6423b8688a363033c0565193a2b62062624c00d00091e6e30d86210c0a1e443c786ad0e920d643a3855d0bf217ac2be852d236246cc3cd85130972225444b879d0f42206c43987f30426083c20d830b06261e7c68580e7025601340ce815e8f3f1e543c991928f3715748d983591b520134000879b0f3e1e743d0881b106209bc1078279189146d63d58836a3671e543c782990d1211dc2439191053e32ca8d8c7910f1e1ab43a3857d0e920d643ca804d23620a6414f8689090e32728d8d12d0cae36728d7c7ab10dd46b68a48834a3571eac41151a9904610748d3c7ab10f546963ce887308391f1e48687c698930894118822d189235648d1c009040546863ca87930c92192c20f8225233f10648cec20f233721e44578820a333186c32451978f4600028cac00b00092e3e3ca87930c5a18bc5c751938c5a18bc5fb51918a26463e20e918d8972462e439890d112946261fc918790ca1e648c2c7970001460e41881e50f4220428c0c4d722e545fe3d58816a2fb003c2388412a2f70fa41ef800f08e20a3c0425179a2b620b28bbd15111254506000914103d11f6648587d8a2eb01140bc815c913722bc44d48c5918a180a8b9c603096e2316462917191b622628b7c60310362434460516d9b6e135c6c9516b845a08428b4c00f0009459e07a8ceaa2cb18143ca87930bfa17e42238652a2c717e42f9801109fd45860bc80fea2bf1e7440d8210a2bb2314301515b921620323e0c90b0f81456647a879ea2af448c13a4b578dd22d5a8aac7930f220c0c36b51538f3e00028a8c90b10c9453e06780aea29b03bc1745137a26e206a8a5c603118e45263d387a50001451e0738004a28b079c8a1c001228320344858796a27f05e4033513d809a09da89dc41d227321cc89bc79d226b1e6c00051338c061074898c8c1225f2434439512d8c06448413b512b91ea20c288ec04d223a09da894c7a1224f230c30151258dfa0cac29751238c06448641888f51185447e0268000a23b084c88dc82f2233243440d51178652445631286fea2271254161862d0d25) (ReplayFast.packedGroup 6 0xfa41ef8d3983da0a3a554c04f0f1e1e545c98793172a0ff45be86290a8a12543c283450e3224043d78aa903a21f4451c806f12f20b140664aa9809e1e3c3ca8b930f262e541fe8b7d0c5215143c88b970f0a49a4554866312f201cc5bf4b818bf20fac1f2926083c31ac434784c90f1e1e545c98793172a0ff45be86290a8a1e445cb85fd0be63694332866316462dfc5c08475009e01cc03d897914722aa41a1833f15f62d6c0f681e097031e3c3ca8b930f222e5c3c98b9507fa2df43148da50cc62dfc238878f0f2a2e4c3c98b9507fa2df43148791172e36943328b2307d20f7c149468f8f1e1e545c98793172a0ff45be86290f222e5c5c086b30d1e46bc001800f1606458c5918d390cca36928d7c41123f2184c6d3468f8f221e3c5cb8793172a2e04359879517260ff45be86290bfa17cc1f283df0d1e2dfc23a804f24c634e46d78665164601cc03d8979147249ac1a1833f235e2bea931c5f30bfa1e3c3c88b970f2a2e4c1fe8b7d0d1e2dfc23a804f0f262e5431485f907d60f946d28665164601cc03c807b12f228e49358345139e498600280e7027934e63ca87930f22183436a86090c911a3e33183f11b0d11a63c987910c2649e21fec5fd07fa00542fc844d0c4e49841f7878f0f2a2e4c3478b7f09221e445cb86630b261e4c5ca878507ca0f7c69c804f08d2221c44487ad0f62237448e869507920afc161876116462bec35886b5235d34e63c7868f16fe0ff400a85fd07d60fa40718d3912f149861fe80150bf217f4223468f87fa00543ca87930bfa17e42f9868f24c20fec22791650c96183427f52618f1e1e545c9868f15f60ff400a8791172e17e41f583e524c219949318b22a4c31e443c78b970f262e545c086b30f2a2e4c3478afb0c5636946d7860d24f51a3e1fe80150f1e17f42fc85f307d60f941ef868f24c2189c22783fb07fe2e046728141139e03cc0978a391a1e065c93bc0e50009498634792611b5e369431f927724f71e4c3c892798d461b5293bc68f1b4a18fc31c92611b5e17e42f983fb09ee49d6350860aa4c31e3c3c98b950f222e5c2fc85f30d621acc5c083fb09fd1a3e1fe80150f1e1e545c98791172e17f42fc85f30cca4a1c591925f12f21a3c23a844f009e01ec3138a3924d62e04930927b155149861fe80150f1e1e4c5ca85f907d60f942a4926095531e443c78b970706165c3ca8b9309320b140e98793172a1e141f58aa8a4d71e443c78b970706165c3ca8b9309320b140e98793172a1e141f586b30a822aa638c88ff12021eb43d787fb0fa222d40c580c90bc6050c0d38089244e2aa2347c78f0f2a2e4c3c88b970cca2c8c94383fd002a1e4c5ca87850bf217cc1f583e507be0fbc1fd8b810d6615042c7868f0c4e1c6447f87ad113e13940a089cf01e649aa347c3fd002a17f42fc844c87fb1e3c3c98b950f2a2e4c3c88b970bfa17e41f483e50d1e189c3158afb07fa310c22782630cca198c30b8b2316fe07b41fd8b5b0dbe1ad462343fd8f1e1e545c98793172a1a3c3158afb0f222e5c93c8037006a273c4bc81d109320ff45bf85930cc634e402780cd0f9e47ae3d6888708cd34e63c7879517261e445cb866318e6016c93b43fd8f1e1e545c98793172a1a3c3158afb006a25e401b89cf005e49fc93c85fd0be649d423a83fb07fa47ac69c8b2300b249de9278a389a731e3c3ca8b930f262e543158afb0f220fa41ef82971a7207b436f51eb8f221e3c5cb8793172a2e04359879517260fa41ef8c7318ee199436f91eb164549d63c78795172612643c98b950a9207442f983eb07be013c06687cf0fa21f4c3d687af0f621fec3f5885d116e04d40d78a3924e7065c5c5c0eb000906be08087910f1e2e5c3c285eb07d60f5c2cb83830bc6062c1e681af02860714554468f8f1e1e4c5ca879517261e445cb85fd0bf217cc34786650cc62c8c5bf928724fa49d423a804f00e601ec4bc8a3903a60b142cb838324de1f3c3d687fb0316063493984f70a7615245c589cf097a34d493b52878f1e1e4c5ca85f907d60f941a2927f24c149f63c78793172a2e042a08791172e1acc3ca8b930d1e198c5bf866516461e141f483df0e3224043d787d124fa30fc92f8c4712f2183416286df0daa49bc304829703da192a93ec78f0f262e545c085410f222e5c35987850e3224143d8882712021ebc3e8879517261a3c3318b7f0cca2c8c2fe85f307d20f7c93c926f08ea0a5c1fe843f03ba369c11e86df03da2bea937c04f00e625e40e9926e8d1f1e3c3c98b950f2a2e4c3c88b970f0a310c93c868f11be1ebc480927f24fa2e0435985410e3149f63c78793172a310c93f8da5087e361c20f84c924fa14ec942c41b25070fdc940d15110e149fe1a1834515f600dc4e7527d9886369421f878f0f2a2e4c93c868f11be1ebc4808793172a1e142fc85f30e3249ee35884fe8d1f1e3c3ca8b930f0a1a3a93cc2c3058a2bec01a8978a4ef17e41f583e5028149d63c7879517261e445cb83fb16fe198c621843f1b4949ce0a1878f0f262e543ca8b930f222e5c3c285fd0bf217cc1f583df09fe065c3588a390e3249a40bc89010cca198c3d78b2316fe1f4423a807312f249c6162926f89320332936c37d0ec149ae51c807b033549a61c185970e321d84933c8ff24cb246448b5263a4be25e400b92618282)) (q (ReplayFast.packedGroup 6 0xa1c34a8d8711be0fd43d7886d12021e9c38c88150d6a079a3e7c3e902c21e3c3c88bdf0f2a2f6c1ef82971652199492647a1802a1e3c2fe85f907d60fa41f287a101c649e23d0c7930f1e2f741a18225002a07e431381610f222f7c3ca8bdb0f0a17e41f583e507be003c0a0916513ca192c2a480170c1a264c184806b00d22d845948a570d6a199493441f982c22d6c0fc45d387be0fa40b0828e83f305843c7879317ba1e445ef879517b60fa41f28b290cca3694314862b17762c341318035005e264c5918a570102493a0b0c78f0f262f743c88bdf0f2a2f6c93f800d02c22c3431581f91652080c33286111b49105620a82f5a262180a0fcd24705ea07e413c87930f1e2f743ca8bdb02c22c34315879117be174c3e78da50cae1d4c6d691dd0f221e3c30487490e8e180c1ac88c30f4220c413a804d0b0234c23e7c79305ea07e43ca81612519174e17a81f90f261e3c5ee879517b60584586862b251a369a17ac7930f1e2f743ca8bdb02c22c34315927f001a1e445ef8b61040a1ad430a86111b4d058693f804f03ba1e3c3c98bdd0f222f7c3ca8bdb0f0a05845dd8545092a18a41438b2903da2d8435a837d067e1c6417a88fe87031e4c3c885f90be61b5c36c86a109ed0a1e15f866507020a1c34a91cb1075058693f804f03ba1e3c3c88bdf0f2a2f6c2e98015006a264c0e982c5093203343e787ad107605845b081ed165219941c0828682c31e3c2e9803713ca00d44c9879317ba1e445ef86b502c1174e93f800d0f1e1e4c5ee879117be17e42f985d30d621acc5ec84f9107303bc00245d3a4fe003402781dd0f261e3c5ee879117be17e41f583e51742264c2e98a57010a165c1c181ed16c20cfc41c80f124bd20e60e791e48ba717f41f483eb01c2022493f804f03ba1e3c3c88bdf0f2a2f6c3c285f90be60f941ef806f16520afc3328381182e310c1438839107a1edc3d88803123a050467281970ec2279409781430ba6343c0d981bb158d2e8693f800d016a2e840f6808097431e3c2fc83eb07ca2d8492f81618f261e3c5ee833f0f222f7c1be927f001a07742f983eb07be4a1c0788a57032e058417ac7ad108a0bd20b0c7930f1e2f7419f879117be0df43ca8bdb058a074c3c28859079a058c0028ba102c20e7456352878f261e3c5ee8549067e1e445ef837d0f2a2f6c24c82c503a649fc02781dd0f0a17ac1f583d705f221143d687cf0fd221640648133079a022408081ab03922b1a93fc3e907be0a4c3c7879317ba1e545ed927f0c522eec3158b0d251e264c3c88bdf0be60fac1ef8b290cca31cc02c9286a51f17f41f583e9006a038a943c19b14ad49fe943878f0c221e4c3ca85f307d60f7c0cd8a5724fe4a3630d864aa517241438c527f8f1e49fc5b092870f222f7c3ca8bdb0bfa0fac1f481ed03e6094c59480e31646264a944c6110f2a1e4c30f82450c9549fe3c9878f17ba1e445ef86b524fe491c6d7527f8f1e1e445ef879517b60fa41ef927ea50f0f7c1f4878f0f2a2f6c3c88bdf1b4a49fe3328293165149f692983f8a4f722fc30152799326005c92f526f8f261e3c5ee879117be0f941ef86b10d6a49ae1848b60a4c71fec48c87e8a4c31ec4470525f828227925cac3e507be1ac41844b93801a0c225c6c3e507be0c225bfc3e907be00140fb8b7d800e0a5a5adc3e907be0a3a591c17704f2199402c808718e52c0e3ca87930c9600dc32446538f2a1e4c6d38d5504a6194632986050ca128e661b8425187d273e38c8439120a238c44046df8d461b5a36cc6df0c0e1b624bcc00700091a3e1f483e507fb096c13081e1801200120d7c7950f261e443c787850bf217cc5cb8b93172a0ff45be84950a8a18a434781e1035e2c8c15f86650d2a237c3d7887f12f228e421c497996b6013c3c78b03139e0ff45be85fd07d60fa400a801901c625e25adc78f0f2a2e4c1fe8b7d092a1e4c5ca86290f222e5c0d78b230cca1e1415f869511ba1eb441d81e11b5e1ad45ad838107ca0f7c1438aa983ba0c220d7c78f03c21e545c98793172a0ff45be86290f222e5c1f283df15521ad45ad81af16fe198c6d2830915f71e543c981f903da194a51cc3ef09fd06be3c78793172a2c0c4e7834503a20ff45be85450f2a2e4c24a8b8d15f6013c03d8073147225e4162926f0f9e1f443e987ad0f5e1ec43fd87eb10ba22dc0d7813495f72e343c78793172a1e445cb8aa90d6a2d6c58189cf068a1e545c983fd16fa18a42a284950bfa17cc1f483df08ea0a5c1f781dd03da10e457d8885058608f48d7c7b510552aa63c78793172a2c0c4e7834503c21e545c983fd16fa18a42a284950f222e5c3c285fd0be636bc38c8663120a2dfc3d88881171a10e455483ef08e92e363c78b03139e0ff45be80150032497c4bc4b0383c22e3434785f90be60fac1f284ff09f204f4581916381d200125c6c1e10d1e1e3c3ca8b930f262e541fe8b7d0c521e445cb85f90be60fac1f283df164619946d28daf0d6a2d6c27f83090282183c0058253040507863c7879517261e4c5ca83fd16fa18a42a284950f222e5c3c285f90be60fac1f286b103c2183432486090dae458c59182bf0cca0e0434a88dd11be1eb43d7891712021d8438c85970b12164c1a28a39171a2dfc4e792211a6a05028b1c1e10c1a1e4c3c8879507fa192430486d70ca6) (q (ReplayFast.packedGroup 6 0x1e142fe83eb07d20cfc06289ef022a175429d854517f22f3c92f811902362b7c0d783a1079a06e404480df133e02f43ca878f0bf20f941e182c101722c5c0dc803715be046409f40bd8f1e1e543c98c05022a15145e7853b17f217543f480c513de0cfc42c88050f22301c1c181cf00d61e1462c811902362b7c0d783a1079a06e416080bd162e00dc60e41158f1e1e543c98c050fd203144f7833f0f22301c35a88ff0f0a17e41f583e50e2a1c640a0813d02c6045400241b3806200cc59440bb916620143c8878f0f2a301c2cb81cf00d61e4c60287850bfa0fac1f486e7035e045c56f85b70bc606cc04480bb01be267a08ac78f0f261e54602811502262fe437381ae82c700b40158b28818b0cfc0e7854901e204ca035c7910f1e1e546038793180a013c93589ef03a215241a287eb16de031468080c500d61e3c3ca82b315be49ac4f781d10be60fac1ef81970286058c6778005177224540b2839d0f6e2ffc40185b1036933be3c8878f0f2a301c3c98c050fd62dbc35a837d00d61e140b18005177205945ff85890e661d72614c1d10b2e03c45ec40c58f2a1e3c93589ef05662b7c0828bf9020201ac06285f90bd62c3441c85308fd71e3c3ca806b24d627bc0628b0d000a039c07782db18521fac0d74c0b99de33aa586c7930f1e189419486a90dfd209e471882690b70744605484988e202123f5c78f0f261e5460285f90bd634542988b0c8f4f1e4c3c884ef0d421b520fcc9030fd501ae3c787930f2a301493589ef001a003c0fc86b1068a15243c283e9000e0f943d382630c4e1c6448087af10b623f43db88490c1a0e041598adf018a082403581af02060e8418a41f98f221e3c3ca8c070f2630142fc85f307ca0f7c0fc42b38f1e1e545aa8005001e003493589ef0f22301c3c98c050bf217cc1f283df056607e25aac5eb07d60f5c07380eb03890ace92383e907ca001c00787a704c61834143406b818a1e3c3c98795180a49ac4f7834503a21e44603878505b208545dc8b5506ee0e6c1e682b70566267c0358b368f4f003c003926b0bfa17e43d34d0194de165c0788bd924c604ca43cc85b0799031643c91470f1e1e5493589ef018a21e40028791180e1e4c60285f307d60f7c6148b6f0d6a340467580f101d6065c5374d01a4d603143c7879513de21e40028c290f261e442fc85f30db2340436b861301de13da680c7950f1e17e42f583e507ae1a7435083330a6249b2614c7950f1e17ac1f583d705b603ac0d781c502062b7a43cd26b0bfa17e41f483e5001a001c00782590f4f111c43641f989fe0c245f681f916dd031668087950f1e0fa41eb80c5250e3212062cd0124d6031414c8c2901121e3c3c98795180a49ac4f783450a9207440278015000e033c09a899f007200ec3f58225083e1ebc10787d11042031c3d3848d10f21062614c2991a021e543c7926f1852186c30891a108ee1a0a062c78f0f2a49ac5aa80c524de186c34240c581121e3c3c98795180a49ac4f783450a9207440278015019e04d44cf87eb056e1ebc3e880c4985330a468087950f1e0fa41f2825919fa08ac58b528785620a7c5aa52298f2a48a293fc1d1026e033493cc7eb12061f42937c5fd0bf20fa41f28261089a21b2936cbf9020e06ba935d25f01ce49aa426c7b5109949ae00292698bf20fac1f280070281497e1f583e50bf204f28f2c907239722ec3f74d93884a364c2898d7ca2cf0ae434a4c47988e109c6c64bd9870606325d0c6b524d928e65ec8a390862360a594c7950f1e2ca43148ba096531e543c78b29179d1c161f483e50e09459662188b09aa7178c687c7eb120622d23d8c7b10fa5310e4928802981704dc931818c91e724344794bdd8c2a1b5a5edcb5b0f412f662138a3894af36742898db08f431e543c8878f0f42295c6034bbb81c6267a5d0c62f162d2d8630a820490772c74314883a965318ac5854b238a5e1bf2586c6e717f12b1e3c987910f1e30243738bfc94af199c59d49e58f221e3c3ca8c070bfa0fac1f483df01c60a5c4d08b3b00ba199c63947a18f2a1e3c3d0486d8f2a1e4c328878f180a27bc58b8bcf0c5e20ee00e8c3e8f43198c3348b36850f1e543c985fd0bf20fa41f28259088e187c32441f98d6a459a0b0c1610f1e1e545ed879117be07e43328b5b165107e60b08d53050e07e43c987910f4249bc6d7860d0d461b5c36a82eb099220ec112886d1b0e264e21f840e90db0fe441ed25b03cd20ee0fc87a102c249bc6d7860d0f261a8c3c886d5050e1e542fc85f30ca210fc41c84f690631e543c9861f0496192a3d0c287228e310c3c783e907ca0f7c1eb8d0f23ce27940978ce4850f07e40b0878f0f222f7c3ca8bdb0f2617cc1f583e907be0a1c3d08297165219946398c430336295c02c8993004e00a432847a1850e07e431381610f261e3c5ee879117be1e545ed87850bf20fac1f2804f000e49bc6218c0b028219944f28b290a920d140358719132624241628499019a174e3da87d6850f07e431381610f261e3c5ee879117be1e545ed87850bf20fac1f283df002a1f3c0a089e50a920d14143899300d601a45948a570cca339493480f10d6249aa143c7930f1e2f741f583e5002a17e43e7814113ca0d142a4800f009e07e43d086270f222f7c3ca8bdb058a126400c82870ba62ca2143c7850cca) (ReplayFast.packedGroup 6 0x1ae3ca878f0be60fac1ef806b0172066c53740bb8f4231ca05cc0b902021e443c78795180e0e0c2cb8793180a17e41f583e50182050c05d8015017a2fb409f8541039e0d14079813724c6062205ec0bb01821e543c7811517fe15fc2fc85f3017a465427b40bd8b0234f205dc0c10f2a1e3c08a8bff0b0234f43ca878f0182050c05e80bb17d902f63c787930f2a30141f483d707be0f9405c810123ce27bc1a285490bfa0fac03580e3133e1e4460383830b2e073c3c285f90d6603cc05e81890f5a1ff43f488ff0f5e04dc38c88a10032189c2728bcf07de113a05dc00509921e3c3ca83e907ae0f7c1f280b90202479c4f785fd07d601ac071899f018204545ff857f02322f3c00c8c1d1876016c25b87cf112602ec3cc8c3710ca0fe208cc5f90be6100c27b41158aba0304075806b0bfa17cc22c847501760012060c0b9020201ac3ca87910f1e17ac1f583d7038a2b7c08a8bff029216c462e82b313de040c0d780c101e22dbc08c8d4105b21d2a08cc7910f1e1e54603873305b22ee2060c78f0f261e5460283450a921e4460383830b2e073c03587850bfa0fac1f481890ff61eb43f488b3026e178c00a80c11775045605c81010f1e1e542fc83eb07ca04fc08a878f0f2a0f5c2f580b902020fac0e28adf0f2217e42f9810502062fe40d7811903662fb425d85830a621be43a441198f1e1e5408a811917da06ce0798cc4822b1e3c3ca83d70bd602e408083eb038a2b7c1ef81a3028e2ee40d98bed056627bc07981150e4e0dba159c0b90202497a0d9c78f0f2a0f5c2f580b902020fac0e28adf028e2ee42fc83e5023204fe09e89ee82331e3c3ca83d70bd602e408083eb038a2b7c3c88c070f2630143c285f90be615241a2810502062fe40d784bb0a62160c370872702321ad416c8b6e82330e0c2cb875d24ce1c5208ac7910f1e1e5460383830b2e073c0358793180a1e142fe83eb07d21acc2a0875d122e246c48f87ad0f5e1ecc3f488b3114220042f184e517b2117c3e7845117c21234245899f179e038c9478033002a2c5c4f78343026d044625d84f681771e543c7800b07fe101c5e78bed0222046205cc0bb00d61e543c783e907ca0f7c1eb8297166e02e408a828123dd045605c878f0f2a01ac1ef83e901760a5c09f40b98f1e1e5405d80b90f5a245c3c88c070706165c3c98c050f0a2e843b08b9516dd02ee08a80bb001202e43d6889f0f221e3c3ca8c070b2e01ac3c98c050bfa17cc1f483df036611d41f783fb0c2e2fb4359854109ca03cc4f780370526080a0d9c16100d60fa41ef82b3036631ca159c06b0f2a1e3c1f483df00be0aca0d9c2930f41045605d800901721eb448b889f0f221e3c3ca8c070706165c0358793180a1e142fe85f3179e151408a8bed0d661d840b1847502c20fc43d08d8d09ca1b640f681b282c7185c2084115822a058c0d942b385262cda0d9c0bb001201ac3ca878f0f26301459486511a1631bc0bc92771a61058e05d824304a6491c2fc85f309f203bc347411581761e3c3ca8793180a0454358816304a61e4c3c785f90be632f427c8c0b0a560cac38041638f2a1e4c594865119c104563c787950f22301c05c87ad0f2630141c1884503ba04545b7816315f607b45948ce082c71e443c78795180e0e0c05c87ad122e165c3c28761039e1fec5ec813f85062cda08ac6b5067e0be205dc7950f1e02e43d680bd17da1fec09f80bb0f1e1e541f583e50bf205044f780f116de17f41f4806b01c6267c5e7886d022a07b402c8b36827f1e3c3ca85fd07d20fac03580e3133e1e446038597039e17cc5ec805b0f9e11d41fd8bcf02331e3c3ca85fd07d20fac03580e3133e17e41f28141184a00644f740bd8f1e1e542fe83e907d601ac071899f113e1fec3c88c070b2e073c3c98c050be61acc2a0811117b2139402d83ef017904463ca878f0bf20fac1f280f3022104563c787950bfa0fa41f5806b01c6267c2fc83e5183a0064088c14113dd02ee3c787950bfa0fa41f5806b01c6267c05c87ad110e1e44603859701760fbc1fd816100b6124c23240bd88ea1f3a05dc5f90be6491c27f40b98f221e3c3ca8c070706073c0358793180a1e142fe85f90be60fac1f487e911fe02e45b780bb13de15241a281350266005407980e317da267c00b8019162e2f3c08881dd03da2cdc02c8115089e02f427f4115857a0fbc1fd8161092620fa088c78507d20f941ef830904c602f635886270e3102ee2fc83eb07ca04f447f806b0f1e1e4c3ca8c050f0a17f41f583e9017a2fe429d8111133e038c0d9803100662c5c328834318de338438b8179017504463c787930f2a301405e8bf9022a0d0c0888b16822b1e3c3ca80b916de02f45fc878f0f2a1e1447f8793180a14ec2fc83eb07ca0f7c0a08b810012058c18486b10e3104461f583e50bf205043c787930f2a301429d88b30f22301c2cb81cf0f0a00dc0158bcf092e178c2db8adf0222001205ec78f0f2a21643c88c070706073c3c98c050f0a046408d8adf035e0ce41d083cd0f1e1e5405c8b6f100a073c0358793180a17f42fc83eb07d20f940a080bd022a267c01880df036619440448ce118de05e40d8411580d61e543c782c1057a2c5c8f68b36817b1e543c78033006e267c1608b168173216440287e90f221e3c3ca8c070706073c0358793180a)))) (q (q (ReplayFast.packedGroup 6 0xb400a86270f221e3c0358785009e0e044f880331342074c1628499019a1f5445d846591ca1a4a1c0c04f018a005403486270d621e443c78793181201ac3c281d1068a152438c890112061f441c0927113410e063c8878f0f2630242a48345018a00540e886b100d2189c3c28719120e22ec3f78135020200b40d9879507d617e42f583d7019e00d40e4864b15c6187408283398a6a2ff2016c1b300d200ae3c98795233100a6062801500d2189c0d986b10f221e3c3c98c0900d61e543c283eb0be60f7c001800b000e0e040cd8a73039e00a45ea8651092a1514015802713e226841a282c50e32240448187d1019a01645bf8b3a80531e443c783df0be60fac003819b14e6073c004801500d2189c3588793181201ac3c283e9005a00a44f889a1068a152416284990e32240448187d1022f033402c8297167503162fe85f9022e031422342b3a2c613da062c7910f1e1e4c60483eb07ca17e40a089f10a920d1435880690c4e1e1438c890711761fbc0e882b3020204d408b88ff1232221c2fe85f307d20f7c1f7833908d20fec5ef84650336038c53989a1018a005c02d8b71163a47b405d446580d612443c8878f07d617cc1ef804f24ee065c539859508c911a63c8878f022e0ce43c286b100d2189c1f583e50bf205044f8879318120acc08086f9036617cc1ef8bf1082603cc53987af032d0ce620184688567045c3c8878f0f26302435883eb07ca17e40a089f1068a01a431387850a921c64480890311be06cc03587950bfa17ac1eb84470e0214bc8aa86a30daa0fec5ef849106720acc5cb83330c3e192c10a8b5917b6459a19cc7930f1e187437e41178f260f9403481b30f2a0fa432886490c3e455412c40698f221e3c3c98c0900d60fac2fc85f307ca0f7c08b819703360ce40a089f10a0e2f543148ce1187e006409789a11a1601a493b450787d60f7c2f981170336065c91d8b8a86730f7c2f983eb022e066c0cb8189800e2e2a08bc78f0f221b7c5b88793181201ac1f585fd0bf20fa41f281170312050422789f117aa18a46708339187e00740978b1d1a16098c07481f30009062608b878f0f221e4c604806b0bfa17e43db87910f1e1e4c60485070a920d1400a811714e6073c358878507d617ac1eb8ce106721c64079890717e222ec3f7813502020624003800501da12fc0e28d311802052457141898a1e1e443c787931812141c2a48345002a29cc0e786b10f0a1c6448388bb0fde04d40808901120622d408b83390d42360c67085fd0bf217ac0c48c6f088a03b40c18bd50842178c28d868f17fa445c29a450f8f221e3c3c98c090d62141c1a285490f0a1c64480890311be045c19c8d8300d617f42fc85f3163a0b0c077897918de11145ea84210d2a118c23a8bde8a0f045c2fe85f9088a0fac1f285f90f1e1e444f8813d022e1b7c5b886b10f263024035878517aa12543148545067203a42838b1d05860d0c38c89011206237c34a8b7f0f4234d45ef45078f1e1e444f8802b00090ce63c8878f0bf217cc27b87b517e1045e3c787910dbe2dc453981cf0d621e4c604806b0f0a0fac2fc83e507de1c042838bd5092a18a42a28ce11b321c1400a87cf08720f041e5833906860d1443e888310fe2e5c58e89f1124a22ec4818031027a200c48387d11342040408d81170e2203345fe8ae302f2143c0da470580d61e443c78793181218a41f585fd0bf20fa41f28141187e27c400e8019163a2684131870501c607cc42445078f1e1e4453985fd0bf211343c8878f0f263024283851d86860d1458e803713e1141e00a87010d621e443c78793181201ac3c285f90bd61c4c4f885490a0e18ac58e803513420b1424c88010e2a1b842968bfd0a3a2f7c1fd8bf101e61fec66c451d839e165402d80cd0fae1f4c43188e3117a1fb42f1851d026920060358499058a1e443c78793181215240e78901120e240c45d87d10fde033409b805b01e62f7c1fd8bf08a0f1e443c7879318121c4c4f88549002a1c040e786b100d61e142fc85eb19c2366438c80f31202241c5f8890311760fec45a87ef17be04d424885950202141c2978bfc8e27005438081cf03661ac43c8878f0f2630240358785006600dc4d08b1d058a12643158d990ff636a4389869d12021b5448183fb0fa22f7c02d80cc8ff71e443c785f90bd61b84289852d17f91f3e24a86290a8a273a36fc1b30f261e4417586de8f4f48cc0cb41b38c2a18340d987fb0f9d06ce30987910f1e0fac2f983df03661e9c0cd8b3b17be02ec02f8a728ff71e443c78793181201ac1f483e5247649a40038bd513e2098c41d47cf90721f3a3f5cd51050236923e7c60d0c261e443c78793181201ac2fe85f90be613dc5f887b50f6f18a42228bd48f6b33846c184d91b311ece1598b968ec31a74306853b8c3a182a0b0c59717b214ec3b040bb817605823d7c6130f261e4435180eb0daa101c00247ad80d61e443c7866500b229ca3d3c5fd0f3317cc23a47018c261e9a159c7910f1e2b1c1598bfc8df307441a285490266479438c453b923e117e45d880087e31a7430542b3820e3452105c6130c15045608a8a6d149605545084115822a2af40a48bb483670fa41ef8615052d06266378d3102f2338209fc3fb08e904663da880a822b053c0a38ada81830d8c13a40bd829e350205cc20b1ad5) (q (ReplayFast.packedGroup 6 0x1d4539804f0bfa0fa41f5803101c226843c98c0900d617e41f2814113e206ac0d683ef03662f54226860f0702005c58e8639010e3204047809123423334944917a870300c43c787910bfa0fa41f580e1134201d453981ad0bf201ac3c98c09009e0f940a089f107de06cc5ea844d0c1e06ac3ca8c21184a023c048808716b22f8c33f864a8367152424c82c503a618a400c80cd08721f5c4318884835b1e3c3c883eb07ca17e40a089f1005217f42f9844709fe2f545f8801901e630920d5c0290f221e3c2fe85f9001e003422382b3188e2f5203ac7910f1e06ac002800f00ee01d41c08b3a83571e443c781ab17aa17f41f483eb006203844d0800300521e443c783eb0bf217cc2f583e507be05040cb89f124ee03b40b2801909f214bc6008c3b17e212c45fe41ab806217e42fe8447001e06161f585f307be49ca018c7910f1e1e4c604806b07d617f42fc85f30bd60f7c1eb80150062189c314862b17aa2c7408f8445006e00d401789f1134207441a28549093206cc066927f0faa1f5c3e988bb10c6238c42f88bd0fda04d408081c915c604145fe852f030a1e9c043c0290f221e3c1f283df14e603cc0788bf116e20fec18481ed010d06163c8878f0bd60f5c1f5810103922b8c3c285f307be31440cd81ab035a29cc1e681850bc506ce3c7879100d61e4c60480310c522f543158b1d006a268401b89f10bfa17e43138445023e00541f585f307be013c0d98465033629cc02c80f1167607b45b84465809e01ac24c87910f1e1e4c60489f10a920d140e880290f0a04dc3f788bb11ca1a449278a730f5a016c59d8bdf03da0fec5b88bf10d6e33aa0d9c04f00d61e3c3c88793181200c43148bd50c562c7401b89f10c4e0fa41f2825b00de00a43c8878f0f2630245868c0a80df00a43c8878f07d617cc1f283df03360c2453980f116e100c63c8878f0f263024018851d0062047c0d9843f08d21e3c3c8806f1342074c00a846511761f5406684df11ce218c41588e111c624143c98c090f0a125458e803704a627c42a482b30e31137e03587850d25125602787910f1e17f42f983e907be08f40ee8475052e2f7c02e8b3a88cb00c40d9843f08d2047c035878508c9045e1a1823a80df00c40d9843f023e005401487910f1e1e4c60483eb0bfa0fa406f80350066013c58e89f1068607442a4811709be2fc41c08b3b00de29cc0798495026e0dec3f78b7111762e3441481dd04790e063c7879117be00a403586671b5e361c1c08ce489bf00a426ec5f90be613fa08bc7910f1e1e4c6048549009e00a42fc85f300e601c459d8a7306fe045c24ac0f30b22216a234c01500521e443c78793181201ac1f585fd0bf217cc1f485df0bb6126424889a117be037c01a803300e601c40278b1d13e22cec539834306fe216c0798116836700c408f806b0f221e3c3c283eb0bfa17e41f4844503661a4c24c849113422f7c23880de836700c40148da7023e00543c8878f0f2630241f283df11c2239c4718863105606cc4f88037163a0d0c11e81dd0673338418482f316e106ce3f68905182a1e443c7879318121e142fc85eb068a152438b81350dc2147c0808338823f01ac3c8878f05860b1458e8035134100c600a80290f221e3c3c98c0900d61e145ea84950a8a047c4f881b31b4e33841c08439110622ec472869322260b1458e803113410e0601487910f1e17e42f983ef09c2045a0d9c78f0f22047c4f8879318122f542a2806b092a00a43ca878507ca0f7c328825300620c244d08b71058a0cfc30d86930c92238430788e305664a2a08fc1b302021e443c7879318122f542a2806b092a00543ca878503a20d1409a87ef0fe222ec4318907110a1c6421c83ef023e194412982b380521e443c78793181217e42f983e507be0c2427f8b710d6e2fc208fc7910f1e1e4c6048785068a2f542a28015036604040e881350fde22ec48387170dc201ac24a87f110c622f41f585f90bd60f5c15985e3070214645718bfd023e071c296857f1a6a11621c0cca10f221e3c2fc85eb0b6e16c40d38bfd180234c42bf852c856701ac3c8878f17aa125400a87931812151408081d1068a04d43f88863110a10e41f787850fde22ec4838719005217e42f984dd022d06ce3c8878f17aa005401483eb0bd60f5c0e48ae324be27c41598da7194206cc68542b38f1e1e4492f89f117aa00543ca87930ca2094c1c087910f1e1e4c6048345005201ac3c285f90be60f941ef830916e20acc3e78ceb07de03d408b43818f1e1e4492f89f10bd60f5c1f581c915c62f5400a80290ca633f40d98c8c85671e443c785eb07ae0fac0e48ae305e632f464081b3835a07343c8878f0f2630242a2806b0c52125401487850bf217cc2f58345020a2ff429a86e10e2e240448289071206238c45d88b511021fbc2f18439026e137c1f7811789fe2fc2062c8e500d322ec3ea402d858a1264064402980d2189c0d986b10f221e3c3c98c090f2a1e141f585f90be617ac1f283df07ae031400a8831005200b41c0819b14e6073c15989f1068a152438c8901120e240c45d87d10fde04d40808117251e192c30e853506661eca08bc1cf002a01ac3c8878f07d20f7c4d08039058a1264129811685671e442f983eb00d20314016843f005206cc3c985f907ca04f4581860905661b521c0c069018a) (ReplayFast.packedGroup 6 0x208e3c786090f22202e2be874690071e3c30487910e8e15743a483590f2a0db43cd8d211aea15f42438d670d12144c14c84b91132236c419913d0cae35c2400c78f0c121e443478747192216043cd47fb80d61e543c986df0e5a2c045db862f17351b7e3ca87930f221b7a3f8cda30a2a345225ecb110f3e2f1a035c7930f1e01ac59484bd0c5a2f4a3f7c741239212e23ebc62b0c5a2d2a34ac41d10e62434417869504e11f565a98aeb0c5e2d223e9c6090afe131a3e7c0e5037604aa3dac4770f4b147c89d4737906e1d0442a89128e630c2c17447018a0244ea37cc7310e6e00a2347c6230c42186c3ca878f0e02121c344845b0532157469e87a50afe1be40b5868f1af235d46b386590f57144c3d3c8c509711a3e2fc85eb0a5a1b34347845b0aba1e9c22d855d08ae1ed4185812b0f2a1e4c3e783131a0e144c3d5820f0f3e2f1c3158bc88f9f34546d185150f5612e410788950f3e1f3648692168f6b0fac2fe83e907ca0f5c3d98333024a34d400280ad24d2038a3d9c7950f261f345c78b770c562de23d3c5f90bd614b46d48d990a261eac109830b062604ac68547a5890e116c69e86230f2a1e3c34482990c120f7c1eb836f05d20c2c3d28d791a4219641b187a68f4b084c4108823115e21543d288c90f66196430147b3a23e35023d7cdad1a6219641b1911c8f4f448c89e47018c46188430d83e507ae32dc6508c910a8a196423b87b301d61ebc3108cb30c46324430d8ca10c121e4c3c882e505d20d643da87a70f6e1f2425e87cd0dca2c6439587008f9b1e543c98af715f218a457947c98c3617f42fc8445089a002c8a347b78c46186c1f483e504b607cc8a347b599661e543c985f90bd6321429a83130a3e2e1c5c2862b0c5200ba3d9c54508ee32dc3108cb30cb2188c648861b194218241f283df07ae0dbc6448c2d193a03bc17487af86160ccc3d387ada2de08423d3c22d0462323461087a18012451a25ec7930f1e2ca458d41af8f261e3c25e81af0dca1b8c59f41af8f1e1e4c25e81af0dce2d423ccc1bb01651e168d482128e2718a4589471197e61cb45fa46f98c120fac2f983e507be0f5c17483330376001437c80ac8e0b232430147018c062304461890d11ea21cc40d890f083a084437487408df348d40b646df98062c543178bcc8d9b17f42fc8445232a1132360c7390e6600a234ac2790c0a3694141828118de354400682028d271814007840e8ca702440498a908bbf180c89884188bb7067c050800122b21f222a2c7950f1e0fa41eb86890d06188c158451d839e03cc1a081368a1f006415e805924fd141e36086cd0c15137e16880de897b2d045ab8b4e88970c8c17483af0245112622485f708950f260db8803124a1f343fc80c90792062a251c4a30b36180224ac78d0d2511a625580de88070ae434843818f220d4c36387208337075c0cd433985a20a4a159c6a9036703bc26341ab87061d7a08dc00b0c1e264a03ac11b069601d20c2c54d0b8e1274300411f8bc645940dc40d383a6016c2ca818c81770d142a485e31a1e04ca03ac551027900ae069824d007900a601487910f1e00ac03a8a730176001203ac3df0be60fac939802b8056001c00681aa805300ac01487910f1e0fa41ef8075023e002414682b31676355413f8c76823f1e443c78005249e29cc05dc02b00521e443c785f90be613fc5f880bb01e62e044f840bb8f221e3c01485f9005617cc27f8bf119d6335426b80ef19b101d63c8878f07d617f41f483df01c6268403a82930f1e1e445ef8b3b00ba02ea03ac5fd0f3200ae01580290f221e3c3c98c0907d617f42fc85f307d20f941ef800b001e00440cd80e30612050453989a116e227c40788ceb184a1adc00c8bf108062f52015c02b000900be8d38210805701d401580290f221e3c3c98c0907d617e41f2802f19d610fc0a089f107022fc435b8b7105b6039c5aa8b97197a040c571407580561e443c783eb0bf20f94017843f028227c41c08bf101e60614539402f8056183c01485f90be60ce4208402b805602243c8878f0f26302403583eb0bfa17e42f983df03662fc42a080750c5218ac5ea8b1d089a00d40178037002a047c00289a113e2074c24c80cb068a1f4c47187ed026e03cc53980eb032d01d6670878f0f2206cc5f880291b4e136c03a8d9908cb004441c41b383660e040d68074870300a42fc85f3067303bc27c41b38056022401487910f1e1e4c604806b0bfa17e42f986290c562f5458e844d07f6100c01a8015023e2f7c00289a10922074c06587d710c622f427c84bd097e2ff46008587245906b60088004835700a43c8878f07d617e42f983e507be0c240a082b309fe2dc44f88ceb01ea2fc203ac0291b4e35443c8878f07ca0f7c19c406f995a32843858cb280630d0c11e402b8f221e3c1f585fd0bf217cc1f483e507be00c407089a100ea05040cd89f114e606ac079806f17e200ac90c844d17be016c05d861b243648a2015c0750f1e1e442fe83e907d600c407089a10f2630240358bd50c5200ac6508c3f016e31ba015c1ad0c2e00aa0d6c0750f1e1e442fe80310f2a1e4c2fc8447035a2f5451c8611233106b62fe87910f1e17cc23a89e517bd06ae62a8c25016e320203ac0310f221e3c1f585eb07ae01d457181c9038e06ac93b408788e201fa03ac7910f1e))) (q (ReplayFast.packedGroup 6 0x4420948ab8d5a0db407582e6914f226c25a48a18022081a44fc7cd2269226625a917707f1223e34f91c491131ab407382e8910f0bac0f4488585d60b9a441c6ef09721db42ae874e8793073c1e4450f892e143a05dc1d1017505860e781609103073c8e9451d8a861472201c78d0805112e073844a83571e240d54863839e2f6242ac79323e11c663c587188e2f1e2c38b418b839e062a0c3c1cf030d06360e7818c8ee71e1c3b947758f0e1dd23b7c7870edd1dc63c38770818f074c06347158f161c52066c1d3019903260e980c8826f074409b413383a204ca09ac1d102691d763c4875c8ebf1e243af46918f1a1a42429c86310a5202645d88088003215400047e790aa1f9a3efc8550fbd1efe42a87be8fef22bc3fb47e5915e1f923eec8af0fb91f1645787c48f7b22bc3de487f91c6223a43ec8e3111121ce48188a690c3240c43f48519232214242fc9251155217646d88ec8feb236c3fa47db91b61f6a42dc8f511a91f0e47a87c290af243446647bb921a1eea420c90b11d120fe48588ca8c07231c30145e3917a178a41dc8b70bc520de45a85e2906722cc2f148319162178a1e6c85f07991ea642e83cc80031ea400048258f2a01ac3c78682836b07340da41b7839a06da0d8c1cd0361032e0e980ca837307340dc44df83b6137a234c1db08d1021e007808682c700440b14823870e486a015c009005500b60e9802c903701ac91447fb8f22477a071c1db01c503760ed80dc81c3076c07040df83b6037a0cac1d70329064e0eb8192839307540e441c583aa07123eac78d222505060ec8140827b076409e476b8f221daa392c7930e491c8e3c987228e431e4c390471f8f261c7a0e1c1d50385071e0ea81c68f071e3c3c147698f221da23b3c7910ecd1d963c8876480eb076403a47d38b3e48820ccc39303311f2e48188248f670f342f1920310c11ebe301886d117d1e6e1e68365109e215a398c85707991c461e6886310c11ba60dd80ac8d9b033c0404287a51201ac3ca87930c9620c41434695924a2102347d12f101d176e37f8331164502e603587930f1e17e42f580b8897b44e420c4401915e1f2a1fec51f0839065e2fe85f90802111205cc6a9224a1bfa035c0b901de01ac1f483e50c36188c1fe40bd8092176a035c623017203bc03583e907ae1a3c04482b10c121e543c7861b0d1235ac0cb84770faa36b432c80bd0fa6140425e869507d70c2c1ac82e8817b02e40778609017a1cc43d7406b817203bc035862707d20f5c3478089056218846ba829f0d9a1c42035c7d5017203bc370862707d20f5c3478089056217e42f985eb07be0fac3e9857f0a6a116436687110f3601ac090816f000a01dc0cd406b817203bc31386cd00d615fc22c8609098a1ecc37286e90ff6101c69a8a388ff720e405c46e98f261e445e8872b17950fae05c80ef0c4e0fa41eb868f01120ac430483eb07ca0f7c913836f05d20ccc36687110f361ba440d91468f370a7c6bc46e98e221e4c3fd86e90c5218b43cd46e98ff601ac3c987910dd220da40dc3eb0bfa0fa4070800701bd1ba6374862b0e5a2c22405c70b0dd91f5e2bf845a8fab208c05c47c98f221e3c40547b791b623da3cfc8db12211e6e53e808f12c902e631180b88e231e4c38847138b021d1a374c793107e2c022a2cda90a26366205cc621017102f61ef83d70f360dba05cc5f90bd614b405c868f1aea0a7c1f483d701120ac43c9861b0a8a36a423b80bd0fe21f2437487118faa1f5c576862915d102f63ca8793169a2d3c20e862b233902e634780890bf217ac29686090c0a186c2a28477017a039c3e480b906161ba4388804b0e260a7c1098821103622bc48687cb105e02840ce879f0f6e0b9c41d8833040520ee1f585f907ca00240a08124906707dc8a347b78c0a0d6416c826f0f4309e4100479f8d1e012c52b865704e60a042898d4c8e27144c6b34711835e12f2374c3e907ca096c3d08260897b1a3c6b581970f0906be3c984bd10e502e63e480e70c360fa41eb868f01120ac430481af05ca1edc0cb87b30dd202e20cbc29f1ad502f634780890a8a11dc2fc85eb0a5a18243c8878f07ca0f5c19980bd0e8e492c2ae879b2322359a05ec8330d1e02242a284770c120fac2f983df0e260ba40758d3d032e1e7c5c18711146a02f45b9471387d20f5c3478089056206bc419861b0c0a0d643899155053e17e42f984f90f260fa41f283df07ae35ac6b38d731076332a389c3e907ae1a3c04482b1035e151423b861b0f2a1e4c3c883e504b62d6c3898b21170a2e245c38af50cca18ac6d247138d1e1c4c20e912f105d1c4e389829f1a8a35c40258659050209d23cfc71310b60c4c6838c2d19ed1c4e6bc83131a3112f63c984bd0f3e1c4a41bcac31696023c4c646e98f2601ac37286e9106d02e63c9878f10fa01ac05c8b0a90fb1b943748bc890e712f45e4862b160d20360f4860324a22032388c7910f1e1c443608bad0e562eaa436c90b101a0792432c5132265216e6b38c2d1a41216688c88668e231e443c7871117511d063a08849a252243a422c56b0f4d1f563ca87930fa907ae11681ea907f18ac5ce47f190661fc2347c6210c461a3a41dc4db0e162f9241bc79f162520ce289851f1a0d12f63ca84bc905701349224803864e04aa400c51522751a3e34788031001) (q (ReplayFast.packedGroup 6 0x1b7e69686271a9a10243c885fd0bf217cc30b861509ea111458a8bc30dbe195c88f4b158c4e343c58c46df8052181c03587930f221e3c5e88bc3082a18ac8b68d411611065e03587950f1e1a143c887930f2a300c31386070bfa17e46968bcd1722085436f8b15088a065c3098beb171a2db40ef86b71aa92e463c887930f2a300c014806b0f1e1bfc5c88d7d8dca44a46d84bcd8c4e1e543c885fd0bf2185c2228bcd1a1e1b7a6a6c4090f1e01ac3ca8683090e32746ce86570d0a0a6423b91310502353430b86111afa34546cc513180964482894c2811ab144963c9806b0f1e181c37e84090bf217ac29786072249200e0738802a24b01ac3c9878f06561bfa672cce50ddd1c4e30387910f1e1c4a88fcd8709ae36ba586c41d1a0e21c240dd15b03d11f26147808288132c3488e84090f92181c2fc85eb07ca0f7c1eb836f103603bc5c385350986001436981fd061144762bf8458961b447440dc81b161a34b288ec4090bd6209422886070bf214d40d9511795662a8408389ae9a0f45441fc44dd88e2115a204cd0701d2181c26180050812137430380e909861b4c263857f0f920f7c1eb836f170d1376074860709ba130a683cd0701d21f24303806b0f2a1e3c1ef83d7222e1b4c262857f06de49241938d2d0d09341e07487c90c0e0f7c1eb8b8705ca0dbc090857f1a0e05bc002807708b1445e0748b8d03fa0012889c28f00f936a63ad87b29b4711dc2ef40b98172295a20ac6e3082936361f483e507be0f5c6da828123d131869268281050631826bac009048600fa6b5c0091ad52d5e5ab86709ae7210493d4d71845a083a58cc41f0f261e4436f862d0c522c626b5c2430405359e8d68c849aa30bcc0f34d4587ea45444164bc18f2a1e4c5e08b050c562efa6a0c2150dfd34f611681e52326083a69ac30b05d60b92698ca11083934b603587950f1e0fa41eb82b1090e1a0a690c27904e134663588dad0f923664670915d22e212d403587930f1e140490285449a2b10942ef4d0f848628e2685c70b0dd51f2635587c89a13067c0504d078be60f7c2bf80ed033605ba39bc73704ed3406024914899fb494c1fb411d823a071267bd18304e91b06360912c83ef000c0fb82e699df00d40704ceba4ca20ca672c7b722b933866cc84d71b4d232e02188ca99b307948af880e99ab46f442b8634999b44dc1084cc5a2322f1a65ec7bf10f53266121821e9923365c2128dac99130fa41f283df07ae35442128d48990b011c1394c8184fe1eba63bc42518dd31ce940841898df1064635cb4b10e13176212925498b30d3439143cb83a620ec41b87b103f2032c1e5813698ab00442074c518772071a623cc951932180261fc0b3015a30ee16580e2986f039c1734c258a26107260ecd0b1a120fb260ac5170969302e3e1915298130c4c1084c078a02301626484c2980318a41f94a7d84f229f25ffc477083922fe45f827497fb0b3c1494bf9a32e1fd40ad4bf5838a02ca5f9c38d058e0fb25f8ce7b09c23b625f6c74f0e9216745c74be598d631a41f64be39a5a34a41f64be18e1618d25efc69f0da21d325edc4d70d7d2f66252920c97ab135c7d849e58d5a0bfc4f24bd38aae04f25e7c7b7103d2ee630f8bb897973c7c2138dd4978f0c2c1084bbb8a26106a5dcc245043d2ede8fe87748d370c0c17242d78022185c34d82d705a6080a5dac30516c12eb62ae84b697570a0c0324ba18a02107258ec43f16392e768a181e497371d3c3a3838b0ed52e5e1258b95800e00fa5c7c3910ed52e261a68720970f03bc1734b8587ea2e0692d81e496ff2044895827496f3131426080030a0224525bbc42507e92dce8a38ff48a13108c284841a96e30a64109490d8626084c377829912192dbe1188210969f2d3c2624b5b84b600e25accde3246237425abc8d324f52d568ad8b2296a7429c14f8f4a96a313bc2618b4f8006104a5a6c6ab098d2d2e8a883f49693461c1fa4b41825e008259fd05509b63e320c7c16f03ae063c3004b3b89b612d259bc69f165318343054b238456079258ec00b23f12c6e14f8b178626084a589c477033a02ca487c8f3121e1072588c6ad15f52c2e14f8212960f0bd420d4b038a9e1c82580c55d09712bee307860a95f3107c264841095ef08ac8df4af585d60d6417149ef883e27bc2084aed853e09ca575c28103d12ba6212841a95bf1e1c1d188b30ee92b1e067803c958710c420d4a7d844a080a539c30b14df08941104a6d8e161af2453c8a70c05292e20d8a11a31612d24f8c12f021a1f8c8cb49ef899212d24f2c36905cd273e34f874f0e9a1df43b183ec933f0c141208b609327185c4504965894e0382492c293040d23fe47f92650eb9246e11f821e92330ed40e44917850223da48ac4111227107c20d4911884e106a480c49f1201243e23b86ef121b1db4345490b89ae136c7cd4903a11213647d1490185ae483247bc23903c923d611281e491db454c8c2912b22b609d4442c1e906b22212474c4db246212d4471c89b10292386156821e91bf0e543b548db853223563468686919b136444c48cb816e454c3e1806491931ab4073832705d1231e193924a918b079413988c3844a0a6410f48c18d3e082a45fc279040d22f638588bba37a23cc37648b7870e0a4a45ac4d7096922ce45c892c9163185c20948af8c2e) (ReplayFast.packedGroup 6 0x1be693181328d8726ec57880f31429192630882008c031b0c30545fd8afa11622fcc6a523b117ae2cd85a10989176e042807f05a203822a2c47308ad00a60148bf2894700a44e7418f8052063a1f6c02909450616014818487d300a490843df80524852143c029243909de0148600817300a41f640a1800e04e4587406f8a26105a035d18707ed00a6037802900d64772037c0b9168e1e543c7806b0d0a34b44128487165a1e442fc85eb07d20f7c0379289051e1abc35186a90a5a09dc0508cad196632743a98513166509de1ef83e90f2a1e3c03586851a5a01bc944828f104a121c01487930c92192c2fe828718c211c400780808143012c3ca878f00d61a1414c8b2d04ee1be4890406f968e1abc35486a3165a09dc37c882508ee01bc6cf88651b6d01be5a386af165a09dc37c80b9237a44bc2a287c70ea617ac2fc86a90a5a1a8c41284870f261e44050806f196632742898bfa814317ac5a386af0bf21aa429687950f1e01ac3428d2d0532209423b804b0142106420e819d16321fc410a80e7025515165a386a90d5e209423b8545083902e659682770df22d1c41284770d5e02e4899427784ee2cb45e086551b46209213bc5db165a2f0432a87950f1e01ac3428d2d0532209424380290f26107c3248277194210c48938c21225634846b545db965a2f0432a87950f1e01ac2ed427797822cb432a87950f1e01ac3428299104a121c893912b04e209dc140804b19192f063ca878f00d61a1414c8825090e2cb4654865908112efe573818a973f157423b845a972311745c6c47708ad28be3608ad88bfb17f41f48cee93972da44e580f3145d2e060a48a48968f00a4035860a968b2d145a3872b16852dee92c88ee96db11ec0db811911212ce635f84b71663226c4774b2f91c612da41ec83d07ed2cb66da8657005201ac3ca87930e0a180c8bf91ab0f3a2cb46d6864b0c92089420f841908ee2cbc6bc928916612cbe3ca878f041e0a643444b2d965a36d432b86030f3a1c148bf8b2f1672107c412847708312ce66da8029081e31540058d5d122e3132597cb2d1b6a195c38291b500d61e543c7847118fa011c141827305321a12596cdb50cae1c148bf8b2f165a36b2597c02900d61e543c985fd0bf2192c3248225088e094c5984b2d9b2e36d432b8b2d1b76180c92c8425165e0fda596c6a316592cd61218220966335746c681e4823711c408d4b2f89c233ca596cdb50cae00a43c98791248e1b5c6ae8d8d05d62032593c5bd0752488a590c4d711312b1650381031351295652a8ac5028e2e7a58ac9f51512053c53f4b0f819e00ea584c18b005a2b9e3d887fe94af08c41074a398022080a43ac6690e7d1fae1b182768e270a040f246e58a3e0c4c01746df883e1062366d14316451b065d9814714d517ce0248d088bb71a1414c8409809644b21f2c32702450f5e00386cc8687480441b41fb89ae0fda0d7d25907ed00a60148d4d081217e42f983e907be0a3c30b86150c2207c427a86c103f60f94389912500d61e543c785fd0bf217ac1eb86830d0a121c222852d1a5a071c1a181af10061fc21a1cd831b4e195c68c41fb9a9a00a41ef83e9051e185c30a861103e217cc2fc840909ea1b040fd860700d61e543c785eb0e4e0d0c2c1855d0d061a1423b8d2d0bb649dc3f8918e8d8317f42fc8d871b5e369426b8445084a2f021f2c5fd0bf2365c6dd8dad09ae11146488bc0868701ac3ca878f0d0a17e42fe802907be0fa414786170c2211146a6845908ba07c430a84090c0e17ac69685db0a5a0d0c3a98db71b4e144c0d743438cae00a413c8b5684f718b40f2419797020fda08bc281165500a603587950f1e1a140148d4d0812181c3ca85fd0bf217cc69685db022e065c52b8513050219946ac86170c2a184422284f522da15146c98bbe832f181c6a6806b0f2a1e443c781970d0611dc20e8877225e45c48de86591b6a2c043a341978f2a195c035878f237a44bc5ff8682822f17ac2fc84090c0e34b42ed852d053200a46a6806b0f2a1e3c3418487022e295c2898657032d045e3c7806b0f2a1a0c23b84871a5a0a643038791165e2cd408b86570cc62c9c2288747165a1cac8988cb6822f1e4c598878f166a1e545978299182e32a46d8804b0dca10745908875042a14448958ae7013e028413783430c560b0c24c83a906ee473a014c4090c0e01ac3ca87910f1e17e42f581170d0a34b401485db0cae14b452b8b3280531e443ca81170f262ce401484090c0e01ac3c785f90bd60a6469685db0a5a2ccc3718683090e065e8988cb2822f102403587950f261e443c785fd0bf217cc0cb83e50c2e18543088d83088a13d46d28ce117861a1413d8bef17d610842138a391a5a1254121820911ce2c3c8d7811687cb01ac3ca878f0fd6183c30686850be617e420484f51a9a181c3c885eb1a5a0f946c38daf09ae176c2968a5717cd176e03587930f1e17e42f585da87cb0a642f985f9081213d46a6860700d61e543c8878f07d20f941ef83d70cae0a046aa8d490d06121c26b8c8d17d6012c3338bd708a21d1c5f486c11b19065e303806b0f2a1e3c2f983df032e1a0c34284771a5a1b7c6308b0908e2003c22c8085243e0012584c6270bfa17e42228b09084a32241408d86961300a403587930f221e3c5e8862b1612085437f8d7d16f5))))) (q (q (q (ReplayFast.packedGroup 6 0x319490c824303e6306c629812f004a27143dd80f71b39486600181d903aa0c2c0918c5700aa31941f181db07ba0f9c1ea91ef18a6487449a89b1244204244ec811113ae03dc0f3880f102a44bc8a4808b2432313a90ec0f301e220f290cc1db03aa02b423b8416a42f07540ec8a79020626f2579caf318a548560ed81d524312bce0ed81d9242a010460d8c6300aa31942fd83e30bea0f54009921d15e6487c4de823118da184491383330c3a193c38d9216a44f487c910921503b6076402080550026319400181d5024a04444eb84e101ee488e63a8303138904462fd85f5022148860ec81d51362000c0eb816f13b6052462d521fa42a076c0ec80411836318c02a8013243a000c0ea80f301e204bc62b81250a02487c00b802ea43f17ec0ed85f5130e25cc18184fe95e7076c0ec8af3139a005c4bb521d80aa319400185fb03aa17d40ec830b0246315c189812f18f21aa41728303242f13fc63a84e113ad4856631800307c607541ee83e703b2314c90a830b0246315c1898c790d520b940f9825b0ec20c2290ac22503b607540ec9215126a26c490b92198532023c0558c4ea42f015463283e307ba0f9c1ea9217183600248f7820d1042206492c915b07ee03dc0f35217804a48e41065215844a0154632800307c607541ee83e707aa076407980f1107a47bc0048c1b025e315c0928501005d06be00a805518ca0f8c0ed81d707ce07644a289a7002e28648fe829924220c2c10a825918c607cc1068c53144e208407a81aea42307640eb89a703aa27fc00181231466040c62b51fd83ae07544ff81db23fa251202ac00307c6076c0ea81d707ce0764008800b001e314c60d8055128a27fc4d3812f002e315c50c812304b208548fec0ab242a288202ac00b001e306c1ea83e707c60f7400891ef00aa089411591fd18c50156005800f1836314c908812f00a948560478c4e80ab000c0ec81d5001e315c091830b00160fbc1f28c2100aa3332908c00b001e306c00880030bf617b41f181db03aa075c1f381d9126a26f44d8825907ca315c01287bb226a022c0a28c4f18b602ac0b78215139a04244ec92058afe14ba8fec00f07aa0f9c1f183dd002247bc10480030bf647f411c8c6d0c3e183c327822106522e24901c6a30c15319e0018c66a3fb314c0ec89bd18cf04bc610405580060f8c0ea81d707ba0f9c1ea81d900aa004400791ef04b2314c60d8c630456286453c89bd028a04bc0788c5b18ae2bbc0b682d90245015600185fb07c607540eb83dd0bea0f9c1ea81d918ce358461a800d1a8e0964668822b143229e44de8145025e03cc6918d03160a05bc088812480a7076c0eb805300aa25128fdc6ad06d21d228fcc34b0441029e25080a6a3e338d42128e3ea3db0d3c1a38220a3d313848f3c4370e160fdc8bd8634a3cb15ac25c51df86ce02e249cc039007e12ac26f429592b2040c49c429185220f6c14a51d387c20f641a3829303fd47261628499092914de1a28549026a49e406545338a6e179c29951a78a9a14b28d0c08f074a06e28cec349059208541305199868a1c521d7c5d10391071e07786af233a0ba40e083af038e14a48cc519d8d5e03bc1da8121038e46662e284c6a32715ac25b469388e21a4a144c289051602e28c1c4b522ee0fda8bdd259119d238631188e0a2db18948f15167890e115a8b2c7b900450cb61968222a2bf145425a515984860024308861f177208146b5915584420ecc1a38028a27b185c1024d559aaa0812899c59d0ed144a60f9821e98df109c6375125a24a087a480c623120144963028202a23f1da436e40a78596029c06f4dbb89ae2faa6dbc5c30e8a1e0a6dac5590aaa058a6d8c74b1b5f1d3c34f876a9b5b0edc3c14da78d0636963458da3859a4832458c0110c2e22c422c8c550aa617042cc849d04ed32a62df8ca89b3f172c6284ceb99d61d72335c6290cd5066e2d4819a9b3b219c1fb45a58b4a066a598cb3114d9366600482510409365e2a585349b2700241218d7c9b1b188c15682229b0f16e41d187b29b07168413b4d7d84060e341024d79848a357630f82209ab335ac1218d558c0a08826a6c6ff0e0e35262a787249a831efc4374d2d884e0fd2690c12f004934663858bd10c69343e32382629a1317042e384c699e710941fb4cef872a02e2670c57d169932de125821e99671d143f84cad8ae209da654c54d07d932861a48c8c82430ed409085cb039132762e785d10d15324605a80ae991b0b3c1c380b8991313841fb4c7d848a318630f864e989b33ec6138c0383b607646014c2198c60f9462b4c17997205e467a4c038012300a1f2c1d503b20f92601c24300712fae5f583f897ff227425a4bf3913a2fbe025800097d745dc25b4be98a2a463a5aac22b041e2d5440c4be78d5e130a5ebc4250c6610645e8c79d119d2f363f3887a9787152c5e0c5c704ed2d1e31087790df92406342868b1202087a599c6ad05cd1b9e88c912f08361b9c1084b2d86060b8a58cc6ad05c90f5e067800707ae2bc603f8a15872648924e7c6f517110afe33282be9377153c39145318a9612ec29848658c362cda42ac35710a920961cc833524150cfe19f86b50e290afe15f86908fe317241db86fb0f051e5632b8c848f270e543b447918d460c041714637a41a1da431b878f966e1daa17bd1fb05ed) (q (ReplayFast.packedGroup 6 0x2a640f2406b80aa06bc0ea81d703b2269c4d880bf028a01ac2c881f280d701ac66841f3802606bc02a8cd1017e07640ea89b103ae269c0a4814713a2276c006831509261d0c0f989e1123e117c431449383b2075c4d381d5136202fc0a1814713a20f741ea836e8793023c63f431587c60f742fa81d90d62135c1848cd7138a15f435c876713c102fe0eb81af00060754660816f0afe02fa0f9c7270e8627840c3c3830eb902fe0d781d903ae269c02a80130bf617d427b89d70b22061c8e88cd719a2132c00181d5198205b41ac816f0aba26c460780071846072c2c08cf10cb207cc047808b017e1cdc2de883283e707540d781db18fe06c624380ac835f004c02a80030bf617b40ea81d703b206bc4d389b1109605141e481b103e6348c18a8d030afe35ec297851513b10f260ec81d5035e26c40eb89a700aa004c4258145001a000c1e48d1b02de124c4eb84d90afe352a249c1d503ae05bc2fd85f50ffd0f260ec81d5035e26c40eb89a700aa004c4258145000e000c2fd85f5079230ac0b7849313ae1ffe2bf84f6892713642bf8c38879307640ea81af1362075c4d380550026212c0a2808b0006213c0b7816d137a164407b89c505b227341d083c906fe0af40c587f90ffe310c3d881b70bae03221e4c1d903aa06bc4d889c50026003416c89cd0742000c02a831503ae269c425814501160f544e081e900f2203c4ea87bb092600941e48225047208ac2db85bd13b2278c5138db7101235a24dec3f710ce21bc3dd87df004a03f4160837b03be270403c89d50b2a124c0c58ae70191213e0ec81d5035e26c40eb89a700aa004c4258145011600341ee83e7109e26f41fb886710de1eec3ef802501fa077c14789c0937b076c0ea81d9035e26c40eb89a700aa004c42581450116321c05580ad00060f741ea84c90b22138426c8d371a521a8426289bd03160e0c4f0874306dd26f60ec87ff0f6200b433c89dc909f07640ea89b103ae269c00189d1073a0dd44de84c90b22138426c818b1a6e34a43fc86a117ce310c42782e9036e0d942de87270fe2278a4dec5fb0bea07644eb83f710de1f7c07e82eb2411212e0ec81d51362075c4d38007001a000c42589bd02da27440a38a50937b000c0068007109607640ea89b103ae269c4de816f13b60524528cd1b14a22bba4dec84b03b2075c4d38315137a294607b806a937b0f8c1ee83e703b2271418486a305b2294467d8c27137a09641318af38c3e2ca24dec3e307ba0f9c1ea81d9137a08e41158c1d1aba33fa528c1d9139a07544d8810913b246143dc915b14a208945778c2f144e350c11883131a9e20246ab4a27944e0882577d18522b6076c0eb8b4903d2117454cc2790105294601281e7185d289e2fd85ed0c4a14d2425cc351a8e06c40f983151a0646143dc8025044a08ac11c8d611afe187c110830b13e2147c1948d8e862b07640eb89a703aa0494091811113ae03dc16c89c483e707640ea89b103ae269c0b689d1028e348a0d8c1d903aa26c40eb89a702de276c0a48d22835f004c0038055000607540ec81af186a04bc00b8d03024a048c18583e50a0200bc6b041af8026076c0eb8003001a001c0d781f301e203cc1fb886f22fe07a413c80830362005c18a81db03aa075c5f78c1f015a0134615845102dd20261f183dd0d52187417283090a63183438d864e83e7000c009800d000e06c400b81af0a6207cc0ea81d703b20494280880905b2289c07a9284901307540eb89ff02da28ec6158151062914c60eb81d513fe17ec2f68c27020a294418a804d185648140b7431583b6075c0009185169221bc8ad845d07ee020c07a827903d107ce0eb81d513fe07640918a330206309a0d8c1af07c607540eb83e7243a36744ff8a1904b208240f982151466040c19b83a1062a46144258809011601340d842958d460b920f9c1d703aa27fc0ed80ab1442023c60f812f07ca320a0d7c3e303b607540eb83e703b230bc097801719f6048c0d789ff1432096410a80ab03e628820d7c1d903aa30bc0978cfb0246005c1f181db07ce03c40d78aef1532096410a80ab167a07ce0478c8a835f07640ea812307c6075c1f383e505b209640b68afd14f2051c68d401380aa0f8c0ed81d503ae0f741f383d518ca004c0d7895513fe308453c8c5301e2487454c81f323dd06be009805518ca000c1f181db03aa075c1ee83e707aa314c14a83590a6205b44a281af18b6308460d8151001247f48c2429598a6004c0ed81d715e625144bd829501e225dc16c897295e7314c009805518ca0f8c1ee83e707aa48546108c6718c62bcc90881af0616306c1068009103247f66ce91ee98cf004c6108c5300aa31941f181db07ba0f9c1ea81d918ce306c601804123de48748fe82152421319e1048c5318ce004a6ced15122b60fdc07a81e69843076c0ec8225002e010460d49c388ee02b2009c1d903ae004c4d34531800607540eb8359028e05b462d401395e60a540ec89cd2442082400185ed07ca30841948c79138614c400949c383b2147c4ec401383b607645798295139a24d40ea89b1242a270c10a804100aa31944eb8c5309c203dc9118012852b2bcc00185fb0bda076c0ea81d90616048c62b8d9d044a01041108c1b0c4a31e429a851f052a005c4ec4d9d800607640ea830b0246315c90b8af300aa) (ReplayFast.packedGroup 6 0x1c4447381d913a6076c4bf85fb07c612648e487b30c4e15243918bb08a73075455a85bd075207644e981db12fe1e1c2fd83e303960d0419b8345067a2bfc5ba8bb116ba2bf45d7849916521c8c4e886e10dea2e9c3bb8ba90a7222ca594c6270c8e12545cc88e50a8e22e257ec5ff07ce190c9064aef81961ea63d887a8945f07540eb87390e5a28ba576c1d503ae1cac55fcb8115752a8e1ee83e7051d2a6619486a90c461de48eb86ff1532153c55191f705ca03bc073822304420a941ab920f0a5d2a8e35483290ef2188c37f8353157e2a8c364860a957f188c1104aa38c460ca435487790dfe475c2a787250c7a182a54cc36923f60e441714a8f88e2003c26e845907d2103a53cc5131675294607b83f892170fcc433886b225e45c420c8b9f096d240e4858902942b167c50a4a4d8f4612da519c0eb06ce0b9a513c27f03c928860258aec943307440e685150215278e2128b0693c3073c0e9804700c1276e1a88557028115062a086b30e292766432878293ab037c5ca80e093a30d4c3658724939b012400044f389e213cc13b49c5809a00024e0d23105e6180c4dfc65f0d7d26f622c849b08b526c63b3838b05fe2e1a4d3c00b0819264642b880e931f000c91f498d89b20fdc435917112c1262e2e8878293130c0c35186dc930b0b9c1a382e892ef11c422a497388a222c24b7c3ab040e32845b0496389361aac2f586ab169a2f0c262496189b212da27bc27f22c207a43ed88128927187457d43c781d6490205fc00300fd014e05f84af0bf617d42ae83c708ee114402984c9092612dc44a912f09f213dc30986df081d1e168d2889480a70f1c2288477017e17ec1f181db03aa075c2ff83e703b215740298087115e011c249840d0826183c226918f0a0214542898c5718f204a41988b5a8927014c0ed81d7010e124c001804703b6075c0298087078e11dc05f84af0bf617b40ea81d901560a644b0812502461404296830b06621e146314961808e076c0eb8053010e0f1c23b80bf0aba2fa462b40538aba02fc1e38451008e11dc0ed81d503ae07648c785010a2a014c03f8c5701ce0492029c5fb03aa17fc0ec8003024a315c6818007088e309c213805292ab10748c584b2928b076c0eb800d00fd24d64b18019137d213e3bc924290970c0c5b043c783b6075405683c69013010401d800904b50f1e025845708ba076c0eb8493010e08cc1e38c9f194a1ffe32b8c5c80a7014c00947fd808e315a3e4c1db03ae0f741f39112878f186c1e386f98c1a480a369c6550c050f1e1e381db03aa02b4249c0470096313a1e4c5130a2a344a1e3c45708ba02fc0ed81d503ae157404380ad046636ec0258caa846717ec2f685ff0bea012c62341f383b60754056405383b6075c029898500a229320dad19b083106be2fd81db0bfe076401c804100161112088cc9b0afe321a083c75309c20bcc35f40bf83b607540eb804b017e013402381af02220034083807e835f0f8c1ee83e707aa2f942bf8c5a82230f741f3828f022104c62138c2a8223076c0ea81d70106041e22880ac817f326c2bf804d190d02562138012811b309c1158cfa80d71d4c5ab405583b6075405540138bf6076c0ea81d70bea0764001805500260034003806b128a24d44aa808d01e603c44c3897309fe1b2c36886d30d6226344c783450a920e0c2cb8095022205bc4c581490316348c6158d1b0ffa487490082390e3102560ed81d512aa076449a81d7128a0f8c1ee83e707aa04944c4810519f6309c681921d044a08e41158c1d18c233fa046c1db03aa01ac4aa81d9126a075c4a28013000e003402a800307c60f741f383d51846303c6688cc7011a041c0888095130e32e42c88543024604c40f980bf036a33042de816d035e264205fc1db03aa25540ec893503ae25140e58145017e2bbc1a0823306f604cc18ac1f910f107ce402880723a207e40c683c7026506be37d8db682630efc1e086f90319041e0ed81d512aa075c4a2816f13160524660409587c6004c1ee83d507ce00346638007184601ac02a8cd1012a08ac66582250472337430f821f053208cc0ed81d512aa076449a81310006023460781d7128a072c08889870b22041c8a98aef22560dec0ef818d08be0f341ce826e820f01ac02a801307c60f741ea83e7001a331c0038c2319a202541158ccb044a08e466e861f043e012c1568c7e812b076c0ea895503b224d4081897707ba0f8c1f383d5198e258405f8259042a02ac4b7809518fd02360ed81d512aa076449a81251312041465c406b8006004c0068007035e01ac0838c23002e0f741f183e707aa331c02a8cd103aa075c0f9808d02de2b04660814d017d07ce0018013001a001c0d7806b020e308c00b805519a20f741f183e707aa331c0ea81d7011a05bc05f81451981041e611801707c607540eb83e703b227fc50c8259020e08540918a33020632e2083c1d703aa27fc0ed80ab07922882046c013000e06bc611806b002e0f741f1800d07ce0f54663805519a2000c0ea81f314f2096405f85fb0bda07540ec808d042a048c5518cb9020e2afc0269205198102360ed81d501562a3c0468c7e83e733441ee83e307ce0f5466381db03aa075c05f808b18fe02b40f98b8504f2114404141f383b6075c1ee83e708ba1f2205fc1db03ae46145a4915b08ba))) (q (ReplayFast.packedGroup 6 0xbe60ea878d0f162b5457e8ad682a30754063814703b6256c29c83dd0bfe17d41f38019158205443c6878915aa18dc56c4151818e07540a3853903b6256c0a5800110de227400c8ac1002a03c41ba80c30bf6072c0eb85ff0bea1c4443c83cd114607e422f813301a629540a88ad107e60fec6ca844f0c7e18e43058b370d5613d20a8c5ff0bea16440c6804f08ea0fbc27185150971031e29c83e303b607540e581d707ba17d41f38a0912920e740638a6b0ed61ac40a886c70d8a28ac52e8371067a03d42a18c0f062a286c57e8a67058a21e40fc8847026e0be400a801903ba343c5294315802e0b0418a813682a317d41ee81d7018e29ac3b586b103aa28240a8839d03b6252429c85ff07ce29a41a285490ac6483453382c5093215a42c7837306e2287451586951436005c3158719120a0c0c3d88297009e033234ac3dd07ce34e22c7c1d703b6252424c82c50a920d143c586b103961c4439883cd1212239c621869500d21c648cc86290c56294c348858f03ae076c4a481d5141217ec2ff81a701961c5600a844c8b1f195c2c787048df70f8c1f3867d042a223c12d458f8cae075c0ed8949058a075450491ab236a163c51182730d020a0c52c80910059163e8d0808f18120a822b4c1d7018e29ac2fa83dd1b5e1da22b1c5f507ba1da42a0c8650ed50d6e2f683d50ec22762063c1d503ae28241ce853906ee031c53483450a920d6c290c751082b1ab43a643cb8d4a1d321adc78903ae076c4a481d51412030c2f681cb0bfe0f9c1ea8db306b61e0c08a85bd0796189c9068a67058a2eda1e5c1d503ae28242de878903b625240e583cb14ce0b1424c87110f6624243ac8718879707540eb8a090b7a1e240ed894903961dd4494892d125e48043888719056e1d6451188b90cf2123452c435b8f12075c0ed8949018607540e586e106b6189c38b88fd1212248c38882b7058a288c53386770ee204521adc6e1018636cc3c481d703b625242fd81d5039617fc2fa83e7241a36ac53382c50c52198c3888a5314aa24bc48487710e2a150408a86b114ba0fec27a86a9056703bc17486fb0565031e1bb87890ea207540eb8a09073a076c4a48539018617ec1f181cb0bfe0f9c063874b022a0d6c90687230e4a299c37086b1058a1dc4493892f24ca1c443ae833d0b1e28ac3658a5c86b7030c6d981d703b625240ea835b14ce198c3328a55143a0f2c6258019002e294c3238a1a8797076c2ff85f503b20f2c323843f1a3a00e21e5c1db07ba0f9c0ec80410076094c5be435b83ae076c4a481d915fa190450d81098082005c62540c78ea217ec2f683e307aa031c3c187210d3e1d32063c1d503ae282429c80c303b21bcc3788a370252040c3bc8d16818717b41ea8727018e1e0c1ad86f30de2030c1b181d503b204a42fa83dd0e4e1da40ed81cb03ae17fc1f38ab512fe2ecc52189d317522dd43c485970706042429e85b7066e0e8468687531a221c6c9068baf058a12643d940c38e4e17b41ea87830dc217d41ee876903aa072c0ec85630ad615a41e589a5136a1e2406181491356445c559853d106e21cc29040c38f1207540ec812903b6072c0eb89fd128628c45208103066e0e8429e85211a1a22a4452875724ae1cc441880c302690f2e0ea81d708290d6e06385f507ba1c9c3b481d503ae0d6c1e5841582aa053c3998a0e87971c9c2f683d50f061b840ed81d7145e0f2c20a89ab0292250c24c848d148a19d451e4415934a15241a285f507ba1c9c3b489b50f1215a42b181db0396075c2ff83e7082a22e43138907241a1c543aa87b3135e05244a182c5148926be0ed81d512a60b1455b43cb8bea0f743938769136a26942f683d50f061b844d783ca945f07540eb8ab90292291a4dac1d503ae2afa4d7c1db03ae26ac0a483a51286287c24c8677148926ae0ed81d512a612642468ab70cea2aba4d2c1d503ae07644d28149135d0f2e1e183c1078a15a42b181d50396075c2ff83e70a92105445c8627120e239490687150ea61a4455b814914890d6e39385ed07aa031c3c186e10bea0f743b481db03aa072c2ff83e703b20f2c90689ab06b62ad44bf8bb313a62ec45d7878907060d142a482c5093226d42e992570e2206940d08361805a05e4099435b83b607540e5835b06c214e40a38ad715b2256c5178ad49357076c0e581d703b2290c5358a69129226ac533835b06c228be3c483450a920b1424c8711136b242447387150ea61a421e5c7270bda0f5406387830dc217d41ee87690c4e0d8c1e54777828e165c56c453983aa075c0ec89b5028e26aa20ac78b068a15241a187168797076c0ea81cb03ae076455a897f1766290c4e98bb10f12165c1a285490e2e2414483926123922ebc33a8ba30b76123445c40c78bea0f74393876903b607540e581d70bfe0f9c0ec81150f0e28bc5768ab512fe2ecc52189d30b7a165c20a82c505820adc5d78aff168a483432186450cf22ec45cc8ba30a92006424b809110760f2c3d88179018d10560eb8a430bea0f7439387691766165c1c181d5156a16f41d481d913a6076c4bf8787039617fc1f38539079a1c4449787770dc22ca45d7920d082a2ec43208b99092e151c3d9441583ae290c2fa83dd0e4e1da45d985970e52075455a85bd03b2274c0ed897f0f0e072c2a488b9092e123420a4b298396) (q (ReplayFast.packedGroup 6 0x26d43a58929125a24bc2c48db3240205445178afd0c82042450b415183b6075c4a181cb068a152438c88b90eb612343888a3d056e19e450f411f818e076c0eb80bb0292250c2d880c30bf60f8c0ea81cb0bfe0f9c08f8a45241a19dc33986750ac6287c51e80b102fe26d415b808f091a329465a87890ef221946588721195628bc386870f1b51047e06381d7017605244d280c30bf617b41f181d507aa076408f8151145e18fc1b98a310252040c68b8779062905460ed81d70292250c50f808f09320b143c681530b6226940e5854902a222e4418884311ca310c1508495234218ac0818ccc82a3075c2fd81db03aa0f742ff85f50b1216142b08a49147e1dac2b1817f0cf602c464f8c9b0c5213bc2228a3a823f031c05d81db03ae05244a184990f1a16c44d281cb0cfa1a0451e809102fe0544517863f06e628c452081030a7a047a0a8c54902a105fe0eb83dd0bea16242c28a49147e05ee283876a82a3076c0eb894309320b143c685fb039617fc45c85e311ca174c24a80cb0c4e18a400a844d1475031e0ed81d7017605244a18153134a030c0ea83c3075206940d083a50742045450f8a310cee18fc5228a2f093214dc00b9149142e20842728215041a35dc3bc85b8817707540eb80c7156a02ec5d7815107520e9408a8677168505460eb80c71486075455a85ff07ce02ec5d7920d0ac61b041c1859703b2274c0a88bb10a920d1417c81db12fe030c0e5817b022a16f43ba892d125e22e4388848d056e2e8c33c8b4282f7076c4bf81d5156a072c33b867516862e8c15b85bb091a1eca099c8ff0e3102ee0ec80c713a605445d88549068a0be40eb8a4303b625fc0ea8ab503960f742fa83e7058a126405d86c10ed60604099837b06fe05ec0bf8b5d164a49fc00b8d3915fd06060ec89d303b625fc0ea8ab503ae0ea40d281a1074a0e8408a853716862dd41ad8015002e467457f41338346126416287b3079a05f40c08069239600b40cf813283470b140d140bb858a15241a283830176068e0d481a703460f3403491cb06c102ee1c1859709320b142a483450f66178c0d281a10ba600b40bc80ba82a30be406381d913a6075c52181db12fe075455a80c30bf60f8c0e583dd0bea14e40a88341066e0cf457f8b7516ba2bf431f8baf022a12642de83810ed61c8442a86c10dc22e642cb8547164d0e060ec89d303ae290c0ea8ab503961ac436586c7174e1b042c8854319d50be606381d5156a030c0eb83dd0bfe17d41f3878d0f0e1e2460c8baf022a1b0490686730f1d0546063858f0a7205440ec89d303ae290c0ed897f03aa2ad406185fb07c6072c1ee85f507ce0f34905887900d2472c1c092650f962e641e08aff002e14745d382f90ed61c9436086270c82165c0d5823d175e077424c8665019a2c9402782968783031c2c7853902a2076c4bf80c315fa0f0424c8bae8b1f075455a81d707520e8408a863f16e914e60eb80c71486075455a83dd0bea0dec1c18b5d0c8a1b021e0c1d913a6075c52181db12fe075455a85fb03960f3490591cb24ca0e045cc885505f22e9c2c8854301e61ecc0d181328703472c034854709e90be635886c50d82165c3ae415183b625fc16082c515fe2bf45d740c78186076c0ea81cb03ae14e4063814706ea256c0a885d50bc217642a1853d0a8e15245688ad315822b5c17c8373022a0e041e0871105820b1453d856915a90f062fd81d506820cf453d8a9d0d9621521c0c5fb07c6075449789210ee61b8439086b10d8a163a1b9c5fb0bda0f8c1ea86f1062b1c8c4ec872085f307540eb8399073e2a9431f811482a30754063814703b6256c1ba853901860f8c0e581d707ba054453d801705820d0417c811507022b543c68499062a0e64552863f15ae18ac1b9927f019a03c43e88a9d24021f2c38c80310d622aa21b9c3410582005c0ea81d707ba0f9c027805902f22c5409b82970fda07744138030862b0d041608017079a0c5403483728703076c0ea895b039619d433b8ac901622a4424686530736303457742f98a720d040ed81d5028e256c160801706ea072c3c3839f062a1c441e68179125e01a406685d70ee905460ea80c7028e076c4ad85390186072c0eb83dd0bea0be40a883c1066e0d1419e8aa515ae2a7457e8ad5093218fc08a83810dc21bd456985b50ee624b445c87770c8b1b1c3b5438183aa051c0ed895b06ea17ec1f183810e462e243bb8ad90c4e1ac43ae891d24c2472231fc5fb0bda0f8c1ea86f30e4627645c4415186ba05422dcc5ed07aa10543c144e587ba17d43b4876b06b61bea0a8c0c7028e0be40ed81d512b6030c0e581d707ba17d40a882b7058a2a4456a85690cf219dc5608ac9022a36c424b85b90ed21dd43bb88b282a3031c0a382f903b607544ad83750a72030c2fd81cb0e2221e41e6892103f201a427a8ac102a22a742728ad710aa1ac436387770b1f1d7456c44e5818e051c0ea8151153a14e40ed895b03960be41ba887903f20f3403484f5158215a456a845f0e22228c490814b07ba17d42c7876b0d621b44568859101a505460e580c7028e0be41ba887903f214e40788151026d034e07980d3169213922c7c0c706ea051c06181d503ae0f741f3877715b206ac3ae86b50cca2a7469c8b148ad317fc1f38645241913d600c849709c704dc1b9c1790199) (ReplayFast.packedGroup 6 0x42606381d7017601a40aa81db03aa053c49e8031141612643c6815703960f742fa8109023e04fc8e488e5029a22e209fc0bb00d205540a78109018e075c0ed81d5127a00c45058499058a1e340ec89a302ae030c2fd83e303960f742fa83e70c4e04fc37087790ed236cc507858906ee1994419883711722c5493292010eba1ac43928a0d068a18ac19f83cd13e627e41cc81ed13f60ca412d413f8c4e047c08481d703aa07644d185fb0bda0f8c1ee85f507aa1e0c3918a0d068a18a44ff813f029205362c48585141e05ec5024149823e04240eb81db03aa24f424c82c50f1a07644d181cb07ba17d441b883b03f21ec49308137019a1a448a987c30292283c3b580d30a0e27e407a8a0482930afc3318066827f075c0ed81d5127a12643c685fb03960f742ff85f5002a113c8a488c10ed6283c2c483770c0620cc32d92650ebd047e0eb81db03aa24f42fd83e30c36188c310867d0cf61c8c4fb80b1140628340498cb1193e323c314862b0dce44d2084c1d703aa07644d1853d0a92281c1b98a0c818f075c05d8069029e05540ea85ad140616bc08a83dd0bea19ec063837706e2283c4fc876b01a71b3c30040c780d202ec0aa814f03aa075c2d781150b5a280c34089f7073607644d185ab140e0dcc506834503b624f40188a0b09320b140ab81cb239e18a489c8416806302ec034814f02aa07540eb80310b5e16b408a8675140500c605d806902aa053c06980c703aa075c2ff83e7241a158c50783770b121e2431381db127a07644d180c30bf60f8c0e588b9106e247c41488610eba1ac401889ff003210e41f78109141a2bf439080410796312a084c6b103aa075c2fd85f50d6613fc50240318d6207540eb85ff07ce48342b18a0f0c4e076c49e81d913460f8c1ee81090ad228344f986b5002e0b040188aa913f1034e0ea81d903ae268c2a3854913fe042450640c780d2075405d8155029e075c2ff83e7241a158c50783770f12076c49e81d91346030c0e585d7091a125c50189ff0cea19e4084811513ee28341cf82b7068a2eda034c0bb0186076c0ea81cb03ae0f742ff85f507ce269406389fd12a605440698a2f068a01a42eb8499091a125c55b8aaf155619d433c8637022a2a344da83a7056e0e0c5db4069817626940698a2f0a920d140a881d503ae031c4fe858b03b6254c06181cb00d204542d788b90bc624b42e99257023e1dd41e184f502922aac00b856914ed047e05d89a501a628bc2a481cb03aa075c06389fd0b16054403481150b5e22e4472891f125a076c4a980c307ba17d455b91c902a61dd43b78769077e1c2c3ae89b480d3054405d89a501a628bc2a481d503ae031c4fe858b0396047c2f192570ba622e4483834503b6254c2ff83e7029a2abc034920d0cee189c2b18a8d0e3226d415b80930d6613d40648ab1027e2aaa034c1d5018e054405d89a501a628bc2a481d713fa162c0e5811f0bc6495c2e9834503b6254c2fd85ff00d105360a880bb134a034c517854903aa075c06389fd0b16072c08f85e324ae174c1a281db12a617ec2ff867500d326bc03484f515561c540a4d2570ba6138a08fc0bb01a628bc0ea81d7018e030c2f683dd0bea0f9c1ea85ab0b5a2acc5578675156e047c33d81330ed236cc3c18dab136a199437b862b162a182c53b81f1051d04ce3bc85fb0bda0f742fa852d0a6a1aac074874d02f6131208fc0c703aa02ec2d68aaf0cea01a631380c7135e075455b80bb134a034c5178549068a075c4fe858b03b6254c061861b0ac647244da88e511ba0e0c0349265026606ac35886b30d6a198c3328ab1152e2ab408f8b1481a705440ea80c70176075c0a4814d01a616ac2d78ab306e604520a8c1d5018e075c1ee85ff0bea0f9c3c687870f122adc08a8abb241a0d6c3b5414d83aa031c0eb89fd017626942fd83e30a8614f42a38ab115662aac1b98115021226bc09f814d0e461c944e886f50d8a2a5c55089b506fa03c419e83a31101053608489af03aa2adc0a481db12a6189c3238a77002e033403488e5092904fe0ea81db12a6075c4fe85ff0bea013c02d813f155904262ff83e7021105260ea81db12a617fc1f38499092e2adc55581098c824832069c0bb03aa075c06389fd0b16076c4a989a5039617fc1f388b91066178c48f882923a247fc2e9925701a62adc9068afd0c8229dc55582c1068213d2069c0bb03aa075c06389fd029a162c0ed8953134a030c2fd83e307ba17fc2fa868d058a034c358876b0e4a1c844da86270c3a06ac3318665155a2c540848ab1023e2a5c19e8c2909ea013c09f8aaa823f07540ed895307c60f7408f804f019a005c18481ed14ed047e1ee85ff0bea0f9c14b84750c2207b41fd864c821307540ed895303ae27f41ee83e701e61ae44318a97009e0a5c0ee81ed14ee005c1a0823c81a707540ed895303ae27f41ee85f5030e2aec3b586c50d8e2ac454b833d06f613d406940c783b6075c05d8149128604245228499058a075408f81150f0e031c2d889a5018617ec1f181cb07ba17d43ba892b125a498424a862702a61da44da85891172152451781510e49054e1ee85f51b610546358892724ca24b40e581d70b121d7445c837d0a8628943658a3e821307540eb811f022a1e1c06381db017605244a185b1134a030c2ff83e703b2483431385630eea)))) (q (q (ReplayFast.packedGroup 6 0xf9c063828f011e00c40ea81d702e2076c2fa80690ed234fc066813102661ccc39589828267260439c89a0826300c40ea81d702e234fc2fa83dd0ed217b41ea87830d521884047803103aa075c0b88d330bf6076c2fa81d9238a34dc3a9894f12760acc66084f901e62652066c03103aa075c0b88d3f0bea0f743b4808f1a66076c4bf899b0e5a1d4c4ce8d370d4618541818b2d0c7e1b5a034c0c707ba0f9c147806902a6116c04781db006207540eb817107c60f742fa83e707aa1de433d8d3b0266223c4cb876b0a261d343558be280d3031c09f83dd07ce0a3c027808f03aa075c0b8803100d203340a4800d0bf6076c0eb85ff0096021c6438d2302ae04c4223897a8293076c0eb89430e4e34cc32b8275105a234c0a483830ce105260ed81d71286162c0ec89330b6217ec2fa818b0ff2217c2b684af198203c4079897112fa0c0c27c40cd80d216c439380c7027e0f741f3828f009e023c01881d503ae05c40ed85f5010e36c422d8d230cea03342c583750292062a066c39d0b621c9c699865703b6075c0a6894b019a34cc0ed81d707ba17d42c48585129e19c44a3876b11ae1b141ad9259129a3004697414d83b6075c1ee85f506ee0dc44a7894106061daa063c13f009e023c01881d503ae05c403481db12ce25ac49f85b1018e162c1ba818b0e4e05263fc885f0add04fe0ea81d702e200c404783e707ba0a4c6998c5b0506076c4b3896b018e1c9c49f83750b1601a42d8839d019b15bc456885306c9031e0ed83dd0bea1da469f873312d9023e04780c388ba1162047c1d503ae05c40188d3303b604fc0ea81d702e200c4699865700d2076c1ee83e702a20a4c02780871a46023c61580c30b62053432b8089017634b4434912b10b609c4338866f018e00b42e988ac818700c40ea81d702e2023c6158d3303b60f9c1ee81510526021c691804f0cae01a42fd85ff029204c42238d2d14a621a442d86710cde165c58483751731023e0ea81d702e200c469983e707ba05441498459009e01e4147865700d20f5400a8c031a3e055c64382b1011e288441688d30ce219bc1628499019a030c5118b4306ee165c5df40c383aa075c0b880311a66195c1f383dd02a20a4c1478c031a3e116403c8157190e288441688d30cde126433888351136005402780690b62030c0aa415783ae076c04385fb0bfe0764587803904a611120aacd1f0cae075c1f383d5190e0ac404791b7143e20b42c588d30ce219bc1c182c50932062c57380cc82a307540eb8171006234cc034815118b6011c0ab80bb02a9055e0238c87011e05568d6879482a3076c0eb804f010e01f400380f4829b321c0a4c08f226103d669185fb0bfe04c4069c447002502ee0ed81d50175031e2c487330add030e39981d503ae05c469f8c1307c6072c1ee83e707aa1d442c4874d0ade1a7c35586a510be34dc5f18d3b1062133428284b48163183438d864a80d719540354069806207540eb817100d202c406180c701ea17d41ee876b1a66076c0eb856301a604fe13c82810506346c62d811f801a01f2069c5fb0ef20f8c39180d3111e045633d845a81a734bc1f181db03aa0f741f38d1b051e254454586290c562a0453a80d304b6316c311805b11822e146914109868a152491540f5882a030a069c5fb03b6075c2ff80870889031e0a980c383aa075c0b880311a7e34cc06387531a6e02c433285ed07ba0f9c1ea80c301ea2ad453f8a8d0e56034c55e40f58bda07541ee83e707aa1ccc3968a8915222b6c069c7830cfa034a061c1d503ae05c40188d3f1a66031c3a98d37016219942f681db07ba0f9c1ea81090e661cb44ad8a8915b6030c3c180f5159104260ea81d702e200c469f8d33018e1d4c69b80b10cca17b40ed83dd07ce0f5455a895314fe1cac0618abd155e1e0c07ac67b01a71a743058615051d031e0ea81d702e200c46998d3f0caa17d41ee8769016201a46098ad91576162c39c837515c6031c1af81d503b6257c16281cb079a117c0c5805900b62d5a063c1d903aa26e419b8345154e18fc57040c38532076c0ea8477018502c601881d503ae05c40ed83dd0bea02c43b48d3f018e03d456c8abb12be1ce457186770cea034c0618a9481eb0f9c2ff81d50bea0f7405887690062075c0b88d3f018e483469985ed07aa1d4c69b8109156a1cac07a8abc821317b40ea83d50e661cb456d80f58ec21e0a063cab715aa1ccc56e40b182a602c4034803103aa075c0b883dd0bea076429080d3136e2b2c56e867b018e1daa069c1d50bfe0f9c90686750ac62b32058c069006207540eb817107ba17d42908db108ee076c0ea85ff07ce034c90686770162321c07a895f01262a5207ac3dd0bea1502069c47703b607544ae80d31526030e05880c281a717d41ee81d515ba1dac0ec89b70cfa031e0698a9f01e2330205dc299015501a60eb81db03aa24f4018817107ba17d40348a0f0ed2054c05d867d0cf627dc0588a030187024c64340bb8bea0f743b581d703aa07644d180d30a0e27e450280f5198101a60ea81d7141227f40b880310ea21ccc20a8d3e806317ec1f181db03aa072c0eb83dd0bea076406180bb00d205540a789a3127a00c4505878d058a12640638109022a054c1cf87690eea283c493892b124616241bb926524c220c43ae84950a921ac431387251419) (q (ReplayFast.packedGroup 6 0x126c26486070e56174c7ad86370a02147c26180e91e2918de7ad86370de7195c7b446378c0a457430187050f6e1e748d5841d083611dc2138de30ca6243478a45d389361cac26484e10ba6140428f86070e6d174e264849b0e5613842e98c7f0e72181c77d863710ee1edc3798ef101d2130c26285bf0a4a32b239cc47d08da115a31bc41d08ee116c2be86368ba7181c301879d0ba6140428f87379df6130c0748ef08e6704b401245d398fe181c2e9841d08ee151422d845708da3bec2bb82771de203a429284c28e573dbc2708f028e3315748c74715a2ba180c8b8879d0e231074387c4771602116a386c42507ee4a045dd46fb884a1b1e63983f68a1314247b78f690cea3d6c36386e38cae180a363d25908be0fdc28f84271e2a378c329c0e912f1142636386530dc6142432b8f590df6140428f8f1301d233842b646fb88be23e43798f1301d225e46f086f7884e4a12379c60706261bbc3b685970ad914662be8f048a134574301927d10ba1e7492c845f0a120fdc28f8519084e108437986470d7e329c6518593027d1bce17986f19de23744373c007228d1b8e7b58f5d0dc619547b985fd08ba0fe4437886b24b21b2c78146e38dc2191a329c6750ca51b3e22c84570aba11dc4aa46539ed6143c367925907f2194c370c2f31e051b3e40a88ef13823c0a363cf471e8a3d0c33a8f3f0d8e19547a485fd08ba0fe4437886b24b23bdc365d17f10ba2702363c64705e63bda360c1210d823cda362c425052d1b0679c8f350cee3cc42f086910cf91a562be85fd12c6116a2e9c3130c0a180c3828ce50f3a46ac3b6841d0ba62c5a348c6070a02147c78480e919c2131c79d855d0caa1d4c8ae885d0f3e1aec371873a8cfb117c30186551e7615f42fe845b08ba11dc586445f8f3a496422f467789ae19d628984948bb317647a2467384d20792332c26703c913f61168d71237e208440c914922b609ac0f244fb89fa17bc27d466390b20fda32ec6470ca60fe4437886b22fe21744df81e88ca7198432e81e90c821afa323d15d0e0a49f442e917f0d7e19a40f446458a2a278a320c85d102518fe1408f688c7308b4212883c8c6f3c14314c6551dfd180630386050d0618ec37f45e189c23bd22ecc4e11ded1646303859108b1175e213822b1079175626b84f48ba711dc14c868a8ad311cc13b44f58a2a1252090c569024213d22dcc2811eb116c61b7815702cf11742b6927c8243181c0b3858f05ca481c1858325024216c43bc8597099b3c844e285890e09048609084cc8b6b138477d45b186de055c22e856d0e0a452c8d58213138a099c7938f2b00d63c922c7c0ef099b3bec2708f5a82cf181c26682e5240e0c2c18e83250b1e059c3bc88ab0b62165c2c445b1a4fa452c22e85fd09c7013479041678b6211640ab836f0afe059c7af86590e0a138c8d58211045602e46ee800701ae01fa0abc3db070e0e240ab45b188ba0fe493e886710de4464000826d0425055e22b81570105163e3038f310242163c2d7c7790b2f15f42fe859188e62e6a2c7cf1b009a3cec2c5c6592295133600180ef1df63d6c79884cd0b13195c7ac456d8cb2195c7b6456982f6126c2b1c4950a2a143c32b8f128a8745241408815246115062f385828a73115c22d845d0aba2faa1bbc45706ee116a27ac60709ea3cfc07782e5024214de78e804d2296148632b8f428243181c2bf87d7137a131c24181210a46063a27acf4509ae13d47a4851d8cb2143e8b98505a4fa030e2ae80c289eb3d1426b817b1e1622ac78e84e58a2a27145ff44e3a29649f402980c2899b1384179915d0e0a49f43ed917f08ba128e07f923102ee09e4042449b89ae1364780449789ae125625a8895112644bc8a8845f87f22e4420e43778aba11746dd42f786ee0bda10bc615042d04260e88108889f0eac8ef44398cb21cda20ac6af13610f9630a896e879b0dc441243cb9162115a1e1c04717550f0601884a28707151c2874161870605820d2c49b0349068e35081a280d30b1403443bf8692474a1d7c007161d0e9e3098b5081631874058425f8c2a26220d9c6af0365097612f83e104b90e9607383e487470a0c3ca439f8c2231f21cec6a523ad0e063528b4686eb1a8c596417b81ce05ea1b9c55513a10d861de898a86bf0ef41d7435b980645621a0c54f139d0cfe0778be6867b0ec46db43158b4e1e4a17cc6af22990b0630b8c54857f1abc5c342b38dce18d2150c45d08ad0a5e26b823d9776144c50842178d460c0c59682e506b2000c45f420d886e0fda0f8c3550279072e06183f883570e540d4c5a30ed1069e19381a723da03220d3c32701ce03241748385061106962f885f7093a103c206861309f1068e27784c300061042064c0e705c901a624c80c9018a01a20d0c4db22e5061e3118181854a088a0bfc51f083505ee354832b05c905c635186da82af1284070897901bd0556302846b081e054e24e845682a30f8c1f38639042e09820a4c2c5093205220a6c3f9138a21ba0a4c1490bc6174c0654149833e069c6a98134827f47ac4194133a2c21f648c24131a4f6210435f411f83aa07640018124819b449c8958a20818f186c57d408f890e116a034c2c50d2100c60ea81d702e200c409f806904f2076c6998281023e346a034c3dd07ce031c1478069027e11744a2406987ba) (ReplayFast.packedGroup 6 0x2714382419181d6039c077804f0006181403a819103c647b43ad830908e20e3c1c6808483c703bc07385690322013c03a80eb000618141ca858909ba11c423b81a508b20204042855d0b82167c03883df0b060f6c1cb91fb15320384340843d043e103411284c903c63d642dc86570b51078e25b81e31126456c31f8d5105023bfa2c4c0eb01ce03bc3ad439581de039c075804f00ea15a413c877509ba000c0d2847108b2157455184770322181c3028771070e0e4c1ca82e30bb60ca42d4856d23f615d4340922f043e10f4112840d099216240f1c4b7112a224c897915b03c6309437045a981de49ec8ad85a91eb648c477d45a98c061e7400191730992103420f880d00de1b822b4c04f00ea1b3a0c8c04f00ea03ac07380ef00061ecc0c8875b08e215a20c8c7b301de039c02780750d9e03ac001819107b216a4038808508e21fec27d8f511df23d2c7868f4f0eea136c179851516d2197c45341918f661f4c07780e7009e01d407580030c0e18143b983cf05621d6c30784dd08e2069422c8085241a17040c883890b060b8c342877906651ece3e981210f651f4e1ed83e10ee51ece07780e7009e01d436782790eea137400181a508e211642ae860f0c0e1814906828f079e0f641c382b105c61a1418583330ef215b43e987052356084411687b310191f4e79f8f4503423bda3bacf511df23d2c786851511d11b3e79b8f2f1e623bd478484710a2a136c3674773809e01d407580e701de000c18487710b5201c404284710ff613ec7978f511df23d2c7868f4f0a2a136c17988a7163e197c5b4477180f61dc404382d1051d1dc602780750eb73d4477c8f1f1e963c3438bc4db09c901ee912807b0e2d1d5626c84f480e3489403887178b3e1162379c6571ec11bc609d813d0ab600f22d4c07d010216a491246cb8172483c2fd852e8d2308b41158dde8cfb2dec35e414b80fa25940424121871a0a3a03ac075029604820d3c3530e49052e0d3814b01de181c26484c3098a14042be88390ada001c30187f90f3a2442334c437047220f231bc1d703b601f20b3c4250ee1052e31b81a701de0bac0b38cab1ed23c0434a8f710caa49f493d915d229611743ec915b0f3e447422c80ff03d23c9c2ae814b10e9059e175865d194a1a542b681670e0a271488e8f248c8f152c27f4637834e03bc1758f3719163cd434a8f3b0a171d4c32a8130834f16d40d34343865208720d3c1a70de63d6a0d3c34305d6181c30281a70cba3d6427a8f1286873cc479a86570eb5048603a81210a160d0a314c68f083517863a9873e8baf216c408450b8a16178228cc22d1df9142e0778607099213142be82eb0a32142c7b44519899213842eb86290c0e146426245d785d6181c262857f24f61c148ad81e90502271479245b18cb249ea2d7c7530d7e1dcc478451b884a33f21a1c12100ea0bac2d780ef0b620d0c6558f690d2a142e7b8865508bf49ec8ad8aea868701d417585d707de186431380ef0cba32946538ca31bc21a543298f130ada49f493d860322b64544420845f03ce0fdc35e86bf0a3e142c28d822908421c5c2c983428b63323c7a28f430d2a191c7a445af9e6a3cdc303867d0d223ce42d8927b0caa16bc79d45b1a2a221041fc86bf08ba1d4c2fe8f3a824316d4090458f8d1e1062290c6070c0a1dd2090c07505d604842c785211e8a175c4bc8de28a4301d42c782eb0b620bac2c781210a1e148427a85d70cd218dc378466992f2378231bc66907f221bc43592590d9516c632e8f588b1f3cc479a84738cae143a090c0e70242163c44982dd24f615b4239855d096e1622239c60708b21d342398b8e8b1f000c175915b22a207a41fc827908ba15a622c87d30109048679884f51e1101d609080750b61126e2138b48882f116422b855d08ee12e48c5841688db11b42b4415788da115c250875480eb16d424d83ef0c321324303858f05ca0cfc26280750c6e15f40ab854d0ada1174301925907ea109c5cb87f99ba213846f141578bfa447430380ef057e055c15f82e506420dba33ac45b137a2f022d8c6750b6204823f6c3ad04451f462f885f709fd1f2e3bc8746838717140e147b1869604f2323c6550c8d1e1e26187b1098d16c61f786070c0a03bc15f81a705ca1cac3c383ab0afa15fc2d841c98772072231bc6070c0a069c39586370f0d1ece7b182f31df91b863708f6e8f63166427f479585320872143c607072e0a1c3a4478781de06cc262854b09fe179429a4771884e377a39ec76d0e791cae07787708ceb048433a87871eb63bec2c4872a8f2711dc37d47878f0e1bce379850e8f1f0fe43c6c0c3096d1e1e09084f50c0e18140d38ef11e261dde32b81ca8eeb1de437f4773a2fe2baa334c45d08b2157425b8b39112619a440d477186520b923aec24b007d072e3019259039519d6798875d09ea3c2433a8f390c7a196479d463d8c0e18141988779073a088437f85270c7a1dbe1ab87248ebf0c9c064475d9e6e1d6e30192591dea072e0e581a08eb31de42c845e18bc23cda3abc0ef05c91d5657880808e971c5c35d473b884e0fda39bc513114d1cae17986471eb1072e2ae81ca8d8316642d084588bb308b41898211179e202a2dac5b509363d6a2dac4d70b69174e1368b168a13157422c41218d82048428485d30bb118de2df85348ba7))) (q (ReplayFast.packedGroup 6 0x1e7444d84958e1e2062197c0d71ef63ee428a86570e290a1e05a809c839740443079022826f46245c8913a81af0cbc26c86cf08ee1bec485832f0d9e136409b80d70396184424386f281af0cbc367847709b204dc38c8287084e125428985011216072c48380e50c2234bc83490651c2a195406b906a8e33242c38c832f09b204dc30887778eee408248fc3291669242e19786cf08ee136437d8719065e1b3c09b86150c22408c0729067120e121c7b1490789b201243c6c9cd2312227422e850912c11c663aa832e8b23039c7c1432f8e3204dc30a861101ce3dfc7c1831f884a135c46e4287883221dc48591710f19035e30a80030ef20e742c8831f065e11442ba82890102021406b828724491c6620b8718913311dc40c4719826e185430885d51f99144626b8fcc88471d4c5ed4137832204dc21184590aba2fcc4b044238a2204dc22c855d0322108c07380eb1f063dd426b80491499144609b845908ae11dc2ae81910112181430684230e3213644c6807100f6109405a84a101ae483407380eb1fce01248c8915300024094288889d013e464c14c90270d0b1de4342447388e6408238cc4230c1a04dc22b847703221c640249135225e106421289288e33064409b845708ee18342118907084a249c20c4423826e115c23b871908b104de0c8845d123e03ac073893b026e3dd47c1804909ae462209bc5151256226421184270842135c2688ce919ce04dc7c9493b89b20fe45f7886e926714540258922925f1094496c4d911bb2374363491f88ba1834073819101d6247a495cc6b072d247e48f804b1691247e212892b1efe247c7f3492b884a108421384230a2a226426c84d119be336c7c881378092067c89d919708f21f8c2f1810b021e495c09b4929920e3f2c024882a924f2fbc43d43378216043c09bc337026d248e000892190f62274388491f89b201248c4491da06e03947fb490d8c0a369a484c515231a0e5a483cf7f01ca3e42482c60d1f9518ee427863b070123fe3678df891fb31cc69648e98cae3fe246ec4770a71235e1168d50917f195c8de46df8dbe103245cd0870c1e42622ebc43704722e1213dc603224e49ec92c885b22b609ec1fa41658bae19ba038c00308b2115c03d84a101c2176c1ed816500e11f2619882208b8311dc63b407b80061704040807f072601ea2e0c00308b2059403f415789ba11c422c85c10006055a25fc0030f91055e2b884bf02ae09dc21e89a69167013478f48b191c635420c8c14d032122a62138c88914b45fc6a848a389b20fda440c7790c0121d621383df89ae0f7a439c42709b20f7a0f8c0cf000607c241ec42708311fe627090f48fa70bd440c46f189ca40ca0f8c3af03e200f22cfc6f1007105362cf814d01d6039c077848709ba116c22b845d0ee21f4c30687f9209e434471a883d219d1fe63fc8fc31f1e37cc7e0883d809a20f23fcc7f9084e2d241fa804d10ce416c7f287bb10351fe670991f10ff11f4e07380eb08b61dc422b845d09ba03bc3e988751f6a21cc869487590ea3e3c43c8df290eb21d482f8e4310f3013424d487589c20bcc1fc886f0fbe271407e8e13025e3f92439c0eb01de183c827886390aa4342430d05d122e384a42ac281009a214e8a192308b5f0bcc2d74847884e1b1a421c0b5019e38fc2138b40907b450c48b4833859602e2415c657229520a626c82390fff04bc21b820d1a8200922cfc7ff0b3d09ee13d866e904f18143bc8da5109d20960268e10903710c411c8d209033145420e47ff8c1a121c30987ff01d6039c40c8fe3072a403a40cc45b0aba03ac28a84b9113a45c48ae8657138a414a3ffc45708ba116c2ae86cf1032115c22e80e71efe1ffc7c048198a2a12e4449917122a245745bb86571f951fee26d84590aba12dc44987d922b6128e00182f30945167e0a6859f090e1f4a38cc5150e311f4e26e86188b3f1f4c243845b0aba183c073859f1f723dec28a84b922e2195c8ae459f890e183c22d855d01d6039c3fd84db20aa167c80847fb88b615748b984b7112622748ad80010ff6195c87047fb84d648c23c2c5150f0a457a3e9c48708b6157407580e70a72135c26c8f831f26167e28a882a829b167c07780eb206a1f4c847814d0c26420c212848708ae11743fcc04d16910536077814d0c7e420a3e9c0ef0c1a183c0a690828f6711dc363414da3aa03bc84984e101d640d4243845708ba05323bad187041916e626c85b88eb7033c8a783b90159167e2cf86130c1a03ac073875b210a3fcc28a877510ee45c425c87938aba023a3bacff30a2a0e5c20e843108ee38843b9c45b0ee3453c06780ad0b8a0ee61dc81c48eb7039c3ad84d91eee3e7c20bc515084a0e5c20b887108ba2d2a3adc0e709ea14e43c98ff68d9f136429c463f890e13722dcc4870a71167e073859f0c7e1b3c7f98ffb1eee11c47fc85b908b11b862ae81a08d9f186432fc51509ba11c423b871908b118fe1f786188b3f039c30789030b3e3fcc84490871f3614548af8895225e107423b845b0b7315742d4c6570341167e307890309ea183c48180e70b133fe47fd87771eed15a626d88a68ac71364266c42507bf0fdc94083978a2a106a0c8c1910c261834075839701de03ac26680e707be158c26c8eff1de2195c32243df9dfa1d5478843979e3e3d3c1cac65703c7) (q (ReplayFast.packedGroup 6 0x252e0228285228124ee76c86131d9124a649490d30c1e43ba494c60d0c26433a493d0650c1a41b2483d18522a2454c3e183ef000643b42318285169234b403281e5083e253c8f845918c1a43d227ed05b0c1a417a27bced90c1a3b5213dc0eb01de3a8204ec0ef013904de038813704f613dc07380eb0b221bec02389070c2e3ddc7fc8fdf11d2136c141817909f9241e09b827b09ee039c37d80710b22011c0758f7b1fc6136c0bc900f0506195c27ed17324f615743e0845908ba019a27bc27b026e01c407380eb124e184c27e892904fe241c17984db101a13dc32b8fe8920f011c483914a925339c4749845f85e6117a27ec4fd0eee40a2493ce8d008e24ea3bbc04710551c5e17984db09ed1bee37d86170c263fea37dcff30c2a4042378c7790e9d164674486171d1913f674a86131d1912562378b9a84f704dc24a86110c1a183c13d80eb12061bc213dc4950c1e183409b807101d61c542c8827b1f1a414c27e90548b233b3c76684fd1cf113d61168a26892b145427a8047226a0004897889d092913d627a807101d61c5430186571dce3a9438b8e7e8b13010c78d44fd91de2054493427b8a2a09ea27ac6130c2a145409b807101d61c5440a86030cae43648438ecd20a613f45138929215608944708f4e84f701144914137826e13d413d86110c1a11cc07380eb0b12143c32b890720521ecc7f4427b826e09ec239853908ee1bec2c8813704f611cc0738777204524ae13f92308f670bcc27b459184f613d40238137131616448c380d688e7136426b859084f709ec26c80e7026e24b4212847284f7039c30a84f5026e262c7bb8f81120e09fc231827a89eb13d4308860d129513d603887b3026f14544c6804709ea266c09b86270c221834495498d932a18344c6499580e203ac4ca804d13360a1c73e499b8a2a136409b49959d46158c739498389ae457a495c00309ae260c4bf8463050a03ac4958f93083e109c0228df9230a1f048ad899a929701c4473898d132a039c74a8e8912963a4a4c6c07113192676022800089eb1d5420b80eb1f22011427a86151f3e26747e544f58a2213d24cec46300060a144959185083e109c3e0915b1bea266e032894f03c91ece4ca84d9133610943d9499b81ce3a424cac0e71ce1263647384f49317039c7bf4989808e452a4c1c3ef09b2240c3068f9e9147013445148498096228a2f0c65510921782234c03908d200fa4bfc4d909ae3f4a288c4d90a2124fe30a8eb492170b4c90648e789b2135c74047b38f661b3a461c8b90c2e4362451d1890002117444e8bad08b1210e79986171e991f565bb8673890e0a8227ec4fd045a19ca3e3c4db22bd12fe28a892284771f5411d91af11cd064621288a282af118c5bb414d89b6458206bc4d719e501ee022914880e3053430b8471097e0644044807b01da055c038409d81d63e3a03dc14d0c26185c0c884dd08ee11c406b804b229244d440a87c71086230c073807b016a02740cf8ff51efa242c80c48c381ce01ec4c1901a9087210c46180eb2069230e0758f8f12164172421c0eb20bd0536077814d01ae03ac827804d0945209e14090d08947452c32b90d0829b03bc0a64287884a209a0a6c0d70946053414386111086109446180eb12fd230e075882720bd210e06b90ef1eae3f0427080e701d6405c82d804d230a46243dc845d108601ea251c191050f128c30880d7029a24fc0258bef226a21ec43787c7050e1d662128758850f3f0427080e701d60fe480b905b08ba067c22b807b08ee0a1a251c0d7029a24fc02591350f8e46143ec9149106a205407380eb118613848c4845d08ae128c03d84771fea40d44c1c0b5033e0272461c04b0c0a47547e182810cae28840f2827311863eaa49fc605009603ac82f8d01127e205441a90ef0c22424c87a82810cae28840f28273118642da4c0c57d011d25fe413905d1f1e195c2708cfc92fb195c4bd4827809a2714413497b8c0625c6212879d24b21d624b7c82b1f8525b632b827492d709840ff49678a3e043a4b2c0e72015258e270894b85e619720a6c0d70c0a185430680ef01d606440a6894b2106434482782810cae012c6808815106a079413982250532087c5a9494b81d603bc4a5908f127e40d24a5c6051296416c876804d1a020a0432b8815106a09cc0f28a210532089410f90b292bf160422d495d8092452a4adc6570cb242824aac4251691170622e85c0929f089405a803c929b20d413a494b97de1fea4a4c6571287012c8a5493f884a01244e68827969221ec22e8b8d08311fee212887b10de1d6620c8b9116ed035e07380d68e331c2431a445f8cae117a32fc22d03cd0cbe870860d21b1035e19780d70c2e184c238865f0e323fe43fd90288e33035c23884590aba137423b86570e3119ae0758fe281af24fc30a8611065e035c413900f201a404426d86570c0649ec45381a10f3a234c42085130aba404c22d84590eb211dc22e901508321d4c33586ba904f1ce449f86150c220cbc06b85150e2a23e4301865721b2438432c84db21ca1e1423b890d104e1db468590e2927f24fc0c849418cb2439249fc0d71266012c49dd14b0cae403a494c9cd1241249e26d89c092170a04918432f865e1374238865f08ee11642ae8719120f195c7c0471980061b7e8de9173225e132436f47158a2a) (ReplayFast.packedGroup 6 0xe042fc839d069a183c3924a758d4213bc2614a6b8a9619d2534c431097928de51b8410948b26f4917845a947732a4237818508b528de2098ca9098928c6208840f0a96360a515c471081d288603b819a80eb013c03a473f801a1cfa50ec61f1441247e312891e8b2f1aac2cb40c18cb203023f5c6590fd51cae353872a8347184c0d143a78d420e9a0e9c007158d05260e98148938323bc4e04a19a26a4464585457b8af6116a506c47508a9282626c8fb293a708b466c49b78cae431a456c6571ca9217e22e847708a5108630884208f1f187c59b47158c3e092c110439589b23f62129c253066f00241024161872a0cdc0b08a3d0a26283426c87148eab144c38ac4cb0d9d174e07380eb1fcd028622180a0872b0e544518337136d051e5d28a5b028e2b3a2b7c55d12c1132e23b8d30878b227443784d70f1d058603885f902c10cde3aa83370a2a269c0b080710e2a105c4918821148a1e3451b85d31476187c8ee43378a2a269c0b08727114e4574301914b09a2132c3f191710f3a286425c8819072e16b424584270ade22b442f9257023220c419b83c5012e06da4d3c515009a248a3c6c61d23c51e16376841f03a31c2432741cf839e074407d47518a961c0a39fc205040e090414445e3883e0e5a2b2c5130969147632b8fd688e721bc44e878e87e318841f844218c3e2872060c04d0181058628e80eb02c23e5c32c8a0d0a2a03ac6618cbf114e46f4382915d0c061344265912f0fc245c440c8397097211dc21384210aca37ac2f189d32292495c0238337134e39ca0b0c51d02c21454239873f09ae3f6c351804d00e2182c30d8fd1084a0bda39fc659108911ce27281618a3a039c5188cbb009a19642b5836322e6180c8939181099211cc3fb912b238e057413a873f0ea2097c504828104fe058228ec4d90a3a1e1423b86ce8a3b1e3426c851d14551e3607384d90d9e276423b84870f0a013432c878d1e31299e2ae917494bb13845364a59808e462252ac0471cdd1c6617587190db5294e92c820c94a3039c80e416582ca07923f5c04d0fd529260759042948f03ac7794a4581d63e42521c049033e28be517919682bf01240cf815f232d2906469866c947f039c7c24a3d81d6039c7f64a3b81d63e2a51bc0eb1f2928be3f1810e943f300c50f469d8d3a28ba515c0e7145528c60738f86945f1c6c36d4a2b81d63fba512c12f05d603f2511c30b042d2886001824504420b6c10241ab8db606ac36b4a1f9b2632641218d6b0442081416383b323da02e250ecbb9048a08148aa8202943747b40144a178b4e11d2508c6ab0c15228e26c88a2941f21045364a0d81ce03ac7ba4a0b845a1c4a504c0e71eed259e0778966940f3cd430a8f68940703bc0758f2093ff0a7c05e477589c21dd24fec28104e527ee270916093f304bc07e49f79ec218347b449f3a2de2c2a4f0c58108b1212626b884893b313642874377890e0dda4e9cbef1de5057e3fa815e93a33c043068efc85630ecc15849cf8a2e229a4b2c0ef12c926fe0738f7a937310c409782310049241e0778906936f039c7c049b589b612da4d8c34d0e4926be1168b9c8cd7039c335499b81de266a4d5c5151641230e81b80ed211d22e645c861111852236418888d08f50d7e7dc860f1f950cbe7a286131e79070e19786130c1e44020e0c1c303820d7c3a749a7833a46c24cac4d7114d25be2128396927725bc49d4905920a40824c6d0bb0c1a430a4b7c6110c2a440249dd09d0c1a42622c8c59121d924163069028894724147e942f7a2720e5a038c0ef00e10a1e75a86171d9904de141827480e30a1c09b807105ee011c758893b0c223b5c4be8ed485ef04dc14382f712de185c251496f905642424b3c0e7202d241e0738ff485ef24a417b4869850625b217bc96f05ee0a1c09b89070c2221a2483c96f05ee04dc4b3890692df0a1c09b80711d6218444948ed492cf118c876494b833e259a49dcec90c2e3ac2494c0010ff5241e1ae8fc090d342442318f9d06bb13848c442f780e204dc14382f70a860d743fd881b808e00022a1c5432126185c86945438c2a184c841435d86ba424c30890ee86bb1854306908e85ef3b6430a8eb0850f03bc0388137050e252c17b835d05e626921aec0e71ef90bde0778071026e0a1c4a5827f132a266c2a1835d02ae0bdc92e435d81ce406217bc42504fe011c32b846302ae2e14434833b046a1f0c895885b13c2019c13a91cd0ce20dec0bc835d05ee482a2a1c0e713190a1e09b8071050e150c4d282f301de011c4b7454381de09ec0268ed70a8646ea143c0ef026e0a1c03889071252011c8a48815144e08b411288350c0a268440d83a30c260a6410f90b6920f03bc49d428781de04dc143804704fe26940009149102a241c8a987c3000221bc30690f508c63f145288066850f04dc03884f7050e09ea4d2c04704fe45024d1c6131d992686868861321e9241e3fd89069337039c0758fe4932b039c80d86132015263680d860d202d252e07780e71d1d206e09b89290c4e000c0758fb5209e43440bc8045050a44d48a991850f761f0c8ad881b00ce01840f28e3508ba02d41128457007a00e424e855b088924a6077894b0c1e24a487680eb050a3f0482d82f3008a45024a5c0ef125203ac7da904f21a20bcc4a5498b8b9e07124a7c4771741)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6495827f16fd02460098cb90292341404886b103ae0afc3ab833f15520d0407881510d6e03dc35c8a7082a3075c0ec89cb0d662722078c3dd0bea1d0c3b34091802632e40eb80f103b2271c0ea8a9b012205f40a48d050d621abc15f8757067e2aa4659834100a62dac5b385bd07520d142a481b9100e07e409a8015002e00648c286c316be456c0a88d5119f6185c30540f1802605246828cb90d62075c2fa81d905e633ec15f8757067e2aa41a081af082a03c44f386b513d1105652f86b514c106be3a184148123004c0a48d051972076c0ea81d7010e315c048817919ea03b42bf816e8123004c65c817d0086052468281d503ae2814048913b0a020cfa0a4c01319721ac42fd81db03aa075c2fa84af09b613e40a4817d010e315c0218001230a21ec44e915b096e15740d78a0514520244179841919f60f2620f8162835f004c0eb81db010e315c02c923119f6116c0b1847715e105f60ed81d703b225d44a380f1126d05262fa86b10bf612bc27c80131972136c0ea81d7029205f467a80eb02de1574516417d802612bc1f181db03ae0f741f383d5010e315c365817d008a05e4307800114b622741e491930c3a477468b417d87ce0f541f1801307ba307461385fb03ae17fc0ec844d0862293c5af80f113ad05260098c830bea1ac42fd84af09f232e426d83e303b60f741f383d503b22c7400586cb0076107c5c58cf5035e089400983e30d6217ec39280151822076c0ea81f3015611dc14c867902920bcc626919f19fd05260ed81d503ae07645148a9b12ea271c5b18b6716ca05f42db853d068a052258fc0131a4632540af8d02961317ec2ff844d0926111a580c4772275286600983c9162a34124a9c01319ea147c69d48098a2a2482069c04f0bf617fc00780d289ff132419f44458456079a203d137041d0e960ed81d7000e01fa092c1d503ae05ba08fc61b23b9026e43b87b71015004e04d803103aa0764073812516120f541d285fb0bda075c1ee816f000a0dbc22c852d1552101c2fd85ff0bea13fc432844510122c040098111809e11d204dc1db03aa06c408f84af0afa039c357857f07aa0f741b782e90616026c59280530aba254c0888cb506c6286460f8b1f000e31fc5968c4e9433076c0eb8c7f165a227c6278427010e32524a9c11f01ce026c2be86af0afe0f541ee836f05d20c2c0298a1881372c9408f83a50afa15fc1ea83dd06de014c6478d1f1aee0d8c04d91ad0fd5026e0ed81d5166e254c04d913a966f024c89d4b2583aa039c0ec8b24823f039c2fd85ed228e047c584852c95ff2bfc8db40958bf617fc04a4b3583b6075c03cc63700f201fa596d1750fe6454a594cb2900f22512594c00d0c6d02562238094964f076c0eb808695f7101c262481d8c3e2bea04fc09f103a083a404c3e303b60f9c0ec8808964b14040924b218c2a081a516c4b700a61e8a4e4ca2d01e6272258fc1db03b200e401d8225083e00ba584c1d503b22c2258ac5150a3e3682587c29922412c363548c7896130cac0914b0195b635fc2188c3495ff446c5854afd8aba4912578c41f09792bbe2fd85ff15dd02fe0ed81d7017d2bbe30f844c902f48c4270881691eb076c0ec8b49230a107c8ad88f500811f2e35287ca95db0f741f3807905252b8600e893680f32b8403c827910722bb20c7c0310bf617b40ea83dd0bfe0f540c74aed95c600140b08d651936366c573c65701992b8e0ed81d503612b860ed81d515c20ab40554ae180f22b8400281611b36252464d4ae180f220e256ec65704e52b6e21284271879063e1b780eb031d2b665dc920c95af15741ac803084a718441294ad58d520b92130c2cf04c12b461d8836e8d371a8c34d4acf8b4213e2566c24105f629fe53f8d54959700445568207047e33ba564c60f0c9d2b1e6da8722958310c431a8bd108352afe31291c0957b0c0c30a817089db185c008824d09da010255dc7d913f12ade55b813c8ecb00445568c8d040d0d0e31283428ae71d943b585730b462aa255cc6af01de26ec39583730606352419f49bb8e4626ec2aa84c288071d9489984030ed12ade2a8855709851ec62ab87b0956b0b448924a938d52445455081a78a9e069a53fc0030442182417244458a9a1112472c2d501c5222e5498127038920ce1b48b328d8f481c1994667876620ca2d2c4a708e9163690382e70666182410f43e58d460c0c1f244ed85a2080a248c38f0b49100e2768a7e80af08b42128c7717ae199c20c86c710f616348d5820f097a015c248846711162394201466798ee199c5eb4ab3808e44d2558c23108621b92557c62512370a8c48d432d85560cb252cc6a305cd1d7e2318a588b331d7c19386090441110607786af13e2465c18587db144a0b9212ac5990b8609da06dc0db04aa11040204aad802244f2555c32104352aa635780ef098929ae3608a6a954f0c0c30a8200954703bc5514aa586561c1a551c52b065604aa550c6a90652189438345418b32150427c4a9f953a429c85684db1f512a7654e8bd51f552a7627084d9216d2a5e6648582952b0c6c1a88122828f136c0a34a9381d6039c0e24a918d161a2430d920c931702ac4c580ae8eaf1abc3ab4a8d8d520ba2545c20103fe181c00182e495130c9c10d4a8187b648921f2c3e505cd29fe35084c494f70ecc16680b894ef) (ReplayFast.packedGroup 6 0x3348a48d61106a188c139829915b21a1a041c053161e015202dc05908a2076c0ea805b015a325202dcd8500a6452402d8d230b021b4c6ca405b80ce014c8a4883500b211440cf8d471b0a076c0ea83dd07ce0a3c32b828104e62a14049895080b3019c05d805b13c2348c02c827901063254024812118ca25141d2845719a2351c61a84772292205405e923111ee0a7c6c48d7f0f1e3582090c05907ba0f9c02782928107016c05d808300cd016602d80bb13c2348c0338059033e3254041c1f308b217f423b855d17d235ea02cc05b03b6075c041805918c9017603391970fea017202dc06707ba0f9c02d804f024205640cf829300b1056605d85fd01762784090805b00860f8c1ee83e707aa2f8c000889d02b2330426c84b482b31454033412180b602ec4f0806707c60f741f383d50242116402385fd0aba01e45f14121817617f4090916719350486033851508b2157402d8045248902fe13f8c8480bf0894513405b817605b44f08c5b00ce0f8c1ee83e707aa013402d8c4f03e617f423b880117c9016e4f08c5b07c60f741f383d5139a227422c855d0afa2f944b08c5280b3016402d405d833e056456b812080b3076c0ea81d700ba280402c895680bb076c0ea81d700be017449e40bb817e076c0eb80bb1b2a19641468c650106063c13c805322ad0d0628b924480b7076c0ea81d7150627d402d8950851b02ec05f8d950cb2011c8a9912b04ea0a0c6c2415b808e452205dc0bb0cae19646d940bb931202fc0ea81d702b605b463d8c4f0cb202ec8968053009a049462d416d83b6075c1ee83e702d906e60c78149166a014c06984272292312c32c894c82b72fbc05f81db03ae0f741f3887b02b605b60418b29051d056e0338c7b0cb2115c23b815b07fa2c320adc04b229220d48db8c630c4609d4638828118be300c60d860b18a6184430a8c6d0eea31d2099c58b1a7d04166ad83631a3502fe1ac81d503ae0244077816d017e03c669183631b2902fe1ac81d701220afc0ed83e701e20d6404881d503ae03bc0b680bf020a00c40998d3f0cb2014c8a5415188ee0ff2099c35901220be419481d50062014c2ae806703b60d8c6de8cf118f605e40908cb50f6a02b2090c19f17f1041668f83631aed02fe1ac8091017e0afc0ed81d707ce03c60418b29024102fe03383590062014c0ea81d7012203bc0b691850fb2454c3f982f906160afc175855d017e34fc6788c7b02f2056c07c819f020a32d458081f2817f0d6401880532292208422b848706c62c2c6434091806217b40ea81d70bea160c046c0eb02d901e628a924480cf004c033845d011a02fc62b81b9002601e46888613011a000c033845d089a103a046c01300f234441ee83e702660d04309808d00220c0c492408d802633ec0a8801300ce11744f08cf500f234441a081330752023465c84c918ae03c422c855d165a02441ac82eb14b105461a083a9074e004c2f683dd0bea0f5468b81510b0609661b7803082a3004c099834107520e9c682808d0992315c07881d503ae05bc2ae84b704fe196491e8150811b004c03c8d110c26315c033845d03b60f741f381d9115e104c205800b1972023402d805f051a24c40798968811b004c67d8c5707c6075c1ee83e70c162bbc1468cff04b209fc0468a12889b107c0788067082b117422b847709790e9e00980791a22184c033845d0bf617b427783a70826102c0058b090a690ea600980790d4634421a0c0130266315c03381b98372340a0fcc425097903c6033845d03b6075c0fc804f00fe003c07841f980261ff2033c01302661ff40334151802607540eb827501820d640b68cf4824b03ac0b74067802604cc62b8151190607e468181251196309c47a80130266315c0a88c8303f2340c09288cb184e01e46888cfb0c2a00248cb9185197245c43e0834100ce2bb40bc8cf502fa11642b78d04824b004c099812483f3004c0998c5703f209fc009813318ae0ea467a8cb902f2302c03343a9802601e4688861302fa0fc40098d050002286449041f9802601e4688861319f600440fc82790683004c03c8d110606081a0fcc01300f234443098cfb07e2344c008813318ae00048c2887b113a1f0403381f91a0a28644f78bba83f3004c03c8d110c2604cc62b86a109de2de42bf8c1682a3004c0ed81d501560a64099815118ad05260038149074904ce0eb81db010e013c07881f8824b04cc62b40798026049462b86b100f207e41f183dd172507e600981db03ae2cd40438d02824b004c03c82eb0d620f8c1ee8309197207e404880eb024a05f42ae8053149a3412048c01319ea011404841f98026136c2708d0508ca340a0a8d149106a0e8c686413385063432048c013026632e203cc07902fa07e404880131a060544682816117d61574092407980260244681807903f232e467a804506b907e600980911a0601e40dcc4631a1906be1b782be82a3004c0488d0309c232e203cc0130122340c0ed81d718ae03c403c414995da18da078c01318ae340c0038095184d02460098091164e315a048c01302923414048804502fa33d2048c04f01e2004c027815119720244264813282fb03b42bf812482a3004c65c83dd07ce0bcc0a84133826633d2078c01318ae052468282bf06b232e41ee83e71156345c32c80f102a333ec30b80111249)) (q (ReplayFast.packedGroup 6 0x1c962ac87208e030eac103820506920252378c5550ea11b2e3d184b48d8703c41fd857908b1014e21f800b163a014c00246858c421a1235bc463050619c235ac60508ae116c5ec859b0d060cf43bf87450b050f2600886171142080c175822513f2348426483c88a471a9c26284c30ae2148c02e419b8afe11c4235846f09ce01740b785cf0fad05be0ba816f0712066a359c4631a5908663858cd48127024c107403f807e2f4c0b1418f8432063a34cc779109e369c34c8bd88b1f10c42c788f6889b314409540ab815611340594695932218d233cc501180a0fda33ac79d24b2199e20c8b9107e918de2c089e10ef212522ffc6070afe131c303857f02921312049c093004517ee2be84c48a43148458c45f5865605ec290c6c90a4117b6261857100f916260d9814915510a260738289038e2a8a1dec3bd0b11174616580de8b7b184c3508b4e81970eec3c140c5a3920314065401380261a6a250c4a108ad0ae615c91ce8b6f30dc19945898ba207122b7c329067915264c7927681971264065453d80e20012296c385075a016a279c7ed0129063e1d9818e8997019c22c446d88e2021a232c2f51775113e189851f0219113625088e4887301142c44421893a01721f9c1bb02450fb62e1845a87d33e641188f9e87cf08b46f743e58b8604ca1f1c5c70b921a2a1eed0070a2640021eac4c30b7e13121e5c22b080d0f1e13f8d66875307a492d83f6874f3e841418e74874b240c841909309c23e721c1c0f3061f15d422c42df906a1fdc0ae428f85be0a3c4bf87f885bf434487084db1f710b162708e7e851f3ee44bf8fc2851b09fc1408ea481970b140654289954614ac00c816b036509de13f81e884b301c43054255842646cc087424986c610e2119d17d09ba132426541f3848e092402d41db8d4a1bc20ecc6a109de06ba0ebc54b0a59075621283f2835f06bc26141b98e7215d402e41b18462479a009c01307c906be0098a36831f004c50d41858026199a0bec013146105b60098aca82b3004c53d4149802629aa099c0131489049600986748243004c12a411380261d92088c01314750416009873e8207004c21040f580261a52079c01308d903c600984f281a7004c54740bd80260a2205dc013089d02e60098972812b004c646408780260f2a014c0130051020e00983ec80fb004c0c2406780260fa202ec01304ed016e00980b880a71c543ae81130f6100661958a8c802700640eb81db010e004c0ea81d700a60d640464053802605f40299149106a017402d805310d2366a02ec05d00b631a202ec17d0025016e033851500a62bf402d405380a6016e00981d503ae0492018c6171471004e02d807d0032076c0eb83dd07aa021c0098dbd1a7631e402291530fe633b41b7803106c6299a009c06700ba00640eb81db010e016c1ee83d50a3e01348a4889f083e0dbc018855d010602541f185fb00fa004c2f68535003217d402d83d507ba0dbc018858303461c842ae8067229223e440a81d503ae07646788db902f22cb449589a9158a28d4082812f10160ccc601839f1c9d025602d85f507ba1da48a480950da6338a04ac5ed07aa01f402d87830bf6004c29a81d702f22cb4532872d14c5020e63d86d318e1017600c81d703b6021c62d80470266016e03e805d12a600640eb81db010e016c2fd80130bda14d404189231a51017603e85fb002617b429a805d0106019c00c81d703b6021c02d81d5162a270c89d408381de338202ec01903ae076c043805b00fa17ec00985ed0a6a02f40418067033e00640eb81db010e07540ec89cd0a3e017444e913b113e290c4d98477061e02ec069817901e612d404a40d383aa076c4ac81d913660f741f3838305262a1a041c01903ae076c043805b00fa020a05ec0670032075c0ed808700b601f4658851f000244ec23b80bb1242326a05dc57d08b5020e63c8cb119da05e402e405b809a016a03ec08300fa15f405d407d8106006400985fb0bda1884460807c817700641ee85f50bf21f2c309876a812b00641f181db03ae0f741f383d5010e2f92041c083012318848e1408387ba0f5412c80190c2e184c2f683e307ba17d41ea8583061206ba03ec52f14ed01660018afa80ab185c8f1401980aa05f402c801908ba07540eb83c701d602440b7835900a601f40a48b291692109c0dc8c41050230ba03ec0590bfe17d423a405580aa016400c8aed08ba004c2fd85ed0bfe17d423a804f029218dc00180d315b602548c48c23099213642708c39188a1a8426187610a690156026805500b7011c62d4055809a016400c8aed009e052407a8636803300640ed81d5036208ca00cc5f50bfe016423a8d8500321574018835903b607540eb915322562b8c02a8d2302de000c02d807c80ab454c8958d8500321574018835900ce32540cf805500b709e44b640559b0a019c0ea81d90c6e00340038cd11a8e30d409782811359006600c8d7b02fa348c02a845b036611dc026870080ab016c64a80191af605f469180530afa01548a48d95053220d43f5405b803235ec044817d163e0d64078857d006100662fa85ff00b20444632805b006212bc03380130bf617b40ed81d50bfe07642978515132e27ac569810317060b7c4bc8c35088e00645e2405b80b211440298d850bfe0f9c02d800d0c6e195c13c8083192a) (q (ReplayFast.packedGroup 6 0x7940f4827515ba0cec15a82f107361e6a010c003016602b401089a91875007e2a7805c803b22740008895225e145456187e102c212bc00f819d021e042c097808b003a02640238e771cfa025c189861d1d05025e185810100e2000c73b841b0626107c74180eb0d520ef438388cb0b9605f200ec08b112a1f8428a801f033a042c097889d000244bc561889322b6000c1cb801d012e040c0238e750732079204bc0471cf9022e0b088950a2a1f8400f819d021e042c04b808b013304bc0388fa9062602447de4097912a1f8428a801f033a042c097810f061622740008161012e012c6c68ef8812f2254045c515225e106c0388003083e28aa00fc515112a44bc489801e80a3012c0238e58804312ac61f401f812e008407c801f113a00040288119012d01460018071081e005402880b3015a129c61d405180e2000c04c401f913a000444a851511261f643f087bb00e2000c097810d02160c2c3e6841f0822046426480fb028a188c1108225003e02d40458051015a03ac72e411980e2000c51540f9912a44bc44c40998096011c4e54097912a44bc44c8021113a000444a912f0a2a2b0c3f087bb02c20264097810d021603e408c80971031046644a8515113a00048978ac3002a05847a6861f139201340758bca81f30c2c05680b5003e0894110861f009a03ac828409982c2012c77c82ad01650086010889d02c2026407589c51f190266010889d000214540b081190992135426d84cf013227140c54099912a1f8428a812f021a042c1d081cd113a00048978ac311261f6403881610836113c20e842b013216ec0c182eb01f205140db8c43045d060e0e6889d02c2060c4188c43138a06da0c1cd811b221a746c54119912a1f84097810d02160e840e6912f11261f6407d89f9028a0cd40c5841b083a10bc21580990b7606dc08c8c43030608be41880eb1a49062e07590408043225489780211031046644987d9112a44643f087bb025e03ec4fc81cf02160dec0db8805188647440c585dd0e6208bc10782b7003d008623b889d0002145444987d9112a1f8489780710006008420d841f08561044264811906220264165812f01f6042c2dd814516d9026688c87e1012e0264085801d041d0b2e44a8515225e106c20f82ca823344643f0810d003a0842010c477113a000428a802109ba011c73b4021912a1f843dd812f021a042c2dd8097023211ec215848d004104661d088930fb2225489780710006224408c81b7028a03ec26489148597227400a8071138a000c2078a47016602b416584a71456038a4e5ca2b1cb1272609787bb0fc23484539810c938f0a145914987930e09fc1408e68893f127c34549c38ef23532084c78b021112260568481891212024d9c4d90e6d26b6243895e814b02944ea43a785023ac21ccc3a704fe0a0473f436587320d924d4c4a7081d0f761ee851f0a2a42e204fc29f013d255e24380b28903120402e43e9875a00a21f3c3e712ae0fa24cbc9451c6e08b47134807887a058c2ab803a8e571cac1948625100d0dce3ab86af067e46e4383861d06e50bf617e830100b5222e2e2888a931f15f422949879cbe0a0c79a497f8d4e131a16fc0c106c60b7a4bacb2f246125ce1a88bd292d3016c05e824d03fd08ee316823a8bbf10c42ef49478bd2251a3d4c86f22fe219c88c821103ce1dd6185877486f322a492d8d50861b0d5409d42bd809627f2016c231086214541cb802f10e20c4418687b922b620fc01188f703ce18cc15e802d06f21ea21dcc0ad077202ba0ecc61303b1256631e85f892af08ac11c8fac92a7254c7c1901109b2406a4a9c9511efa1384805495189b6135c7bd425b8446096a4a6c2ab0d15251e2418da6928b3884842823120e924f617a817e87cf37d41f38dec926f41d42129078926324c457089869263006c00b89d6924b1d0c8994901871e288247dc2390d2a245a041c579010523e6075801291eb004408148f181d21abc193880705c9232e2f485f70a5d22be5bb928115d1229603e840e91430bcc536822d114a23c2434c46b00b921462128c888a4314842fc46c389ba28ac8be849d0d85213e3ab88078fea0be23fec5770bd2179450647f98aee17a42f281b30b8e28323fbc42502fd1fd60c0822323da14b23dacd7314d9020603f8a1501011ec69418ae88db7181430486da8957127425580ac8cf3181c30287030d920b922e7c0710c0e11fe212867915d1072623f84568153173c05481c880b3184c27786a108160164208478f81d2149409c81268eeb0bac14a4767909e1a2c16682b08ecb0b94173835906162bfa3aec80b021e1f9c47d418f8c12181c1108205043e063c10143b7855624041db82228ea31c2c5e4468186522afa2b7c42517750fb6189825487cb03bc00943bb8f9e048c293814086cf186c305433d866608fc02d41f58e7e0eec1f282a500b60da40fa83290ade1e0c2f285e7026507d61f283bb0e7e0a9402d83870a5a0d9c34087571af207d435a820683eb1cfc1f282a50a5a0eec02d838715161a0431181f523860cf422d43e587761cfc152805b0ea20eec39f82a500b60bfc1f682e306521e0c2f285e707c90fb61dd86810d520fb43c147518c461ab412c89e48e7f0c64566472d8b8a1cb42c180a90b36115a396c5c518a10f360228b2c86cb0dc41e6885106c9) (ReplayFast.packedGroup 6 0x181c172822d05d6079c4079119041e0a6442b912f0c0a109420c863308ee2352294c7cd045a0c2c294924b1dd61964382917f1aa239fa294c0710c0e0b94175822d1d4a01348a244ad9dbe183c7664257a32a372a114c7cd00ae3b9a09ac0a500ae175477340a580ae3b9c0528ed709ae3a4c03486670c0e18141148e7f05e604d42898ee904ae23bc35e870906561c0a12bc4d724b2226c1fc80c3136908a602b8ee7014a3b5c03486670a0239fc09ac4d705e623342679183116a08a4115848f11261f6407f80fd0b2a151c09a91eb0fd1029674980690cce077476f80571dce0fbc03886070b9e372c73f84e10d920c2c3c782f905ca1e1c1c285010a520c241f0834b04ae0ad41a99285083e010432884ad00ba02942f584568d93015c7738e7f00d218a433346698e8a1c1a314c0710bae46f48a58705223245fc10982672461175e32c80f51dd5173e034866700e2181c115858f0992130c28089110d9221ea2c7c42700d2199c11583f70d9221ba21bc17f06262f344a5434d87ee21bc4e681191d4901a602b83ef0c4e18640348dcb0127002429e406980ae3b9c21b806910421e7492c81fb0b9e3b5a034c4370462015c7738e7f1912219c89787bb10ae20f40118633012601a202bc93f0d62070c3148dcb069a3b0402b8477086e115c33a845d1042180c2eb826914ad015e02b858e869b201435881c30c52372c49f8239069a13243ff8e7e869b1ac43148dcb0cd20bac0e1893f069a3b5c4148e7e8c5318144038ed70c521f9476088f10e563a4c28f8ee88c531ac40e184250c5213243d84629900e3b5c31482eb069b01c430384c50c1a0b9c0a2834c8c531ac44038ed70fca3b043038071098613142df86290386109449f860d0c0a079c1128221043e0c2c34c8ae9115e21dc3db872b06323ba429a8ab70dda17dc2a6862b1b4601045c880a7177918a635881c3084a18a2403c8071d82207c418c4d91cfd207e35881c3127e08b421280710f520fda403c6b10386105c402c6991d251f9649f86b1038608b403886c90f5221ec2e745bd85fa16f2334c93f0d6219a473f47cd93463b9a334c1c30856203c89780710c0e19a426484d91dae130c2808ac28ae703bc2b9839110651e6e0ed87cb06d215ca0b9c00306da22ac4f08581120205ca1f5d1b707d62c2a3c5c51310891ade29683291dc60c2c34c8e910a3e1adc73387898096162a35bc605055a196430191bd0f3a243a248caa901da0afc2488172868f0464048432380960c8c18583130d6e3a4476a80e7068e0d6417486a30f123b82191c3231dca19644f9478987da39f235bc30b05f20d641a343ed8a26136c365434786463b9432c829f08110c8e14f832301de03ac0738ed51d463a44289819f07d90c8e35b878906b21e2c410881f0f3a1f9444d87b7083a11dc4af8ea30d5a0b9c174830b1106252c76a8e91036e15f419183470e9a2f7c1ed85728f170a7c1098b1b061622247484789853e012c89686571dbd1cc607680f48db3144c49046b78a02144c6708ed48d3b22d40e146679dbe16463088eb489471e243c586ba83871b6449d81c300e2181c333869d0946269417582e706b21b742c881190b12249c2ae83cc8ccf199c35b807112f11c6e13f86cc8dbb136423946678db221bc43d81c3084e199a36cc93b22fe46ac36c898d0dba1adc591822b041e099c00046dd80e21b7236cc0710db21adc36ec97910361a7236cc699120a070c2518873138a164408c89268d9346ac8bf80710c0e079c69a82108d6f39443068e488d3b3b9c3068ede8d330c9c296434d81de1abc26187570db20d3437a89ba8c9f181c302817b06560f1a296c0710c0e1814217c42f05c90d3e1a7852c86a30d4401441f383e6087a1a5c0710c0e0d2c1a882e48c6f185493a45fb80960a7c20345639e663c2477a85631e5d17763038b9a8b97195c84843c78ef20e742fc83c70dfd16f64198b190632016a1a3c6ad05d21d341738391068e016a069c07101a508ce2de85dd00e2000c119818b099711c426584dc846717ec11985cb083e186c759804505ee039c7fb45cb8bf608cc0388003082213242e585130c6e186c7594637808a1b2a2fdc0ef0bf517fe038917d031613743608553090a01722fdc61b211d177630d90848b97188430d909a8467172c2de80710c36421448e8515124208cc40d8eb28b97186c46145bd8c360584077908e8b77332422a44d589060172267cd5111c62cea1aac35523f112ae23889e085e322c44da414f8cae136c179804d050248c4178881510221f7489580ff029e09d2246c57100b9113e36b86dd0aaa3162217c7f505d10ace218823110ae0aca08ec3b5023902c638d860d0c3a02c432784a9088d075621281d5180e106a215c23903cd0f1e36481a6807f002c01f43bd8d4a18da1dbc047078d0b7e02682de8743188434c437b8c460eda19ec349067909260268248866b0ca4549416d8c2e05b215ec65705790cb6005880685e3136c4ba42cb8d522a9215bc6570d6d066e076819a837315e40dc42b581ce2a52117c73f1571044e30b8112839b13bc2de41b78d5617ea0c5c00f1455060e0048a1e82fb184450e41458716249208cc0ed0bfd00660738018821b187c65b410b8c460cb207cc8151381026638185c90dfd025e0738327024d022e1408815106a)))) (q (q (ReplayFast.packedGroup 6 0x21b621382968eeb08ac8de927b2232456c1088775088914ee308853a90d31abc30a83030d360afc0a2844e90b3091418183e5154e0afc00688231771211692988a8905b2f844c881e687d3090c6ac83e9043520a68978ac2841b083442c8a56903f1d5c38082be9023144c45e4807a25646ac1f5480589d20f523ffc4770c65017621e805c8a470fac78d43818c421de41c085550a451fd620f817e8fdf1fd4172466388b226f450b455384221094331403b8aae154c01d41338d5611d427784e702662e6a00fc5bf003d04f62fb813c8e0f46a410841498d4e13140a4897e836b10c40da8a568dfb0bfc02d45238dfa26c438344d5870e476a250ce291c7e08b471143d58d4e0f54291449d88a611f426a41a9871606a2042c00f01090496275849d024a0e442508080824b139c2758125036512762bf8119036622944bb4287881a104c24e82868fd317fc8b4454d8aa6153419f45e58bca179c27c47e5800601c420747d18ae211623e6c45708b211f424642df84fe0b7a16ac60901c61c8c1ec8353223d038e30486db0f9a1b52013c2d5094e01b401380e28723139c2464315862a1da41c889928f9b0e443b442df82f20b7a3d8c4ef0d4213023cdc0df06590e9e1d38ed704fe42421d3c283074d1e3e16788b68f071c7422b458981a645a221dc6af0c1510862bf858880bb10ec02e41cd800601c420841118e3a13ac4c78421081d01660e6811100b11b0e309800f0d851d8e1dc80e318760f4c5fa47418626095238ec46f10d1102e14c810c82a7054c20546f1914e2be4232413189c204c2376d1ab0d9346d41f546c18502195c35488ec8d6f19641394595932e25142ca823921511a7e8df927b04ce21b2347c56b0cb20d8c8f287ef112e1db4895868b05321faa333c4d70ebd1986174838505c9194632b865921f118ce52b88db0b2112362bb848c8c57369c06587830d0e0f4c5ec4629894a11d2300c4d9231117b6270927c8bd70a0c13f909c8baf35141d145d5809622ca271c04b09c5173e025804d1e35165611589448b2308c4319458f85060a047574547853e295a062c835105a1f144698065018a19ba294c23f0482016a27fc27f008e45fc8da88c489773adc1408ee6895b1a7c3b186d688571044567840e87bf0e5c57c915e837f459c04784870b361e6405981bf0b0509560cf829f04a90ec676980eb1d3e03bc76480e71d1a0ec444d851523c90ec632c8602869b03bc07a428780e2181c14382470bda1312143c0710c0e3422123c6c10aa601720d3c0491cc1045e14381a70c0a045c10f8247044a14b4190810d012601c48ca80690cae01c4757861905020bf452c835919ed0a1e0d38605022e087c123852d064207cc086809300e2181c002800b0c32013417e8a331d3d069e3028117043e091c112852d064207cc086806901260ca434c80710c0e0fbc30c82fd14b220cc5198359034e0d34143804b009a001472e802713150d3603486571d123ae428f89e2850f195c1408cf6822f14b410a88e100e2181c08b82e706b20a6403480930cae0a1c2048e5e850f01a4140829900e2181c08b82e706b201a432b827100d2195c89141178a5a0c8408b82a505f9095e2128464822f01c4002800b0a5a0c8418c802905d60a6404983290d320ab408b806904ae252472f425780d2195c14081e9102244ac13982bd009a046472e411785d613ec0348117129239aa08bc53300d2095c1438eb91da23b6c26b8515022d0a1e034828712923992143c517050e39e4731804b07d90a1e26b89ab132a198459542579d123a3474789510cb908a62aa833e834f1adc772406980ae0a1c33380691d821a647498eb50e7e08a41f7893f0b22181421283df1dae08bc0498dcb089239fc09d84e10ffe04bc1a689d713be39a43e8862b123648344ee4151834e1bfa04dc3130a3e026c57440a79a6a079a052d1ab03ce0844175830b0ead015e0ee80a5014e015c76b81c3095a135c1f786990d621864749898310ea22546e5912f0e2a0ca477481510a71015e05280570a5a0ca477440db8856030e3478ac280af029c03880570f9a3b5c3858513026a372c8ca8ecc80af029c0528057084a030c14b86991d1e1c2c212851f02fe21dc3db824b0dd9030e2128ed90d32144c74a88af01862422053c25700ae3b9c06d80a71dd10dce1fb82c58a0213fa125c30b0a59029e12b80a50d323a4c28f80a71b96244489791bd00e2175a053c6991d26147c1f7805703ba186403886070e2a043412583191cfe2adc2709285083e010405385d7054249f212bc0db014a01c43e686991d263b34774860f0a3e3b7c3858257026b08e456040db8e56029676080a501b6274c8b59119237a2084135914881b7029406d8ec08243013475140db9dbe183c76681351dae070c3148e7e814b0c2c2948ec11dbe183c76680a506263ba476f860f1d9a070c1628edf0c1e3b3409a8ed701b61404038860705ca0bac17481c302420dcc30286070dfe1c2435e88eb225e107423b860086e701c430384c50aba0d643b687451dd619643a0412181b61ac4038860705ca0ba41c281dd0c0a12ec09086ff0f36046456841218d621c7418440db8c1e3b34052810100e2181c17282e9070a181419f84c70e060dcc26489730de21c741d8858f0242016c06d8dca8a533b04294830b00e2) (q (ReplayFast.packedGroup 6 0x15e43f246f381223f3a27bc6ad018d010619180410de60d34764804d0e2e000427b886f0faa3b5238bc34d1cf513de0268627069a459c08f845d06ba13da379c04106461bcc02689c50db23b4438b8ecb13aa25da38bc9c50db23b44026863a8de7058402689c512ee1b640b086ad0e2e23b414086f31dbd1c5e32b883108e51bce14080570f1a3ba2349c4d90ea919ce2138b230cea205207dd167090e0e82020c323069a010407d864784fe01148a49153102a1f0c27a8fc10beb19cc89f44458456109c33a881510421a4c22245218cae23b207dc045229220d440a80fb00e2047a0efc86521a503ee1a68045127e195c43290f512563f0a020c0450646000407d80411012011400086d9229220540ef804500021b640b085ff078a25dc1158e4b1c9a381c2fa8090808303ec022800110f6454c3e181430082040440c847708ae116c22e857913460ee2020c04500021b648a488150082077e0ef84f50d5a40340bd832b078f18841e341df89ea4372020c04500021b644378161078a01044bb8fcf1efe3f34195852081f7011400081df101203ea0efc04500021b640ef86470c771e3400089210a02121c31d46478e3638f20efc045229220d440a81610bfe0f1411581df0ec226f472841df90ca395a07dc627008a000436c886f229220543568647008203ec30e878d04b21c5c41a8815137a070a07dc92b10ca439a020c179008a465c3ed91530f8617fc26c822507ee458407d841f03be04b403080b50081191e3238f7b1f7a26c40bd4647808a452441a881502c20f143238761137a3f4a323c8651fb118662be80588647191c1918619009a1bcc733822d12e91bce35686f30f6226447ab857d01de06dc02c8efd09921ecc7b147b193223d32379c27f2292000440a84f50f6201c437988ec8f631b640488f648647191c4b989d30bf21ec41918ee292e71ab402689728b43159457c8bba826711ac2d0857d0265191e30c89dd13961ab402680c71e9603bc0db8ce10a0244ec23b898f0b42191a4efc6ad12e70a7c8a48821106a2c2c1858972939701344e545c98b922e6a323c8650c8d277630c804d13961ab48a48815106a277430e849304b2398c49f86571e9d277602689cb0d5a275c0638f5293af000436c49d392a2015a4e5c6ad2292208441a829f16160af418589731377015c08f497384fe269457a826e8def33840db850109921bda358c51f0e8118660268619137625cc4e589d50d61272e352804d2292205441089d31396275603885f892e726ec30c89d50d5615f402683ef0d6225cc12c49d5809a1ab48a488151042274c14f89cb1ae2259c58b90f093a73d5c27a8e6493970a7c5858d7106163b544d882e4939318841ce49c182f60064175835903d245e413746b199c206dc28084c90d6126ee3568619009a45244d58815106a26ec732861b04b23d644dec657127d26ee0269149106a20844d586ad0c322c2c14f830b057a186c12c8ed713622c624d5c57d155213240d985010d6344ec8c4847708ba263a30cc04d000222748a48835102a05842ff822d13561ac430c8e67127e269432b82eb02f60244788898313ed186635889ab009a452441a882107de186404846b1935601342ff822d229220d440a89bb1379186630c86b1135126f60b08e670de624fa4ddc9ab009a17fc11686ad0002452441a882102c21b64881865707d526c617589a4935701342ff822d0002452441a81611356261c8a082eb16660d6430d91dd078a25b40e149ab809a00048a488351042186c8ee83c51351268e05a89a280e701cc1dc44cf9df2133c7a849a9853e0af46b881c2934709fc0324975a29220544c381e48bff05844ba41c988e207242ff4997801e11c426e84590c1e019c207499184fe26ba3f2d19500ba1f92389c6570e251ebe32b8281045a1eba4c6c22b0bf525fe32b82ca92ef08b44bad149228a2084349c2eb04220c2c58c44cb8c0a1a4c00784ca8f6308b42fd405980b21ec24b9c45b0cf6198c3a349598ef62e6a4a8c657050203324a7c40509d6127206dca1100e203d2017c22d0862036c69a802e92931884311904a928b188c822493f84fe09d40f4835905d62cca41ec83d1c2524ee1599134924f002c41c483d92f23a8217ac2f51079098e13f88ec843b098c10e4139806e04e2492c51f117924768a486d2923708941a1491581ce22ba489c8c112b1243e28f89f0920b1c2c11c86348187030c47b47ef81ce1ab419387ef1191221e1ac8887057d2406193871491d7244470b48e38c260fc21ced119225e1de4108820f06160a641ce894f0d15235615a83088e7b0d6439e4523a35646d429147ad8e0a1ea68da896c86cb32f4690429b845a1ea20f5c22d050249ec89391bf0f5a456c895829b03d60d944b64713a4f6456c38942cb850223b20a8c17b0656054416548cb8eae232c17c41d1844a074245bc70522fe08ac05388b69197198446548cd870a232e1b783d106111ea63d48b76918b107c0e948c3845a1eb245bc22b0f59049e29691dc8247048c6cf8126916b10c42324733824e089439948b3a2e21592458cabb11251bc628986f08b7b47d42de48af8d520ca421747198e0a49ec67e917f107e132438c81e6914b144c488489985fa296209cc1390855225e68c8bba9107144c2188d19158521d60fd917b17c1) (ReplayFast.packedGroup 6 0x3cc40ae8f2f08e21374265845908ee47742ae919117d23ce43278f0882bb00b41f7804d06a6375c00391470ac502061ae81a5005a1ab40ae818d2106003c26e84cb08ee09648488657053e020420085f316e50636356802d031a039c12c84cb1fe614543a08254831b1ab4024802d2292000441080810db22c2c32b82550616248484f847109960ba4280866908b105761ae81a5005a05748478425031a01c448384370bf242520c6c02d02ba423c35684250cea172c040415d8d5a013c016829f02c201248a4800122a617ec410883501021fcc58586570616248423982e909b21344258835904de057415d837f23c206321aec1a5005a265c1ae8f2f10ca01d408f435d8c4e00b41ae86ad0466047c1af88b886bb0d7401686270d5a08cc84886571a0202021aec02d0c4e1ab4119804922920004410883507d6195c1e281c3023d077e89388070e09069601681a503be00b4026914b0cae3cd20efc35d03bd0956845838106160cac7f9851504a9077e026802d2292077c3718eb483bf01348a4882116160c2c41a829f005a0e8c4eb838300e2039c2fc81de870700b43568b19078e427a1c0c6ad211617e41e3807116310da632785f886bb00b40d2835d009a00b435683691e5e124c4eb8f3886d300b43568627023e031c45c858f15cd08ce119825886bb00b41ae81a59e623ac414f807b005a06921aec35d1cbe219479b86671e690d76026835c86bf195c45f870522321b221aec6ad02c245248cb8821106a1f6c1f58b0b0cae0c2c58c82eb06ba01a408f435d87de21941d291611f41077e7fc8b1b213d069641a83a321210206410883507d500b6040898100590106067803a805b0104040802d034a077c07090cf009a08b48a48815104e07920efc1a50132179c132814303be01341ae835e83bf039c0268368834b06940708fb5009a452440a8381045635440ef4381834a050c07080990bce38d4003914706bb121c3ad4353884e105424d430f92fe39020d2c1a504cb099423b845708ba21e2132c427009a12f20d2c1a50286459c243886508ba1dcc7218df3009a0d720e5c3130a3e1c1a0d2c099014209946f9804d22ce219422e835d1c85026604c845708b615e40794099890a0e0c2404081810203bc0408041005a072c0388353061e02640d28f4a861f01c44b281a589964772040c02d008203d41c081cb06a602048a4881501323bec7a58f57099623041168d511eb502661c09149104227fc14f84771ae213748674081808203d401681cb06a6050c04c8f0f01023d2a04cc381053e0f2c2fd820912f21282040c00f08e213740d286e708b20c3c04c808086a70e741a98071070200043fd8f5712ce1ac48ee862121e10e7607a83812292000441a87fb1eae0a7c15e90ec8703050c271436992f20d7e4948e3e8397010401681cb132e186c43280db1f6a218c86941cb8396219430d86ad023e096407a835f1df63d6c42a8f5886bf34044108835053e27fc58d8b0b057a11dc185888121ed072e0e586ad0c36219412c80f51efa406c42a901886a701344d541cb83960996073844483971b9c07380f51bba0d4c72040f792f237c2070c00f09ba06943f440998bb62a04070402d895e0104016800f09ba06943f48041005a11c422c855d001e132c46084dd08ee265c04c9191009a271489d9135229212f444e8501223220d420f89b5081e103430389a907023dba04cc041005a11c422c855d09ba11dc5f48041005a13742388459132e11dc2ae9191009a003c89a84bd2232107c1af840f1e06193c778402d808208240a181cb013200b445183690202145402689c52292454c89d889d102a1fcc23b845b0ee615742ca84b3080e079c0f280f704ca05721b4c04d138a1b6407d90dd0a4e404a016c09903960224020804f06d2334c6678fb7009a0c8c7de839d005a37c4003853d0bf10e764df897686d30264020820902c225e41f3804d0bfd02664d381cb008202644518323009a452431d88152026039c4bc8e3d10ca08ac6a890e68133010404c89bf12f201346f89135000208ac36c84f70c360e7204cc041138a1b641e284f70c3a1d8404c8f828397269c0e5804106d2228c28c8f0d1e9a0134293c0e712ed14661048d0110420a7c2fd8d710b2a1b9c80643698396010419184f70c42013489a9119073a14641afc209053e17ec6b883e70dce3dfa0e5c9a703950d4e680829f106a0af20e5c62700820d7c323878d0c3a1d841a983690396053c8074369813201021a9c78d00e21d84352862700820d4c0e182810cae01344764353878a273403a40998d4a05ec00c832b06d20c241a980990dfe1c0c3a2852701e61162323c35f0646228c7a99013131a1b9c71e435f8c4e0c8c4e284f70f1a01c43238ef906be01244bc82810d9a37c2323c7610c4e0f147c189d10386013414f8281138113de7de8f85147e11143738dfa8647271436c4041869a01043238323009a452440a84f71daa08b41d381e486471bcc0268647064627148a486d9102a03ec7718a0b1dd11bce35680c70081191e19180410de60d3427b86468e2f195c7e146f38646011400086d92292205489a804109ea13dc379871704fe01142fad1530f8617d238bc20907ce27247e746f384fe01148a484f7102a13d400086d922a61f0c005853d0de644fc22e8459061e))) (q (ReplayFast.packedGroup 6 0x33f426c8f988903120422a459195861e74369458f8cea180a2bac431113d0dce8c2889f22a20dca13ac27f04e9159e1798fa88ac7452440a88f683a3107c0e845618502030229fc28300d514c61ac91568a4f08c48df41d18e0a46ac1898c0903a222ea06ac47501aa0ee21e4c2790791148612691a28a3301148a544f780120f9227ac02f19c113464bc8dd4820f190408343ff8cb20ffa260c7250c9512ce1b185e089630d8c8964261840a098410344a1819a29f42fd412f825e1e5a1dfc0ef0d5e077a152ca530c0507ce02d82a503e50cce1df8332893f0034009449b81de21a2088c4e7022110363bc840c8587139c4a741518d520542092c00f0249038e30280e2804301c4010423b858608ea245c625122504ce238813282a711ac0a943158b4e0c5222bc0710cf1111631288ae888711bc3e8434f8c4a2452164c2c9069d10de31287c8882b0774016408b8cae022a206c6210ecd101e67b828104fe01a2200c68701961a0a1ffc4ff0e090206356808087d7039c7fe40418006010207bc0f71cf10e861d08e7c87af1ee48c243cb9c9a25e477143c7845a1a7c135826d1a790e864bc8df4873b011c4c8436d8aba01e20f8c22d1901010602081f086bb0db41ae4383808e1c6a1b6c22b0d3e09b41358b5486bb0d748a54365844a23121aec6cd04d20f2a15ec5130a2a404a137c365072d04d6385813484bb147c2ec420f9e223c5c45e8f1483b744dc60441cb8f3a2b0a0dac7790c42127c34241758ef21a940ed80e58e9216743b540e18c3a14c2067c5670ac2122c29f888c814307a48bc896c81032fb4173407d845a2f1a017c6ab0afa000c03885fd08b604cc23784c100fa1042016c34d005a00bc0408173206902668b2918480ef08b43fd917f2356000413781e4805b01dc4d6834d00ee00b40178099209e02840708ea081431ab46938d2b0e4e011c063905b02ea417204cc02d005e01dc0728ea1013217bc2f3836d1c2620f405080cf07ae039c82d85c1077102862f38ea11c2620f4067800708860284038899b007a0ee43c6822508ee072c83040e584fe011c0728071135e047c82d40e584fe3e3c8b3845d102e417c432829b20b501de1a6802d005e01dc0b98f2080ef05cc025829f22a644ac15e905c80cf49dc03b8548805f05cc017825d095e039403381b501c240ca0dac25d01ca3e2412e80e5005e05844bc8e0d084e24b2033c0e5005e097478d820f08e213744cb845908ee40dc033807112f2383414f81b4841f039412e90330b9e00bc0b0897906a63832033c00f00ce062a072c02f0b12097401780e5041e0e0c1ae8e110456414c14086570d3e1b321c1c25d005e039410783831c220e7482883a1101e0acc07d90568743245c829439d841e3e34047886520a615742d49054870704043358978841f05844bc820f06db08ac339835304d61a7a107c5b91bd5039612e80e50baa3c7c8a4829f106a0af482940e584ba00bc0b080e512f22f2c6ea8675045619cc1a9882104ce083a072c16100962fbc1a987fb078a25e470a88651c3100be07289ad04ba00bc74d8047229607ae32b903881cb05cc017825d1e3600bc12e829f1d36010c8a48835074640e2017c0e5135a00ba02bc6570e0900be02b825d0d5a00bc001807103d63a9432b86f1032d07ae0238001230a21ec44e915b0b4213d406385f920d100be356805701ca09748ca81eb1b86121c8b380c707423a8c7548513005d07ae02b825d008e4654356918522b613d40638e15138e419202bc0e5135a09740f58e9f00ae39ca0cbc5f91d51015e26c86931d52015c7518425045a1fec0cb91ab000209be1338d7080af1e343b0805712c63a9a0f5c25d03d6011c7c69149102a13d4495905110ca41520f5c04703d600043fd86dd1f2107ae023827f0c4e0584356800111da0f1432b892108e6070c28984d90f1a3e52072c17301c905d632b81ea81cb09740728e5d00960a7c2fd9149045a20d475182bd137505ce075817281cb039412e8175008e09bc8a488150d5a13d40638f2282eb097402383832292227440a84f502ea09bc78f8f071e4621944c18f2684df011c4ef417584fe011c0ba80e70d5a14847924175808e452441a882104fe0a7c585826f06160d6444440e592be16040ba80e502e505d607586ad06da05d42e6874e82eb492c1b6891902e905ce0b9800487072fbc0008381808e39721bfc4310b210d7e14187ac84bb12bc04040c5808a012472f408985323242040c081005a022406290830c7e00b406280811d62011412e91d5074e17d212ec02d018a0824040808921061ab48ca8e2322ce031c847825d074e0a4407d82310862425457286e507fe2dca1aec4870ee5095632b81a58c06050e44d879d0a261c42062c081011201348a489c50db2031401680fb0dc6427a062c04d005a189c8a4811f0dc622e2044c081005a050c12a8089034a423c02683531c46001c8a3877308ee07e2044c255005a3ac40228089211e109420a804512a9022612a802d1d6201141f780810112189c30d9167090e023c22e857521220e9c23a86570d2e1a1c14c85d70746109c06242bb884e19d212ac1a5010200b44e2887b10de1b643ac80fb21350696040802d009a000443783ef22ce219422e83a507f106367cd81a1211105761d2927c810300b40d2835d0102) (q (ReplayFast.packedGroup 6 0x17e00586230a7a4772029c05306f6002c5c587670c46012c249914b0ed6172425f8d0105da2054193805f0441124e31186ed0f32049c18c81f3136220ca230c603229601340a18f2887371aa424942b98f2e0ae2050c28101410dc6238850885db196432b902c85731c6c31187ad0d62189c4cb8b11130e15b43718f6b1ee63dbc6578e6d0ea6011c00083b70c9a269446c839b06e20bb4338866d08c20ae2371cb110ada183c16287a48d631c6c3d8870522fe1ac437187b3058a1e7a3d9c2811eca23dc6f247b18cae1ac67b08de11ed61ac47b447ad9286188c3d689971622172402186590cae275c88747ad8e361eb432b8659221e44143b186b11ca91eb632b871b0c461fbc49990211c1240ac35890288e371a8c38d47a9855a11123d2c7050c061cdc8bf84c90dc645f40ad8e5a8dc7039c8b4898703ca1b8c0f4479f9e2222d46e94799a3ba01c44bc81168f2f024403884448f2b1a8c4bf478d86c6455a3c2d12d228a0a6448d477386b20b820a0c0e7064e0502347d08b185a144c23b868e8bbb1de435585dd098911fe437887b08fd177e4ad894289a719542ef44798a26119439b8811184a342c216842909a611e456f474d8cb2195c87245c98cb2195c77541b98372116422d848301e513fe271858a89eb195c27f44eb8afa1d32088c4eb0afa13d42e481108a470004291476b8cae19648384381809a0e023b3c0d312f11d8e32b865922191d6e32b910a8eb319543a986e68eab2fbc36c452390f6148a3a2cf5f0cb2163a138c2810e2609c411287948e830464226473d97de194438245dd8f96168c2ee4733884e1f5c88e847708ba23f2392c6a10e37184c2264711919e10c448245518c461aac12c82c2889b188c305408b811641721aace43084e434a0a0c22302460d540a085e70aa21132387c7c71d4d1c1e238911c8ac7010c383428580860a142b142c3898e15f416181b68e0f02dc04c46f38c462302263c6231421019e03384c68ddb01c43764663889e1d0c33146ed8c464772156c5150c06229c3ce82ac8dcf0a045ab4159870e056227fc4ff00ad0ab626485e3039905a614087a900ad047628985151d2d009e01382ad0c4636340478487016605a464e811c8dc70bac11285988dc31824364c6590c951ac62188239112d19e632c89888ce71a8c217464d808e1932334c51f0f4a2c4c517466788622c1a327c86120b509d602382748c9b09fc8ab4027804e0012083c1072461192e02382628c8f147c3c2817e817702ec44c44c189821932013c623090e0ab401391668be317c42fb84f8804f02bc013821e890b160c2f48485187d072607a81c9005d120624087988c8304347fb4439a296031606284391d3518ee58e80208c671cb4056461d808a15d22ffc42502dd17f6213816fa37a44bc20d8c0719f9019e033816e8a972aa46cb81b28a6b109c1b943f987f2217c20e44c78afe1314263854b0a6a171c3fe458f884e163a0b7c57f037605bc88e40678afe019a17ec30b109d019e033911c852b0bf414a45f58096011c72f433186621ccc21b45f392be278423b845d18dd176e28a85688baf1e8c3e345cb8cae0d7a09bc047026d16762ce86028b8313248be45b98b621d4c520435f808e0d7a2d3c0470b4d16a62b580788b4f46b41d145a1a35a030203dc07b050620d4060459d82b6397a2a1c0eb088914ae118888282a30544295865720f514ae1df81508a4722742d04505884a136411e44578e1a3e921f5c045232d0efe016895a87331364282896083ab14ac1958456832310c42e54151832207542ce8f9922ba1e7c301889b02a2069483f41518c42238c83e907b0f8e3fc41b490810ea605420c8c1d5032201c40488603058a050c1f54191873206441df8f331f3e16e484243bf8c0625c47978989090e3abc2f989791c4106461cc860324b20efc0a18190877f16a43824191a1163e940c8909a8733250c0d283bf11c600b42918ef51f4e3e847d191670c7e1d4c22e839916ad148e4c491691cbe3adc370808e877f3ce431f89891d710eee85283632079054600c873d02a10b16301889b0a2a1c3c3e941498e720524402848c83ab075484787050842271481b41d583aa41dc1dd8937058a41d21ddc6030776249c70f43bb8f3a10848188431083211dc26e807b1d5907561dd85c10b4e150c07781d5077e175c21282c5858a278a0eac0ef0d5e40cc0ea870508ba459c29145d7805a4234797836312f2023c757855d079a3e6a2d3c5c10776175c71190830862345493d87050b4e11dc41f91ab0bb642522ebc3bf03c6175a2f9c43124f61c142d3883f2356422c2edc6210c650756301879d24b207522ebcf1b2066459c22e8c5c8b830eec2e089270bad17061dd85c10baf078c81a45c1877e17040479167090e18fc2bb846b0e3a0e4419f85cd8a4a1d8a2e0c02d1e76375c21882310b8216c410c86030e0a20fc79c879d0b9917062d385c08b9b46ac31085cb8ffe10622e0cf3711c63ce21ddc4210776150e4bd90828777108407583bb232a388a1ddc421005a425c1f7852705320a7c79891670c7e06fc22e8ff521220e9c558806b212a150c04842b581d605ec19581bb056a0eea2d4c6a90dd9120661d86e8850f25e472f419b83361202092c471001e049414384dc858b0b1467e45a7856646f22cec93720ea) (ReplayFast.packedGroup 6 0x3ff408b91dd139a257443d889d0cae0e6a08bc0490b524292045d08b02c2188c08587ef064e42940c08659011503160298755018a3ff40b982392149031602588c70b164292045c2950115017e02980c51e623ce4289805f00a63cec32c871b1e6e144c2b48ef480bf014c1f7862323ba017c58888431e6a375c561912f117d031602980c5212a014c0258117212e247484841178c461fbc02f8b1121223fd4711908f117e147c41440c5818a014c311871b2146427c08b8ffd064e162411181231d71045e02585d71f49031608b80c482470a642d3411780a605cc4ad81a4818b045c0298997018a275a08bc053022e05ac0a0800b0c46014c38d81f303d6039c19386990442088c09c812283e7014c4ad414180a6045c0b5862300a6256c0a081eb9fbe1e2c7ff416b87de188c39391dd0fde1bec4748cf91fee180c8ae879d0f6e11e208bc11700a6256c2c48438822f188c37686ad0a2a014c2179169061603148a58a4303d5022e84590a5207a0284851405380a6052c04581f302d615b404580530d5e03bc08b870512f227146ea85fd1e3d07ce02986af0e8205ac029808b01de45a408bc56d022d05ae1a68052822f261c893927b2256456c08b8e5d018239ba045c0530e56014c045814b8d5e1d02045c0530116012c31188f1069a0bf208bc27f110e09d2045c05302960d3404585010a3e06cc2ae804b0d5e03bc10e804b02be25fc1b1910e81170d34025808b03e61abc22680ef02d625e4131811682d71abc077816a843b25fc837416b8c060b2c3ce88eb20a5022e045876a8297014c35786230aa21134392860f02d6052c280851f067e06cc1c885770e7211f44278dad0d160a6410e840906b20afc1758363051a203210ed10f0b4e3bba0a5c0530c461abc2a88725089a183c0b5804b01de052c13180c28297014c357844d0c1e154431180ef02960be4330836f07a20f4c155821c8297014c31186af0aa21c94226860f02d60dec02580ef06120f6c1c7838d02950c2618c872506110dee02986af089a1544025862311e203bc15f875706b20c8418c836f07b62adc1bd8979001611a4112840686f7014c15f85510eae0c841b78389070e0f6c357804b01de052e0a581f3051a23b20a5c00f029505ae32c86570ed61d8c8879105033e147c0b5437983660f8c2a542fd85da452a0f9c049011505ae17e875c824f0c9c17c81b302d6200a045c6af01de290c185875705f21984175836f228a0eb41128aaa80a7014c1bc86230116049c1bd8f5c824f188c1ca8ddd07fe3d5c21281271e1e039c193810b030e1fbc4bc829503e50ffe31186f91eb63d644b18efa872b109c0938f0f0fde1d12093c17f10f627147908173024e3d7a045c05306f2022c025862306f60e5437c8460872b0e5487f865912f643c21cac04b0d5a2a64376897f21ed07ce0f9865907fe3b5476c8e8f084a08641938a6e83e7407c87990fd1dba0c9c212870b04fe0884112869503c9022e029837901161cf2093c6591279022e02586230dda1fbc04586ad12fe4062045c623024e147c37691f502e6012c311830b0632290c045879903e609fc7c783db10a616f482f408b9a56349c31191dd0e4e384c48888710f3a456c3278627011613f21bcc05302c2188c20b8395099e139427a84d70a12196428d8445064e0d3c1108f65044a1c546f283791e0514267b9834f1e3113d60b08445064e0d3c0858187052a3dba222c4451e2d139628984e5052e21b421284f50cb2265227acf191ece24046f344e582c2139432c81a489cb3c642728f70899f15b41624395882e014c3aa8849072a012c0b0858b0096133c81786a312fe40b2267c327069e042c0c3829522210e5628a8bef113a260c27a84cf0d521a8c1ca84b4899f133c22644f597de22744c181c3182a1e2422684d90d463f6a272c3270ce5105e31180530d5a05cc54c91dd0fde13d40e18f171e0e01340b089c512fe21ec44e84e48387145416284170cae125c0e144f58d5a188c8ee84cf009605845f7897f10f6227427286230fde2a6481544e58a2615bc34e44cf809605845f7897f10f622741cdc96f1306070a1a0c04d1e0d033e2128c5d10be01ba050c56b2301014e02980a11e96033c3c490d6819f1ab40b9904f00921bb44bf90d08143014c05080cf0f2e3d4a067c513019e188c1a08f0d01ce0c9c21782210d460894267434184723d52067cc93192e05cc78f85d50c461fbc786834110020bdc06784e48473196416240a18472014c54c86a90652189412c82e906b22b54175804b014225043c2423980a608e402582b98e9a452a11cc6230fde012c15e892281871d9c08b844c80a7014c06182391eb2188c3b384f51cc908e60058b8b0ece188c02f86510e0a273482e84f51d41030e02982b904720e6c39e8ddd1eb23d5c218828111f6030c38482718a021a0211cc0530572188c32885091bba3d7c7ae8f590502015c3898603237a45fc8da822504721e7447981e901823d5c1758a030c1e1664787864706161dcc138450980a60ae439e44938ca2452a230d0f721f60a044298fc68573188c8ee8a990dda1bcc3f78b1108c237747ae8f0f1eb60ae47ab44618d5a05cc025897f1c8243b487b89a120ba340438842b98a3e04d2029c2b90c46014c1bdc6a904b21112029c00b1716014c02f856d08c1))))) (q (q (q (ReplayFast.packedGroup 6 0xf9422c80c50ed60e344c48ea6871b1dac1c687b5012241cc285906e871b41ac2859064818b03140b7437388b205bc0088617005e05bc0088617103e0bac35780ef035e13241f28459071a0dcc1c6816f00220f9422c83eb1d0201ec7e943eb8d5e10140b7438d8d5e05bc30b801101de06bc40f82eb09920e342308fd70cae031c04883ea88c31abc30b801101de06bc40f82eb0992116415c85c9018a3b943da80911ddd0e36357816f0c2e004407781af0992207c175850b08c2196406380910719118635784058c2e004407781af0992207c1758459057217240f143eb9fa21ed47ee438d9f961ed47ea43739fb63bb415cc38d07d505be0b780091071085e32c851c82df0d340b7411f8c22047a0b7c2b906e605bc22c82170096011c7538e5d080a023c30a837b0935085e29a84591c32370c70e8047042d05be22c80ef0d5e05bc0238eab0116370a0b7c53501de1abc6f58e1d0cb20eec0b781df08ba459c5e542178cb2452441a8821042e1854181830b057e08441ac82250f42455a1b9c2b9009a0dca15cc45905723a7c33c90588573013415c408b884e022a1b9c0012296015c32c8373084e3952024c0490ed51166006883887130dbc1ec838887af01341eb438986de0bfc1c444459ee61ed47b3443b80b602f429044398826104421e871c885f3d847a78851140d04462e58efe805f00bc0ec86ab005e04440db441780960e02205c04d008e3a7a204c231086208621cdc4870736459a202c61b0c6d100600881d887ff435c2b290ea87c7138428d43d5808e452c000865710de37dc72488511ca10f4e00180f4877716c42708d068747494c359439b8902129c3744395808e0d4a1c6c7db22c10e261ed838712d500e61018d7d067200e21bdc6a723b10de6353853a86e3163c6e3435f8b1e37721a0c70105cd0c7e78a86451ec50c6618f910486130fc487542fd8efa039216ac65721c50b0e02583408557012c0238e62851b02f41014287884a2372131c6a50c42270a0dac685036a242a12dc2bd09710396072874e849708942b142398a46443a10ec22b190107ce8de915d22e244bc1ef41eb809a168209bc657026d07460e5907680a7077402941cb804e017a0e1c61b0801068e30282d482bf20845b8410d82be043402f802d1e590436086805f030d052e4ce847e821b057c79d815f1e6e052c7988f350ea61b4c2d8925911a6043479782b71cbe01d477a88511e66186c21d410d82be052c0868f308297017c0af8f2d005a057c0a58f2f02c23cec32c858b0bea25e42c78dd68297057c02f8f2d005a057c79d8659029616720c3c1510303186c37c415f82be017c025882b20f505ae063815082bf00b42ef414b801e11c426e845912b611dc2ae86de828318843bf8946807700ec567413980862472091c6a70c42182c09183d50bee11ac3e6412389ce10143e640598d42184c27780590c16054c221848d01c6156400f81a2821b017c0a880c58d5e031a061c51f03a224f2050c5f90c4215f40db85dd0a0e1f2a045c65902dd017e050808b00a6030c02f8f31069e3c2454c895b0f51030e395808b01de0b0c050805302963c6c79c808b0d5e3cd432b862311e23c241f78f3b06c6113440e8843127a0d7c21880c31bad028604580c500be043405080710121043604580c50a86017a062c62311e2022c02980c5021a3fe44748fdf0aa21c6c7ff8ffb06c60d7c2f083711d11043639580c5011603bc02982c30219045e301851f0395043631188f112b61c6c893912b021a429481e83bb213e428c3f581410bc10436357881d089a1c6c301879d22ba1f8c077851f027240ec81b824b1179031602987310bbd022e029808b021a3cc4062834d1e750316029810d018a022c79881170b9e3c6c79c862311e23c2428f80ef0d5e3cbc32c836313c63ccc2fe912d0816375a08bc053021a022c0a58f30821b03140458053021a420c31188f11fe603bc357908b029640cc1a6908d0cb21c1430187e70f3a04e2086c0530c46022c0868907022e3fd408587ef064e425c0c38295212616c48a88f9d10a222a409141178c4623c40a58fdf00921abc1a68fff0cb20d8c2fe816f225a380421282990c81043602980c5022e052c1a6804b01de1abc0808623021a273489a887b0fc204e485283bb0cb212c40af8141853215741bc41398c460ff44a5847706160ba43308ad1129a0dba086d03d207e147c32c89e30e0a17f481b91b51c1a04344bc903905320e8c74d411780a6031404590950a3e012c08b9035113e290c21384250616048e7118715211d045e02580eb00a6031404590950a3e05cc84b865913c6423c49e8705084e46d4711810d12f20a641d386b6818b1aa431285430e560964050408b8f2e022a050c3290d5219841748a99069e1894568836f0dfe2a841e883d30556153c1a1852f04b6171c32186888117014c0458f2f018a3c6c0508f09022e1ab40e1844c822f014c0458f391e5e031478d80a11e12145c0b08f3b23ca225444e912f122226741438dd68143058431180530fde0c9c79d842f0cb202843518f36818b014c0458f2f1e72031408b865902e63cea08bc51700a619144ca8f331e6e1a8c57940c580a6022c79781611e72188c78488c702160c9c0c08f3b052a196479b84d70e6d022e31180530eaa422c062903d0116) (q (ReplayFast.packedGroup 6 0x3bf203cc005011e2e2c0b089bf0aba0c5c03c4137807205bc0668021001204dc20781fd0c22452c3a6865706321d8a0fec0c5001204dc048840f001246148cb915122e20c344b084d90aba07f42fd82250c020fdc8d1845d083e114c01e847d09bd07f67b983ed1ee105be06680390042002409b80090a7a044604886590e0a000402382ab11ce044209bc005011e451c03881610762157404880470f46096a056c317229500e60668021018a04dc30b8009012200cc30b8239081e452a019c6170012023c2438b8b0a822a5c20885c5015a00d40198038826f162c30b8009228e04dc0759194826f011c026865906fd044632c84a1114e144c7364021819a0084008813707761964066813700420044088867906bd044600180c50d520244310853b03fa077c17382e506b20c740b78110826f0084066827b0022000c062838906aa1aa404886210a7607f417382e502f60d64185831d066605bc8a48821106a2c2c09b8f6c87130134023840f06660e6c75543558002227418683c513ae4442186d0e909b60ffa13dc659019a00840088003018a09ec354853b012218840fe817b05ca0c740b7914b0096011c1f2416f800607f417382e507560044243829d0d6a05bc02d427b84f60af42c5804b008e0d5215ec39b011e459c0df859b0e5a121213dc659057a012c023827b06a90af6000889d04b6157422d8477000221ec49086d9103212f415e84271c15096e4b0825a804303341c48021061a0eee7ed8e851f7e135c3af8fd6861b451c066802107120ccc0238001061a01c40b0837381220af449043339da6373c4398e98861b08241868373041208141038bfd0f1e0f3c1ec86c705c10c360668389079900861c4800501d600847eb83171055008606280050c2e0fd4102820717fa0f3c073830d0712033410480910a660eec199802087eb0e2400280e7019a0f3617583cd13120fd2207c04b14a90fd67768dcf08b23a621ddc61704720eec2508a548473172432b804704710f363b1865705da116472a43bb8c2e12842918f7287171f1c82a4389800a03340b08659071226241d84389819a001407380eb00e219648a5804d008e0dfe0f98e86804303ac0478487111600821b9c6070c220b9c17283ab17160e221afce811cf237044368e8286ab39ac6df8e6d10da398a0e7c4d9039d0c5e02680471ce50ace207921308250a760479167090e0a9c2cd86290d0d04460888e5884f7023c243855d03131b3c0d08ece819b03340c483030c2a1a8c006820703560a2c12f827b001a212c1ab86150606094c1f8872284bf17bc2aa876904bd09ee006884b06061854351820703560d5c104836704c10626062827b1dba011c06681890012212c112865108d1062613d80c5019a391c14e80030ca2062214ec0c50c2a1a8c009869b00220c2c86b8367053a43ca13dc659019a185435180c504f60acc1b3897b1f810ace0628659019a0c0c30a82b30012004c42588f9040e0894012827922ae11a421142b3818a09ec32c80cd06061854351818900061a6c52c8765075619641f88367089e0e2c1b7897b1c7e3b547ab90f1008e0e6c1b99016853b2dbc15d882084f7033418180c504f63ed40088993002609e40f5809c84f7196406683030c2a031414e80090026212c47c8207044a009413c84691d9209ec1f580c106ea3314417429d818a0c0c30a86a30312000c0088a590eca3b2471a8f4b06b2011c1f890d506e6402c764808f073615741e6904e831303141818615109623e41038225004a09e423040cd819a031414e8189001a194438289c51716418a0c4c659001a03140c48fc51f860014038809d09420d8c1598efa8313031432c8705001a27140c48b8b20bd062618b80c5077611748b3818909fd0c5e06286590c06496400683170c220d5422e916706bd0d561f785ed06aa0fd21a2c02522950a7606280cd068a0a7476e8fc921fa13843af90f8853b031414e800917150d7e250835e868b0314066841906fe031406684190cb203141a284671c860e8c87a446789c221143af8e4088330fbc73d8fc91be619642138cfd07460a3a1bfd0fd1dba391c454881b10dd0d1676c88451b8d0c5e1f784b121de1c1472187bf00450336066800d018a194423690d321ae4344002807101d612848278f4b06c60ace3c985e0804726e401140cd818a033476e80470925033606680c5053b00942c540cd818a196414e90d31d924344141806b019a11748b38f4a853b00445c5423183c63a82012c04d008e3a82011d1bd10ae1c148d586030f7a1e7421882310a4e0acc561854716de0dfc20c8635004a008c14e84990b660d1423d8317109a2242108d153226a44ac88c821088470d8c13d42ef8942181c0ef41cf8cb20eec2d8899523021cdc67e87d910821434281855f091e10940e784a3106e20ec900887d08ce108c3a982ef0e95133e17d8d988963138467e84251c7e126e42290ce8793465c89a91570fb61eec1e444818022185c0f94479a28e37a2230c46108d32acc8a49119106a0846511821088c33b740f58ea088b3136c45887c6880b371c73d83731db50fae4c9878f15590f967328e591cb6176c73540c5884203121c6d0d921c60acc71c43738626243a0b7c2ff1465031622c816f0022185c017837302de004430b881f05d61abc07781af0992) (ReplayFast.packedGroup 6 0x3842a680b0822317ac25d40fb8cae196488240c581e2038a05ec0f1087102d62b880d4815b09445da409f8992142a03fc57d01ea165c22d80710cf62842017c617005d01ce2fc90e28057064471f4021804200ac181861502e61ab410483f1049a020405680031096081c11282cf00e6058406284cf03fa06e439c828b017a17bc485836b0efa489417183c1076615743448477090e11442ea807f016a027c0b091911ea50316104802100560204039861507e2093405681610006212c18181730d5a09841a4835706ea2af45ee84c90e86023c2ea81f70cae06d2039c02b0606185401083f1049a082404080ad0006081c42582cf044a05cc35680c500e603ec26781fd03721ce414580bd0bde242c1b5877d244a0b8c1e083b30d1211dc243845100fe02d404f8f4b03f23d5a07dc0c5004200ac30a83f1049a01cc12d81f6815b0c0c30a86ad0d362964624866280e70c0c30a8173004a138c00681b9090e459c8a382070bce01ca040c24d0c2a0fc418186ad0d86264c556808104a207f2040c0110c2e0b7203cc04d00963c92028c0010db900e602581450ba900ae01c8093005500e6028814d0042047c0b980c501f6078c01081730102003403c89d9007102068a5804d008e05d474f402b80a20534010811f018a0824040816f099e076c17582ff0222016c21d80ad0cae0a3c0158fd51f721c347e5402b829a195c062828f00a200840b98657032e144c11e86cb083e012c0158380832f3ba415c906e82231ab40eb40ad804205cc056816f01020534004802102e60444002416f81020144010811f029a05cc062816f032e078e32b828f036a195c026826d1c2e41941069052836b44d400084730719065e006802102e6452c026803902eb163c0d28e1a82df05bc32b82d31566195c1c6839507a905be056914b009a011c74f8693032d02060288021023e05cc35680c50412020407d84cf03b60bfc0eb843a81f703ec12f8657009a093a07dc1e320b605bc70940818042047c028814d02e6031410480250102076c175823110560a3a040c0c50042047c028817304c501460a68021023e1ab410480910ef20da407d8071010227940ff835902ea0b94206831d08fa06d409d8c4901ba00840388c4908921ab4172830b018a13ec0288657051e01a40239135199a44644988b0b1bc101460388c4904f601448a5427b804201c462486ad018a077413d8047230a44b48ab9151053e0a0c217427b8eca0f920a6c02102e6185c236809104f60a340a68657062e275c7ea414d84f60a3430b8091004211b4008811f02e6082432b82ef03b60bac17b804702990bde77483231d490bbe32b80110c2e08241698047029a0bac16ec993155a09841ec8bfc85b3136c15c414d8a4646143ad906f0fb20532169cdcb1dce3ba42958ede851b09ec0108173002211b430b809109422624382860311360a341c08000851b023c8a3855d023a12e213dc0210c2e02442368011023e05cc35680c5041209ec13181db05d62fb43bd8439099208c6118871704be0ae432b8ed684630a3416982b904610b4e7e28fc10f6a3f1a146d06120b61ed482f427b818a008408f8617012211b40b983eb05ba4654131c345004a096a12fc65720b9096e32b824fa1da43dc49d8e408423003414641f780421ab40fb82250421093630d888e84731844127820305a613020ffc36b064a47ca0fbcaa7109609e429881f6836b016c0048969049a07fc41181b482eb0bec0ba41db8d5a00242678207040a076c0fecbfd0f1e0f3c2db82e283b702f414581d786d60bf20bac17505b2098a0c8d0ef09363f020b7d05f081241820a2c5b50a1d04de8d381d7082103367218e4100d6391a011c4051d1d0086010800d00461a8c30a83031096081c14581ab06ae097c1f883670e45008e01080cd08da051410b802302c204da0a2c021001a451c066846d018a008c03880eb02c202443a6915d094245c4186825b0aba15ac0478f1e804700844bc8022822305848ae870522e227141c5866a80470084066846d004601c40b0874d022104de16289be822311b4048800d0071008e01080cd08da008c0888fbf1bfa3f5c32b858e822303340108023019a044426c84730a1e14e45f784870ad90446066802108da00343a690e903420bbc2ae808f1ea9008e2368659004601e603c800d0c060b1415d847880f3003416291471ef5008e32c89d908da008c3088091001a196401cc2c5034a451c80940238cb200348ae82ef22e20e6432c91bd223244bc8ae917124f620fc3dc8023228e023c2ae825b0342188471d819121b5008e7a680231bb5008601c80210606033408880791d0a3efc0238161002600246fe842705ee3e1c0bd89d71fb9044601c80210606185435180cd00f204dc00180090d36296418583f107120d9c227913522322c2c08889d71ee504de01c8079019a008430a80131096039c0b083b1044a405402381db061101e601c802106061854066865900f2000c004869b14b21a8c1f88367089e1d9408886032296011c15582bb1b7d04460a2808e80f31964009884b02c20ec4112804708d100e601083030c2a1a8c1048993155a0b3c14983eb079e0f643c883f10b6d008609b80390042002406680790776002432c811100e2184493d82ef22a205bc77c4111801204420b7cf0101ae))) (q (ReplayFast.packedGroup 6 0x452c4e282671de648c479340898c0603ac05980890b1e013c06189790b1e250c04e40c392f237744a88e40813b00840168dd11bc6073c6f340899312180c059808901a2143a044c98912863992032c015014a180c92c870501860334032808902c20d748a589c520be1a7c04e8e1306ca3222044c0c3004200b404440cd8186008401680eb00ca02264bc927b22b60fbc24391670b1e117493e828f05021b9c06681e90d7223fa032c0c3224e44ac30187c5090e459c22e927d01a2011c13f806501123212068c8e717e1030e8de91190c06008401686af0166048c18582130532030c24391670e7202bc22e80d124fa2a4426487f1067d030e8de911900421abc01686030166048c185821305320fbc047848722ce15c42d280ae817f3c843f58f5e816b459c0b7845d053638fa00fc149003d02ce92c879d0afe06cc554850109920fe2053c835102a09fc44282748047008c0b79149008e0482052c021005a00541048151030e04348b3845d090e023c05286030576029c077816101d6039c3b88e22814f25e493e8e2509c237b2052c627014e08cc05240a7821a459c22e83ef0d5e0572052c3ef021a459c22e808f0b36121c23a927d0bd20e940b58347024617dc34b87870fe2490a012c0fd06220422011c0ef045a11fc8bf80a4802b005401189431e9e0084086828100ae45fc0128f4d0042043477c923103023d42012c0210f5e0432011c0151286008c001807101de03ac073860322961e7444d84e307be0b0a011c0230042043401286090c0e1aa435180a7132e261c93d915b03ca2c8c1128b59001610fc58e842b0aaa2b22053c6031136029c7ab8efd1eca29e47b140a7804204341e3914a804b031c01280a68163011c4eb40a78042043493d915b1ec2019e11680a711850096010810d0e264654348402380460084357810d082a031c02c84211ece048c795822d06160134666402380461abc010810d024a1b24734402380421abc08682cb009a0f1c35780c708423c8a00ac023002a019c01280b301ce01c405889c506e502c6075866b0162102c1ae80f3104902c63358145016102ce075807112ca413c026814501224352012c02501d610540388003016a01348a48523106a024431f808f090e2a5c2e280b305320edc3f58eee816b009407380eb2296011c1e382ad0ba63a1c08d835d1bfd02c60388091011e0db451e4025804a03ac20a8071000600840269149106a18fc0478487074e2a5c13985c5053202ca012c0eb016218fc01240b1933603ac038814501224182011c01500e2019c010820901d6008c841903302a200b4048861b0d1e4232011c02101d601c40018209005a035431f808f090e05443518a970a82171431d401580ce008c00a80b480331984174812b0f9e06f41b7401580321054058808f090e459c00a80bf000a06fc03686e90c6502fe8b3845d082a038c16286a3202a403c3ac9010802b105405880c3037e0af414c82a7055e00548938705225646ac109830b052a02fc047855d090e062407b40c3a2ce117420a80b101c60b1435190151d1a404413f806b201d02c686a84150162402c0df8299076e3b244bc8af71c6902c620a90d70626230c867861b023e030c76486070d910066354841501220474071817b065600640df838501620eb4153834b00b5038e07189790299038e20a82c501c5053645b82c51c090476310811d023f459c22e848712f2434471a828104562d5446d8164823b1aa43258ec881e71a7c8de8225225e178c0e940e382be3a3205ac02300ce00841049083011e061c2ae818c8163112c1f9836e8047019c05880e322d2008c4c49195082a023c15e855d023a1e9a011d195082a02d402380230d460af40794023808e105415e802304fe1b3418740f3804609fc10e8e4310a637ca071d16901c61a8c06a40e38042019c016808f22ce157422e80e3131239d40d08eb681c7424c84b9091074e01aa058c0670d5203548b488e3232a008401680b101c6452c02383c70d52031c1628e9081c7038c8a540b182f6006405888cc81c7011c05ac35d1b8d02c60bd801903760e1446a406781de02d4058811f029a1054033801f8d42023c243916702de1ce42bb857101e618ac27484c3003e038a033c6a100ce102c8a5415f8d9240520a6c0210412061a0a2c3132292057c334411f823e105402c411f8d42064205ac0b100421abc016811f028a05344bc87f9016a05ae047848722ce15c423a8697038505360a286af084205d20a2c021005a4224846808f084215740a69086823f04943578145232a023c24391670aee11ac38e83910b9a130a06ac021041205aa05ac4150e0a45fc05a81f10d92437a05acecf1cf2235c76540b181aa02c403883f08163035408f86a7032202c44bc87f906f6023c2439167068e075405a40b181620dec310848722ce0d1c0a48761053a2f64921878111320d64205840683230084104815102df18341b340d581de047c0b7802112f21fe401686a7011e121c8b383470ae2048c19580d482df047c0b786a7068e05d68a588b7104905be010802d0d4e082484681512112189c1b3808f068e22e42ae814d896640ca0a2c4430afe1314273819a824703bc465411f86f601c409140e18d4e0be415f86f50602100c36a40b180420824058409f85d6027a058c2250b2a) (q (ReplayFast.packedGroup 6 0x22484780a5212d022604480570c42186c04d80212136008401690a5014b19644bd409b8112058402b80650c42186c20a809b221219644c4835d0795026e21288dd099219d440a88cf0135022602b80650c36188c2898089084a15bc52588710992456c41f809b0042054204dc65f045a0bac31a87090db5022604480570c36026c04ec0210059026e32c86931fa1022600a805680eb015c010861b0c46054202bc0750c42188c02b90af0a26186c8548d5f1ac6026c21684290112457430187050e6e45c43ce84b9083a16b42c2883b10fe2fbc23d409b80ea18843118057215e1194044c6572155015e03a861b0c46015c32c80890a26180c4d9879d113612e42ae80cf1f59022631086230cb2186c85f8425141233f202bc0750112188430d862300ae42fc4be90c480af186c311809b013a015c85d409d8c36188c4e28bef128a26b47a0409b8a26188c2b789e310ee195c8b884b509b23eba044c61b0c4643042128621219a144c44f8089009615740478f488113144c8c6856e80fb19543c540758c46429c30d90b300ea3cfc8b3845d18ba195c85a407597de015c85a4067878e162a032c6210c36188c304806700ca01d4044809b00fa3f3c33b8fc080fb008403e802109ae115c11684d702c218e469a85528137008405940898042188430d8089013624bc8498415019a43f204dd1070d2643ba044c61b09c2022404d82f30cba43b427082f30cba188430d86932205026e010861b021a0ddc847408989c2008431080c3011242540d8809b1c46241c4bc4089804203ca03ac61b0c461884032802100ea420c20a80cd21ad01d630d86210c46019c03280890042182403a8903082a02740668fbe813b105426d80cd21d102260108fbd2116439c04490dc80eb008428980751f363edc7dd81350bb237c44df897880eb144c0108565112a224c88c915b00ea422486d822d1ae2199436540758aca226c0108075210a03e486c40758aca224c420889511e6144c010808914da202c175830b062603247f940658c12181454f8065215a42bc7d490a72152027453c907511260bcc507406580ca42e48598fab01c642da032c065050e0292032c0651f59019e310861b0c461824302806700422a7c04e80751f623eac7d68fb301ae22cc43540758c0a1824311861b0c42019c04e8021153e01d485e90c90e1a42da03ac6050c12188c30d862100ce02740108a9f00ea42e485980e38e1610944288cfd10ce21ac42b885d0c621aec32d90b480eb181430486230c361884033809d00422a7c27d8074816b18243028341019101d601086210c36188c03a80a58d2642fa03ac0210c42186c31186090c0a035c435915122e212d42b283dd00ea16c486640758042035c43591710aca3b1425b855d10ba21bc3ef842502c2029407f807502ee15245f78f46814b008476282eb1632279417388ab0e02064c825800902f21124527409d80422a7c85690af1f52429c854870b14f2144c44a8893114e44bc47988411586202c6858a6d0d76389c18582eb0e5200246cc82e32162081c102836b0129019e04e8067014a02d407180f312c60bcc3108693134a3ba2079c3770219038e05a861b0c46054430d84150186035687980cd8cb20052061c2f309c218e205ac6210c36182405a909321f643bc76c8415084a08b487e86e52036039c36440b58c42186c4978693220d0296310861b014a02ce7e68fd91f8a3e8c212841508ca19647ed40a58c42186c30480a51f8201f67ce8fc7045a1c2c212825d0c6a20b47be88d105d646ac03e80c8814b188430d84d7014a115c7cf40a58c3610540528e7d1fa2058437040a589ae1884304822d014a18e4266855305d63e1418580c8814b08b42128874813b019c30d86210c1202747cd8e791f6e3ef47dd841504ba3efc4df86c8813b019c30d809d2112436c1ce8ece813b019c30d86210c1202747649083219e435420a825d21ae2594364409d8c36188c0a886210c360bcc04489a51d950226179841509b608b44508d5105e243ac409915b10ba49ec39786be80cf188430d8623153e019c83a90ad215e3ea485390a905e62cc453c40678c46186c31080890c46186c3108a9f00ce42f48648505216d019e310861b0c46019c85c81d121661c2c179867d10a1019e310861b0c46027483c806720fd027630d862312c642ec17986210c46109414b83a904fe3b12044cfb11f563eb43628fb280eb29744fd904a80cf035c8bb8a7880cb1c347d940458f6a2be410c404180823c740218e9c808301140d34039800e465458e843f228e0102011c60b0a72121c03a4015814a005401c802300ca019c07781610199019e03280c30d461c143ba81df138a1342032c6a324f6456c30180eb0166019c0ef816f1dfa27647ab402380721a8c00a80a5004200b401180650112023c243916702de151422e858324fa179c0a085c30992068c4a3408980ca1a8c382816f011225ec0b089c520b50196351927b22b603ac3ba8067013a013c4bc86a3090e05bc03280b4813b03ac044d27b22b61a8c0338775090e05bc4c48ed500cb1b3c1d04023804200b4077801f0c0602cc35180228073005405280650112027401c40cd89c6452a01cc3ef229600e427140c3882e452a04ec089237a446493d915b0e0a008401686af01de048c0ef830b0426) (ReplayFast.packedGroup 6 0x256c01c874d0c4e186c37c876309c20bcc4d285c9000e451c1768057102a208447781e700861af4113826b04d209f48cb8213162e1f6c01240578cae19643ee91490cea03f4025841f025a0ebc7b640398cae196402b91490096011c1e38f6d0b9200e407d4057842e2054410804304d209fc6b885c9132e03ea021c1e5246208b43b1818101f500d601a8623004e017c02b804300a319644564043806a010c02f8623111e019402886571c82131c355873100fe01c430b86111c2e372c71c814b1c91014603280350086014402f861722da188c44786571ca23784729804b07da37da028c4af00ca00d4021805f0c46223c028806722be159432b8e091ca618f48f140678086019444e865717de3782032c0350086017c02ec62300af024c0c140518cae0a3a021c027006900de2cf8939027a137a01ac6570cb200d401b90c7008342d43989046806f195c32c90c70cae00d401b8041215612ac8234041806a00dc32b8ec1008e12bc00b86572156411c460803b877a275c86240378cae19648639047135a27847a1845d009618047d74035806a00dc026865700a23eba01bc035095e005c32b8659215638b486388c121861ab48ee82590c2e41ec01b82f31f5d00de4d2897900d100d632b8035216a03d432c89b6806b195c07790b4802700444cf861700260c0c425817d006a47dc2948113095a0dd41948ac6806b0c0c4c98011002605f435188f9133e00d45638032806b0ca4312837509aa088a019c61700cd005e00b80210c36188c0a8801700ca015c310861b0996105406680331dca02c48844033882a0f1c1ce89d71ddd005e0328035002e00cc310862300ae132c7628047105600d200bc6210c46005c7d9801700ca1d543118ef6802f00d402b84cb002e188c30d80650c4200dc12a90bf1e8e3b141428e30806f005c032803500ae132c3118621006e3d1c7628043105500de00584cb0c4618144eb86f1008219540aa8143006e10e426480f101f201d4865403580ae132c31180650c4243140588ec0802f005c086862320f6188483f80650067023c2ae86570f55005e02e805700220194310861b0c4618142368033006a00dc0aa8087026e1c7423783151b6a031400b803b00d60f7428982bd1d8a433409c8f4680d701bc0358e310b224332037d0bd1f5a430432a856880d701ac7178591219501ae3858bc917f610c43a98e32807738b486290bb218610c42898750802f188c02b80350c36017401b801102aa021c237871d1b6a03140328621006611b420f80170aba023c22d847700d6144c037803b10ee44bc3db91bd00fa42ec86190c70e6a342a03ec6551e92010c89a406ba17e38c486284d32199005e02b805d006a00dc0088155010e11bc38e8db5018a117423686210c46005c76290c5219214fc866401780ba01943108057006a00dc0088155010e11bc38e8db5018a107c484855b0c46186c3028137006611b428987ab0cae38b485d90c32006220c38582bd13da037400b899880773afc6e28ec70b223b0201ac03300ae11b402e80650c42186c31180351292383c8229047209a144c2c84035807601ac71990cd218200d4763406b80fa195428c8ec4807738b486290bb1d8200d6289861c8067015c236805d00220194310861b0c4618140198411082610e421e845d08de0c5424181a30e3e0b5c01b803504f2066401d845b0aba170c2e285bf0d12208c040806b218a3ebc8618513028d01ae03e806b2191020686690c1218e432c289870b0f4e2fdc32d8bfa80774124823806b209900de241857a806b181402b8011006610440188035006e148402e80650c42104c237843d0c4610e4241841f02a6116c241855d0b8617142df890915221224158812920063f84803807d201100ce02b80110c0a00cc04e84f10f06015c019803b0606264a01dc5e900ae186c3108011006602b45638605013a11b402e86090356242c18381ed24360ce434485c308a60fec01e40338bca015c2f8805d08da0044302803b0cfe020401985d10659020627c8acf0b7500ee02b846d00ba004404382470e3a155c2768081011e037c01d408180ae11b431080b915220d844ab879a80bb015c00886210c4618140448081199215e421c805d058211ac38e80f10aae0294276877d099e1bf40ed40838cae430a040c6050c12015c00886230166020404140b38c0a182402b80b308da004404e84f108a61c743bd87470e9e1b441f540b3822a0296302860900ae00442368083014a02e466482b309f2484c235855709da2a440598749104600c416489928167237c5c78992814b18243a385a31735020e2088413087210f4041846f12b1027623e848301790226032805701121884311846d1d8a00443028ec10cae1bc2044c05700220194310861b0c46011c0b9808913ae42fc7188fb30aea0f7407380b500260bac16c90c881131814291894880eb18242c0895f13c219ec24a40678356264a032c62300ae0194033804709963af2033c82b21690196010802d0ca2005202bc07500ca015c04480212106105403390d680eb022403280570c42026c2898075078e248a04dc0212116105403390ea8113019402b80210c36421420a80cd21bd019602b861b0112026c20a80d500ca015c044809b045a182430284250e321054328409b80ae027402b80210c36)))) (q (q (ReplayFast.packedGroup 6 0x1de00091bc80cb0194232407580021cda039c017118101be26d85ae80d3011c017400b80d2002c2c48f3c80d7456c000927a80d339843bb8f4280c3136401b400b8002002c79f89d91ded00f60008602806f00042874015800200dc3958014806f000401b803d002a015e1ad805e807b00f4033800a807b00dc02f873f00d2187c1228611098200f41cf854d095223d4223403d960608a4390403780020054395805f007a004430b881f05fe1cfc0308327064214a4108803700ad018602f803d0022185c40f82f90e7e0fa402bc00100be00f40088617103e03bc35781af13b61324175806900720d34222850b24f63d8400088410fb229b46f28f030cce27e428080971e2d00f6033800b00be1cfc0348039007a1d5c17c83e900ae059c00086af01de17f467e84e11ba1015e0008067001600f417c805f0e7e1d5c1f4822f1e9a376c333827100c100f60008067001601a401c830b064e0ca401e8f4d1e1a24947a9403d8002019c0058069069a0ca48de88f3225e49ec469805f06420c9c18580390e7e1abc07785fd00ae090c004806b1ece3c447b28f6102fe147c1fe86ef0ea6107c23b876d056e00f473380d9121a0842035c00100ce002c0348329237a44bc93d915100721094428806b02fe3c0a035c06700160c9c778406980020d340348015802a002a034c0ef0d42017c42c8615060608bc52c8bdd035205c2032c42708623d3201dc3270d3500e6000806500723d6c01d801122c6000401d861700723d6c78a80691ec601ac49e837b1edd01ae0108f450076185c008841f0862062c01b8de280d300847a288f5007500e60348f7100723d140358f15000200ec240805e80d73da401c8f450076017c2368e6b0b960d6446440699ed200040348f15007601ac00892771e4e0d8c2b586170b9639ac2e0917280d70004032c1cb00c901a6034810d0002120401d40378e7e090c01b8d6a80d300040298065802a3d1201dcf5100763d6c03280671e8a000430187bd000201ac301879d00d101ae000805f04860d6c21b831e80d305846f1842708360e5c28083311e29019e000801480cb00047b7803b1eb63d442da87368077019400080671e2a3d440348f63084a24f47b780211e8a18943538259007501a600080211e8a0d6c6f18427127a3dbc353817d0bf9019e0748f5100ca0784000858f1bc5019602f8f45069a03347b84063886209ba030cf5300023d342188667127a14047868127038e200a02bcdd31bca1fdc6ef405580022032005c001069a3d240058f4700aa043407786af1e86015c79e860324f617f43ce88d31bb213dc7a28753056e39843298f0b0a3e2ba47a0825305d604c477b40579e861abc0778055021a0d347a480110c2e10040d7881f013e3d1202ac001069a3d247a18705236a10842b08f1c8017002c076853680173bdc000800b05123c2c6ec86a7069a015c1f791691cc2011c8c2805522b60434495864d1e8a0cbc1ac84ef01c229d202bc00b1bb21a9c1a68f4901163cf202ac001230a1f6430b8011079206bc1ac84c9144a0afa005c05500160de4086400b9e860a040058f3d069a3d2477b81070ec23d1202ac00b1e7a3d04353803a80a300041f1400b801607647a286a700a2043430b81af09923d0c30b800b069a3d2440f82eb0a15014600581d91e8a3d0c22f8ef6809303a42be81b7088604cc273849c8087013401740418002278a01dc0010bfd00e60108415021900d61218336805f00048a5402d802e4772003c931126a2c12000c00700020d7401740018cae00040038659218e00b485585f304ca411a016c001000e195c32c802d008e00d48639185232e1f048b8803b007205e402180b71e86023c0e4855d002e42d44da88c1010500e632b8659000200d48638041208e12bc01c4043808e0184031827f08ba021c83d403b8cae000401a8fae8073195c32c8001006a431c00b88c1216a00b4023803a806b00b40038383005d00b6003802d06ba000432b8659000e431c76084ab0c7e13744cb807908ee29a485d402d8002195c016802f80420efa016d07b08da3b02000c0070cae009c02f802f007200d40168001002211b430b848b11ea11340c7822513ae3dac8818ee90862158a000c02d007200bc0138053000e195c0008431084e22e44eb8072800300e4000887b230a45443dc802d006a009c02f8623005e223c32b889f1776140402182d50c7a01ca021c02d006a009c02f8623005e223c003816103f60cc43ad402d807200b4003865700860d4c8684043804e3d6402f801108da185c47a8ed7089a43b405b818f0862089404c4035804e017c311802f006a185c8ee4035805a009c02f8623005e223c32b8039006a43d47ac800721a217cc12f89cd10de22a438b4039805e009c02f8657000e012c02380791cd217cc2368f4e806b001c25f802f004e017c311865706a6275c8078055205500be013802f0e9a001c2b6804b06a500be013856d00be195c32c8007002211b430b88f50b921134882818f0862092a016c02700be00b430b86af089900b6013802f0e9a00b42b6402f804e188c32b8007005e2844398807100f2338428080350aea436201ac6f7000d00be30f80da805b001c399804906a500961e9846d005d001e01a8021005a00d4028802112b6195c32c80390e9a01dc07d8fd70042) (q (ReplayFast.packedGroup 6 0x3faa019c0870086005c0e580030206004c07380eb05d60c0c0198f751fce01147f54033802e072c18182eb010e010c39f80030206004c0b080e701d6145c019905120ce3e4426d8b3b112a224c89787d913f2385412187f5007d00ce00b81cb06060bac043804300260584075803320aa2cfc05b404589b602da019c01701de072c39f82db05fe00cc0388003008a080c10d827905320aa4018804b00f1011600b81cb06060bac0438043002603ac0388003044a090c0228e1900c63e4a043c043002e072c03f800300260584075807120ae022451e403380e2000c294805b04060b1c10d4029860600ca00bc06701d6010c00b80c7005d005e075801302c2019c06980432081004e033801301de010c524401381d603bc03880030396040c03f801320c243c45288fc7009a00a410282db002e0882014c1cb044a090c72291350f7610c4690401380261a8c038844c8027004c07781cb0006040c075808700520894017804d20be416c7c7904f23d2384a043c0ef03961cfc07380eb00e2000c01a8d6b0486364c2cf82db04f20b4410d805b0532037a009c0ef0396000c0818013010e00a4112824301b900a607781cb0e7e000c07580710406081413c82db04360a6401480df8552138c03c40dd81ba38fc0568e4281bb039c07580ef01be02b47e0901701ba416a06fcfc52036417c06ec3d71a41021e0e5800302061cfc073841f02c62f4c6ba80eb01de021c021905a810f03ac07784310086384a03fc087065201fa06dd075005b42ac25780dd004600b406d40dd829e3ea206dc04d0f2900b6026828100e2168401690b081b3011c4bc8eba819f0134063c0471d3902860348ebe8123145404b40598c320162012c50b004700948568091216e0584011907d0142078471740a1812242dc00b80a12386432401290ad084e0292050c091216e0094856802320fa184485e8425125a3ec2048c081084227148244025804a005c85b802320fa004430b80911d86011c29191c321910246011846d20f9008e06790c90c42430c14086a90122096401190b70232028482481eb2195008e06790c90c421aa412c90c30046031c85e808122fe245c8ca8e2e804712bc06790c90c421aa412c90c303ba42b4360804b008e3b0c54f8022819f036406790b681b30364210904881b31abc8618081236a0a0402680c102d2432c1ac857309d502d68da8080814f185c05a40018002029a06bc00104ad011600080448057000401540d580020dc2067c001034903360009156819300042c740c580020a92061c00104e902fe00085b8817b000445d40b9800233f205bc0010f6902d600086f08167000464040b180021f4a056c001043102960008464813f000462e409d80022d5a04cc00124f9025e00088a6812b0004642409380024572045c001224d0216000866e809f0004336404980020bd2012cfb10886013c35581c9004a1cc42c4804900160a440889049032a3b0c80281c1033e05e44fa404f8002110c86590c3009e3b0c238870720920d8c026915704f20a04042907d244a0e3c4c9404f8002430c865804f008e0a0c04590490afe455c1ac849081170004023878c811300040f9408397de002a040c0010e09017e00089ce80af002c01dc04b005d00e600092368063017c018803b0072021c04080890106184402b40898062017c01c808701023d7428f803b1bba3d643568f5f0da6015c3ce824512222ab47a5408380be00e4043873f0112187c122817d010619242608d791772056417340898076017c01c80870102015c01840878e7e1894354832915aa29fc171800300e213cc103408180ca00c2019c0830d46185439f8ac700661b5c8fb816c80cb00041624039807600c4080805f0e7e0c0c17f8039010e0c84194833d00b6020403280568103187c308823909820b3489440658002145402f8065114e26540088080810f000402f803b006235e403f82c500ad0196000851500be019445389950c2e020626d8ef880af37747ab80571eb901fe6bc83030c4a0cd40fa822280af000408b403b800200c4080805f0e7e0024121884b031e00e401d82ff0b3e015c1f4852d04360ba414c81f501d60394893912b017e0196000915d22e2260c0f987c71df1015e39f8321030a2ad402d403b812600d2018c05f0062002402b8243123e212c01c803b1e1e3c4478b86c50a263c340438aac80770024121818f0e7e039c193859907d20ba2018c031021600c4190805f1e1e374c044803b0c4a1fb41ba403180be1cfc0328031069e3c3c6e9803b06061a6c1ba8a7f00060254590403b80020d3c02f80811e223bc435486250e7e00e46a684db0ad207d4152850106863c343818db50edd00c6000806500be02240738d79007600e403f8f5d1bba3d5c77d84310cce211410c85011e96089404b8031155a0d44544407f8002017c8ae860322e2496404581ad00fd022e000851314f237443338efc8113000402f8f0f1ba63c5c289808714fe091445a8f10810f000404440658002017c19483271e1e374c78b851300ca021c044c303007215a4778408780020ca41938f130616017c39f81051cb60e8c7868aad02da091410786a3089d019600086170c220192041c303048a05f45dc8649093e208c52c4081865235e203fcf031eca21447a9407d8002495203cc0012241) (ReplayFast.packedGroup 6 0x3241498339155e02bc23b80490001004e0198012803b02a4150809e8037005406880d907ed004e1f083d90526090402e801b04020c1400a80128037005430a8013805e011c068803701a90046005800d0066034c017400d801a002c010803301b900360058011000a003400940198606017a009c015004201a475e4011806e0054005802109b22a7404380210021002e03381cb20ea00540e581d100c23e62001c06900063b04034800b00063ebc00180311c5a35bc6b6809322e2162485584d9125a258404c8097086610d42c385ab027d002e00a90b5000700540ee800b00360064853801300063ea40b9803500de1c4c01181810b29004e005801b010201cc8bf86a3016a159c011400b8b120a0400586a3004601ac73b82810d5a00d43518023017e1a34045912b00d61aa43038609010245fc00e81dd0166030c13b822506b20bac009831b0982018c1f3400b802a0074040917f050207a403982eb019e012c03188ab057a002a00ec015003e008c3518029006a01fc012801d1d79009600f8023005200d4351807f00ca1624745401f850201ac00f8f79010245fc01e889b050202c4048851508ee12e42ae845308ba027200fc015050201ac7d5401d8996082a00dc01f003a0a0400d8025006a00f4045889b2256030474e8f8b09b2258404c855d08ba11540188477108e383a012c6ad003e0074039804d00c23e2a00fc01d0036007c0308e76803f00f43ce8081003a007c04180311bde109c45283971f660ad47bc401f807a226c92c8081003a13648af873b17de002c0188001056a380a00ec03d002a006c75e8031057638a200dc28308c600f4045808100aa01f43e2885b22fe02140f2833b0476006c1e14019802a429c0169040802339dc023882b1f5d002601d801c800300040338009018e00cc0348dcc8013072c03480b68003004400080670032002428981cb092e06040114009804e00140068009003e371426c875f1c59007e0048dee8033005400c80271c51006600a8031000a00240e581d11d7a3eac023827f00aa01ac00f80cc8023019c00a801100c600c40028009039641d47d490a71d76036c13f904100d605cc01180350d4601fa008c0010022009c71340118c1e005c0088e1f0032003c6f78dc5008e09fc03580230d4601cc7164019802a005c00c8e288023005400b8e29002200668a380891c05005e01f81ca8003005c0138019000200940a88067002a38a404987b7007a1e74045885b0a2630c461980a5083a10a42168e2d05021c4c02a8235046e18b43178085009e02f4375837d0b26361a012c0671c61000600a8017004e00640a8806300620094000803900ce42e201cc017004e00640a8806300620094000842500ce24b47d9400180ce005406b8fab1d7a014401186a3000249640ab90b4804b00e400a8067004a429a01cc09b215d0096289808b010200f4895917f1136019c7d48ebb167609dc061801f80460bac1ac805e8033031c00a80211c6238a428980190082029c7134019802a008471480111bde1a4c7134017802e006401981ca8033005c01880671c55005e03380a10396001400480691b91005600b803b0029005e033801701c2007c83d80191d8202ec047857f0aba411c16f8fae803f01a400c86af01c2005c7568421019e01ca00bc0c7002e004430b881f1302005c30b8011003e1abc02b401f85d6007c00c80170022016407084c9004a3b047d78095057249dc06f402581c200d41758024803f038c00bc01901c202ec047857f002e42ac75d807b2081005e8b38019011e15c423a84a7094a15fc2bb8981090e007c00c86af015e005c15782a70196016c34182ff00e2181430d82bf233a208c100401f81c2459c00c808f0ae211d4252845d0afe157424380bb0d4e188429d92430d0e1db414c80e1013e09248224019811e1ce4246834d003e459c22e857f0aee157431f848700620384002806d015e0ee414c85250d5e0cfc00c84c9061600e401180bb01c2026405683632081038e30b837a81c300ec0138014816b2bac8554095a00643147608e2d0a3e011c2204053816a0252005c0530015037e0339046816f02dc718401787a20f641b7801681bb01a475d40d9884e10946e440d3804e0aaa064c2a30552016a063c009000902ee4c08034813b07a435c809c80d701ac91840b780623b12056c5e1007a42ac15d8e2c8007000c06c401f8006007a043c003093d006600180188003000c000407f80061b2203cc003017501ce001897e80e3000c33040638006465202fc00314b1015e00181ae808b000c2c6404380060b9a01fc011000900d601a80691d8d00d601a90b10062032471940358c7e015a019c003189100c6001897880530164039401d802a00c200bc0031309004e00182e0800b0014001c0eb00e2000c0098161002e072c0818043010e00cc01a80290a2e01148288f911c2a00fc833801d1675011604380130052145c0018017039601c40198205044a00d4021816101d60114031805f0992073420f80ad1c323e4c097804701a63a9a02fc013010e017c0144063967e025a022c0290006005c0e580710066081411280350086004c0b080eb007e3e340318e10807f1c6c00b40298006005c0e58071006608141128035010e010c03f81030026058407380eb0cd63f9c6ff88830052))) (q (ReplayFast.packedGroup 3 0x9144704007864e001c18580330026017400d819d076a0064100823f042a00743cb80790002005400f803d018a056c068401f802a01dc3f0801f00d2043c77185171da9007e00a902512a601d480b401d838a262c2f488e48037001c019805d0036006630a805d0066006200dc201042a02aa003c327000d0066034803d24b2006a003c015000e007c1c382790066017400e82990032014c00d886f10d627148b88e731d421c3c743401d803e0e1c1e78013008a07bc0024007802a004c02e801f070e0e4c04681bb02760f6c1e7879700f2010c27d8609000a07bc10f80a3003a00ac2248511000e000200fc0330026) (q (ReplayFast.packedGroup 1 0x72c0ee8001800e019c0028001002e003c0348eac800f00fc000c00d0012003400580111b1a001c18180330f2e00540008427017201a40684007800e) (ReplayFast.packedGroup 0 0xce00140018000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40944 : (runProg 6 (evenMask 217) (s40944,get4 s40944 0) p40944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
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
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h57 h67 h69 h74 h85 h89 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s40944 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3456,Z7325,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z931 u81 81),Z5064,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1752,Z5868,Z1752,Z1752⟩,⟨(R u112 Z2487 112),Z6765,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3656,Z7500,(R Z296 u69 69)⟩,⟨(R u21 Z1102 21),Z5212,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u119 Z2013 119),(R Z6104 u74 74),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2833 119),(R Z6914 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z512,Z3860,(R Z7834 u118 118),Z512⟩,⟨(R u89 Z1340 89),Z5369,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,⟨Z3048,(R Z7050 u74 74),Z3048,Z3048⟩⟩,⟨⟨Z680,Z4857,Z680,Z680⟩,⟨(R u32 Z1534 32),Z5692,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2341 101),Z6547,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u119 Z3255 119),(R (R Z7183 u74 74) u118 118),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3505,(R Z7383 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z986 u67 67) u81 81),Z5105,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u35 Z1819 35),Z5960,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6796,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z326 u3 3),Z3710,(R Z7560 u118 118),(R Z326 u3 3)⟩,⟨(R Z1173 u55 55),Z5247,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2065 112),Z6148,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),Z6939,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z3879,Z557,Z557⟩,⟨(R u89 Z1397 89),Z5448,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2212,Z6300,Z2212,Z2212⟩,⟨Z3101,Z7075,Z3101,Z3101⟩⟩,⟨⟨Z736,Z4903,Z736,Z736⟩,⟨(R u32 Z1578 32),Z5724,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),Z6646,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,(R (R Z7210 u74 74) u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3536,Z7413,(R Z192 u67 67)⟩,⟨Z1017,Z5142,Z1017,Z1017⟩,⟨Z1863,(R Z6010 u118 118),Z1863,Z1863⟩,⟨Z2671,(R Z6864 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z366,Z3767,Z7622,Z366⟩,⟨(R u32 Z1218 32),Z5272,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2130 u97 97),(R Z6174 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2978,(R Z6966 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R Z617 u74 74),Z4755,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1430 32),Z5529,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),Z6348,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3131 u57 57),Z7101,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z771,Z4956,Z771,Z771⟩,⟨(R u32 Z1628 32),Z5771,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),(R Z6714 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3372,(R Z7272 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3619,Z7472,(R Z268 u2 2)⟩,⟨Z1040,Z5176,Z1040,Z1040⟩,⟨Z1940,Z6048,Z1940,Z1940⟩,⟨Z2744,Z6888,Z2744,Z2744⟩⟩,⟨⟨Z404,Z3829,(R Z7760 u118 118),Z404⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5310,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2156,(R Z6212 u74 74),Z2156,Z2156⟩,⟨Z2999,Z7024,Z2999,Z2999⟩⟩,⟨⟨Z645,Z4789,Z645,Z645⟩,⟨Z1482,Z5624,Z1482,Z1482⟩,⟨Z2302,Z6410,Z2302,Z2302⟩,⟨Z3184,(R Z7158 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5019,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1652 96),Z5834,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R Z6743 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,Z7294,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3465,Z7331,(R u65 Z64 65)⟩,⟨Z936,Z5068,Z936,Z936⟩,⟨Z1758,Z5872,Z1758,Z1758⟩,⟨(R u113 Z2512 113),(R Z6774 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3675,Z7528,Z300⟩,⟨Z1133,Z5217,Z1133,Z1133⟩,⟨(R u119 Z2023 119),Z6112,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6918,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z531,Z3864,Z7842,Z531⟩,⟨(R Z1359 u74 74),Z5380,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u35 Z2197 35),Z6270,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3052,Z7054,Z3052,Z3052⟩⟩,⟨⟨Z694,Z4862,Z694,Z694⟩,⟨(R u96 Z1548 96),Z5696,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),Z6558,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7188 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z180,Z3514,(R Z7389 u118 118),Z180⟩,⟨Z991,Z5120,Z991,Z991⟩,⟨(R u35 Z1824 35),Z5968,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2645,Z6811,Z2645,Z2645⟩⟩,⟨⟨Z346,Z3724,Z7591,Z346⟩,⟨Z1191,Z5257,Z1191,Z1191⟩,⟨(R u112 Z2073 112),(R Z6152 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6944,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z563 u67 67),Z3883,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u89 Z1401 89),Z5480,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2228,Z6322,Z2228,Z2228⟩,⟨Z3107,Z7080,Z3107,Z3107⟩⟩,⟨⟨Z740,Z4915,Z740,Z740⟩,⟨(R u32 Z1582 32),Z5738,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),Z6668,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,(R Z7217 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3572,Z7420,(R u1 Z205 1)⟩,⟨Z1023,Z5146,Z1023,Z1023⟩,⟨(R Z1867 u99 99),Z6024,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2675,(R Z6869 u118 118),Z2675,Z2675⟩⟩,⟨⟨Z377,Z3774,Z7630,Z377⟩,⟨(R u96 Z1232 96),Z5287,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,(R Z6180 u74 74),Z2136,Z2136⟩,⟨Z2987,Z6994,Z2987,Z2987⟩⟩,⟨⟨Z622,Z4763,Z622,Z622⟩,⟨(R u96 Z1444 96),Z5547,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z6364,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3153 u117 117),Z7106,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z775,Z4988,Z775,Z775⟩,⟨(R u32 Z1633 32),Z5776,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2433 112),Z6725,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3385,(R Z7277 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z284,Z3635,Z7477,Z284⟩,⟨(R u21 Z1046 21),Z5184,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1950,Z6074,Z1950,Z1950⟩,⟨Z2754,(R Z6896 u118 118),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z3842,Z7767,(R u65 Z447 65)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5330,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2165,(R Z6223 u74 74),Z2165,Z2165⟩,⟨Z3018,(R Z7029 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z657,Z4806,Z657,Z657⟩,⟨(R u89 Z1499 89),Z5636,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2311,Z6426,Z2311,Z2311⟩,⟨(R Z3208 u118 118),(R Z7164 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5040,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5845,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R Z6748 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3433,(R Z7302 u118 118),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3491,Z7359,(R u65 Z71 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5072,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1762 u97 97),Z5891,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2552 113),Z6783,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z309,Z3688,(R Z7547 u118 118),Z309⟩,⟨(R (R Z1144 u85 85) u118 118),Z5230,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2044 48),Z6120,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2864 u55 55),Z6926,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z539,Z3870,Z7852,Z539⟩,⟨Z1377,Z5404,Z1377,Z1377⟩,⟨Z2202,Z6282,Z2202,Z2202⟩,⟨Z3073,Z7062,Z3073,Z3073⟩⟩,⟨⟨Z717,Z4867,Z717,Z717⟩,⟨(R u96 Z1558 96),Z5703,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),Z6563,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7196 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3521,Z7398,Z184⟩,⟨Z999,Z5127,Z999,Z999⟩,⟨(R u35 Z1828 35),Z5977,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6816,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3758,Z7596,(R Z351 u67 67)⟩,⟨(R Z1195 u85 85),Z5261,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2084,Z6162,Z2084,Z2084⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨Z573,Z4736,Z573,Z573⟩,⟨Z1406,Z5496,Z1406,Z1406⟩,⟨Z2238,Z6328,Z2238,Z2238⟩,⟨Z3114,Z7088,Z3114,Z3114⟩⟩,⟨⟨Z745,Z4927,Z745,Z745⟩,⟨(R u96 Z1602 96),Z5744,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R Z6684 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,(R Z7224 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z249,Z3591,Z7447,Z249⟩,⟨Z1029,Z5151,Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z6032,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2679,(R Z6875 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z382,Z3800,(R Z7749 u118 118),Z382⟩,⟨(R u96 Z1241 96),Z5293,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2141,(R Z6194 u74 74),Z2141,Z2141⟩,⟨Z2991,Z6999,Z2991,Z2991⟩⟩,⟨⟨Z632,Z4769,Z632,Z632⟩,⟨(R u96 Z1451 96),Z5576,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z6380,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,Z7134,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5002,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z5786,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R Z6731 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3394,(R Z7282 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z288,Z3642,(R Z7482 u118 118),Z288⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5190,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z1957 101),(R Z6082 u118 118),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R Z2759 u50 50),(R Z6901 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z471,Z3849,Z7821,Z471⟩,⟨Z1325,Z5345,Z1325,Z1325⟩,⟨Z2176,(R Z6230 u74 74),Z2176,Z2176⟩,⟨Z3031,(R Z7037 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R Z668 u69 69),Z4827,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1520 32),Z5652,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u101 Z2326 101),(R Z6432 u118 118),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3233 u55 55),Z7171,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z922,Z5056,Z922,Z922⟩,⟨Z1723,Z5852,Z1723,Z1723⟩,⟨(R u112 Z2478 112),(R Z6754 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3439,Z7307,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3498,(R Z7378 u118 118),Z159⟩,⟨Z980,Z5078,Z980,Z980⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5951,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R Z2574 u118 118),Z6790,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z316,Z3703,(R Z7552 u118 118),Z316⟩,⟨Z1148,Z5237,Z1148,Z1148⟩,⟨(R u48 Z2050 48),Z6132,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2876 119),Z6931,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z545,Z3875,Z545,Z545⟩,⟨(R u89 Z1388 89),Z5415,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u35 Z2206 35),Z6292,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3078,Z7067,Z3078,Z3078⟩⟩,⟨⟨Z721,Z4891,Z721,Z721⟩,⟨(R u32 Z1573 32),Z5712,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z6632,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7202 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3527,(R Z7406 u118 118),(R Z188 u67 67)⟩,⟨Z1005,Z5137,Z1005,Z1005⟩,⟨Z1844,Z6002,Z1844,Z1844⟩,⟨Z2664,(R Z6843 u118 118),Z2664,Z2664⟩⟩,⟨⟨Z356,Z3762,Z7616,Z356⟩,⟨(R u32 Z1210 32),Z5265,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6170 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z6957,Z2965,Z2965⟩⟩,⟨⟨Z600,Z4745,Z600,Z600⟩,⟨(R u32 Z1420 32),Z5506,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z6340,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,Z7093,Z3121,Z3121⟩⟩,⟨⟨Z749,Z4935,Z749,Z749⟩,⟨(R u96 Z1606 96),Z5749,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),Z6706,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3351,(R (R Z7252 u74 74) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z261,Z3615,Z7452,Z261⟩,⟨Z1036,Z5167,Z1036,Z1036⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6040,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6884 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z392,Z3817,(R Z7754 u118 118),Z392⟩,⟨(R u89 Z1281 89),Z5305,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2145,(R Z6208 u74 74),Z2145,Z2145⟩,⟨Z2995,Z7019,Z2995,Z2995⟩⟩,⟨⟨(R Z639 u9 9),Z4778,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1466,Z5586,Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z6396,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,(R Z7153 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5015,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),Z5801,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),Z6735,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3412,(R Z7290 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z292,Z3649,Z7495,Z292⟩,⟨Z1095,Z5198,Z1095,Z1095⟩,⟨(R u35 Z1995 35),Z6094,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u119 Z2823 119),(R Z6907 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3856,(R Z7826 u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨Z1333,Z5360,Z1333,Z1333⟩,⟨(R Z2185 u74 74),Z6237,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3041,(R Z7043 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z676,Z4848,Z676,Z676⟩,⟨(R u32 Z1530 32),Z5669,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u101 Z2335 101),Z6448,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R u119 Z3248 119),(R Z7175 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z927,Z5060,Z927,Z927⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5859,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6761 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3451,(R Z7315 u118 118),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7327 u118 118),(R u65 Z21 65)⟩,⟨(R Z932 u81 81),Z5065,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1753,Z5869,Z1753,Z1753⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6766,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z297 u69 69),Z3658,Z7524,(R Z297 u69 69)⟩,⟨(R u21 Z1105 21),Z5213,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u119 (R u101 Z2017 101) 119),Z6106,(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6915 u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z518,Z3861,(R Z7835 u118 118),Z518⟩,⟨(R u89 Z1342 89),Z5370,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u35 Z2191 35),Z6254,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3049,(R Z7051 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z689,Z4858,Z689,Z689⟩,⟨(R u32 Z1535 32),Z5693,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,Z6548,Z2344,Z2344⟩,⟨Z3260,(R Z7185 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3506,Z7385,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z988 u67 67) u81 81),Z5110,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u35 Z1820 35),(R Z5962 u74 74),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6799,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z334,Z3715,Z7564,Z334⟩,⟨Z1180,Z5248,Z1180,Z1180⟩,⟨(R u112 Z2067 112),(R Z6149 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6940,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z559 u67 67),Z3880,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u89 Z1398 89),Z5453,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2218,Z6310,Z2218,Z2218⟩,⟨Z3103,Z7076,Z3103,Z3103⟩⟩,⟨⟨Z737,Z4904,Z737,Z737⟩,⟨(R u32 Z1579 32),Z5727,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),Z6648,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,(R Z7212 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3542,Z7416,(R u1 Z195 1)⟩,⟨Z1018,Z5143,Z1018,Z1018⟩,⟨Z1864,(R Z6012 u118 118),Z1864,Z1864⟩,⟨Z2672,Z6866,Z2672,Z2672⟩⟩,⟨⟨Z372,Z3769,(R Z7624 u118 118),Z372⟩,⟨(R u32 Z1219 32),Z5274,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2133 u97 97),(R Z6175 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2979,Z6968,Z2979,Z2979⟩⟩,⟨⟨Z618,Z4757,Z618,Z618⟩,⟨(R u32 Z1431 32),Z5537,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z6350,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,(R Z7102 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z772,Z4969,Z772,Z772⟩,⟨(R u32 Z1629 32),Z5772,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2430 112),Z6716,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3375,(R (R Z7273 u74 74) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3620,Z7473,(R Z269 u2 2)⟩,⟨Z1041,Z5181,Z1041,Z1041⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨Z2748,Z6891,Z2748,Z2748⟩⟩,⟨⟨Z405,Z3830,(R Z7761 u118 118),Z405⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5312,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2158,(R (R Z6214 u74 74) u118 118),Z2158,Z2158⟩,⟨Z3005,Z7025,Z3005,Z3005⟩⟩,⟨⟨Z650,Z4792,Z650,Z650⟩,⟨(R u21 Z1486 21),Z5632,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2305,Z6411,Z2305,Z2305⟩,⟨Z3191,Z7160,Z3191,Z3191⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5020,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5837,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),Z6745,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3427,Z7297,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3467,Z7355,(R u65 Z65 65)⟩,⟨Z941,Z5069,Z941,Z941⟩,⟨(R Z1759 u97 97),Z5874,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6777,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩⟩,⟨⟨Z302,Z3677,Z7529,Z302⟩,⟨Z1138,Z5219,Z1138,Z1138⟩,⟨(R u48 Z2035 48),Z6114,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6919,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3866,(R Z7846 u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨(R u35 Z2198 35),Z6272,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3054,Z7055,Z3054,Z3054⟩⟩,⟨⟨Z695,Z4863,Z695,Z695⟩,⟨(R u96 Z1549 96),Z5697,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z6559,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7189 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z181,Z3515,(R Z7390 u118 118),Z181⟩,⟨Z992,Z5122,Z992,Z992⟩,⟨(R u35 Z1825 35),Z5970,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2646,Z6812,Z2646,Z2646⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3733,(R Z7592 u118 118),(R (R Z347 u67 67) u69 69)⟩,⟨(R u119 Z1192 119),Z5258,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2074 112),Z6158,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),Z6945,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z564 u67 67),Z3884,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u89 Z1402 89),Z5488,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2231,Z6323,Z2231,Z2231⟩,⟨Z3108,Z7081,Z3108,Z3108⟩⟩,⟨⟨Z741,Z4916,Z741,Z741⟩,⟨(R u96 Z1599 96),Z5741,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6670,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3328,(R Z7220 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3578,Z7421,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1025,Z5147,Z1025,Z1025⟩,⟨(R Z1868 u99 99),Z6026,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2676,Z6871,Z2676,Z2676⟩⟩,⟨⟨Z378,Z3793,Z7631,Z378⟩,⟨(R u96 Z1235 96),Z5288,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2138,(R Z6182 u74 74),Z2138,Z2138⟩,⟨Z2988,Z6995,Z2988,Z2988⟩⟩,⟨⟨Z626,Z4764,Z626,Z626⟩,⟨(R u96 Z1445 96),Z5548,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),Z6374,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3155 u117 117),Z7130,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z777,Z4989,Z777,Z777⟩,⟨(R u32 Z1636 32),Z5780,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),(R Z6726 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3388,(R (R Z7278 u74 74) u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z285,Z3637,Z7478,Z285⟩,⟨(R u21 Z1052 21),Z5185,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u101 Z1951 101),Z6076,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R Z2755 u50 50),Z6898,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3843,Z7768,(R u89 (R u65 Z449 65) 89)⟩,⟨Z1307,Z5336,Z1307,Z1307⟩,⟨Z2167,(R Z6224 u74 74),Z2167,Z2167⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7030 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4808,Z660,Z660⟩,⟨(R u89 Z1505 89),Z5637,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2314,Z6428,Z2314,Z2314⟩,⟨(R Z3210 u118 118),(R Z7165 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5042,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),Z5848,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R Z6749 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3434,Z7304,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3493,Z7360,(R Z87 u74 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5073,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1763 u97 97),Z5895,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2556 113),Z6786,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3697,Z7549,Z310⟩,⟨(R (R Z1145 u85 85) u118 118),Z5231,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2045 48),Z6129,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2865 u55 55),(R Z6927 u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z541,Z3872,Z541,Z541⟩,⟨Z1380,Z5405,Z1380,Z1380⟩,⟨(R u35 Z2203 35),Z6286,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3074,(R Z7063 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R Z718 u74 74),Z4875,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1559 96),Z5704,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),Z6564,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7199 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3522,Z7401,Z185⟩,⟨Z1001,Z5128,Z1001,Z1001⟩,⟨Z1831,Z5979,Z1831,Z1831⟩,⟨(R (R Z2651 u50 50) u51 51),Z6817,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3759,Z7612,(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1203 32),Z5262,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6164,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2958,Z6953,Z2958,Z2958⟩⟩,⟨⟨Z588,Z4740,Z588,Z588⟩,⟨Z1411,Z5497,Z1411,Z1411⟩,⟨(R Z2239 u99 99),(R Z6330 u118 118),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3115,Z7089,Z3115,Z3115⟩⟩,⟨⟨Z746,Z4931,Z746,Z746⟩,⟨(R u96 Z1603 96),Z5745,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R Z6686 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,(R Z7225 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z251,Z3596,(R Z7448 u118 118),Z251⟩,⟨Z1031,Z5152,Z1031,Z1031⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R Z6034 u74 74),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2680,(R Z6876 u118 118),Z2680,Z2680⟩⟩,⟨⟨Z385,Z3810,Z7751,Z385⟩,⟨(R u96 Z1242 96),Z5298,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2142,(R Z6195 u74 74),Z2142,Z2142⟩,⟨Z2992,Z7000,Z2992,Z2992⟩⟩,⟨⟨Z633,Z4773,Z633,Z633⟩,⟨(R u96 Z1452 96),Z5581,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6384 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,Z7135,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5007,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z5787,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),Z6732,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3395,(R (R Z7284 u74 74) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z289,Z3644,Z7488,Z289⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5192,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 Z1959 101),(R Z6084 u118 118),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u119 Z2818 119),(R Z6902 u74 74),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z472,Z3852,Z7822,Z472⟩,⟨Z1327,Z5353,Z1327,Z1327⟩,⟨Z2179,(R Z6232 u74 74),Z2179,Z2179⟩,⟨Z3032,(R Z7038 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z669 u69 69),Z4828,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1521 32),Z5657,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,Z6440,Z2327,Z2327⟩,⟨Z3234,Z7172,Z3234,Z3234⟩⟩,⟨⟨Z923,Z5057,Z923,Z923⟩,⟨(R (R Z1734 u2 2) u33 33),Z5855,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2479 112),(R Z6757 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3445,Z7310,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3500,Z7380,Z160⟩,⟨(R (R Z983 u67 67) u81 81),Z5083,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5954,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6791,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z320,Z3704,Z7555,Z320⟩,⟨(R u21 Z1149 21),Z5240,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2058 112),Z6142,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2892 u118 118),Z6932,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z548,Z3876,Z548,Z548⟩,⟨(R u89 Z1389 89),Z5416,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u35 Z2207 35),Z6294,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3080,Z7068,Z3080,Z3080⟩⟩,⟨⟨(R Z723 u74 74),Z4896,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1574 32),Z5713,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),(R Z6634 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,(R Z7205 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3528,Z7408,(R Z189 u67 67)⟩,⟨Z1014,Z5138,Z1014,Z1014⟩,⟨Z1857,Z6004,Z1857,Z1857⟩,⟨Z2665,Z6845,Z2665,Z2665⟩⟩,⟨⟨Z357,Z3763,(R Z7618 u118 118),Z357⟩,⟨(R u32 Z1212 32),Z5266,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,(R Z6171 u74 74),Z2110,Z2110⟩,⟨(R (R Z2967 u50 50) u57 57),Z6961,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4749,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1424 32),Z5508,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),Z6342,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3126 u57 57),Z7094,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z761,Z4939,Z761,Z761⟩,⟨(R u96 Z1607 96),Z5760,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),Z6708,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3352,(R Z7254 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z262,Z3616,Z7468,Z262⟩,⟨Z1037,Z5172,Z1037,Z1037⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6042,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2736,Z6885,Z2736,Z2736⟩⟩,⟨⟨Z398,Z3823,Z7756,Z398⟩,⟨(R u89 Z1283 89),Z5306,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2146,(R Z6209 u74 74),Z2146,Z2146⟩,⟨Z2996,Z7020,Z2996,Z2996⟩⟩,⟨⟨(R Z640 u9 9),Z4779,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1476,Z5597,Z1476,Z1476⟩,⟨(R u112 Z2286 112),Z6398,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3176,Z7155,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5016,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z5813,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z6738,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3417,(R Z7291 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z293,Z3651,(R Z7496 u118 118),Z293⟩,⟨(R u21 Z1099 21),Z5203,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6098,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u119 Z2830 119),(R Z6910 u74 74),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3857,Z7830,(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1335 89),Z5362,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2186 u74 74),Z6238,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3044,(R Z7046 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z677,Z4849,Z677,Z677⟩,⟨(R u32 Z1531 32),Z5670,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2336 101),Z6542,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R u119 Z3251 119),(R Z7178 u74 74),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z928,Z5061,Z928,Z928⟩,⟨Z1749,Z5860,Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R Z6762 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3452,Z7317,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3462,Z7329,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R Z933 u81 81),Z5066,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1755,Z5870,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6769,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3660,Z7525,(R Z298 u69 69)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R u101 Z2018 101),Z6108,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6916 u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z519,Z3862,(R Z7836 u118 118),Z519⟩,⟨Z1348,Z5375,Z1348,Z1348⟩,⟨Z2192,Z6266,Z2192,Z2192⟩,⟨Z3050,(R Z7052 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z690,Z4859,Z690,Z690⟩,⟨(R u96 Z1546 96),Z5694,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R Z6550 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R Z7186 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3510,Z7386,(R (R Z165 u2 2) u3 3)⟩,⟨Z989,Z5116,Z989,Z989⟩,⟨(R u35 Z1821 35),(R Z5964 u74 74),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2616 113),Z6803,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z3716,Z7566,Z335⟩,⟨(R u119 Z1181 119),Z5253,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2070 112),(R Z6150 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),(R Z6941 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z560 u67 67),Z3881,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u89 Z1399 89),Z5459,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2219,Z6311,Z2219,Z2219⟩,⟨Z3104,(R Z7077 u118 118),Z3104,Z3104⟩⟩,⟨⟨Z738,Z4910,Z738,Z738⟩,⟨(R u32 Z1580 32),Z5732,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R Z6656 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,(R Z7213 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3564,Z7417,(R u1 Z199 1)⟩,⟨Z1019,Z5144,Z1019,Z1019⟩,⟨(R Z1865 u99 99),Z6018,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2673,Z6867,Z2673,Z2673⟩⟩,⟨⟨Z374,Z3771,(R Z7625 u118 118),Z374⟩,⟨(R u32 Z1221 32),Z5280,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2134 u97 97),(R Z6176 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2984,Z6969,Z2984,Z2984⟩⟩,⟨⟨Z620,Z4758,Z620,Z620⟩,⟨(R u32 Z1432 32),Z5540,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z6352,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,Z7104,Z3147,Z3147⟩⟩,⟨⟨Z773,Z4981,Z773,Z773⟩,⟨(R u32 Z1631 32),Z5774,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2431 112),Z6718,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3378,(R Z7275 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3632,(R Z7474 u118 118),(R Z270 u2 2)⟩,⟨(R u21 Z1044 21),Z5182,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1946 u37 37),Z6062,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2749,Z6894,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z443 65),Z3831,(R Z7762 u118 118),(R u65 Z443 65)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5317,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2162,(R (R Z6216 u74 74) u118 118),Z2162,Z2162⟩,⟨Z3006,Z7026,Z3006,Z3006⟩⟩,⟨⟨Z651,Z4796,Z651,Z651⟩,⟨(R Z1489 u25 25),Z5634,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2307,Z6422,Z2307,Z2307⟩,⟨(R Z3206 u118 118),Z7161,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5028,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5840,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),Z6746,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3428,Z7300,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3488,Z7356,(R u65 Z67 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5070,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1760 u97 97),Z5883,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2550 113),Z6779,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z303,Z3680,Z7530,Z303⟩,⟨(R Z1142 u85 85),Z5224,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2039 48),Z6116,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z6922,Z2840,Z2840⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3868,(R Z7847 u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨Z1368,Z5389,Z1368,Z1368⟩,⟨(R u35 Z2200 35),(R Z6274 u118 118),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3055,Z7058,Z3055,Z3055⟩⟩,⟨⟨Z697,Z4865,Z697,Z697⟩,⟨(R u96 Z1556 96),Z5701,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),Z6560,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7192 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3517,(R Z7391 u118 118),Z182⟩,⟨Z993,Z5124,Z993,Z993⟩,⟨(R u35 Z1826 35),Z5972,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2647,(R Z6813 u118 118),Z2647,Z2647⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3741,Z7594,(R (R Z348 u67 67) u69 69)⟩,⟨(R u119 Z1193 119),Z5259,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2076 112),Z6160,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6946,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,⟨Z1403,Z5494,Z1403,Z1403⟩,⟨(R Z2236 u99 99),Z6324,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3109,Z7082,Z3109,Z3109⟩⟩,⟨⟨Z742,Z4922,Z742,Z742⟩,⟨(R u96 Z1600 96),Z5742,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),Z6672,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,(R Z7221 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3579,Z7422,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1027,Z5148,Z1027,Z1027⟩,⟨(R Z1869 u99 99),Z6028,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2677,Z6872,Z2677,Z2677⟩⟩,⟨⟨Z379,Z3794,Z7632,Z379⟩,⟨(R u96 Z1236 96),Z5290,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2139,(R Z6184 u74 74),Z2139,Z2139⟩,⟨Z2989,(R Z6996 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z627,Z4765,Z627,Z627⟩,⟨(R u96 Z1446 96),Z5573,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z6376,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u117 117),Z7131,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4992,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z5784,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),Z6729,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3392,(R Z7280 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z286,Z3639,(R Z7480 u118 118),Z286⟩,⟨(R u21 Z1058 21),Z5186,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z1954 101),Z6078,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R Z2756 u50 50),Z6899,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R Z7818 u118 118),(R u65 Z450 65)⟩,⟨Z1322,Z5337,Z1322,Z1322⟩,⟨Z2168,(R Z6226 u74 74),Z2168,Z2168⟩,⟨(R (R Z3023 u51 51) u57 57),Z7035,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4811,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u89 Z1511 89),Z5648,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2318,(R Z6429 u118 118),Z2318,Z2318⟩,⟨Z3211,(R Z7166 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z920,Z5044,Z920,Z920⟩,⟨(R u96 Z1658 96),Z5849,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R Z6750 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3436,Z7305,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3495,Z7361,Z141⟩,⟨Z967,Z5075,Z967,Z967⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5930,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u113 Z2557 113),Z6787,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z3699,Z7550,Z314⟩,⟨(R (R Z1146 u85 85) u118 118),Z5233,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2047 48),Z6130,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2866,Z6929,Z2866,Z2866⟩⟩,⟨⟨Z542,Z3873,Z542,Z542⟩,⟨(R Z1381 u25 25),Z5413,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u35 Z2204 35),Z6288,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3075,Z7065,Z3075,Z3075⟩⟩,⟨⟨(R Z719 u74 74),Z4887,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1560 96),Z5706,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),Z6566,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7200 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3524,Z7404,Z186⟩,⟨Z1002,Z5132,Z1002,Z1002⟩,⟨Z1833,Z5990,Z1833,Z1833⟩,⟨(R (R Z2652 u50 50) u51 51),Z6841,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3760,(R Z7613 u118 118),Z353⟩,⟨(R u32 Z1206 32),Z5263,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6166,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2959,(R Z6954 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z590,Z4741,Z590,Z590⟩,⟨(R u32 Z1414 32),Z5498,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2240 u99 99),(R Z6332 u118 118),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3119,(R Z7090 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z747,Z4932,Z747,Z747⟩,⟨(R u96 Z1604 96),Z5746,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R Z6688 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,(R Z7250 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z256,Z3613,Z7450,Z256⟩,⟨Z1034,Z5160,Z1034,Z1034⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z6036 u74 74),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u49 Z2686 49),(R Z6877 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z386,Z3813,Z7752,Z386⟩,⟨(R u96 Z1244 96),Z5303,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2143,(R Z6196 u74 74),Z2143,Z2143⟩,⟨Z2993,Z7016,Z2993,Z2993⟩⟩,⟨⟨Z634,Z4774,Z634,Z634⟩,⟨(R u96 Z1456 96),Z5583,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z6392,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3165,Z7136,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5012,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z5788,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),Z6733,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3397,(R (R Z7285 u74 74) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z290,Z3645,Z7491,Z290⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5193,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R Z1976 u118 118),Z6090,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 Z2821 119),(R Z6903 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z475,Z3854,(R Z7824 u118 118),Z475⟩,⟨(R Z1329 u25 25),Z5357,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2183,Z6234,Z2183,Z2183⟩,⟨Z3035,(R Z7039 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R Z670 u69 69),Z4831,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1522 32),Z5658,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u101 Z2329 101),Z6444,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3235 u55 55),(R Z7173 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z925,Z5058,Z925,Z925⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5856,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R Z6758 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3446,Z7313,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3501,Z7381,Z161⟩,⟨(R Z984 u81 81),Z5097,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5956,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 Z2603 113),Z6792,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3706,(R Z7558 u118 118),(R Z322 u3 3)⟩,⟨(R u21 Z1159 21),Z5242,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2061 112),Z6144,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),Z6933,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z550,Z3877,Z550,Z550⟩,⟨(R u89 Z1390 89),Z5417,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2208,Z6296,Z2208,Z2208⟩,⟨Z3087,Z7069,Z3087,Z3087⟩⟩,⟨⟨Z724,Z4897,Z724,Z724⟩,⟨(R u32 Z1575 32),Z5714,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R Z6636 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,(R Z7208 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3531,Z7409,(R Z190 u67 67)⟩,⟨Z1015,Z5140,Z1015,Z1015⟩,⟨Z1859,Z6006,Z1859,Z1859⟩,⟨Z2669,Z6846,Z2669,Z2669⟩⟩,⟨⟨Z359,Z3764,Z7620,Z359⟩,⟨(R u32 Z1215 32),Z5267,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,(R Z6172 u74 74),Z2113,Z2113⟩,⟨(R (R Z2970 u50 50) u57 57),Z6964,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4751,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1425 32),Z5511,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),Z6344,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3127 u57 57),Z7097,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z767,Z4942,Z767,Z767⟩,⟨(R u96 Z1608 96),Z5764,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),Z6710,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3357,(R Z7255 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z263,Z3617,(R Z7469 u118 118),Z263⟩,⟨Z1038,Z5173,Z1038,Z1038⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨Z2742,Z6886,Z2742,Z2742⟩⟩,⟨⟨Z401,Z3827,Z7757,Z401⟩,⟨(R u89 Z1286 89),Z5308,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2153,(R Z6210 u74 74),Z2153,Z2153⟩,⟨Z2997,Z7021,Z2997,Z2997⟩⟩,⟨⟨(R Z643 u9 9),Z4780,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u21 Z1480 21),Z5603,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2295,Z6400,Z2295,Z2295⟩,⟨Z3181,Z7156,Z3181,Z3181⟩⟩,⟨⟨Z883,Z5017,Z883,Z883⟩,⟨(R u96 Z1650 96),Z5815,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),Z6741,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3418,(R Z7292 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3652,Z7498,(R Z294 u69 69)⟩,⟨(R u21 Z1100 21),Z5205,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u119 (R u101 Z2006 101) 119),Z6100,(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨(R u119 Z2831 119),(R Z6911 u74 74),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3858,Z7831,(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1337 89),Z5363,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2187 u74 74),Z6240,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3046,(R Z7047 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z678,Z4852,Z678,Z678⟩,⟨(R u32 Z1532 32),Z5671,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2338 101),Z6544,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u119 Z3252 119),(R Z7181 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z929,Z5062,Z929,Z929⟩,⟨Z1750,Z5862,Z1750,Z1750⟩,⟨(R u112 Z2484 112),(R Z6763 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3454,Z7318,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3463,Z7330,(R u65 Z62 65)⟩,⟨(R Z934 u81 81),Z5067,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1756,Z5871,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6773,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z299,Z3672,(R Z7526 u118 118),Z299⟩,⟨Z1121,Z5216,Z1121,Z1121⟩,⟨(R u119 (R u101 Z2019 101) 119),Z6110,(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6917,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z522,Z3863,Z7840,Z522⟩,⟨Z1351,Z5376,Z1351,Z1351⟩,⟨Z2193,Z6268,Z2193,Z2193⟩,⟨Z3051,Z7053,Z3051,Z3051⟩⟩,⟨⟨Z693,Z4861,Z693,Z693⟩,⟨(R u96 Z1547 96),Z5695,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R Z6552 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7187 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z179,Z3512,Z7387,Z179⟩,⟨Z990,Z5117,Z990,Z990⟩,⟨(R u35 Z1822 35),Z5966,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2628,Z6808,Z2628,Z2628⟩⟩,⟨⟨Z336,Z3719,Z7590,Z336⟩,⟨(R u119 Z1184 119),Z5256,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2071 112),(R Z6151 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z6943,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u67 67),Z3882,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u89 Z1400 89),Z5475,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2225,Z6321,Z2225,Z2225⟩,⟨Z3105,Z7079,Z3105,Z3105⟩⟩,⟨⟨Z739,Z4911,Z739,Z739⟩,⟨(R u32 Z1581 32),Z5733,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),Z6664,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,(R Z7214 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3566,(R Z7418 u118 118),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1021,Z5145,Z1021,Z1021⟩,⟨(R Z1866 u99 99),Z6020,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2674,Z6868,Z2674,Z2674⟩⟩,⟨⟨Z375,Z3773,(R Z7626 u118 118),Z375⟩,⟨(R u96 Z1229 96),Z5284,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2135 u97 97),(R Z6178 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2985,Z6970,Z2985,Z2985⟩⟩,⟨⟨Z621,Z4761,Z621,Z621⟩,⟨(R u96 Z1440 96),Z5541,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),Z6362,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3152 u117 117),Z7105,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z774,Z4984,Z774,Z774⟩,⟨(R u32 Z1632 32),Z5775,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2432 112),Z6724,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3384,(R Z7276 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3633,Z7476,(R Z272 u2 2)⟩,⟨(R u21 Z1045 21),Z5183,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z1948 u37 37),Z6064,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2750,Z6895,Z2750,Z2750⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3832,Z7766,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5321,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2164,(R Z6221 u74 74),Z2164,Z2164⟩,⟨Z3009,(R Z7028 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z654,Z4802,Z654,Z654⟩,⟨(R u89 Z1498 89),Z5635,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2308,Z6424,Z2308,Z2308⟩,⟨Z3207,Z7162,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5039,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5841,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),Z6747,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3430,Z7301,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7357 u118 118),(R u65 Z68 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5071,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1761 u97 97),(R Z5887 u74 74),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2551 113),Z6780,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,Z3684,Z7546,Z308⟩,⟨(R (R Z1143 u85 85) u118 118),Z5225,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2041 48),Z6118,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2862 u55 55),Z6925,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3869,(R Z7848 u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨Z1370,Z5401,Z1370,Z1370⟩,⟨Z2201,(R Z6276 u118 118),Z2201,Z2201⟩,⟨Z3056,Z7061,Z3056,Z3056⟩⟩,⟨⟨Z706,Z4866,Z706,Z706⟩,⟨(R u96 Z1557 96),Z5702,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),Z6562,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7195 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z183,Z3519,Z7396,Z183⟩,⟨Z995,Z5125,Z995,Z995⟩,⟨(R u35 Z1827 35),Z5974,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2648,Z6815,Z2648,Z2648⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3756,Z7595,(R (R Z349 u67 67) u69 69)⟩,⟨(R u119 Z1194 119),Z5260,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2083,Z6161,Z2083,Z2083⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6949,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z567,Z3886,Z567,Z567⟩,⟨Z1405,Z5495,Z1405,Z1405⟩,⟨(R Z2237 u99 99),Z6326,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3113,Z7085,Z3113,Z3113⟩⟩,⟨⟨Z743,Z4926,Z743,Z743⟩,⟨(R u96 Z1601 96),Z5743,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R Z6680 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3333,(R (R Z7222 u74 74) u118 118),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z247,Z3589,Z7446,Z247⟩,⟨Z1028,Z5150,Z1028,Z1028⟩,⟨Z1870,Z6030,Z1870,Z1870⟩,⟨Z2678,Z6873,Z2678,Z2678⟩⟩,⟨⟨Z380,Z3799,Z7748,Z380⟩,⟨(R u96 Z1238 96),Z5292,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2140,(R Z6193 u74 74),Z2140,Z2140⟩,⟨Z2990,Z6998,Z2990,Z2990⟩⟩,⟨⟨Z628,Z4766,Z628,Z628⟩,⟨(R u96 Z1450 96),Z5574,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z6378,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u117 117),(R Z7132 u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5001,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z5785,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),Z6730,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3393,(R Z7281 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z287,Z3641,(R Z7481 u118 118),Z287⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5189,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z1955 101),Z6080,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R Z2757 u50 50),Z6900,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3848,Z7820,(R u89 (R u65 Z452 65) 89)⟩,⟨Z1323,Z5342,Z1323,Z1323⟩,⟨Z2170,(R Z6228 u74 74),Z2170,Z2170⟩,⟨(R (R Z3025 u51 51) u57 57),Z7036,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4816,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1516 u85 85),Z5649,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2319 u37 37),(R Z6431 u118 118),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R Z3232 u55 55),Z7170,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z921,Z5053,Z921,Z921⟩,⟨Z1712,Z5850,Z1712,Z1712⟩,⟨(R u112 Z2477 112),(R Z6751 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3437,Z7306,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3496,Z7377,Z158⟩,⟨Z971,Z5077,Z971,Z971⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),(R Z5934 u118 118),(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u113 Z2558 113),(R Z6788 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,Z3701,Z7551,Z315⟩,⟨(R Z1147 u118 118),Z5236,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2048 48),Z6131,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2872 119),Z6930,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z544,Z3874,Z544,Z544⟩,⟨(R Z1383 u25 25),Z5414,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2205,Z6290,Z2205,Z2205⟩,⟨Z3077,Z7066,Z3077,Z3077⟩⟩,⟨⟨(R Z720 u74 74),Z4889,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1561 96),Z5707,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),Z6568,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,(R Z7201 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z187,Z3525,Z7405,Z187⟩,⟨Z1004,Z5133,Z1004,Z1004⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,⟨Z2660,Z6842,Z2660,Z2660⟩⟩,⟨⟨Z354,Z3761,Z7615,Z354⟩,⟨(R u32 Z1209 32),Z5264,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6168,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2962,Z6956,Z2962,Z2962⟩⟩,⟨⟨Z591,Z4744,Z591,Z591⟩,⟨(R u32 Z1419 32),Z5505,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2241 u99 99),Z6338,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3120,Z7092,Z3120,Z3120⟩⟩,⟨⟨Z748,Z4933,Z748,Z748⟩,⟨(R u96 Z1605 96),Z5747,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),Z6704,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3341,(R Z7251 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z257,Z3614,Z7451,Z257⟩,⟨Z1035,Z5164,Z1035,Z1035⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6038,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6881,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨Z391,Z3816,Z7753,Z391⟩,⟨(R u96 Z1245 96),Z5304,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,(R Z6206 u74 74),Z2144,Z2144⟩,⟨Z2994,(R Z7017 u118 118),Z2994,Z2994⟩⟩,⟨⟨Z638,Z4775,Z638,Z638⟩,⟨(R u96 Z1457 96),Z5585,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6394,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3167,Z7152,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5014,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z5800,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),Z6734,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3399,(R (R Z7286 u74 74) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z291,Z3647,Z7494,Z291⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5197,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1977,Z6092,Z1977,Z1977⟩,⟨(R u119 Z2822 119),(R Z6904 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z478,Z3855,(R Z7825 u118 118),Z478⟩,⟨(R Z1330 u25 25),Z5359,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2184 u74 74),Z6236,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3037,(R Z7040 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z671,Z4839,Z671,Z671⟩,⟨(R u32 Z1523 32),Z5668,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2332 101),Z6446,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3236 u55 55),(R Z7174 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z926,Z5059,Z926,Z926⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5857,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3447,Z7314,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3503,Z7382,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z985 u67 67) u81 81),Z5104,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6793,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3708,(R Z7559 u118 118),(R Z323 u3 3)⟩,⟨(R u21 Z1160 21),Z5243,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2064 112),Z6146,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),Z6936,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z551,Z3878,Z551,Z551⟩,⟨Z1396,Z5436,Z1396,Z1396⟩,⟨(R u35 Z2209 35),Z6298,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3099,Z7072,Z3099,Z3099⟩⟩,⟨⟨Z735,Z4900,Z735,Z735⟩,⟨(R u32 Z1576 32),Z5720,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),Z6644,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,(R Z7209 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3533,Z7410,(R Z191 u67 67)⟩,⟨Z1016,Z5141,Z1016,Z1016⟩,⟨Z1860,Z6008,Z1860,Z1860⟩,⟨Z2670,Z6863,Z2670,Z2670⟩⟩,⟨⟨Z360,Z3765,Z7621,Z360⟩,⟨(R u32 Z1216 32),Z5271,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2116,(R Z6173 u74 74),Z2116,Z2116⟩,⟨(R (R Z2971 u50 50) u57 57),Z6965,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z4753,Z616,Z616⟩,⟨(R u32 Z1426 32),Z5526,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),Z6346,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3130 u57 57),Z7100,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z768,Z4945,Z768,Z768⟩,⟨(R u32 Z1627 32),Z5770,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),Z6713,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3359,(R Z7256 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z267,Z3618,Z7471,Z267⟩,⟨Z1039,Z5175,Z1039,Z1039⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨Z2743,Z6887,Z2743,Z2743⟩⟩,⟨⟨Z403,Z3828,Z7758,Z403⟩,⟨(R u89 Z1292 89),Z5309,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2155,(R Z6211 u74 74),Z2155,Z2155⟩,⟨Z2998,(R Z7022 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z644 u9 9),Z4782,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u21 Z1481 21),Z5610,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2301,Z6409,Z2301,Z2301⟩,⟨Z3182,Z7157,Z3182,Z3182⟩⟩,⟨⟨Z894,Z5018,Z894,Z894⟩,⟨(R u96 Z1651 96),Z5816,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),Z6742,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3420,Z7293,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3654,Z7499,(R Z295 u69 69)⟩,⟨(R u21 Z1101 21),Z5211,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2007 101),(R Z6102 u74 74),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u119 Z2832 119),(R (R Z6912 u74 74) u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3859,Z7832,(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1338 89),Z5368,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2188 u74 74),Z6242,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3047,(R (R Z7048 u74 74) u118 118),Z3047,Z3047⟩⟩,⟨⟨Z679,Z4854,Z679,Z679⟩,⟨(R u32 Z1533 32),Z5679,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 Z2339 101),Z6546,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u119 Z3254 119),(R Z7182 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z930 u81 81),Z5063,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1751,Z5865,Z1751,Z1751⟩,⟨(R u112 Z2485 112),Z6764,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3455,Z7319,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40944 ok40944)
