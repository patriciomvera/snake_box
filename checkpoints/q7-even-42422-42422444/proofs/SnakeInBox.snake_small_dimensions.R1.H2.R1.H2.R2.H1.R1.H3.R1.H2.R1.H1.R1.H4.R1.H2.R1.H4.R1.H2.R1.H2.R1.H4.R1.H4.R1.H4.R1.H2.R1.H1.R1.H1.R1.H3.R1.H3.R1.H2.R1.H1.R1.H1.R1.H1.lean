import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s49580 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 64324987412517) (lf 918844288233209928) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125265038) (lf 76968229961736) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 7748434236359582302234) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82209907429036952849072140) (lf 3383707) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001260109979) (lf 6862891440528599253016) (lf 138001260109979) (lf 138001260109979)) (node (lf 65427317907527) (lf 1044932977064558600) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310192311) (lf 882803388063301670) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 981886983818403978) (lf 900809546141335580) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564833) (lf 8043537107742221467678) (lf 1564833) (lf 1564833)) (node (lf 138003676356763) (lf 9076842996352382992396) (lf 138003676356763) (lf 138003676356763)) (node (lf 140754468946108) (lf 7305793456577180106802) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12349472937) (lf 954870334929666092) (lf 12349472937) (lf 12349472937)) (node (lf 1663051) (lf 9298077857433082495048) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 8781695092272004923406) (lf 1990891) (lf 1990891)) (lf 3490079))) (node (node (node (lf 4899151881) (lf 3473761) (lf 4899151881) (lf 4899151881)) (node (lf 1098981675520925844) (lf 981896879892283468) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027448465) (lf 1125977980355592200) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 130849265991716) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 46732801187861) (lf 819744752043212816) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 7526983236581629083676) (lf 8389107741) (lf 8389107741)) (node (lf 14430134471) (lf 1071984262045827080) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456473) (lf 1071967769371164710) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 846764701413179532) (lf 878300893987373086) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1613893) (lf 8855274911780210950174) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 9529753614) (lf 6241820701) (lf 6241820701)) (node (lf 140204310257855) (lf 9003083062545895768114) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 61026049777679) (lf 954858789453594670) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458688581) (lf 666609719321985036) (lf 51132458688581) (lf 51132458688581)) (node (lf 1621361844068098120) (lf 945837291111497748) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3277107))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655833) (lf 1117009266760155220) (lf 3825655833) (lf 3825655833)) (node (lf 981902380739748034) (lf 107756703219720) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675407239156768820) (lf 1107983372787269668) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14429905055) (lf 734173610880778264) (lf 14429905055) (lf 14429905055)) (node (lf 8523341883) (lf 8855211860285916020764) (lf 8523341883) (lf 8523341883)) (node (lf 5973286937) (lf 666609713080860684) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 130853829984306) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14966579343) (lf 783718705078321192) (lf 14966579343) (lf 14966579343)) (node (lf 5839069255) (lf 9150485872852442087464) (lf 5839069255) (lf 5839069255)) (node (lf 14967070927) (lf 1107963581577871374) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 9224281872839343685702) (lf 3350935) (lf 3350935))) (node (node (lf 3288702993) (lf 963869287243235380) (lf 3288702993) (lf 3288702993)) (node (lf 114362968211596) (lf 10805788698) (lf 114362968211596) (lf 114362968211596)) (node (lf 876619) (lf 7748434233061047418900) (lf 876619) (lf 876619)) (lf 3473729))) (node (node (node (lf 25840603766799) (lf 3473785) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 1144050655733727352) (lf 16711622825) (lf 16711622825)) (node (lf 134704470319301) (lf 134148203528200) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618382004) (lf 1098993765584617508) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14564139161) (lf 963859940656201752) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 9297996768450533867548) (lf 17114325151) (lf 17114325151)) (node (lf 51133398212635) (lf 882782497342275596) (lf 51133398212635) (lf 51133398212635)) (node (lf 9372081034555501134010) (lf 127556905664586) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 30239724216359) (lf 981877088682983464) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 9372026949020989390894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1056857) (lf 8781451897892126474254) (lf 1056857) (lf 1056857)) (lf 3326229)) (node (node (lf 1466419) (lf 1080963977066709046) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 891810591411847218) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441197944876) (lf 945840589646364698) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3244363)))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 93089501971846011145191444) (lf 963880282359513160) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436465225) (lf 891789696731021320) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712696787118) (lf 9076680874462378754074) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 114908697059469) (lf 3506559) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126003273486450842) (lf 8043492068447412797464) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12618104419557713788998) (lf 891820483057057800) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1144050111280234678) (lf 1125997771565187110) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 51129237069845) (lf 954870333855924252) (lf 51129237069845) (lf 51129237069845)) (node (lf 1548449) (lf 6862972508620426952734) (lf 1548449) (lf 1548449)) (node (lf 138003407790235) (lf 6567707501054132387854) (lf 138003407790235) (lf 138003407790235)) (node (lf 69826975227999) (lf 9076680887656518287410) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 127555698294953) (lf 1116987276527599660) (lf 127555698294953) (lf 127555698294953)) (node (lf 12175328519692063703115) (lf 88520619204628) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1990819) (lf 9076897040647423164430) (lf 1990819) (lf 1990819)) (lf 3227941))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 40134926016521) (lf 40134926016521)) (node (lf 65425170161715) (lf 1135019267223158860) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948553) (lf 801722100888010760) (lf 16174948553) (lf 16174948553)) (node (lf 16443662515) (lf 13153894436) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 918823943845543952) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091067) (lf 8043492070646436053020) (lf 16980091067) (lf 16980091067)) (node (lf 16577716439) (lf 1099009158747635720) (lf 16577716439) (lf 16577716439)) (node (lf 136905641238713) (lf 1071984262045827110) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52231030431771) (lf 900809546275553310) (lf 52231030431771) (lf 52231030431771)) (node (lf 178126521466949) (lf 8043681222930297585694) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826911) (lf 909805195020763150) (lf 1826911) (lf 1826911)) (node (lf 9445881518900173848766) (lf 7748542345840383574084) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 131404458745999) (lf 1116988376039227438) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 1071934785297694734) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 1125981278890672148) (lf 136904835899593) (lf 136904835899593)) (lf 3391797))) (node (node (node (lf 95117487743109) (lf 3539313) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639541) (lf 1080981569252753494) (lf 8120639541) (lf 8120639541)) (node (lf 1744981) (lf 127550328438792) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 945863679390810148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117659959279768) (lf 783715955561054232) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228243487) (lf 8043564128240474112028) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 9002677717688710758412) (lf 16711885015) (lf 16711885015)) (node (lf 13946297033705294348346) (lf 111063828348996) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 270365) (lf 819747502097350696) (lf 270365) (lf 270365)) (node (lf 963883583378350274) (lf 9372062974519473537064) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587351) (lf 108861181181966) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 8781695123058330501190) (lf 3547567) (lf 3547567))) (node (node (lf 7583703057) (lf 1116991674574110772) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 115454224138273) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846282987) (lf 8560172037099036901396) (lf 16846282987) (lf 16846282987)) (lf 3178821))) (node (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 67624059232307) (lf 7822122127965194256400) (lf 67624059232307) (lf 67624059232307)) (node (lf 119311307415701) (lf 13153894408) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 1108013059601661988) (lf 2023543) (lf 2023543))) (node (node (lf 50029859676187) (lf 1134996726496591896) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 7822338307344378200092) (lf 516145) (lf 516145)) (node (lf 67626341195803) (lf 97865930522636) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372076526007534436538) (lf 137452510462026) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 26940786663461) (lf 1144006675268616232) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 9372062981116543303732) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827033) (lf 8781532962685419290638) (lf 1827033) (lf 1827033)) (lf 3473689)) (node (node (lf 168229171806259) (lf 900822190994817082) (lf 168229171806259) (lf 168229171806259)) (node (lf 113813078204559) (lf 945863679390810145) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 909811792090546202) (lf 69826572574767) (lf 69826572574767)) (lf 3375437)))) (node (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 103915996995733) (lf 1117002669690388552) (lf 103915996995733) (lf 103915996995733)) (node (lf 7583965261) (lf 78067875823624) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 8560181047596826542106) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836693155233932) (lf 734172510832263184) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4094124077) (lf 7822320290746845429784) (lf 4094124077) (lf 4094124077)) (node (lf 14564384979) (lf 1044943972181000200) (lf 14564384979) (lf 14564384979)) (node (lf 66528440393785) (lf 1071964470836232230) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736230924) (lf 1080953531236483100) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 6863008537417445982238) (lf 2105529) (lf 2105529)) (node (lf 1126021967331803290) (lf 9002677718788222386190) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138711704186097745982) (lf 8781541989675883348018) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3020201997) (lf 810743601377476654) (lf 3020201997) (lf 3020201997)) (node (lf 120410416455883) (lf 2550407176) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638241477) (lf 891794094777729044) (lf 15638241477) (lf 15638241477)) (lf 3424553))) (node (node (node (lf 13624254603) (lf 3309923) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544570728486) (lf 981897979403911246) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1728595) (lf 1107966880112607240) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 15570108452) (lf 16846315731) (lf 16846315731))) (node (node (lf 810733705035423876) (lf 954870333050617872) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12684992669) (lf 9371657643955939688476) (lf 12684992669) (lf 12684992669)) (node (lf 5973401685) (lf 639588115450806284) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812229816) (lf 1099009158747635750) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551960982613844549646) (lf 963859941058854942) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8412670172896167502018) (lf 8043744273325080887326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087583) (lf 9529769998) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 9076743947946906239044) (lf 1056881) (lf 1056881))) (node (node (lf 1071961176731410574) (lf 837768497676632116) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912724082885) (lf 1125988427059118094) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 111060607123476) (lf 136904835670185) (lf 136904835670185)) (lf 3522871))) (node (node (node (lf 112711552966797) (lf 3342709) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 1080983768276009050) (lf 12416639157) (lf 12416639157)) (node (lf 46734814781461) (lf 311304) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028021) (lf 1044943972181000228) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 48929945329673) (lf 837759151089598488) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325103) (lf 7379535384781250838556) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 9395535884) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140443) (lf 137452107808836) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1319069) (lf 900812295390167080) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 7527109346167288709164) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 130851414065166) (lf 17114587295) (lf 17114587295)) (node (lf 3375377) (lf 9076870049835984470086) (lf 3375377) (lf 3375377))) (node (node (lf 16174686383) (lf 837769597188259894) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 1056806) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389484621) (lf 9002902902068126203924) (lf 8389484621) (lf 8389484621)) (lf 3293509))) (node (node (node (lf 783713206245908618) (lf 3375485) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67623924949019) (lf 6862900443329807499280) (lf 67623924949019) (lf 67623924949019)) (node (lf 972894631594852500) (lf 15570108424) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69826975031351) (lf 13288128550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194837147) (lf 756694358065217564) (lf 120407194837147) (lf 120407194837147)) (node (lf 499745) (lf 8043735265026314502172) (lf 499745) (lf 499745)) (node (lf 67626072629275) (lf 115458116829196) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615709) (lf 130857453863016) (lf 8389615709) (lf 8389615709))) (node (node (lf 31338833174537) (lf 819749701120606252) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 8043708259921224646714) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 8560181040999756775438) (lf 1777825) (lf 1777825)) (lf 3391773)) (node (node (lf 1089973376486105250) (lf 963872585778118714) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 131406606491847) (lf 1044946175029739594) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 97866870046746) (lf 69826438094895) (lf 69826438094895)) (lf 3539279)))) (node (node (node (node (lf 319503) (lf 3318163) (lf 319503) (lf 319503)) (node (lf 846777897163571348) (lf 927853684363739212) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 7583965201) (lf 1044913185854963720) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 311332) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1220629) (lf 878294295977984016) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 6641539521041959993372) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 1071967769371164680) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 1044943972181000230) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914386137229) (lf 756694358199435294) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 7600896314765679738910) (lf 1614019) (lf 1614019)) (node (lf 8389369947) (lf 7453178238191565750286) (lf 8389369947) (lf 8389369947)) (node (lf 140204578824415) (lf 9002956961756329164850) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103365905588364) (lf 900827139535339566) (lf 103365905588364) (lf 103365905588364)) (node (lf 8634058123378647646346) (lf 2105352) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642313) (lf 1098959680723779604) (lf 66528037642313) (lf 66528037642313)) (lf 3457327))) (node (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311026) (lf 1144027565989544014) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 185823505596499) (lf 1044919782924828680) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867093) (lf 16778215460) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087519248516) (lf 1116982327450206224) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564735) (lf 6715389547731715719196) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 7305550241306580729868) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 107764085456946) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 105014032031887) (lf 1116982328389730334) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172895966150788) (lf 9371927861033094037534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604047) (lf 909805195020779534) (lf 8523604047) (lf 8523604047)) (node (lf 2105585) (lf 9224480030123436720196) (lf 2105585) (lf 2105585))) (node (node (lf 3288719401) (lf 918841538447507508) (lf 3288719401) (lf 3288719401)) (node (lf 114362968260804) (lf 945837291111456788) (lf 114362968260804) (lf 114362968260804)) (node (lf 1117020815994978472) (lf 135249863294996) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3350935))) (node (node (node (lf 7527046286980976582794) (lf 3375481) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416622761) (lf 1117024659922944112) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400518164) (lf 111055640772616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461493) (lf 1126008766681628708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573028833030774792) (lf 918823944382414872) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 7896044218846057807900) (lf 12819292319) (lf 12819292319)) (node (lf 9150562459341049888920) (lf 1044912086343516172) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578857179) (lf 130855172161606) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 29140078370853) (lf 927833893154439208) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 9298140892434703007788) (lf 57729259986953) (lf 57729259986953)) (node (lf 778321) (lf 7231925395697705566222) (lf 778321) (lf 778321)) (node (lf 3522833) (lf 8781695129655400267858) (lf 3522833) (lf 3522833))) (node (node (lf 11879653521) (lf 954863187500105782) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300615) (lf 15570575464) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533741) (lf 9003056024455457079316) (lf 8389533741) (lf 8389533741)) (lf 3424585))) (node (node (node (lf 927837191354310794) (lf 3473789) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 103916399648923) (lf 9150359758868735950864) (lf 103916399648923) (lf 103916399648923)) (node (lf 1761367) (lf 16778215432) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 15972810790) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120409073901723) (lf 810737553593761820) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 9150566931048665137180) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356819) (lf 137448349712396) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067245757) (lf 135255903092846) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57728185999397) (lf 918828892922937388) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249747652) (lf 9150566947541339553850) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1925349) (lf 8560199055398266290190) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 33538661834789) (lf 1116994973108994106) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297862) (lf 1126027460996972648) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735727) (lf 115459056353306) (lf 140203907735727) (lf 140203907735727)) (lf 3277139))))) (node (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 64324987412501) (lf 927851485340483656) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 76968364179464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374734) (lf 9002812833374113513498) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 82209907429036952849072136) (lf 3408255) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 855787295844221082) (lf 7379400274593406222360) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103367511432038939215151174) (lf 1071954575231434760) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050661371822294) (lf 891810587452260390) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 981886983952621706) (lf 918823944650850332) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105535) (lf 6862963501421172195358) (lf 2105535) (lf 2105535)) (node (lf 138003407855819) (lf 9076870017950147264524) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468896956) (lf 8560172053591711318066) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 127555698294953) (lf 963864889196724268) (lf 127555698294953) (lf 127555698294953)) (node (lf 50033081294923) (lf 8043735291414593568844) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925315) (lf 9003056021156922195982) (lf 1925315) (lf 1925315)) (lf 3522847))) (node (node (node (lf 4899282953) (lf 3490145) (lf 4899282953) (lf 4899282953)) (node (lf 1499191) (lf 981896882039767116) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 81366276538376) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 134148203528228) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039680132481045) (lf 837759150552727568) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685107381) (lf 7600770212876601507868) (lf 12685107381) (lf 12685107381)) (node (lf 16577650899) (lf 1099005860212703240) (lf 16577650899) (lf 16577650899)) (node (lf 136905775456441) (lf 1126010965704917030) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302559) (lf 819744752982736926) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 9150422816960100646942) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 801718802353258510) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 7748524331441874059332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11142328850567662002190) (lf 963865988708352046) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5167996997) (lf 78073982910478) (lf 5167996997) (lf 5167996997)) (node (lf 1621357445551554600) (lf 1044916484390043668) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3309875))) (node (node (node (lf 1207006484530069517) (lf 3457393) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639543) (lf 1135023665269669972) (lf 8120639543) (lf 8120639543)) (node (lf 1089988771796639938) (lf 108856349065224) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1675405039931916340) (lf 1125997771565187108) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12215107736) (lf 756694357796782104) (lf 12215107736) (lf 12215107736)) (node (lf 4228309039) (lf 9297933718055750565916) (lf 4228309039) (lf 4228309039)) (node (lf 8120901657) (lf 666609713215078412) (lf 8120901657) (lf 8120901657)) (node (lf 67627146502203) (lf 134152364916786) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 8191210140627843104910) (lf 878297596123529256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5839118407) (lf 7822338313941447966760) (lf 5839118407) (lf 5839118407)) (node (lf 17114587355) (lf 1125977980355788814) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 8781596043866528170054) (lf 3449251) (lf 3449251))) (node (node (lf 7583703085) (lf 981883685752750132) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 891797397272313882) (lf 1695823) (lf 1695823)) (node (lf 8255299691) (lf 8560090972305744085012) (lf 8255299691) (lf 8255299691)) (lf 3506497))) (node (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622809) (lf 1144052854756982908) (lf 16711622809) (lf 16711622809)) (node (lf 117112149942421) (lf 135247849373704) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150688575524852891828) (lf 1126015363751493668) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 972878685320454292) (lf 981874339165716504) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9371806279240076607646) (lf 9371783744745506291740) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626206978075) (lf 909804095509151756) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501002938) (lf 130855440597066) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3154452519) (lf 1080956280485314600) (lf 3154452519) (lf 3154452519)) (node (lf 99135754527527676485877768) (lf 8043618184630142189620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 729121) (lf 9002812826777043746830) (lf 729121) (lf 729121)) (lf 3375385)) (node (node (lf 32439284441139) (lf 1116992774085738550) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 1044932977064558625) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 1125984577425539098) (lf 1957999) (lf 1957999)) (lf 3260747)))) (node (node (node (node (lf 106663500660868) (lf 3490135) (lf 106663500660868) (lf 106663500660868)) (node (lf 93091568025198314593337364) (lf 963880284506996808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965263) (lf 1044912086343319560) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 9224254827052323602458) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559503) (lf 3539327) (lf 114910844559503) (lf 114910844559503)) (node (lf 1126004372998078618) (lf 6346436649659320827928) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12618104422856315822150) (lf 909834881834975240) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2039929) (lf 909834881834975270) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 963859940924637212) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105533) (lf 8043564129339985739806) (lf 2105533) (lf 2105533)) (node (lf 1126021967331868874) (lf 7231790287708884205582) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138711704186634747998) (lf 7453376416366379712562) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 127555698294953) (lf 1135001675037114412) (lf 127555698294953) (lf 127555698294953)) (node (lf 1486246156383649867) (lf 137449759055994) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1597603) (lf 81366410887188) (lf 1597603) (lf 1597603)) (lf 3260709))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258023) (lf 1144026466477916236) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027399313) (lf 882786895388639240) (lf 14027399313) (lf 14027399313)) (node (lf 16846348531) (lf 13288128548) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108257235077) (lf 918841536031588368) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685058221) (lf 8855148809891132719132) (lf 12685058221) (lf 12685058221)) (node (lf 16577650887) (lf 1126030756914511880) (lf 16577650887) (lf 16577650887)) (node (lf 136905641107641) (lf 1099005860212703270) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960966121102983182) (lf 918823944785068062) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 117111747322053) (lf 8043699237328807100446) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 1044913185855143950) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 8781560013969997512772) (lf 1056895) (lf 1056895))) (node (node (lf 104465417232526) (lf 1135002774548742190) (lf 104465417232526) (lf 104465417232526)) (node (lf 6241755205) (lf 1098966829294845966) (lf 6241755205) (lf 6241755205)) (node (lf 136905372803273) (lf 97866467393556) (lf 136905372803273) (lf 136905372803273)) (lf 3359031))) (node (node (node (lf 95118293082253) (lf 3178869) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825541145) (lf 1117010366271782998) (lf 3825541145) (lf 3825541145)) (node (lf 48933972369477) (lf 130849265975304) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576181) (lf 1044942872669356068) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14362787998) (lf 810737553325326360) (lf 14362787998) (lf 14362787998)) (node (lf 8523341871) (lf 6862999529118679597084) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 693631310845132812) (lf 14564384921) (lf 14564384921)) (node (lf 13946306040904549089338) (lf 115461874925636) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 270361) (lf 878301994170105896) (lf 270361) (lf 270361)) (node (lf 113263121064130) (lf 7379481350381815316524) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967038111) (lf 111060204470286) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 9003056051943247773766) (lf 3178765) (lf 3178765))) (node (node (lf 11879702701) (lf 1135006073083625524) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 127550328438817) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 9002893894868871446548) (lf 16040943819) (lf 16040943819)) (lf 3195205))) (node (node (node (lf 113810124972175) (lf 3244411) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624059232283) (lf 8043483056850111528976) (lf 67624059232283) (lf 67624059232283)) (node (lf 134704738771093) (lf 13288128520) (lf 134704738771093) (lf 134704738771093)) (node (lf 69827109511255) (lf 1099009158747635748) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738724379) (lf 1144003925751349272) (lf 50031738724379) (lf 50031738724379)) (node (lf 516129) (lf 8043699236229295472668) (lf 516129) (lf 516129)) (node (lf 67626072694859) (lf 107761535320076) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 130855977467986) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 1144021519011135528) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 8043618185729653817398) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827025) (lf 9002893891570336563214) (lf 1827025) (lf 1827025)) (lf 3490073)) (node (node (lf 102816619602099) (lf 918836589504331834) (lf 102816619602099) (lf 102816619602099)) (node (lf 131406606491851) (lf 1098986069003108385) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856700463) (lf 945840589646381082) (lf 62129856700463) (lf 62129856700463)) (lf 3359055)))) (node (node (node (node (lf 122889) (lf 3440987) (lf 122889) (lf 122889)) (node (lf 134702322573461) (lf 1135017068199903304) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448785) (lf 9529573384) (lf 5436448785) (lf 5436448785)) (node (lf 132507192074417) (lf 9076689881661633511450) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638256168252850316) (lf 734173610343907344) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124061) (lf 6198817663272125448220) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415303) (lf 1071965570347876360) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943320) (lf 1098986069003108390) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86322065875085) (lf 1116982328255512604) (lf 86322065875085) (lf 86322065875085)) (node (lf 1450145) (lf 8043600158137004769310) (lf 1450145) (lf 1450145)) (node (lf 1126020317460381850) (lf 84671925010446) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457138711701987074490430) (lf 9002902918560800620594) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 103365905588364) (lf 819750800632234030) (lf 103365905588364) (lf 103365905588364)) (node (lf 8634058124478226456770) (lf 270344) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443547845) (lf 945837291111481364) (lf 16443547845) (lf 16443547845)) (lf 3457321))) (node (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 16577405111) (lf 1080977171206242382) (lf 16577405111) (lf 16577405111)) (node (lf 50033618231379) (lf 1125981278890524680) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 15972810788) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848893111279748) (lf 963859940119330832) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16980091053) (lf 6346436651858344083484) (lf 16980091053) (lf 16980091053)) (node (lf 5973401673) (lf 78074720927756) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302006923448) (lf 1108016358136594470) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10671579279) (lf 981874339568369694) (lf 10671579279) (lf 10671579279)) (node (lf 7822338331541218279556) (lf 8855419026968287068190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054863) (lf 801718802353274894) (lf 6376054863) (lf 6376054863)) (node (lf 2105599) (lf 9224317900536851087428) (lf 2105599) (lf 2105599))) (node (node (lf 130854635823246) (lf 900818892459933748) (lf 130854635823246) (lf 130854635823246)) (node (lf 114912724082829) (lf 801729254290505748) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621449416) (lf 115458653700116) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359035))) (node (node (node (lf 6346382602072256233604) (lf 3211639) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639145) (lf 1117012565295038554) (lf 12416639145) (lf 12416639145)) (node (lf 64327135158293) (lf 97859890626568) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205941) (lf 1071965570347876388) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330428900450345582600) (lf 878304192119652376) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819325087) (lf 7527109337371195686940) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 801717702841630732) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140411) (lf 111063962566726) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1319065) (lf 900827139132686376) (lf 1319065) (lf 1319065)) (node (lf 48933166964805) (lf 8043618180232095678508) (lf 48933166964805) (lf 48933166964805)) (node (lf 9371950412022486253726) (lf 134149948997646) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3440913) (lf 9224480031222948347974) (lf 3440913) (lf 3440913))) (node (node (lf 11879686313) (lf 900819991971561526) (lf 11879686313) (lf 11879686313)) (node (lf 100948774286038799349235726) (lf 2105382) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389484589) (lf 8781559987581718446100) (lf 8389484589) (lf 8389484589)) (lf 3342661))) (node (node (node (lf 927828394321764490) (lf 3391869) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11585104751533025091634) (lf 8043492064049366286352) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1098997070630109332) (lf 15972810760) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1684415537923154006) (lf 13556596774) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 102814874558603) (lf 878294296783290396) (lf 102814874558603) (lf 102814874558603)) (node (lf 466993) (lf 9298113862040845713436) (lf 466993) (lf 466993)) (node (lf 104576584825608357357961242) (lf 127552744914956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566557) (lf 134155988795496) (lf 8389566557) (lf 8389566557))) (node (node (lf 57727112241161) (lf 837764099630121004) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 8043735281518988918842) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 8781541969884674048014) (lf 1712289) (lf 1712289)) (lf 3473693)) (node (node (lf 1089973376620322978) (lf 981886984287633466) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 122609439662223) (lf 1071967769371164705) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735787) (lf 107762474844186) (lf 140203907735787) (lf 140203907735787)) (lf 3162451)))) (node (node (node (node (lf 581647) (lf 3375457) (lf 581647) (lf 581647)) (node (lf 1098981675520925874) (lf 954875282128011340) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027448525) (lf 1071934784021839880) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804336) (lf 97859890626596) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 29139004497941) (lf 774708755769425936) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 6715326497336932417564) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068499) (lf 1098989367538040840) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 1071965570347876390) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720662262378037388) (lf 774708756708950046) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 7822257243650597011486) (lf 1630403) (lf 1630403)) (node (lf 6241869853) (lf 8559982882616152113166) (lf 6241869853) (lf 6241869853)) (node (lf 140204578824383) (lf 8781695112063214223410) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12617883788) (lf 918829992434565166) (lf 12617883788) (lf 12617883788)) (node (lf 8634058124478159274122) (lf 127550328414216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642281) (lf 9932423188) (lf 66528037642281) (lf 66528037642281)) (lf 3162419))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 963886879429279828) (lf 1515577) (lf 1515577)) (node (lf 120410953392339) (lf 2550431752) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 891810587452260388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224793) (lf 1134996725959720976) (lf 12282224793) (lf 12282224793)) (node (lf 4228341815) (lf 6862963500321660567580) (lf 4228341815) (lf 4228341815)) (node (lf 8120901717) (lf 7748272099076415275020) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 108863597101106) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122606218076303) (lf 1134996726899245086) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 8855211866882985787432) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 1044913185855160334) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 7748542346939895201862) (lf 3187075) (lf 3187075))) (node (node (lf 3288719377) (lf 927840490224205876) (lf 3288719377) (lf 3288719377)) (node (lf 936861435992506508) (lf 1044916484390002708) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1925227) (lf 137448886583316) (lf 1925227) (lf 1925227)) (lf 3375425))) (node (node (node (lf 7527046286980775231620) (lf 3408249) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622745) (lf 1135039058432458864) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530437) (lf 115454224154632) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664330421) (lf 945866977925742628) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107194376) (lf 927831143637172248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 8043618171436002656284) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 1098955282677268492) (lf 1794139) (lf 1794139)) (node (lf 140204578791611) (lf 134153707094086) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 160531650773029) (lf 954855490918711336) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729796874309) (lf 8043618181331607306286) (lf 57729796874309) (lf 57729796874309)) (node (lf 1056863) (lf 7305712371992677990414) (lf 1056863) (lf 1056863)) (node (lf 3178773) (lf 9003056058540317540434) (lf 3178773) (lf 3178773))) (node (node (lf 16174686377) (lf 963870386754863158) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967755) (lf 15973228654) (lf 131405666967755) (lf 131405666967755)) (node (lf 7583932461) (lf 9003083046053221351444) (lf 7583932461) (lf 7583932461)) (lf 3457353))) (node (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 138001394393243) (lf 9297933711458680799248) (lf 138001394393243) (lf 138001394393243)) (node (lf 48934106587207) (lf 882803388063301640) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204444672183) (lf 16375513126) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 837756402579759242) (lf 819744752848519196) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564861) (lf 9298140883638609985564) (lf 1564861) (lf 1564861)) (node (lf 122610245066907) (lf 9002812825677532119052) (lf 122610245066907) (lf 122610245066907)) (node (lf 140754468946164) (lf 137454926381166) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 57727112224777) (lf 918841537910636588) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258756) (lf 9298140900131284402234) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1990885) (lf 8781559984283183562766) (lf 1990885) (lf 1990885)) (lf 3408159)) (node (node (lf 33538661834773) (lf 1135009371618508858) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191291231262545068174) (lf 1126030759531855982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191861423) (lf 130852219371546) (lf 132507191861423) (lf 132507191861423)) (lf 3293523))))) (node (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 33538661720085) (lf 954873083104755784) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 9395339272) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374702) (lf 7453367395972985421850) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 82209907429036952849055752) (lf 3441023) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1126004373065261234) (lf 8043483061248158040088) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12617996333166656897094) (lf 1098976173398310920) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1144050661371822262) (lf 1044932977064558630) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1286173) (lf 927831143905607708) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 7527046288075924013086) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 9076897039547911536652) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 8781532982476628590642) (lf 2089087) (lf 2089087))) (node (node (lf 15570698409) (lf 981879287706239020) (lf 15570698409) (lf 15570698409)) (node (lf 58829174317131) (lf 9298113888429124780108) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925283) (lf 9003083042754686468110) (lf 1925283) (lf 1925283)) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772796967) (lf 1080976071694614604) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 81366410756104) (lf 16174948557) (lf 16174948557)) (node (lf 16846332147) (lf 137447141064740) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243039680132513813) (lf 900809545336029200) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107373) (lf 7822131141761518780444) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068487) (lf 1108013059601661960) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775325369) (lf 1098993765584617510) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 34636696870927) (lf 837759151492251678) (lf 34636696870927) (lf 34636696870927)) (node (lf 178125984563269) (lf 9297996769550045495326) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241755165) (lf 882783596853886990) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 8560181070686570725444) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 91277957943850287122137102) (lf 981880387217866798) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 801718807654973454) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361843598065704) (lf 1071938082556919828) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3326259))) (node (node (node (lf 1207006484530167821) (lf 3482023) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825639465) (lf 1144030864524427348) (lf 3825639465) (lf 3825639465)) (node (lf 1089990970819895490) (lf 111055640756232) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1675407238955171892) (lf 891820483057057828) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14362591384) (lf 878294296514854936) (lf 14362591384) (lf 14362591384)) (node (lf 4228309023) (lf 6715398554930970476572) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 81373255860236) (lf 14564384981) (lf 14564384981)) (node (lf 13946306041455445885018) (lf 135251876560946) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1318945) (lf 810740302842593320) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 8043699242826365239336) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070879) (lf 97866064740366) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 9076743949046417866822) (lf 3482023) (lf 3482023))) (node (node (lf 3288670225) (lf 981891933230809140) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139655) (lf 2550431777) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960523) (lf 9002812830075578630164) (lf 7449960523) (lf 7449960523)) (lf 3522881))) (node (node (node (lf 43433863553039) (lf 3539321) (lf 43433863553039) (lf 43433863553039)) (node (lf 9150418326558640242840) (lf 5829873768000938803216) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 134704470319253) (lf 137447141064712) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298262528114529304756) (lf 1071984262045827108) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269787) (lf 1080953530968047640) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 7822320292945868685340) (lf 516157) (lf 516157)) (node (lf 52232909905947) (lf 1044912086343532556) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372081034554964132026) (lf 134153975529546) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3691323431) (lf 1116985077504344104) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485861384) (lf 9297996781644673400884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 663585) (lf 7305793436785970806798) (lf 663585) (lf 663585)) (lf 3408153)) (node (node (lf 168228903354419) (lf 1135007172595253302) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609439695047) (lf 891820483057057825) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856929839) (lf 10335076378) (lf 62129856929839) (lf 62129856929839)) (lf 3293515)))) (node (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593222676) (lf 981894680869027912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465169) (lf 1125976880843948040) (lf 5436465169) (lf 5436465169)) (node (lf 7584211049) (lf 7453376403172240179226) (lf 7584211049) (lf 7584211049))) (node (node (lf 114910844559501) (lf 734170311808974864) (lf 114910844559501) (lf 114910844559501)) (node (lf 1548349) (lf 7822176175558769311768) (lf 1548349) (lf 1548349)) (node (lf 119311441748167) (lf 1044942872669356040) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393833) (lf 945863679390810150) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280084) (lf 981874339434151964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515697) (lf 6862999530218191224862) (lf 1515697) (lf 1515697)) (node (lf 999919527894007962) (lf 7305577264003856629774) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 115457138711704186634747966) (lf 7748524321546269409330) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1417261) (lf 1144008874291871788) (lf 1417261) (lf 1417261)) (node (lf 1486246157188956235) (lf 76974471086088) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1089999767986520226) (lf 9932406804) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3309861))) (node (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 65425170161703) (lf 954876381639639118) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948497) (lf 1044916484389896200) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 13556596772) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136316053) (lf 927831143100301328) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058205) (lf 9150296715071022415900) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 1126035154961088520) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 1108013059601661990) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10551960982613844549658) (lf 927831144039825438) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 117111478853765) (lf 8043708244528061857822) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087631) (lf 1071934784022020110) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 9002920942854914785348) (lf 1056893) (lf 1056893))) (node (node (lf 130854635831471) (lf 1144009973803499566) (lf 130854635831471) (lf 130854635831471)) (node (lf 5167947789) (lf 1098956383061966862) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803241) (lf 107762072190996) (lf 136905372803241) (lf 136905372803241)) (lf 3424567))) (node (node (node (lf 112710479126669) (lf 3277173) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639529) (lf 1135024764781297750) (lf 8120639529) (lf 8120639529)) (node (lf 51132995625029) (lf 134148203511816) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 1098986069003108388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1253401) (lf 819744752580083736) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 8043591149838238384156) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 84671790792716) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140467) (lf 130855037943876) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 270353) (lf 837761900606865448) (lf 270353) (lf 270353)) (node (lf 117661167575234) (lf 6862999537914772619308) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114587343) (lf 115458251046926) (lf 17114587343) (lf 17114587343)) (node (lf 3293453) (lf 9076843028238220197958) (lf 3293453) (lf 3293453))) (node (node (lf 11879702697) (lf 1144013272338382900) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534031) (lf 311329) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846250187) (lf 9224254823753788719124) (lf 16846250187) (lf 16846250187)) (lf 3227973))) (node (node (node (lf 113811198713999) (lf 3277179) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638576115739) (lf 6198817656675055681552) (lf 34638576115739) (lf 34638576115739)) (node (lf 134704470204565) (lf 13556596744) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511223) (lf 11945787430) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738740763) (lf 734173611149213724) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056831) (lf 9298077833243826683932) (lf 1056831) (lf 1056831)) (node (lf 50033349713947) (lf 108861046964236) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615733) (lf 134154512400466) (lf 8389615733) (lf 8389615733))) (node (node (lf 57727112241189) (lf 783720904101576748) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 8043681238323460374586) (lf 128107132035271) (lf 128107132035271)) (node (lf 1826977) (lf 9076680867865308987406) (lf 1826977) (lf 1826977)) (lf 3522841)) (node (node (lf 8929061901273753084066) (lf 927843788759089210) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 122609439694991) (lf 1126008769299300422) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826438324303) (lf 1071941381091803162) (lf 69826438324303) (lf 69826438324303)) (lf 3408207)))) (node (node (node (node (lf 319497) (lf 3490139) (lf 319497) (lf 319497)) (node (lf 134702591025301) (lf 1144024267454660680) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965257) (lf 882783596853706760) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 9224263834251578359834) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845490254913678) (lf 878288798419763216) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8389107771) (lf 6346391615862070296604) (lf 8389107771) (lf 8389107771)) (node (lf 14564384967) (lf 1098987168514752520) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955258445950812216) (lf 1107993268392067110) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914386186389) (lf 1134996726765027356) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105521) (lf 7379535385880762466334) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 7231817309306648477710) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889967) (lf 9076689894855773044786) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 12617908397) (lf 837765199141748782) (lf 12617908397) (lf 12617908397)) (node (lf 8043708269824413548682) (lf 1318920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 134155989721284) (lf 1044916484390027284) (lf 134155989721284) (lf 134155989721284)) (lf 3522857))) (node (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 16577388723) (lf 1117005968225271886) (lf 16577388723) (lf 16577388723)) (node (lf 185823237144659) (lf 10334978056) (lf 185823237144659) (lf 185823237144659)) (node (lf 16309182643) (lf 16375513124) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087519273109) (lf 981874338628845584) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091037) (lf 6862945485923151052828) (lf 16980091037) (lf 16980091037)) (node (lf 8120901719) (lf 6567680478356856487948) (lf 8120901719) (lf 8120901719)) (node (lf 9445854496202495295672) (lf 1126030756914511910) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12819095707) (lf 981891931754414110) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 9150566932148176764958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604055) (lf 882783596853903374) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 8781695121958818873412) (lf 2105597) (lf 2105597))) (node (node (lf 1450033) (lf 900827139937992756) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 882786895388745748) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621449384) (lf 130851816718356) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3391803))) (node (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639129) (lf 1135026963804553306) (lf 12416639129) (lf 12416639129)) (node (lf 64327135043605) (lf 107756703236104) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 1098987168514752548) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573015638421438472) (lf 900809545872900120) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 17114325179) (lf 7600896313666168111132) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 882782497342259212) (lf 14564270233) (lf 14564270233)) (node (lf 139105067163835) (lf 115462009143366) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1319057) (lf 918826693899681832) (lf 1319057) (lf 1319057)) (node (lf 57729259987013) (lf 7527172396562072010796) (lf 57729259987013) (lf 57729259987013)) (node (lf 778333) (lf 135249460641806) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 8781695125257353756746) (lf 3457297) (lf 3457297))) (node (node (lf 11879686289) (lf 918834390481076278) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 127550328455201) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181279277) (lf 9002956945263654748180) (lf 7181279277) (lf 7181279277)) (lf 3211591))) (node (node (node (lf 927837190414786698) (lf 3416479) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 94905178124558541550665754) (lf 6715389541134645952528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1098995421161226388) (lf 16375513096) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1684412239320891446) (lf 14093533222) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 120407060603019) (lf 774708756574732316) (lf 120407060603019) (lf 120407060603019)) (node (lf 1056825) (lf 8043744272225569259548) (lf 1056825) (lf 1056825)) (node (lf 104576584825608357357895706) (lf 130851279847436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389566525) (lf 135255500439656) (lf 8389566525) (lf 8389566525))) (node (node (lf 26940786647049) (lf 900814494413422636) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 8043744288718243676218) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1153043564894748832) (lf 9002902898769591320590) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3490077)) (node (node (lf 1482805) (lf 981891933633462330) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 1098993765584617505) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090799) (lf 108861986488346) (lf 132507192090799) (lf 132507192090799)) (lf 3195219)))) (node (node (node (node (lf 581671) (lf 3408225) (lf 581671) (lf 581671)) (node (lf 1098979476296319124) (lf 954875284275494988) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14027448521) (lf 1098956382188716040) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731607728) (lf 107756703236132) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 46731190542357) (lf 783715955024183312) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 6862900449926877265948) (lf 4094009373) (lf 4094009373)) (node (lf 14967038163) (lf 1126010965704917000) (lf 14967038163) (lf 14967038163)) (node (lf 136905775554777) (lf 1107994367903711270) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 846764701413228692) (lf 783715955963707422) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1663171) (lf 7896044219945569435678) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 8781343811501069385742) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388959) (lf 9003056040948131495986) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103365905588364) (lf 927837191689322542) (lf 103365905588364) (lf 103365905588364)) (node (lf 1679437) (lf 135248588226568) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 882786895388786708) (lf 62129453998121) (lf 62129453998121)) (lf 3195187))) (node (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655861) (lf 981901277938794580) (lf 3825655861) (lf 3825655861)) (node (lf 133605361377491) (lf 294920) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 945853783786012708) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429708441) (lf 1144003925214478352) (lf 14429708441) (lf 14429708441)) (node (lf 4228341807) (lf 7527046286976412385308) (lf 4228341807) (lf 4228341807)) (node (lf 5973385241) (lf 8781289767206029213708) (lf 5973385241) (lf 5973385241)) (node (lf 68727732002907) (lf 111062620389426) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 122608365592731) (lf 1144003926154002462) (lf 122608365592731) (lf 122608365592731)) (node (lf 47834058006599) (lf 8043618178033072422952) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 1071934784022036494) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 8560199086184591867974) (lf 3252619) (lf 3252619))) (node (node (lf 7583703087) (lf 954862087988478004) (lf 7583703087) (lf 7583703087)) (node (lf 114362968260748) (lf 1071945231933227028) (lf 114362968260748) (lf 114362968260748)) (node (lf 909419) (lf 7231925398996240449556) (lf 909419) (lf 909419)) (lf 3408193))) (node (node (node (lf 7527046286980976582788) (lf 3424633) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622837) (lf 1144046257687216240) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771155) (lf 127550328455176) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513108) (lf 1126010965704917028) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416393365) (lf 954852741401444376) (lf 12416393365) (lf 12416393365)) (node (lf 12819226783) (lf 8855274910680699322396) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978131) (lf 1107962482066227212) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578660539) (lf 137452242026566) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 160532187643941) (lf 954870334661230632) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 9297996778346138517550) (lf 57729259970569) (lf 57729259970569)) (node (lf 778273) (lf 7453286324582622838798) (lf 778273) (lf 778273)) (node (lf 3277077) (lf 9003083092232709718120) (lf 3277077) (lf 3277077))) (node (node (lf 16174686353) (lf 981884785264377910) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 16778535034) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389238829) (lf 10335059994) (lf 8389238829) (lf 8389238829)) (lf 3539273))) (node (node (node (lf 9346855575561) (lf 3539325) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015911276699) (lf 8043618164838932889616) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641470535) (lf 891810587452260360) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775308983) (lf 16509747238) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981871590655615114) (lf 837759151358033948) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564857) (lf 9371927859933582409756) (lf 1564857) (lf 1564857)) (node (lf 138003676356811) (lf 9076599801972504543244) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153060609606975676) (lf 135256305746036) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 89464347826477860678582280) (lf 927836092177694764) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874766045382) (lf 9371927876426256826426) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1876163) (lf 9224281842053018107918) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 64325524299827) (lf 1144016570873266234) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781587041621250719886) (lf 1126035157578367094) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773485263) (lf 137449289236506) (lf 140203773485263) (lf 140203773485263)) (lf 3342675))))) (node (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 64324987297813) (lf 954873085252239432) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465229) (lf 801717702841434120) (lf 5436465229) (lf 5436465229)) (node (lf 1080995317913600174) (lf 7748515301152875118618) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 97316511015053) (lf 3473791) (lf 97316511015053) (lf 97316511015053)) (node (lf 1126004373065261210) (lf 6862900447727854010392) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12618104422856315822162) (lf 1125997771565187080) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1117028513516011702) (lf 1071954575231434790) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 15944730714125) (lf 954852741669879836) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 8043555122140730982430) (lf 1548465) (lf 1548465)) (node (lf 138003407855771) (lf 81373390077966) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827243729007) (lf 9002893911361545863218) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 15570763945) (lf 1080958479508570156) (lf 15570763945) (lf 15570763945)) (node (lf 58829979623499) (lf 88520216551438) (lf 58829979623499) (lf 58829979623499)) (node (lf 1990851) (lf 9076870019049658892302) (lf 1990851) (lf 1990851)) (lf 3195173))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307680295) (lf 1117004868713644108) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027432081) (lf 9932275720) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 11945787428) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 900827137522073616) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107357) (lf 7895918118056491204636) (lf 12685107357) (lf 12685107357)) (node (lf 14967038151) (lf 1126027458379579400) (lf 14967038151) (lf 14967038151)) (node (lf 136905641238745) (lf 1126015363751493670) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52228882915343) (lf 878304192522305566) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521434181) (lf 9371783745845017919518) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369885) (lf 891790796242845710) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 8781541999571487998020) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 131403519221903) (lf 1080959579020197934) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996941) (lf 945833995731091470) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803301) (lf 1098959680723795988) (lf 136905372803301) (lf 136905372803301)) (lf 3375413))) (node (node (node (lf 95117487743115) (lf 3506545) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825639449) (lf 981902377450422358) (lf 3825639449) (lf 3825639449)) (node (lf 1089990970954113218) (lf 115454224138248) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028083) (lf 909834881834975268) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14362787992) (lf 774708756306296856) (lf 14362787992) (lf 14362787992)) (node (lf 8523341879) (lf 6862972507520915324956) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 6567707499954620760076) (lf 14564384969) (lf 14564384969)) (node (lf 13946306041455445884986) (lf 108864805060676) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 270367) (lf 878300894658461736) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 8043735271623384268840) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 107761669537806) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 9224317901636362715206) (lf 3514795) (lf 3514795))) (node (node (lf 7583703081) (lf 1080962877555081268) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534087) (lf 1056804) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266891) (lf 7305793440084505690132) (lf 8255266891) (lf 8255266891)) (lf 3547567))) (node (node (node (lf 43433863667727) (lf 3187075) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 6862891436130552741904) (lf 1531963) (lf 1531963)) (node (lf 134704738771141) (lf 11945787400) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040562678857908) (lf 1099005860212703268) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437673631771) (lf 1116982327987077144) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 8043681221830785957916) (lf 516153) (lf 516153)) (node (lf 52232909840411) (lf 1107962482066243596) (lf 52232909840411) (lf 52232909840411)) (node (lf 9298289549712696230074) (lf 135253487173706) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1384489) (lf 1134999476013858856) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 9150548929844295155764) (lf 114912455614661) (lf 114912455614661)) (node (lf 106390194915959185433296928) (lf 7453367389375915655182) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424537)) (node (node (lf 168229171789875) (lf 1144014371850010678) (lf 168229171789875) (lf 168229171789875)) (node (lf 131405532717255) (lf 891820487016497220) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574799) (lf 801725399423041562) (lf 69826572574799) (lf 69826572574799)) (lf 3342667)))) (node (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740181) (lf 1080973872671359048) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 78067741605896) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 7748524308352129875994) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 792721505079378060) (lf 878285499884830736) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4094124085) (lf 8043618169236979400728) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415315) (lf 1071964470836232200) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393817) (lf 1044942872669356070) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85837127663781805736280076) (lf 981891931620196380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 8043591150937750011934) (lf 1515681) (lf 1515681)) (node (lf 1126021967331868826) (lf 8781316789903305113614) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457138711704186634616894) (lf 8560181060790966075442) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33538124849165) (lf 1144021519279570988) (lf 33538124849165) (lf 33538124849165)) (node (lf 1486246157188972619) (lf 2416189448) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16443580645) (lf 882786895388770324) (lf 16443580645) (lf 16443580645)) (lf 3326245))) (node (node (node (lf 10403029131) (lf 3260771) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544570728498) (lf 963883580894396494) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 8855378520966094717072) (lf 1098959680723648520) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577880243) (lf 14093533220) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136348821) (lf 954852740864573456) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091061) (lf 9297870667660967264284) (lf 16980091061) (lf 16980091061)) (node (lf 1777753) (lf 639588115316588556) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360888) (lf 1126027458379579430) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614550798350) (lf 954852741804097566) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377182341) (lf 8043735266125826129950) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523604059) (lf 1098956382188896270) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 9224281871739832057924) (lf 1056889) (lf 1056889))) (node (node (lf 130853696299150) (lf 819754099167117364) (lf 130853696299150) (lf 130853696299150)) (node (lf 100344237589254090412032012) (lf 1107974028549603342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789159081) (lf 108861583835156) (lf 132506789159081) (lf 132506789159081)) (lf 3506487))) (node (node (node (lf 112711552868493) (lf 3309941) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 1144031964036055126) (lf 8120639513) (lf 8120639513)) (node (lf 64327135158341) (lf 135247849357320) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 909835981346619428) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31337759285257) (lf 878301993096364056) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325111) (lf 6863008536317934354460) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 76968364376076) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140459) (lf 134153572876356) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1319071) (lf 878304193193394216) (lf 1319071) (lf 1319071)) (node (lf 117661570228418) (lf 9297969755648862617644) (lf 117661570228418) (lf 117661570228418)) (node (lf 14966972575) (lf 127552879132686) (lf 14966972575) (lf 14966972575)) (node (lf 3326221) (lf 9003083073541012045894) (lf 3326221) (lf 3326221))) (node (node (lf 11879702673) (lf 1144021519816441908) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556239) (lf 1318950) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389533803) (lf 8781541973183208931348) (lf 8389533803) (lf 8389533803)) (lf 3260741))) (node (node (node (lf 113811198828687) (lf 3309947) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624193450011) (lf 6346391609265000529936) (lf 67624193450011) (lf 67624193450011)) (node (lf 1098997070630109380) (lf 14093533192) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 66528440148023) (lf 13153894438) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008792731) (lf 878288799225069596) (lf 102815008792731) (lf 102815008792731)) (node (lf 499761) (lf 8043708243428550230044) (lf 499761) (lf 499761)) (node (lf 67626072694811) (lf 111060070252556) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084797) (lf 137453047332946) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 26940786663433) (lf 810742501865848876) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906183) (lf 8043699252721969889338) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 7748524301755060109326) (lf 1777873) (lf 1777873)) (lf 3375389)) (node (node (lf 1089971177462849698) (lf 954865386523361338) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 131405532717199) (lf 945866983227408458) (lf 131405532717199) (lf 131405532717199)) (node (lf 61030076637231) (lf 1125984577425555482) (lf 61030076637231) (lf 61030076637231)) (lf 3457359)))) (node (node (node (node (lf 581641) (lf 3539291) (lf 581641) (lf 581641)) (node (lf 134702859460757) (lf 1144024269602144328) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436416017) (lf 891790796242665480) (lf 5436416017) (lf 5436416017)) (node (lf 132506789224625) (lf 8781559990880253329434) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 936845490254913676) (lf 756694357259911184) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4094074925) (lf 6420178592157042720796) (lf 4094074925) (lf 4094074925)) (node (lf 16577667287) (lf 1044946171204288520) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445145505848) (lf 909835981346619430) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386186381) (lf 1144003926019784732) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445588753034933305504) (lf 7527109338470707314718) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869901) (lf 7305604285601620901902) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889951) (lf 8781560004074392862770) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 11812577420) (lf 900815593925050414) (lf 11812577420) (lf 11812577420)) (node (lf 8634004080183119200394) (lf 1056776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 1071938082556903444) (lf 1908841) (lf 1908841)) (lf 3359023))) (node (node (node (lf 13624369291) (lf 3178861) (lf 13624369291) (lf 13624369291)) (node (lf 16577454263) (lf 1135020366734786638) (lf 16577454263) (lf 16577454263)) (node (lf 185823505580115) (lf 891797393312530440) (lf 185823505580115) (lf 185823505580115)) (node (lf 2007157) (lf 16509747236) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813060) (lf 1080953530431176720) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9298010295745849426076) (lf 8043537106642709839900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973401625) (lf 7231763265011608305676) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 1126034055449444390) (lf 2056315) (lf 2056315))) (node (node (lf 14966579355) (lf 1080953531370700830) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 9298140884738121613342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054815) (lf 891790796242862094) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 9076843027138708570180) (lf 2105593) (lf 2105593))) (node (node (lf 3288719405) (lf 918833290969448500) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 909815645347594260) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992018976014504) (lf 134150351650836) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3506491))) (node (node (node (lf 7527046280383705464964) (lf 3277175) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622839) (lf 1144034163059310682) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632852) (lf 108856349081608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 1107994367903711268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573028833030774804) (lf 900827138058944536) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819292335) (lf 7822257242551085383708) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 909804095509135372) (lf 16711884953) (lf 16711884953)) (node (lf 139105067032763) (lf 127556637229126) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1466531) (lf 918841537642201128) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 9298077842039919706156) (lf 40136939708425) (lf 40136939708425)) (node (lf 778329) (lf 137448483930126) (lf 778329) (lf 778329)) (node (lf 3490065) (lf 9076870052035007725642) (lf 3490065) (lf 3490065))) (node (node (lf 16174686381) (lf 927841589735833654) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929432590) (lf 137449758998566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533773) (lf 8781695095570539806740) (lf 8389533773) (lf 8389533773)) (lf 3293511))) (node (node (node (lf 927837191354318991) (lf 3441021) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11585104751533025091610) (lf 6862963493724590800912) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1098997070629994644) (lf 16509747208) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1684415537855774774) (lf 15570108454) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120409073885339) (lf 783715955829489692) (lf 120409073885339) (lf 120409073885339)) (node (lf 401441) (lf 8855419025868775440412) (lf 401441) (lf 401441)) (node (lf 122610245066955) (lf 134149814779916) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672658288700) (lf 134156391448686) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727649128485) (lf 900827139401121836) (lf 57727649128485) (lf 57727649128485)) (node (lf 972891882211819716) (lf 8855419042361449857082) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2900074) (lf 7748542316153569624078) (lf 2900074) (lf 2900074)) (lf 3522845)) (node (node (lf 31339638579237) (lf 1080966176089964602) (lf 31339638579237) (lf 31339638579237)) (node (lf 131406606491791) (lf 1108013059601661985) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735759) (lf 111061009776666) (lf 140203907735759) (lf 140203907735759)) (lf 3227987)))) (node (node (node (node (lf 1677860873) (lf 3440993) (lf 1677860873) (lf 1677860873)) (node (lf 1098981675319574676) (lf 963882481382768716) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16174948559) (lf 1107963581577674760) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 127550328455204) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46732801155093) (lf 810737552788455440) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 7379409283991684235292) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 1044950569250865160) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 945866977925742630) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 846764701413228684) (lf 810737553727979550) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1728707) (lf 8043618172535514284062) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 78067876003854) (lf 8389369941) (lf 8389369941)) (node (lf 140204310388927) (lf 9076843017243103920178) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1433647) (lf 927848737299611694) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 137449758998536) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 891794094777745428) (lf 66527500509225) (lf 66527500509225)) (lf 3227955))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655849) (lf 1080980469741125716) (lf 3825655849) (lf 3825655849)) (node (lf 8929206034056162730178) (lf 97859890610184) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329169461) (lf 1044932977064558628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905049) (lf 734172511369134104) (lf 14429905049) (lf 14429905049)) (node (lf 4228341791) (lf 8043555121041219354652) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 9076437672385918910476) (lf 8120901705) (lf 8120901705)) (node (lf 68727731871803) (lf 127555295051826) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12819095695) (lf 774711505823563816) (lf 12819095695) (lf 12819095695)) (node (lf 5302198343) (lf 7600959370658021179432) (lf 5302198343) (lf 5302198343)) (node (lf 14967070935) (lf 1098956382188912654) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 9076707920249398837318) (lf 3318163) (lf 3318163))) (node (node (lf 3288703017) (lf 954870335466537012) (lf 3288703017) (lf 3288703017)) (node (lf 112713499443340) (lf 1098959680723755028) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007723) (lf 7305712375291212873748) (lf 1007723) (lf 1007723)) (lf 3440961))) (node (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 1135043456478969976) (lf 12416524441) (lf 12416524441)) (node (lf 119311307530389) (lf 130849265991688) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298276040563618513076) (lf 1044950569250865188) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14563877013) (lf 954870333587488792) (lf 14563877013) (lf 14563877013)) (node (lf 17114325167) (lf 9150422815860589019164) (lf 17114325167) (lf 17114325167)) (node (lf 51133398278171) (lf 9395552268) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034555501134042) (lf 115462277578826) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 160532187676709) (lf 963862690173468712) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729796874249) (lf 9371783754641110941742) (lf 57729796874249) (lf 57729796874249)) (node (lf 761945) (lf 8560090969007209201678) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 9076870068527682142312) (lf 3293461) (lf 3293461))) (node (node (lf 8855234388183685070992) (lf 981891933365026870) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405666967751) (lf 891810587452260385) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639371844128178220) (lf 909811792090529818) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3162443))) (node (node (node (lf 82209907356971112272592904) (lf 3359103) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 138001528610971) (lf 5829873772398985314328) (lf 138001528610971) (lf 138001528610971)) (node (lf 65426781003847) (lf 909824986230177800) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421719) (lf 16778215462) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 981886983952629915) (lf 878304192388087836) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 6862945487022662680606) (lf 1564849) (lf 1564849)) (node (lf 122610245001371) (lf 9076680866765797359628) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609606975676) (lf 137455329034356) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 89464347826477860678565896) (lf 954857689941966892) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044953874766045380) (lf 8855355999663247949896) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1876131) (lf 8781596013080202592270) (lf 1876131) (lf 1876131)) (lf 3473695)) (node (node (lf 29140480991253) (lf 918844286085726280) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 666609712007053320) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 7305712378589747757082) (lf 140203773485231) (lf 140203773485231)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p49580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20bc21c50ab826601e2419c8330aed29de5a88abb007a29da854c35506492d665a986bb16b12e06031806516152dfe27885c71eed2d565c08b550bb22dfa853c149013a092c06d50a5804e070401d83148c93192432b858c824315c41568120a147150c39450a18a9212b21bdc42d03ba02521bcc3790ade0dea84fc2b50e013ff620d8ffca13b108c2ba460f8e62183a84dc42b01251bfe32d86fea1331cd412e86510d61425e0a88120a12b18bc22350938ad60ef2848c4c70a8e10742ba508f828e101c03390618ace4184098436189720c8c1b0481782920a4c075810c8f0704b427988170f05423625b80d6a117053401e8525022142260a4829d00760442843c309060e109c02680969b7f08041038dbea10b189c18f84650889420e12784c30eab159c3aa80d6a1030034827417f849a05fa3eec1810b691d663ac87c70fb9416e04e852120b541fe4238757904a1d5a83ec1c9083202021d7c517075d2df63118b398b1e1632593c14b049e130c06b90670d312bf643d8775904a1dd2571c5930b192ac65938afd15c603b45584b2796722c9c0748b7ca0f70c6c2c6507986560f027b2c31b0c4e3d923a4c7490f052ce607580e7167141d60a49074a0ef12ec0a4824f013a41d606d87710219410e15085270dee410c34a507384920524261809b01ad41c60a585270136418a3c9c8450f25416e0a5905aa0df071418a506d85f203643df876790be1d9a80fc7bf05f12e6680f82f88f630cac23b43158296036c04283118ece217c3a9430b8e921ec2181c31506220c2c1818b9917a51eae44087aaa0d73fbc0875069849e1a5406d906790c61dae412876aa0cb00d4005506385420442830c77910351d563b3885f103d1d163a28754902f1d2440b505f907a1de64408778a0bb004419c50198022406282dc0db0ee204423cec79d10a721a44294f9b9f36079282cc5b303050d061a08326a0af02bc32e47a98c760a6c10586990f5221d442d5055a0720c92829c329207340e40ae50518e921d62827c02f001541361138fc2a0971f241944829905215da7b1c5771ec60e2a3b8c77110ea1d92421c7451085011e023800a8fb72184333c8450fb51986333857b0cc1412604c84768f2b1d243ca50478062002a822c0370015410e42d887390ea21ca820c4570ffe216a81fd03b065140f62bb873b105140ee3e9874102bd40e63c687d190321f423b6c7490ed940de19287c98aee1f2481ac867105140ce0ab8633050207ca818c033020540be14080faa05b04cc07e502b89424072814c0330015409e103815ea04b1ccc2a6857481eb03d408f5023a0460a541488ac2a0472aec14f8ae0a0430be434b901f8e861efa80ec31b069d401e2119006a0373fbc08840f381e6002a80cc5910671405e01780569047159c4118458a027159c809870ea02b159c7e490139fc6206a802c151200921fe43f888110e140460a882a7059e0c5a807cffb0a194036186900b85fa06aa804c1cb0331401e1958376a00b15042ba5003899a11ca800c319083a15047fb85750722133419c46218e7210a43104fff8e7218827fec39107f51ef63de82f89fef10747fb85749ff7110422186310a213fe61c883bc866f0c6419b4fe79fce0be27fbc36907f53fd631781f09fe700bc0294ff18c561a0a5a4c749104d2176395872f16911d0e3a1885c9fdf159c3b8887510393f4e7e9810a84130aec1044fed82a2014408f4823903a1ffe43a87fe8e8f1d1c41185669fd715a41fd4fe985f23f247f3c7bb1fc7220443f4e638722143272ece6309da3972104c28f047a078c17c8fe304113f9643a87a8841b083417c8fe38f5221d43de4fe189a61aca7efc2711d713f762c883369fb716c435a4fd98c5616327ebc2ab04353f56211832b06fd3f4e3ba82f90e8e1f0a7e8c71b0c112f4e5e78bd3062d3f3e16782829f830c647e047f78fc21fda389c72b0a6a1c4a3d9c8810f653f362e4858c875f0e0c1d7434986360d227e5c72b0a721c4a7e4c72b0e253f1e396852705f204443de8fc590ea1dc27e1c7310c1e0be442188450f813f0623184449f7f21544354fbd80120d3a401c88110051fee41e87eb91021faa39fc7fb0c8a1cfc427483790ce20da415c82b0aed1f5e40c87d69f770f0c7be4fb98942032a7dbc3cb1f6d3e062e08f809f6f17047be47e190aa1f827dac7c910ce1e6a3c7c44f1f411d063a0878e9f670c7400783b506711cee39d878502bd3ec62278faf886e3eb61948fab9eda1fca7d4c01100151d6e433875a9f4f11e421c4fa583ce3e6c21b4fa390321fea417c82f0aed3e862bb8437105f20bc3fcc83b0ff13e7e1b585b29ef320bc7bc4f9d887207a47cdc7fb10321e8a7ccc22b1f0315dc7c081e89f2f0e9c7c24f95820e02927c9c22b03d13e4641785769f1f1e6c7c6c8670f093e2e7c38f899f0215da7c3c20103cd1d2e433874a9f0b17047bb4f639ec61f827c1c57703ce3e0641787a190761e827bfc02d00e93df67b9838e9ef715dc1e488310fca0e3a7b7cf6f06491f9640c87e49ef316f42bb4f779ee60e327bac00f1ecd3dce39e87e09ee30e341948f6f8fbe3db643387c89ed70cac1dc4b99802a2e627b4c191074e041c0224f67805a002a3eac8690fa91cf639e882d905a15da7b2c4a1088d3d8e42a882c9ec310540e3859d0c1d) (q (ReplayFast.packedGroup 6 0x459e32d86e6a2cb005463e5163889e19128b0c4251ffd457e2278da699c30e9c1d18ce0a2bb075c30e515b850240c28acc3571871455e20f834a9fcf3f9c388515589da20b42bb87e11f4641da8a9c4792039454600a8c1aa29f181c0ee8074a29b004c62b46d58daa19928a5c43506a211e41a651498d1619727dac4a120560d3420e8fb49a4f005c6934fb5869a44841b7912680bb3ed40f3405980ba000402c51478c621114221848d224d45161ef9108a2871b9c37082db0e654506374913f8dbe44f61548702a2770abc381513984ae1ac289ad13500a944de1ef836d069544d61588194a267118419b513189420d323c1c5310f0544be1e1902aa25b0e8c88f512b8b26118419c45a18d1a1682894c5b70b660984358512789f215d241bc837105144962c98334a247118422151218c62111a88fc577217f1f4487983c3217d44760438052a13f0854331427f805e044c006901b01fa02cc05c827b04fe053c84f511b8b922ce2693c0131a4d44661e48f62a22f109430e50f586d643dc1a583c321ea3d8a88ac41f0c3943d62c88479073a43d419851138fee10da888c5c915c5168e30685a2a21f0ad4373510d88a610d259cc62516711d3e3a787d2a217073c0d6510986ce0d2a372c36b06951b8e37285810dc5441e00e8e52a20b05ac0ad510387920d12880c78105f143fe3a18884a1fb1e043db50fb802a310a87cc7ef103d43de1b5834ca1eb112482d50f387463d8a86fc59121be15da878c4c90d61437e3f28fa307160e7486f8330a1df0c642c8858ca1db08040f250eb847243a612a80c4a1cf0d7461b50e58d1a190a871d0d521b1416e82d8576a1c304cc03850df889210d286ec8430c1d436e1d184ed1eed435613d90d4a1b318942e486e90dce1c6c37c8316a1af109c04a50d584fe0c5a869c4d7016d434615a9096a19f216c43986f6a19b079432188210f35010e03e8042a197084c83150c983b63ffa863c3a308a20ca283bcfc7071e11e483b50c589da0d2c1a683c308f20e3c3fb8fc6a187084c2ca50c19f461e3285fc34b06a20c9285ec3f50695429e1598702a14b0d441e1834aa1471144821509f84b60c5a7b7c3a31ede0e2a847c02f001e0c640054ae386321894571508d8592423a841c7471111168633985a10e0a182c301507787864072834c3a30651418e319828103e1416e7d18434a0873eb421a501b805e044c0804ffb8636413a7edc3a707153f4e1d183249f8f13b421c4b27839e0252440c46d0b26401a3c1c1470f0521d60a4901a90d305247e94867882e429242fc72d208521560a590828f531cb43d4484d8e5e41a2425c31f1ff521160a48fc6907712f482d48398a4241da412c4bd214d20663978b2686c3103c1b04815829642323e3c14920c51cde39b8fda8d331cbc34c46978e5e1a5a349c72f0d25043e0a4810e821b0524086410b8292042a088c14902211c3e395870e8e231cac388470b8e561c2a386c72b0e1901fe0a6807e8d2b1cbc34a4085829a0212040c14d0101036e0a580da81ab052c06a40d78296035a069c14b01a503660a580d88def1cb437b47778f8e1dda405c82510291ee6412880a8f0320943c047a58f721e923b0c7b90ec11d3e3dc874e8ebf20643af474d90321d323f7c8450fdd1e664228798900f217c403480190be20023ecc85f0fb11eb642f87ac902321d440847b590ea1ed2407c881101d20d641d884c8ebb20ec3ae483190aa20e2413c86910692086433884a8aef20c42bb4567904e159a40fc8210acd207640f8566903720742b347c39036159a17cc7c305f11f063e082f89ffb055c0054f7586323dd2095c147025504b60a3812c825f051c0974083829a020a098c14702611cd62a08ffc8e671ccc85146ff8e6a1bfa7f0c7371fc1426e39a909ea12b055484d507d863e42527fac1571fe941761529008a033053483e48178a36205a803c31920b93fb618c90189fbb133480340f582a203d27b0c3191fb91ce612c8fd6812f055404b409182aa0242047c155011d02560aa8094823b054408e433586320cd2049c1550125046e0a8811a823f054408f4397863a0e5a30fc7390c3d187639c861c8c371ce430d46198e721862199c31906650ce618c833888870c7c2214441863e110221fc31f087d2d263988f6086630c64198434d86360d321a5c31b0695111618f8444888f0c7c2234393863a0e4a1cdc31d0735038e0a980e2872b0c741ca4399863a0e62381c7350e051ad639b86b483e7055c0f947298e661ca2359c7370d651ac639b86b08d5f1cdc35746ad8e6e1ab20f7c15703dd07b60ab81ec83e3055c0f84143829e050a393c7330e4d1c9639987248e471ccc39147018e6a1c0237ec7350df91bee39a86fa86f705541bd47bf85623fb23c8c17d05f21efc42f87908f8b0be42b38b490f891eee3dd82f8a1770be43e387c4a173005462350b7826601ca1a7c31b07ea0d3a855c033215542d62758403871e1fdc21c43fd834239c20d9c4030ad60ff20d7c1af05fe06ca859c3a31f091e5e4408796a06b10ec32e5031826640c233ac68d0ce920263f788451011215e41d885690db20ec43640ab801602ac0624f7b8b8a3dea7c7cf8f03cd1e162bb90350f0942c62e187070d9521ae2e384f1071d1b2e365873d8e7a21aa857c4710cb942b609980ca905f) (ReplayFast.packedGroup 6 0x1c040a781511562484c97a85730626178c30e8b770bd22d7497fc313060206b297ec08325f71d143e052f984824bde8808130a427053c0a886c10d76484a97ac14f02a21ae45afcb5f16494bce943828a9c9b4bcc6cc84511c994bce22784531b1d09e613c81f0a3af4b848eb4bd584b602b45cdc4d101c52e465ea8b9b02da2e425eac16b02f62f52978c2b50152425a977c4bb0c721a52976c0f1023d4bae392911b0e514ba60289096a5cf097432a86b4a5cb075404b52e388ce0a2a970c34d083a40722e9c5d30c894b7e1558218a0130acc80452dd8732106c1cd52db883e187a96cc19712f14b5e3e787f9259d4b562a88724a28317348a052d3883618c4890924708894b4622d8f60a59f114421b52cd88be124422052cb8b960e6a964c54107314b1e15f827721fa04ba962c36b0b2216da961c19102b54b06860815ea57f1c5430152bd84ce079a95dc5bd23194836376920ca57305540a783e900e53e0e0ff8f82a56f07fc0f352b58d36197a959c7e107114ac63768836a55f043409687790edd4ab606b92ab8ece407a954c53d059a04ba953c2a10ded4a9631481ee8db71b6c3935279884249e2951c75f0fa2028c0108326a40b14fc90252a189de10e20cdc0330266425c07d4197832e0c1c0cd529f83921064307529d85ba15442fc8728a537093c261929981b20c440415297898e12b294ac061059204c2949c4130a3a2072948c39f07422072947c253251b07340c1528b849e1a528a6c01922994a261698143093a15142235287899a13141a65285889e3eae21a8fab064d4a0e16d85490d021ca237fc2af0dfd4a0601a83e9072d49fe2e583ef072d3c5e3b087d29e2310ac04a4d5b9ab63c441e783d11e153c4678b83cb1e2149f61708551028549ee21080969abb108c1e04d5b9ac2356c1e48d5ca4f3073c0368092a4ef150c36e8724a33f0b7c8cf52758dc61ba43128702a4e70b6c39252718c0649be304926d83a23ffa935c34b203a495629f9254a4d3152c8c951b3a3661bda933c35d06494996214861e9e073c3c1ab8f02a4c712ac063526188360ffa92fc6850d12132435a525d8a9a1c9a8cfc54d233d496e12f80c2831716c40c552598a82151c22352578a06448292ac4c72021494e1b4828aa4a3153c2a88608a49f074c1528288a49b18d4221524b883e17ec0e8861ea49310a430c5247898a49162a3828aa4871c5434152418446031a91fc50307310e2e1d1838aa47b0ac408e523b8c0601b430252398cfa44e291bc4c90d6545ee2af85610ac61aec160917aa46b128c31684428e6f098439b523381362052918c2bb047a1ef2917c2490c761a52916c54905b61a04392522b85661c02914c4d704c6038a913c1dd012d489626384d5018d17d62fa861ca4473ffc30e92218e02172490fcb390e05487600680b0a4371dc406b521989ae1ad2325c64b055e163490bc5c90e0145ae1b985b8a28f15fc2da512780b601540ea809486070c0c8b54fb586063ed213fc30304fd438e18190e2a1b30c0c86c50d58606451a84ec303224d424618190d4a0230c0c84e500586064242800c30320013fde18190048aeb0c0c808431786063fda145c3030ae90a261818316843f0a2417d828a843b087c182821ca42b241c51e80eb13dd19068e38640a42747b459b4b5f81d22b825aecb5d16be1ae45ad52118652483e3e8884ea41b191421b8fa3109d482e8d2860ea07340e41934fa789b63e9a904c96712c6176449f50138a7a0b348095207859a1c425b7c53d059a1f122d1c82b104e168a5a8cfe30e212cae5758b2b01ce2dba583c50701f92c165a88abd01ce2c12581ca95160e03ac581520588761432901c0f7050548062c285890dbe03e43704ac18bae2b028ffc527022147f6087901923f71d143b951f9849e130c34b91f78c1e47d64218860a3e704143ad80a4871f3e8c1c783c31f4e40727ddc4791f7640728f8c60f20fe020a8f7c2950f8942de01990b6a3db2dec0738afa8eb31d641b151eb9f1a05728f4c7431039479e3d081e49ee73dcc1c451e5805e044c02d51e387460c943e885c10aed47861ce805aa3bf16740ad51dd801a044c05c51db806a01e28ecc031076a0e5a8ebc37f069947560138314a3a71bd43e251198b8244628e8c47f20b541ae150803d20d5473e0088334a39b07ac10c51cb82920a74020906aa39304b43a48566906f20dc2f051c7904220a28e2c20702b9470e21d850aa383128422351bf8b8615da8ded03b064946ee21d846ea373258c4b485e9128146de4d685e7134d46d63bc81308f5309243d451b390e6206a8d8c7c9064d46be2758438a35b13ac4174f899f1207928d5c3910a1546a6255901ca34f12ac1a651a59086221a8d1c7ef110d46861aa9036a33f1804394519d84ae1aca179c14d103e20743a2876701060bcc06d519b8236047c15680b6a33315a426884cb201d465e153811ea32b074430e519385ba050a8c8c25f01c5463e26684c50691463630688370bbd462e31885070889462616b918784aa08e28c2c079230701cc8c0c1cf012d45fe2a683f8a2fb0a548bdc6f710e61ef28bcc065010545de1698282a2eb141c89051738c12107c7ff5171803a3c028b7c2a3050544be89790f2a2db3ffc1838702a09f0c7c827516b8556072c18b47fb87ae1fec30751698c4a))) (q (q (ReplayFast.packedGroup 6 0x19443278acd016a2bc41478247013e12f45c48797156e4c0c57b81c9203e1d9c06d802703162b9a3cbc025038a4aac06d46f3861205442e78afb0e021c0c312814f15520afc487890d151215cc1898af9049e130c3798fff15ee1e5c36787f1051e2b3432c858c950b00e404247f182a2055453581c90986093c3978637028a42ec43286990b362adc187831303051e5e0a883130ae6173c57d8a8915f2093c26186f31ffe2bdc18487010e06189437485c90e732f6c3068bd88de7054457c872f06121c043818637029e2aa415f815514d6243c48681450ae60c4c2cb911b0d3218744328af7039242ec1488195157d1bbe2b683010d9e2df497545cf829e054455482bf02aa29ac54485730dd60a543778af9049e130c39c86e30b9e165c37981c10376072455f8ac915ee17e48ae46f38dd61b8c261824f0e5a05440aa8a6b029e2aa42b68145060242ec3dd88650fe221243cb86970cd21ca42f191e91f862bdc2fb85f915de2b2429d806307ae00740d245cf8dd6093c26187390dc61cb40a8815514d615b40a2857306260c047ff8af70392106485d82f910ca1d5c3b585cf0d2e3f0c33485e30e51173e37586e302a20c4c2b98fff15ee1664573887d10ca055453584190986093c396814f155209ac0a285d70b9e2cac37986f70ace18e431d81271066406406b87611f291bce26185710ada05442b983010de6147c9458af10cd20cac39483b907820dd401883e725951ce6396815102aa29ac0a78aa904d615b40a2857306260c0439c8725156214f454285971ffe2bdc0e4860d1fcd2a160a78151155214f4396815514d605145428af70392106485d87c510ca1bcc34c4a85829e0544554853d0e5a055453581450ae60c4c30e85e30e222214444888b0e8642ec34c81bb0de62b243a385fb081a2bba39cc72d02a20554535826b029e05142b986690e72165c34b885910ca3f8c85d81c10376072455f8ac915ee45742fc85e30e1a2ac239cc66904d61cb40a8815514d615c40a781450ae60c4c7ff8bf915ee18340e485990b36175c2ec90bb15ce2adc5958abf11162194386869525de48bc558863715e22b3439c832b08de18bc0f9868120f91bbe14a872d0dd6053c0a88aa9057e05545358a8904d615c418781450ae60c4c37786e315622a147ff86b30d6a2fe457b86690c6e18340e4870d1106222c43990bb0dee091c28f8acd0caa2bc2542c26b02a205545358b9f004e009457385b1156d1bc60128b9e8ddf1bac2b8856d061e0c0437787290e4a1ac42e486250dcd1bbe0a781530ddd0bce3dd87ab045d09ae2b6814f0602054c35b82f30e4a09ac377c67b0cf20322274c81d09c7201c243426b85e60c2435b8701029e054413584e301da03ac35f8aae89c71adc2b683010e4a19a4393815502a22b7c37884e3150a03a45338419081a2b742fb8ad489c72a04261824f06121adc3808ac50e5a13a42718155028a05442b9831316ba1d1c2cb88631ffe1a5437787c5150e03a453381c915b92a1e0aa814f14e2072459046f186121adc3808ac5150215b418087270e4a19a454386f095bf053c0a88b2301d22b7a562c14f02a22d7a543c15502a22a1407482c914ce2b1c20c85f915b92a160aa814f14e210642068b210bee2c62540c14f02a2054c54080e9150d1bc617382ed09d2138c0a284c30e8e218c562426b8d6e15b418082f30e4a19a4184870102aa053c0a285730626054c3788fff150a09ac58f8a7d16f62a3c5bc8b770e5a0a8412784c303922bd4828876d21760494137d019020e035a135c155029e0514135826f1512039c59a8b3714e62d645994a8582aa05140a8815315b62bec57c8a6b150a2bdc135826f16b31cb412784c3039242ec57ac865158b1bb434a46f18d6e15b418082f30e4a19a439383090e02053c0a8859716b209c4135826f0de22b1457c80e716692b16544866902aa05140a8872f049e130c34b885910c221943d588432176484c5ae92f501ce14ec29b8a6b15de2bd411781bb0c021a0456252f58bc605540a78a73253e06ec59985f91615484e2f18155029e47a40738a73253e103459985f7165947a62f1815502a229ac94f840d15ee17dc57746f186121adc380814f02a22dd43788afa96eb039c2938b369513053c0a881531512039c5424b5d8e5e093c26191e90d2d2d662f18155029e05140a88153163e29f45bd8adb151e2de43968527049e130c34b886110c6210c94f8b770bee2dc429d840d0e8d0bce18486b70e0205540a7814502a215cc189815315621cac90992f5163e29f45bd8adb151e14f4293930116ea07040e481c503762d645bb8b3d16ba45747ff85ad0b5e17ec5bc8b6d16e2130c013841700c6207c1798745020e01fa5bac15115b60c2435b870116f6149c150814f163e14f41668153151e055453e872b028a15cc1898b752176222c4328fc90cd24c145bb8fff0b2e4c1c5bc85ab16da105c26087c4a60f0c2435b870116f6054c54784c30dda1a62982c145217621240a98a8f02aa29f42b8830f08324a7c3e2859709861acc5bc4b75829e2c7c29e82cd02a62a3c0aa8a7d0e5615c41878145049609041278247167a2dac5bc8b6326062ddc20c93050d664b9c334867d16e63f245ba84b121054c162cb85b10c1e2db442384c10e8d4c0e2b983130b5a3ffa980c3090d6e) (ReplayFast.packedGroup 6 0x4940aa8151021203a453388ff11fa14c41358571061e053c0a285730626062c56e861d1ffe17d42fb85f3024e2b1c56a80770de62b140dd8061081a2ec4396871522362ebc3588bab15be1a3c34891d28317054408480e911fe23f40a78153031620942ff8ade904b05540a880e914ce2b1c20c87310a622a040a284c3104a1f0c3bc9294904b0544184851915c229cc380418b824a0424074856d02a20c040c587290e4e19a44128adf126a14645708a738d9e1bca49ac1091502130c127815502a203a4533841903921cc40928531028a0c2418987c50e8e218c34a86370e060654811482582a203a447f88fd029e054c2ffcae70e1203220c5c15502a203a453384190e6223fc47e8531150205142f185ff0c022b5403186f303162b7c3848ad9096e41820c5c4c303151bce0a888ff11fa0c2428c851515c22b5c2e7c6490e05062e0aa815114ce10640e487310ae205142b987470f86211c3f5860f07ae165c2cc833b06fa2b42092c15502a204240748a6711fe23f4540814f05d20b3409282c9058a2ac45638acf0bea2b9c56e8adf0832007c94d4109829e05440c58b1f02122ddc2e782cd05922ac42fa8b5a8b9f05440c58adb029e2c7c4fa89f30ae60c4c0848b770c3a3ffc09391ed0542149c2f18153151e173c5bc84c3049e1bcc0aa8a7d04d605144128ab10a7a1c44444888b0e8e42ec20681bb16e217ec5ad48258ae60c4c30e815514fa053c58f81450bea17dc5ad8b71037614ec20687c484df14f49034129a19e1a62093c309244104260a9818b151e173c5bc84c3049e1bcc0a88adb02aa29f40a78b1f028a0c2418981c9083204a48f687010e06049c084829d032a2d4a093c9f313ea054c547815514fa053c58f8151059a049416482c515624a6c5ad8b6b0dde00949478b3c8213049c20c81c90f8a0be4084876b01ad049e0e4812682530724261824f05422094093c129024e0be43ab876b04dd2096150852708320724261824f0f8a159c09290512032041c42a45cf8de6062c4f989f502a62a3c0a88adb02aa29f40a78b1f04d615c41878145061229cc2e7824b0482091c59e8b6b16c64c0c5738b771562106429e88250e061ac439b91ed0cd22db429384c1202520960a98a8f02a22b6c0a78b1f028a18dc32a865116e647b429084bd23651bce0c589f313ea053c58f826b02a20c242b983130e621cac3968b8b16ee2ac48f686cf243e3ffa2e7c18b151229cc2e78153151e054456d815514fa053c58f826b0ae20c3c0a2830906260be43de87570ed61fc44398b6d126a2cf4012882516e61bcc38186b523da16ac5bb84190bb202145a98abf8072067249ac18b151229cc2e7826b12692a264f989f5029e2c7c0a882cd058a2ac45738b6a94e705440c58adb029e2c7c184829905422d8c57791ec926b054c547815115b6055453e814f163e15c40a282f90f7a1dac43987f116da1cdc3798b73097a027406b47f18ed61d5c2608a6a8de718dc32791ed0a4e1bda2e7c15514fa07140e48b3d26062dda0c5c26b02aa053c0a281511512062c0738293126a29cc49985cf0aae15842af84bd096e13042618b2f16622ca459a86f30e122ac43f88abf217607140e48b0115522cca55fc571029e092c1238b01161e195439b47f18ae20c3c0a7888b10fa1c3c33486b10c6e193c55f47098ae215b418783010cf21acc97586b08de7053c499893502a20aec1608b1315ce2ac22e7c14f0316039c499815514e624d41498a8904d60c3c0a281510612173c5808025038a092c3798ab10e122ccc39884190fe20aec5898ae7166a166c57a8315010a026404d8753161e1d0c34c863704412bd60a7815106120c4c01c803b033a2c0a3f8c24b038a009417c87970eae1fc2384c155029e29cc0a28573062618742fb85f5165a01dc585840d17020af45c392fc8de72a241258155029e039c53981c5004a0a4c0a2857306261cac160879721760be4083888b0eae02142ac84190e222ccc2f1861c8b9f053c0c580e7126605545398935151209ac0a2815106121bcc2e782e70482093c1238b13166a2c3c9818b3308322b9c55887090cd219f459885350e1e22243a38b7515df19443814709829e0544073893512662b9c558815514e610641498571061e051484c86b322722dd459b86e30b2e18dc5fe86f710f221ec42187470e124a7a573c5710ada0c3c180867b0d664bac89c45cf8316039c0a78933126a09ac0a885cf057a0aec1608b0b16262ac457392ff0bfe2bbc2b6830f06021c9411c86330dcd2bbe38a8bdc95cf0c3c18483130e021c0c37781828beb15cc18985f90c39173e0c580e70de605540a78a7304d605140a883090ae60c4c2e781bb03922c2c59985f50c3a2aa42f185fb0bf22ca45968ab124ea105c29c87010e222dd48414abf8dee2cda2e7c18b01ce053c2e78b0f1512055453981450de60a4c80f876705f21d5c5358b2915522ccc1848abf0e06196c5648b2e8b9f05140c580e70de60a4c80f87671512026c2e780da9593027400f80da957f062c073814f02a20c241898b37156f17640ca8b02955315cc18985af1ffd29ae0138417121f036c3f8c10701091bce0a787310e5e2ccc9818b348b9f062c0a780e71512055400f8a7283172a241878155029e05140a883090626054c5548a6b057e173c57d87030de6)) (q (ReplayFast.packedGroup 6 0x3b4075814f02a214bc558852d1546180454b82bd0bfa178c0a98a7f11de23b42958aa70e122ab4127815514ca04945558419039209ac0a28fc30b322a7c1a385cf17da00745eb4125821201dc07580ed029e05442b983130c3a0494297852d156217dc5514125821201dc07680eb033a04940a7815111de23b42b983130c3a3ffc0938aaf052a1464396859702aa29940a98a7f04d615c418781450e8e159c40e887b0eda1f6437b863703162a7c0138365064217d455686b1173e1c5437145f58c6e053c0a9815114fe15c4127863901b64124552418b8c6e06740a7815111de23b42b983130c3a3ffc0938aaf02aa29940a98a7f061e0c240c58aa9155a2a4c127863b004a2a642ff80da833b053c0a9815114fe13042618a9f03162ab2092c077029e042407680eb02a223bc4768573062618747ff8127155e0a5439685e302aa29940a98a7f04d605142ac840d082e2a8c54f86910bf6062c5588a97155a0b040dd824f1fcd01de084826b02aa053c0a28151061215cc1898a8100ee249c54e8a71124a1bbc0928adf049e06742ac8419081a2c8458c861d0d2217ec91185e315622c2456282cb03760a847f3419d82122a040928adf0986093c377814f02a201dc54e851b02aa29c413581450ae60c4c0ce8ab10a5e1d1c2b3888920a21db42fa861d0bc61c441748a6b0f8e2c540128aa915fd17d60848a81024a2b7c2618145029e054403b8a9d0a361bbc0ce8ab10a5e21120cec1091502049456f84c3049e1bbc0a7815100ee2a7428d815514e205142b98313033a159c2fa861d0fe117d637781091502049456f84c3029e054403b8a9d0a3605140ce85670eda41443a38863049e24940aa8a71124e15cc1898825163223fc7ff85f50b2e049c5848699158a06ec032863914d6020458d86f1162923fe0a780770dde0424540812515be130c0a88a9d0a3605140ce88458ace093c0aa87f114e1209637781091502049456f84c3029e054403b8a9d0a3605140ce8567049e055453886910fe32a1c00f87c78eda4144487419d8212049456f814f02a201dc54e851b124a249c5408309062614ac27384e50a5a2c7458c8691164206743e385fd0fe2173c3808ab71589173e38a85ce8fe3053c1a383e7162a16645f845cf8ae215b418484ad0c621b9c2e784448f8f130c0a7892502a22a74493856d06120c0439487270cd219fc37a85cd0dce163438186590c6e195c586928b1636026c82046f58ada15cc1fc849f17dd067603b814f021214b458c8691150e14ac58e8a81024a2b7c261824f124a05545388151153a249c2b683090ae60c042cb819d0e521c9c334867f0d2e218c3f88b15068e45fc2e68b7d0de71c0c373419d8b2e01dc0a78b2102122a040928adf0986093c0a88a9d0a3624940aa8a71124e09ac2f18127253e2b1442382a10eea04a431b863b0bb22c340ce8b028d2315cc18985f70c390496377814f00ee2494493810902a21a4437981250a5614bc58e870915611bbe0a78077124a249c1358151061215cc18987310e561cb45c58b2115622c947ff86ef0e051bce0a78077124a054454e892702122a042b8830f097a12dc2608b1b163a2c543848ab103162a1c37886f30d661ad4973867d0c9e2c345888ac50536026c12382c710891bce0c58a87029e2c84348815514e20c4c18085970b622bfc01280850eae211c30785e30bd206b458446f1829e05545388151153a15cc01c803d20f22c5a0c5c5730626062a348c14f02aa29c42b983130832105c5908b15031716ac7ff41258212053c0a88077153a146c0aa8a71150205142b983130e8e206c2b3887b1f8a41443b6812516423ffc98185ab15fe2c540e2824b14d50496084814f02a201dc54e851b02aa29c4540826b061215cc0e481250c6e1c0c56285d70bb22c5c581818b16360674586824720e229ac01c9079162906760a78151153a0a841878309033a00e48ff85ff813208820cec309062606720c5c14f02a22a741848313013a2afc3e34125829e05545388151153a0c249538b250e06193c3288b1b161a091c564407782122a040aa814f028a0544184815301d214c4533807715621cac0c58add08320494380870324ea18dc2e685ff15be193c3288ad7159602d428a84bd013e206c5db87ff09da115a2ffc151021203a40c58add0a62053c03b8ab10e560c2409287030c6e1c0493a85cd1502093c26185790d2217fc39c46918d1605540a88a6715ba10640a285730b2e16cc34c88630e8e145c28a8ad31ed62b5a092c5ff02aa054408480e914ce062c56e84190392053c03b8ab10e5604942988a8104d6051456286e30a322fec3068bf90d222b7c12784c30f8a1d1c37a88630d311a460aa815114ce2e7c013802515a216c455a45ff82aa054408480e914ce062c56e84190392053c03b8ab10e5604942988a8104d615c418781450612178c38888871112210c30785970d1e1c0456285190e8e130c56f85ff0d691a3e18485c924e917fe31b888310e622240a281510a321bdc3a3829b097a2b2c32a8ad68317053c0a8807715621cac0928155021203a453388ff11fa14c4540826b0ae60c4c30e8fff0bc6165c0938711158a1b8c4428889111614643a1818b15be4c0c3788ab4831705540a88a67028a093c26186990e8e1bd420690bb15aa06ec2fd8ac680ef) (ReplayFast.packedGroup 6 0x2dd62bc871524de24d25b9c44f08a237425b8c4c508e12dbe08e805296db1504288438ba14a0e2a5b5c39d20952d8e3e88fa316bf452c1934b5d822602ca5adc03115960a2c5acc3d9072d2d4e9078642967b075c0ee8056966f0e6c29f850e966b0f945654b3380a6435c02d4b3185560652597c21b055a02ca596c4c508ed2cae151821a9537051c54d4aad8dda1b223c4c4db216517860af85e10ba720c43c445d1955a17442e94b2986ae40e2591c0f716492c3e1548282961b0b3c1444acb87660a2a54cc57b16450d1e5658347153203ac587434781da0d1a565cacb16c603a45864b25854e0472591c48d250e110a590cd4b0b8a354258fc39b25ba491258ec56908ed2c6e2b7847696331c5436f4b179a3234741e48d16962b01541588056962711dc2214b118b7a15da585cd610402361257ccaf91a2207fc6b14b0988360d2a581c48d06de0d3202cc2a500b12c068f3878a95ff0b7c3934afb8e063f3c3704af98402081c6844af78fe63e347b6882102ba0c9c2cf864295eb1c543424aef89da0e3239dc5dd0e752b9e100843504d61fcc7c68f6d02be17741944ae185761e4256fc5c10f92431a2d4c5a90d0d2b6656c8d3c95bb16f46a84adb891a0d3256cc01d1ae52b5e1b7849506992b563c6815c95a7133c3564ad187ce4072567c00d016d2b3626580b6959312442214ac7801a3ff2562d26b07352116281884525a60e6a55bc35123612ad62e090da9563444c1c64aaf8b820e8c82545d386521f4c3e78741106a174c0af4aad9f2220cc82588350e8219142ee815e8bab136c7c245d18baa17440af9163106a1e2a555c5bf0b8235f2554c47904461a2c3434aa787ce46a2552c2011aa52a8e1f3834b203a0e5c92a839a9543132c1a44a9f83a206aa54ec39707360e7426d8fae95371cac5b74a9782964be22b6c4bd0ad90d960a5836480ef052c03b4153829a054a549c1472025168e2de85a2951f14948e54a898b8243ca33bc2bb0ced15c60a68570950f05349494a81851e48c253fc36724a5007e00f90d890cf130443348558e5e2152426c14b10991bbe20d86ee94fb189c8914659837a1962539c5c91fb129c61239232871717041c54a6b8b2245aa1d7c407075d15ce261857294cf149c95341878b2600442368336830b061c186818494cb006c8a649358b924afa487c37325a123fe261928a91df00348f248458b9a48fa412c62b24851fc615892e88f8f133c9734797806a4ae239fc2e125a91cde26987368e73098c90c4709899248e237ac42d244d1bc616a92768ddf15bc20e83350666164c23946cd8c52198a348c4bf0b321a5a347c2af0df919fe0e581aa8cef0a3c11e87c08cb317ac30746579ae236041e48d788c970734324c2d7035517fe1868307239917d606c82310f561d8a2e7c41d072d15ce12786968ae30a440e090ba8adb0274273c0db08b21ffc3b243658986093c836434781ce2b32135c2010e7e10d20f6c031073106c636690ee833b18b424f844682a30fbc965414f8e0e19da00fc14f02a203fc00f8bc0831747ec04241558a321afc27a415384961e5a0a2c58f0d3616ca093c58f0d3616d2092c4eb1eed04262df92b080ef093c2619020803f15c41878155029e05140a8830902a609ac084807701da03ac53f8a65024a2aac39881c90832049c0c585e3003e2ac434782c10e021c445578883110e3f8c28c829510e6210c3e186f70c1e130c31b85970d6a2ab200fc18b0bc6049c0a8810900ee03b40aa814f01d629940928aab08321cc447788ed028a0c240ce801f253e211c3a385190a2a2abc55287010e061b3c324401f821201dc07680eb033a062c093815102aa053c532812515561064398826b0ae20c3c0a283090626165c00f87150e022abc28c8295103621cc37b86370d6a2ab42cd81831525007e2cb819d02a205540a78a6508320724398815314fe15c418786b3155a093c2cc8a9f036205440aa814f14ca054c00f8a7e836305440aa814f14ca054c53f81450ae603643b487670e8a207404285170a2a00e455090791549062e0c58151021201dc076814f01d60c243818aaf024a2aac1898ab6833b05440a788ef02a629fc47684b709862a9c3848aac8317049c0a8810900ee03b40aa814f01d629940928aab0832072439888ef02a629fc476826b028a18dc0c58aaf0a320a5437b887b0e8e12f425b84c3154a2a9c55686550e122a64558824722f5062e31b812702a2042403b80ed02aa053c0758a65024a2aac20c873102a629fc0a2818b0ca2196c5568aa5049e130c28a881d0e861a642cb873883170c24380812702a2042403b80ed02aa053c0758a65024a2aac0e4873102a629fc13581450ae60c4c1808a99051e091c0c58ab124ea0b042e682f921761d5c44587110bd22a5c0d8805f203200e41de8199154200fc581418b82a2053c54c83090e0218940aa8a65083223bc0a98a7f11da15b40a283010e521b3c334858d0c92193455280b5155a145404f8b5d0c1a2ef2093c10900ee03b40a8814f01d623bc0a98a7f11da15b418483010a5614bc27384e50a5a2a9c5588aa3024e1ca439386810cfe1bd454d85cd0b1a1b9c38186570cb22a9454c80b503da027c0f18bb2824f0544084807701d603b40a788ef11da0c240938295051e2abc54c87030cb2192a093c0770212)))) (q (q (ReplayFast.packedGroup 6 0x16e43458b531cde0cdc22480ad08c6190c73a884f10a23e8c3d2843503ca11e49204b5395ee39dc2bf931702ae086c18381810b721a2c70c8c51055a087473d8e6d0402000c1ab9315016611245a98326a62f15fc12c825d0b714c560ab821d15ee39dc73d85890afe096c056821b140a0c1c22781811cea16e422184c9246a1ac257bcaf706964c4e73893118b2e38640c28c5106b205ec4a8530f936626ec19e89c095ef2bdc980530d855e086a97cc33720ab13141454af796ee39ec5e781571cda3864001857f069a11e42a384a11cea2bdc73792f3066d2bde100844f15ee10d25bbd2f920aa39dc5bb8e7aa61739c4984c01b1a612dde2b7856b179e3864003858516ee39cc983839706962b2c1d88e7119be065c737819106aa25d2983c0030afe106c20f83d907b60cd47388e791cde18341aa8a0e96ef38640ab8e6d0402000c2bf85c1106615dc41687410fa220c45bb841b083e0cd473783a3064a05742ce8a2496ef3864001857f06964c0c73890a91cde0cd41db8cdf032e2ddc982c19112e94be60ab8e6d1c3239ec1008003000e161420e842308560e5c73985c1207a06340c8805719bd415682a836d2601415682a856f2252107c1a58e7125f24c0e001857f000e16141ce83351cde0e5c97e51298afe44a297ec3a31ce5415673d9055073a4bf4980cbd71ce14bf6001857f06da4b8424f833508f239d45738e6ea0ab39ec82a86a3260239c41b6834b0836107c97e53019cf6415435181571cda3864100857f0b0a4be497e8423083616dc98089b3138e26ec19e89c10cf2273430185e71cf14c060ab821b25ff0c1c0c052fd82ae39b470c8e7b040226dc512821b05560abc4bc92f58bb228a282ace1902ae39b4100857f25ea39c497c85b30b6a0d441b8816720aa39ba97cc0070b0a184420f84251cf20e5c50c83c91ce54bd62bf836d22ae16ca975c0fb0a8a0402573c1571cda2b9c70c52e9876a0cd2973cecd034239ba945c9a712da17644d5507d889e41f2760c1a11d8142360898b32952f0b1454b50278a7642322b6c5210ad92a4e3958a92908b17344224f638b1e3d8a5dec58f251519662058658841b00dc8134171806e2ef20b7c17102de0832550c4d515414b5e08980faa5ab096c10d52d389fe0e6a7b3c31b1ecd4b460188aa2a59f0a941414aa9889e080432184351552079295fc01318e93ef61f38437086a136c23c8fbd25954ad61a88faaa0cb0c74832510387d20d2a3cbc0350f2d3d8e31192b48faf17141e4857720b61f5c88183231ec54ae61aa8f1ea563007473652ab86aa11fc7d550278b9a409a5dec5cd17794a9e3d98276a54313143435293884a4a3e0ed861ca517188c34d865ca50313b477443419052416c7b683409e8313bc7a052778b8e3e42937c1d9012941de2a487228fcf13b43fe87e720ed494e215837ea48b094c11c524385c21ca27ddc5c71f75458e2249162829f170c0a7523f9a42004c61e4fad88a20e5c1cd839d09b63eb291cc0191a253eb67d692cea467004c62852319cfe170c73c52279dd2170c771484d898621321c7c7e5071d488e401848a9f7713ac7dd91ac8f1f171c275878ea443004c6324ea389da3a8a90fc1d51661174e2e9815a97332e6434a52198a921c9a7d3c5c71f112c065808bb68f731ee424543959f4e0e52909c3e920393e567ca8682a41f1a6c0a285b903b6445205ac11f0169481e226844b0f89053e7c88857029d431e86384eb25ad479631191e4a3ff09c40f451fb9f9247b609891e98e92222a8f3c0191a1d479634d8662a3bf1a6c34151d389e20e328e6c01518dd472e2388662a3670db430e518d85aa1ca28bfc25d246d2cd62e68b349547172c551517b84e23e628b5c2711c71458e0fa86649cab080c72a514d89560d3a8a5c57b09561a1a185c30b10c9448e16f860124b9444e24f834ca1e7006469750db88f24a8286ccd4d214b004c6374b87875a06445c350998d2e1f6e3ed836297030e945c0507d88aa36ca70dc5c11c3541e61f983e1051541c62e0912c87170e8c3e887e507160c92836cd3107ea39e2828c2ff032941262e283cf1ef94106252903987e24072813c5090731408e28686e6a04306441d68107008a0ca25adcd730c1a35c259acb3509fa2d6a59ac39b166a0e62688c1ab0c0d2b166d380191a211e5e3cb8ac496bf1ff43e98b5ea02709c476e4ffd8b7a0eb40c8918c9fb339dc2c78e7a9f2b1a1c16d925c958b4a041f48ac49ed714343744f1784ae1ad25bac93516ea18543104e1f8b82345a5e0cbc11065386e2de8ee29afb11448d84d798a6613a268cc57320ce036268bc4ed0aee3df47d183431f8d2006400845697032e047ca474f8e9a1e32022c74f0089342638a86e896ef06445bb4bfd8322409a556c3ad20951cf62df873d15592fee00e8e1e97b311445ec4bf988a2113c6ec480b901621ea5f8c1d71ffd2fbe0ff8cc897db2d240be879510912f7610081ff1b6d2f6e0c88cde97b3113c6db4bd7802e31425e0c741176d2ef6284839a976f07fc0ae4bb384a208625d8c0790a8a143a5d7c6ed22c52eae24b8824973f0d5464045d1889e08042e84b8b86aa31225c4ce3f02e6386a573c44f15cd2e1e2bb882d10521f444188f8d16ee0c922e9c5d30bbd2e0678b832896f7073c1444b798b7a3b625bbd1df0bbd) (q (ReplayFast.packedGroup 6 0x38642df87d71cde11b47c18d9a8faf16fc5b547d3843e1e4e14282d301f91b0e0ab8e6d000e099c13884e582023792225c5c11f210d6e23c839d04d62f3c0ab8e6d1c3216242bf80070b0a1fdc3b08e7506b607d40ff8d9b030e39bc82184490cc613242258b1f1ce60ee42c284250836180c1a58e790fae39c2225c4c90a9219e41458b0909590d6e0ab8e6d073a1fdc3b08e7508f209ac001857f000e16141ad8e6f030e0cdc6cd8449086a1fcc3fe875b0f4a02940f3810504ce04046f2827101d639fc8b489c286b7001c2c2835b106617042de8e731cf20e6c1f383ef26150d6e3fb839d0ec239d40ab8e6d08f2386482190a31b36112c5e68bd10e821e940af815d03ce07940df8291057608fc17c87c10ed61dd43c987d306b6059c1ce8e1909ca1b0c3e5c17b18a11b0e0b38bcf0afe39dc0be85b706ae109473884a7051513962bf8495099239c42dc90a91ced0d6e5e88bcd0576407c3a187bb0f561ef43da8267089609ac31b85890b0a1f2c3e787d110a61fe42bb84390d8639fc13b86e909ca1c1411892070ce60d6c34c47d39366283440b8901014e035c46a476184d6055c7368e190b1215fc2229085089211846cd8e6f03fe0ca482987d302ce1d840518c5102f600ac73b89b30caa16e23fbc479073a2f3c21184c705161fdc224832b1cde0ca43e787f9086a127473a47f78b12111473a80070b0a2f3c802839b1ce6108c263828b0a9611e41ce83bd0b8219146f280fd009a01cc698801b094e39c2322cfc70fee2bba2f6c11301f909ae5e781571cda38642c480030afe001c2c28e7b16ee213c2f68479098e19147378b531cea208419c925504d63e1c3d18fa30872490473984eb1f8e39fc6f2921505161524374827b0e05485690a86dea4834954802839a84d709ac5e785ed109e000c3228e6f0afe208419c9255098e2ddc0ab8e6d1c3239ec10085890b0a099c92089c3262a295437386391cfe294c35d825d14ae19e43585315855e0a2c37e92478a921ba2920c267179e17b442780030c8a39bc2bf8821067249545a98e75098e2ddc2c480070b0a0a2c802854907361ba473984eb1cfd48562a4828aa19b099c2c485850dd64332135cbcf0bda213c00186451cde15fc410833924aa055c7368b531cea11e473d8e190b12161421a826b147a1ff437587a51f0e099c866c6bf0dce39fa410cb531cea191473785ed08f2213c224832b086a20843f94b538c8a39bc2f6884f02ae39b470c8e7b04022f3c2c480030afe001c2c28aa9065610ec2318399200a087473989bb13860e0c4db4aa9867249542224645909e17b4263847906a22ddc73d8bcf0b124a1473a864508921114428c53f0515191670c81571cda39ec42783510bda11e49428e7504020c9c3e987cf0e821e9441a815f0c8a2aa47c385ed08761bac0ab8e6d1c3239ec10085890b0a099c3738e7f0d7e270c428821c955317b44278bcf0b12111492a85dd1435214613381571cda16240038585015e10ec08086e7242917b642783511c3239ec0ab8e6d040217b473788511cea113c7d583270fa61f3c3d287f9106a2aa4321485182ae214410e8b77179e1624221844708be02b41458af78a8a0312428ce190bda39bc427835116ee39ec0ab8e6d04022f3c2c489c110a2112426683270fa61f3c3d287f9106a190c3458aa91cea111c1458543139a1a0c3358e7c955338640ab8e6d0402162455481e50cde39f2428c1571cda38641008589088626f42278e748bdb055c7368e191cf608042c48851088639d42f6821d1b36114c4de45ed90a22bdc0ab8e6d0b12110c73a884f16ee386473d8201179e000c2c28b53138202e405b84d505163fdc2a18545203a26ec4e68e7108fe39f4065868304460df47c485ab0bda180c73c4b5390a22bdc2c4844302ae4334001857f0672213c5bb8bcf02ae39b470c8589000e161415582ad055e0a8c05984d50516150c2a286e101f639fc2898de5076a09c466f819112e52bde2c484431cea055c7368e191cf60804003858516a62bdc4e18ae704360ab415782a302021b9c4f992159bca09c473f4af788662bda5a9c1571cda386473d8201137a2d4c866cae704352d4e00382ad0546040490a8de495ef055c7368e191cf6080400389c115ce086c15682a3121604044f880eb1bc92b9e128825b018d243e66f8e19032e06444c14851909e13345bb8bcf0516213c19581571cda386473d820110421e6c4288223000e161406580c70a9e15145ea89bb0736270c4db83831ce520862248e191cf6055c73682010006001c7c6882102be19140c685dd032226dc66f821d015e016a428c1571cda43b470c484f96ee386473d81571cda08045e78589000615fc57b8e77109e26cc628890f069a2704738930f06ae39bc19b844910a239d423f8e7d15ce4094344868304461a2c8664ae78afe000c19b84d1099e29ac06385b303b6094c0c0490f909e2ddc0ab8e6d1c3239ec1008bcf0b12000c2bf8bd71ce20d2c2a392f91cde243c4de844f08aa39d46cd8445091a3fdc05c490f979e2ddc5eb8e71248e0d2a428c447121e1504145484f8afe000c5e78b77109e39c41a6834b0a8e4be4737847902ae2bdc73b931704360c1c73d81810b721324358849f15ce39d2427c15715ee39dc98b821b060e087470c8e7b1cda0804001857f0302) (ReplayFast.packedGroup 6 0x17470c81571cda0cfc6cd81ff138607a45108449000e16141cc8e7322d2099c7d28e7508c20e1a19fc1e9144201740038585073239cc225826a80bb001c2c281e9073239cc001857f067239bc1d18e19000607a42bf83391cde162402e826b0cc607d432e86eb088a39d40038585073239cc50d8a2108a213b46cd8de50b8217840c6819111de337a02ec1e904d6055c73680030afe0cfc1a88341067239bc35e81f50ca21cec5108a29064a433402e473b800607a42bf8341067239bc003858507324bf235ec5890682000c0f4857f067239bc0038585073239cc1358665074616241a084451cea000c0f4857f067239bc0038585073239cc50d8a2108a213b46cd86bd1bc90d06003858503d20e64739826b0c6e055c7368e190892193c32a8341144228a44db851903fe07dc0fc8d9b08da11947378e75208613ac27686f710ee21ec3b38775021a240c054881511b10d0613586550c9e001c2c281e9073239cc1a08d9b089711b41c3c3a31cdd0d060ab8e6d1c3207fc4e189cb219a079c39d879a867f001c2c281e9073239cc001857f066a39bc19f8e7507461d8219fc33f08f2000c0f4857f066a39bc34580070b0a0e64739826b02ae39b42c483411cfa0e1c27584ed1cfe37942258435089211446cd879d10430e8c35e479d8cca1b7c37381f50e0a099c339879d03cd1af61358e190ca2477466f819125b1112e003858503d20e6473987f908950e1e00181e90afe0cd4737835b800e16141cc8e73074628821a0c00303d215fc19a8e6f04d61a6c73b8341141a0d548d38e70868309ac34d8e77067e19e470c800303d215fc19a8e6f000e16141cc8e730b1213ac2768e7f1bca1b7c32786510b822b7c5c38d9b23ba337a19fc00303d215fc19a8e6f000e16141cc8e7304d61624223834d1cea39c419f8e7d0d3639dc1aa8a0d141227fc219838706810cfe23f8a471412287c191838720b507a65e78589073a0d6c2238e7503d239f435e8e73104221bc427828b0846106c9708e7108fe28bc19f8a0890df1af4739835b0b12111c73a81e902ae39b400385850196031412a823905b60b3c08186e91bca39fc276827113e5213e2a78141203a34c473883cb08fe28ba410c26b02ae1f5c42788211ced1af61ad81e9073a09ac35e886f0d4e20862bf8821018e48940708b098b722bbe2d9890f83b60602437c0070b0a0e6c96e835b0b12111c73a81e91cfa2f3c0ab890f0516153c1f283eb019603147388e7904aa11fc11c8a4f059e1c1c43746bd800e16141cd92dd06b616242238e7503d239f40ab839d04d62f3c73b86bd109e243c145854f07ca0fac06580c51ce239e4111825508fe08e40a782cf10df1ba473f484f904248941a6931290431b1c13581571cda16242bf822303ca1e8c3e888210cba198c12882af043208e406f82d901892086135844908ce208235ec6bd0faf1aac26b879f818e0314362c2d904711af6145919d0a9e032a0f4c58906b609ac5e780070b0a07a4341869d0d7a39cc96e839b05160fb41f2930a8d7b16241ad81e90d12088c0ab8e6d0b0a1af437482671f011af6135858906b607a4341869b0d7a111c73a8e191cfe13ac52a86512456270c4c28159071306144b041e98d7a16241ad84471cea0e745e780070b0a1c140f4890f1ce61e7c73f86c509d6171c4378a470fca0e241e1901d1ce20f2419e8e79141a1c74808479f84d62f3c38a87171cf20a2c211842508364b840a28e711cee0f243068a328d8b13ac2e386c483d30d6c2c4826b0d3a1a1c0ab8e6d0fae088c36381e50f42213c73f81e921361b0a363c26b02ae39b470c85890afe07d40ff866308d6366a0f4c35b0b1209ac34e868704461c1435e81571cda07a43cf87a11f7e213c73f85bf0d8d213e38a8f791cf11f5e35e858906b6111c73a826b179e15fc0ab8a4d14aa10cc5218aef13f61f5c73f8717109e0a2c34e846b0cbe1a1c1518bb2909f2934211841b25c2284c4278a3695df1af452a858906b6111c73a826b179e15fc003858502ae099c3738e7f0d8613ac40b8e730d3a243e96e902507351af61ad826b179e055c73685890afe001c2c286eb0d7a099c86686e7148e39fc36182710d76379452b81030e7e154440b869d0516108c20d92e1141a28c4427c33d1ce1205e32f865d0d0e0ab412880af04311af6375858906b6111c73a839d04d62f3c0038585102e27c437389f3086639fc27584ef0d721af44f78e731bca27f496e839b02061cfc170902524ba17dc2339287099a05147378e71234239da40bc6eb0fae39fc40b85890b0a1b7c16a835b088e39d4135857f02ae213c487823904a2095c32f490f85aa09ac2c4857f02ae032c0638551121e197c32e82a304b602b410c490f9cfa2f3c001857f000e135c131828b0d66108c212842725c216dc738924f08fe014c487484f8dd61f5c73f85890b0a1b7c1ad839d04d62f3c00387150e2e39e442786870d3a0a2c96e92e11ce64464738484f84d6055c73685890afe088c119867b03d2197c32e87a30546086422487d108da20861948e6e902f16242c286df05aa0d6c135857f02ae0a9c14180ef018a032c12a8575047219ec32f865d015a17fa3ebc35b02ae001c35b821f0fae03f415387f7850a0b3c06547d782ae1adc2c4826b0afe0b4c14282a30cca11240ab8e6d04d6))) (q (q (ReplayFast.packedGroup 6 0x8622d2caa9066d11f670c8e7700ba05e423c81e909b610e43f98f8d070f1f2c0ae417986822f3c39d81791ce24b84145417982f21cec0ab8e6d0b12110c73a834103d2017426d826b179e0e1c23e8e7d08fe10e43fa87fd10a61e940f381e504461d7c065447d8d362ef434186d10516142c1ed8f94870f0cec0bc873b06822f3c001857f1cee4c44808841d06720dd20bcd01d1ce21cec2c484431cea0d0402e84db04d62f3c001857f000e16140bc843908fe39f41c3901106720e5c1bc869b177a142c3688682870f16242218e75203a39c402e84db02f210e423f8e7d070e07a4135857f261e4c4412d8e770d3611ee0a2890f0b7105e680e8e710e76055c7368589088639d40f4826b0fea1fcc3fe882710a63db43d281e703ca088c15d80cb0ebe19a4343868b0d3639dc3b0847b08fa4c4470c8341179a2f445e780030afe001c2c283512022169419c839702f239bc739823121521eb494847618b12407473887f510a607a40ab8e6d0ffa1e940f381e50446032c3af826b0d0e1a6c73b87f91f221cec1a08bcf000e1614517931120220e5c50f83851ce51d7e2c484431cea0174135857f1cfa11fc3af87050e7e19cc36891488ebf07a44e0826704d616242c28a4f0cda292c3288a4d0dc21aec73f473b82ae39b42c484431cea07a402e84db0a82151480e8e710ebe39f423f873b01951d7e02e8541203a39c42a1856b0b120d0413586830d3639dc1be9310870f017457b83868e7710e41118f9a870f000c1c380b30b12110c73a8761068209ac5e7857f000e161414592e11ce21d7c328873b0f3e0e5c80884250f391e7e2bf841d083e1e762d986c68e77017439d850c8ebf2f3c1a0805d00060e1c059828b0b12110c2bf80070b0a1d7c8088429083a0ce41cb8e6f1ce614341d181130f1728a496c87898bb228923afc57f0b1209ac32e92e11ce20e1c2218e75030e39bc1358c5126220d5c73b8a090d3611fc73e43878b12110c73a87610ebe055c1a08bcf000615fc00385851b36086496f82ad0f120e1c808828b066e109c20d8e6f00a63eb41df4387800615fc19c83871cde11444bf478995ee01723b0c34103d201741358bcf0b12000c2bf8665016e26f44658d9b08a2027473788f9066e0ce415a9011023a1404380475f8b1209ac2bf86bd0cc61d7612b80c68d7b0944063434184d616242bf81570d7a19741a08663055e0864128825b018e1d7473a85890afe09ac35e86630682055c32e82af0432366c00184c7066e4c5c6288e6f1cee0d742288a048ebb16242bf826b0d7a198c1a081570cba0abc10c8443091a131c73893170d8f4c4473b43418b122b2435e81e900ba136c70c857f1cea0d0423c84c708721fcc7c6815d02ce16e43e58e76868309ac2bf80030b120d0410a86bd0cba15a402e86c70d061b4428780df01661cee07880c48d8f055c06f879e8d7b09ac272c1570897132434e87d68683434c33141e984d6055c7368e19000607d40ff8d9b03d21b1c23590d283d3139435e844b1cde07a402e84db179e001c2c2873b0a0a39d4145834108922a7421b83db0ff248c47c8434182ae39b470c81e903fe366c0fa826b0b12000c2bf83408e7713940f48e1902ae39b40ff8d9b03ea01741358589000615fc1a084650a1d139635e81e91cfe01740ab8e6d0ad214fc2a084e509fe40746f2821f1ce209c44f889e9067a27b235ec6bd03d238640ab8e6d03fe366c02e826b0e761194285473b83d239fc73985c71c32112c73781571cda07fc6cd81f500ba136c39d85108d7b07a473f8e730b8e38642258e6f02ae39b40ff8d9b03ea017426d85890a7e1af422185130e7720b48ee87e119be1b0e1d2838c8d7b017470c81571cda07fc6cd84db04d611242328fa11ce9139602e853f0a8240742b583770897055c73681e91c3207fc6cd81f504d61624001857f08da0d06332909b017107a670c81571cda07fc6cd81f500ba136c1358bcf0b12000c2bf833f0cc602dc26b81e91cde0cdc19c839d202213f47c28e7283d309ac2c4857f03ea38640ab8e6d03fe366c19f86650cc6000c05b84d70df2017405c8bcf000e0d0408f835b1ce6211427e8e7503d20a2a1adc78900b907a62b5805d179e001c2c284310a1a0ecc59a81e9072d0d06190826b0b1215fc0fa8e1902ae39b40ff8d9b067e1994331805d0a12477473983bf10410cfe02e84db04d61124236846508d639bc73a84371f5e1fcc7b6832706a201745e7800707460eb49818e7319be150459a828b03d339c41ee930880bb09ac003858503d20e64739805d08920cfc6cd846d155e39ba19fc1571cda38642c4858503fe0d0473f835b0ebe1e8c19f92bd0dd10cfe1ad875d0f160d0473f8e1902ae39b40ff833f00ba001c2c281e9073239cc1358bcf000615fc225826722d226dc1c183a31376057c737854d0bb60cd49718429138d112e1ad875f0f4638640ab92b71cd90d6e70c81571cda07fc02e8449014a0d6c7c78e1902ae39b40ff810503d2057c1c3ce190006001c0c6805b17b50d6e082833f000e099c07584e4868338640ab8e6d03fe017422483410eba1e84052838703cd0d06003858503d20e6493b8e72867f0174224826b02ae39b470c833f1b3607fc1a08e7f06b639bc2308e75086e3e943f991f30d850d6e0f4835a870f0414361434184d6) (ReplayFast.packedGroup 6 0x381e2768f969c0b0f244354def89d60e326f6c03524fd37ae2e390b49bd311b419c4a9181362a425cac15720510c4e2e08fda861f05ac0ae43098c4e110a180c31306020c3c1848b94960307fc5804b29889e2ca26f1c37d066d37862cd88189bbf03f41414ac195822b0a2f9c6850be616ca5e9c1810b6d028e31580a2972b2f4c00a8b9499c7037c23580b297eb11a41454beb8c5e07ba5f4c5910b712f8e26790d28d9b11b42c986cc819313440644bd1899e110a143c2a9050d2f3e26584d108852efe0ec8096977734e469e83c91a6d088616b82d105fa0bec11082190c5207ca5dcc2d9018d2ed629c872b0392179c7f44b818d0e1c925bdc6d30e7d082e11e81e3041521fe29a86bb0e1e21fc37b4b7788e244942394759897e00a42cf875901052dae5b58e0d1e823cea5b5cb6b1e8e13c47074b6b89da13ac70a4b59863a41122b2c3830a2e206c1ebc81109e90d8e19e836285ef0cf41eb42eb8aca0bdc175855d0bce183c8d2871082fb05f43cac79510c92d4e46888d300152c661588192961b0b5c5bd4ae1884e0eea564c1d50325202e40586f6924f2494493800a9553013408f4a9d97962eec0ff8be290df109c02683bc90a31c9c34141e9885a07a2427c84f17d22ee422a8bf4909f213c5da845317d5213e2278451177d208615690968feb0b2409747f384a22c323eac11f01611f3631481f08f9716441b885b68f5b150c14547a38f461eb427684ef1e5d1eb679984f11e511e8e7058e0709d638123cfc79f1bc637842758dde8f3f397427884ef1cb51e7697984008f373a2c1d68ce28ec33ad46f684f11d411d7e3af8ea71bd613c474f475f8ebe13bc2758de88ebf3a8c6f7475b8c6a1112363c3910a21173e2e78e8d1d26114c6ce45cf8b9e457c6d045cf88aa114475244f984b6030a23ec0fb05b207ca19fc28f067d0e16216861e868b18bc0f9433f848a1eea135c0a7023907a60ee809282f30b5c0e8828882ef125407180c2814b131458f40a38b922c6202ec26b00ba136c0bc8449068a028c73780a502ee0f0c20e841f028a39dc9838e7320d20e8c2e092b30f9905de0bb8e19014639bc1a2856f0ad605e422481e9179e001c2c2839715960e7466f8329032240ea0bbc26b02f205dc32a80a503d2055c73685891ce60e143438223067e3e9c73f433f82ae05dc0bc826b0caa02942c483850d0e094419f846525be366c2bf865b102e39cc0518e6f089207a402e84db0006001c28388251bca39e45c085c519be47847b8433f81460d142b7856b00ba05e419f8470870b028c1a2856b00ba05e421d833f16e105de0518e6f068a15ac02e8179089207a4003858502ee0e14738847d261e10ec73a8b71153a0cfe19f850a88fb05dc0f480a31cde0d142b7856b179e001c2c29011072e4bf44db4385814a028c737834502f21124970849f069611e495a8e7482ef029470c80a31cde0d140bc844903d209ac20e841f136605144e38e7706aa1674738815d25c2127c3a08b5f1ce902960518e6f068a05e40f4826b0afe02949708e7102ee107420d841f070a26dc4d989c706aa39dc2d9864f070f175c4e54385868a05dc1358179014a4b8473886550f3d05de1a280a525c239c40518e6f0ade15ac0bc844903d209ac5e78e1902ee0e74808842520a64c3c0b38655228e1b1a0bbc179014639bc22480070b0a0e5c5578e72814b028c73783450ade15ac02e81790892001c2c28479087612b473a8b7120860cfc1ce8b590a15028e1a2856f0ad605e4135800308da11843778385221212b40bc826b08c20d14001846d0892055c73681e900ba136c73a8fa51b3610dc3fe87a503ca0aec70c87f30eb6029414980a304823e345e68bd10afe19a411887ab0f7605dc73b8371066a10940a2417782ee05721c2c1e902ae39b40bc826b08c239d42368d9b00ba136c22484370ffa1e940f282230fe61d6c05180cd018d0d160bc844903d2017426d826b179e0d041a28545070a39bc23684611b3639d421b87f30eb6028c06680c4870b0d140bc844903d2017426d8e19070e39d41c28437031a4b021c3cbcf00ba05e41a083450a82407473881571cda13e427d8e7f043e379413889f1068627b21c2c32100ba15042b481790892136c00385851cea11c47d7833f153a0e742898e7311de0d6e1d28cde868b01740bc844903d2136c1358bcd17a22f3c0ab8e6d1c324b8c1458e6f08d611749438d9b1cea39c421b8fa50fe61ff43ad8f8d1eda1e9405180a502be057419381e504820a4c0df835506ae2b821a0c4c510a105e602e8bcf068205e429f828b00ba136c0bc847906b639d421c87f31f1a0d1429f834103d209ac70c857f070a05740b385b90b6e1a6c20f834b09590e1602e84db02f211e41ad8e7508721fcc7b68345179e001c2c2835124aa10741b883971cde3f4c739435b80ba05e429f8341179e001c2c2835b05160e1492a85ce870b38642bf8bcf02f207a40ab8e6d00ba0d6c2828de5000e211473f827103ce1e6c7c6815d02ce1e841a0853f05160d142db8f910c2248c21adce730afe000c2c48bcf02f216941ad8e6e868b15fc0018589179e05e423e8e750b4a39bc73b8479070e1e1c3c68f8d0faa1f441a284a11ce10d16003858506aa42a44148345073a0f0c1c283971ce50e1e70c8e7703d20e1a39dc65d055e)) (q (ReplayFast.packedGroup 6 0x30f40ac897103c64e3e629816d19014dbe35586a926fa4e440ab826104ba095c182811d26de240447c88f111f623f447a802b03c6056461f536f82961aac354937d2722098412e825704c608ec9b7938f013602744d78945137626c44d9896f137a06fc15d84c10812193c4e5872d0a4e1f129c8c42b06fa4cd4145538fa266363c9c78945136600ac6135133800615fc899538fa71e4e34806806901854e3e0ab938f02b225c44b9897502c2078c0158c52a71f055c4a4894d03c636aa9c6c94102b225b29c5c9490056274a9b5d36b05154df634f86ab04ae098c9be834b0186031c9c4c54b09594e1e4be833d13054e164ba809f02b2363a9c1c90112160cf44825381813e026c483537f8526039c957537d8d521aac0038585061a0bf4215828b012a0df480e854b0a9201e493881aca6f700e40c99097118e010445f537980da40329bbc28b06ea4cd4238537591860584464537381de030a9b8d36d05154dbe149829d05322d329b6c0c726d7152c061534b82ae094c9a5536983b6132c12f828b0c22060a922c157248947a609691e90e1d4d9e39881c70f754d9629b853d149d4d8e31e82490d294d860ab80a704314d7e1679186a6bb001c0ab821f05a241129adca9f0c054cfe2c4933ea6b3162422f8442a6af006402e5355869a12547a35353a1c608840d653518b0a4d3e0ab80c52312032c304934d84aa4d2e16d8238a6930174003899d00f206846aa5347839a06aa9a2c49526794d0e02e9341802a31da99fc4cd098e110a99ec34d0696151c99dc3df05154ce600e805ca313055c062918901954cde2c484430a7e111299ac589093240742a08446a667009c01289b3128a4cc62d88184a65f162c001800700aa02a4089900ea65b06144a2532b8142027c45f53298006001c2c283b3072e4c9e2108054a5f34be44b7532594be290c31e89ca8e7716242bf8157043a096c39d53238006001c4f980e9124d4c862bf8423084a16ca577c1850afe135412f8aee9b1f362c6c78c231b2a0d740b98950a63f0de498e93211882310c1aa931ea6434c740b98e1d06ba4c7e508859b141d4c764b189650b32254298dc8e711aa230c2cf8c490052223298cc0030b1215fc0ab8b31032a02c418282b3030222ec509865f1396259c0148c4ca62b28d419e8a1097732ee40a1531385520a12988d0d511e94c1e4fe85f113293936251873e9c9339347248e6108aa364a981c5dd12dd2bf657e810ca5fb17dc92e4cc7840e331a96cc191074e4b6297cc97f014223d2979c20702ae3b0a977c1571b5541f683e8ecb08a636b25eccbd91d9d4b9615281929e3b074c0c04dd98132038a6e1cdc303fe081c78e4dc39bb208046e152e38b2e0612968c2b32583075c0ca52bd8006001c152819700aa07540ca52b780aa065a95ac40707060f52959c1cb035947ce2c480030afe199405c8da69bbb47cc6ee52818dea181a93fd2811ddd49566fb84eb1bf133ae57e8a668fa7001c0ab82a30fa5335e92a8cea99ab33541d18cd6999747cc665527793d628ac35d8cf9032238e2935d24112e549561d18ceea49f039c17c8775021949064fd85dd13d548c609980faa43f00745b5521593f627e431c89eea40f241c1918902a3e7064466651e18bb629428d2ca1b013a23628c2c03b007a25e28afc1d71661200629584330962200440e514983ae064a892c52d080e159288cc003000e015490f805aa1c7055c183830d0431435648a85dd1205434e169916ea19b1254943834d09a613540c2893f216a48941a684d5118e134c4c4824f203a4a1c4bf84af0ad215bc0ab8251018a0b6411c8669219a226c01280d90ed6218c97788ff131618dc98650cd8006055c0358143012a02441838b5d043142d60c2893f118e26244bf8589000615fc0ab896f0cc602dc31e809f189a36640bd8dd8978b3174652822b19012e3e2cb8b91178a05cc5c750a9849a166c34b509d8392020a848c06b012941e60088463060140ee81d901c9f9b00240038fcc9c17031406584d11c15415609980c4a08b03f41538284a08740ac8e084a115ae40ee2a092e10515342615a811c989b321461f8c4d0406308a642cd09190a081c6144d09840207fc6174ca3994631241008c808c5718ac2e48d08a04b304c0168c04a023106c1b88334a00b151c19a841b1f0540065b684469fd313142564fdb8a9e01ac2108fc782860bfc04a4fbf89d63df27dac5bf0b823ba27d6c8c9103226a27d3c0a5073201340594f9b803a00646a44f8f8b9a1e5a180c30108853e1e20e8429126928064ff8a010b1916962bd91c109422a62180c3010b492c361808b0c9f070c0497c4bf586022fd27c0c30120a905e61808178814b0c040524b1f86022c7a3d6c3010f590d0618083408fe70c043f9479d86021e727a3c30120f12cd61808b34908b0c044224acb86022b2a7a0c30125a12a8e1808aa29e770c049714f33860249aa794c30124a93ad6180924e94ff0c0453f430386020c0a753c3011f693a9618090e29d470c0486a4e9f86024272749c30121213a3618090109d170c048024e5d8602400272dc30120490c5e180831685170c04145428986020a22558c44f15612a66180901d0a824b8454c828a868b08d41a24151806a054270ac04f25c9383e019813b230938360628e0b84aa038a3a7c74f0085) (ReplayFast.packedGroup 6 0x3a160ab802b004a1e6c5c485390a5a3654215938b142a28340f186f113d1365645088bd116a078c37888a29713280c21588ac8f372e240b5817b1d0905d62ae855b0aaa14a4001800702ae233446588c311b614e429688eb11c61c9437886d10d6e2d4c47481e305760a3c61f86f7171221f40ba90ba81a7098c182830d01a636543cd4fd5805223526cac26301a6494c446880b11b20984461825d1196095c466869f0d521aac2c4857f02b236543328fd5069623540149395272d3656130826301a6230c12e88cb24a6223440588d904ae233434f86a90d56000c32780b71b2a4dde6188c3e9b2b00a446a842326e12a6e6c581731b29202e1318261118609744658003000e0c14186839d1016193c05b88dd26f60654463805702b2425c9958cc090170c1418688e90bba1e6e0ca88c681a7494c35486ab04c20974131823b060a0c3440580d3128a256444b840d0f36064c49f829703822a6c4aa803f26ee193c9d3c5dd12cd4dde4a28003016e256c84b84bd013e14744788ba110e92a6e211828b06fe0df4195901d12b63ca42a58549097a258448c89690a2a2a6a3cdc26101a6494c12b880b0d521aac131879b26ee25523cdc003000e0c14186839d2741034e069880b24a61aa43558003000e097412b8263060a0c3417e802511421e6c9bb93a1832a015a9bbc42306fa4dac80e479b913e055c0c9889b02b22e240f188a305060a140b8879b1152108c1de479b913618840aac5db116d034e40592530d3e1aa435585890006001c2c2826104ba095c131823b060a0c3417e8a85013202dc058846d0c9e0dfc2b58423072e030c0ca80d300ae1d8c3ea92ed101e039407786e70e4a055461f920324ee1e6c4eb89bb03c627b293bc97924ee28a23cdc3830f35480e4ee89c303c627ca3cdc79b192e3c0e0b68c4482ab25644b3895512c225341c18154950b1a7c35486ab02ae098412e825704760c141868f030c9e2a144a4894512b630c404f8c28950b30fc5428c312406276404f8c2d02da308a542cc3f113e26ec63e89bd081a071461284bd013a036447c8769212e1d145424f038b12000c2bf80070b0a1994781846126ee108c2148397032a015c9cc8c3f274231f44db8ce118b14e8661889d5273727942eb89e0a733259c4aa85d712c53c0e0ab8f03129225146338c31a40608ac6188c4ea40730ec0ff8c249e0711c461f920306fa3c0c2b58c6318ae30ec6128c5b095a07fc23f89c0a40740748848fe5894e0a2a61fc1571fc9202e929869f0d52000c2bf815704c2097412b834b10160cdc236920313a625449b7805d178a3c0c0b68c3ea407480c0159385804e225a901c34b02ae01746338f0398fa3c0c61881ff129205b46164f03803a310a63ec9af128a2f14115816d189d202e1a592530d3e1aa40ab826104ba095c781880b270a480c4a48897004e2e2c5e28c7b03fe30c46124c7b98f60d5463e4c3183fe08ac6184bc582ae2f129c2c9af128a4dbc9d18b8b26e64e6462e537382da31541aa8c56a4074dbc9d18b8b03fe30b4837c16d18492e2e6218b8b1881202e354815704c2097412b89d312a226cc9b7880b13d2078c7f2d38f187d202e12e89b304c2254435486ab02ae0c1418682fd05060a14405864f140a06549c2480b8d6e03944d986370b1215fc3328a1308e20a6c2188507141a146440584f29e07052c929869f0d521aac31b800302ae098412e825704c608ec182830d05fa026405b80b10c9e4e447f2936f1e06274c4d98a13114a1cb40e2906f240627a2837c20903c64e3a781d36f0516000c05880b701320d2c2c4858509824e8c9b98f03023e00e49cd86e72742228c4f6840d20dd4e8602e939f187a05b461c539f84e231e2781c5890b0a044c0c98f030a021b9a9b9c0030162055c901d37305053f960a58157129225144ac895112ce225c26084090e5a0a6c01380db0eca1d9c7f2881d041614644a6920312c14e4600180b708ca0d2c9cf537d92b2254419e895ea6df009401588a4a4a71a7c35486ab0006098412e825704c60c1418682fd26de02dc058846508da193c929834b26fa4e449cfc56b095a031a9c8d2530b1216140ab80970226012c1418f030dce1eb4370537d800602c446688cb1186000c0038157069623549d193a103c6025c5a9811305054dbe35486ab0b12000c003858502ae098412e825704c60c1417e937d27220d2c899936f11aa233446588c3273e193c9d0828b2746078c5a98283050a45d427d93a58a921b7a9d1c157272e3c049c753a191d210b421388e50bae23629cfd39111aa4cdc46e828b085a109c47288d90b3a0c8c7478c8d02d6392a9b7c305061a06549b7539d897a1304502539b8682031a9b7d37d0d561aa49c8913306961a7c2c4858502ae098412e825704c60c1417e8f0326de0a0c8ba85072316193c36f854905161ca421680c302664034303536f85fa0c1412b825d04c21aa434f86ab26fa4e441a591331e0616242c2936f0a0e462c32786e69e07055c1428f03135e25144d9802b187a4e3c02e816d273308ac652538f82ae4e3a781c157272625244a8894d03c62e7e7808c7b173e31f2780cf0306b20d74780539782ae30fc71d83591c7d4e4e0ab939312e627444f48159005630fc9cacc4f045630ea9c9c15727264e2c01581e312ea05645c4539382ae))))) (q (q (q (ReplayFast.packedGroup 6 0x10b421389c70b6e0e5c19a89b70b3a32346488c9706464c3c1c189bd2376270a72bc26304ba054c4658e851366130412b89af080a0bcc11d889f1cae0714806805f25313a16131825d02a6095c4d7856f080a0bcc0698585061a0bf42158429113e271c0e28e57035a1a9430185970d5a19e40634e57913e26ec003899100ea05840328c108d4b0c3417e900d035a017c2f191f08d470bcc130825704c61bcc3528e8526ee1a8c89b805d02d6055c713822b003a395a9bbc42b04c6095c13082f30de615bc0698003000e055c18282fd0d5a1e6c7c381e3050a228c0128b529d0b1a94131825704c20bcc379856f01a6055c18282fd26d61ab43cd81e31d094dae2bf86110b6d3a160ab8e8500564dbc4f4842d126a0a12742c003000e055c46a8b5300520a14446842d12691a96131825704c20bcc379830d05fa06b4352805c9b2b00ac9b78997085a17ac5074ca991b600ac5014c839192009444e47919d5205ec71046f3919a4e2c012842b11411a969ba8161005600944cb842b1139054e12b8263018e055c0698c4d0d4a1bcc17980d304ae098c18682fd02a61e444d6855b03591bce12e8263000602dc2b7856b01a616242c2815704ae0c1417e86790d5a1ca4392913710fa12b480680c3026610ec14186f28d4b055c06986a50ade15ac17982fd033e058464186790d5a21f43944c8384ae054c4f3487d8b0a184430346a58d4a314a3c8c9e702ae0c1417e8c3f0d4a078c0b089fd135a0a0c80681330185054e069815705e6054c6518c3f0d4a05b461e46a598c2080461d41538e56034c0ab8c4d01320bcc12b826304760c3417e85970ab606b455f8153133a275c46d82c3037205840a58c5318c207f43c841538e560bcc069825704c60c142f885e71192264c4d382c7085a16ac44e89970e0613044d5829b02a5156e2c286110c050bce069815704c2097412b8263061a0bf44a282f30d4a1aa4356855b12b221dc2b5887d035a1ca44a089690be22afe6258abf1905156e35486a504c2034c2bf825704c6156c542c56f083a107c2db86ac8d4b0bcc12e8261128a098c46180d302ae095c11d8305061a1a94542855b0842107420f841b080a225c4a889630d3e313426081c90326026401c8314950b2a1435286a305e60974130894501a6000c2bf815704ae098c1868c4d018e02dc058867919520a2c04b84a5093601341be833508dd32a64b4815719462564001857f0b0a10b4213842b12c6180c19a834b12a2179c5c58c7b157f08046544a8584c2256435286a305e609744a280d3000615fc003858502ae095c131830d05fa313465180b7018e19e458580c30a960a2c2128429072e255419a834b12a211bc5c58c7b087608044b0838319350bce13082631186052c12e894504ae2524069823b060a0c3417e88770aae256454286690d462afc21584230852225c4aa896303921cc4585867912be12dc6ca894d03c60aec14782f29b2b055c14182850dba039435b912512c12c2e4b1889712b2001c2c2815712d2180c2f381ad128201d40328b0b1a592afe461855712b2052c4a480030afe055c1a589510982009c44b842d084e258c4aa83350e623c040f1894d05060a1407286b7224a258407c80c2950b098413188c310ee155c4ac856b0d5209744a282571292034c2bf830d05fa1ab443e81ad0e5225044b485f1150a16dc4a8842d27092a164a08959000e16140ab842b08460db444b8075072e01946ad8d3d0456361a43ec5971186052c4a4858502ae0c1417e85e30c22181c4b19129201a030c398842b0266225c14181c9253e2534421867690ef098c12b80c70d52098c12b936a8d53098c12b84c9018d155e210841d112e036e013895081a7098c06986ab04ae155c14580db04c2034c182830d083e106c0ca869f92aa0f364b185db127d036e069869f0d521aac001826104ba095c131823b060a0c3417e83cd0ab610142b58421083a107c06d936f018e030c4059377016e02c423284ad032a3d1c0a180ef2725202e9b78c3f1142274c4f081c509821674624815903fe25c455f83148abb07fc62443cd935e232c2ad8421083a107c9b789b3079a271a2adc28b0aaf153c06143cd8b3a2f120bacc4f18762e2c11589d281b7034c20d842104c6202c46c40d38d3e1aa435586370b1215fc130825d04ae098c11d82fd01a614a42aa8557051605d406d894512b214e4299852d12d2257c4b087250de21b4435b894d0cca259c147843b0dee12b443b91090ece11c404c80d681b71aac0698529051615742ad85550d3e18dc2c4857f04ba095c11d82fd01b626bc4dd85390a6614b44e689c113861c9437886d10d6e26c433289cb05760a5421d86f7095a21f41a590bb0856071444f40db85fa08ec131825704ba098431b86a90d3e034c0ba86ab0a520a2c1828e85079a14e406d43cd987e000c0ab89d703c64ddc4f680b1050603dc0778a310a6224b206dc6a904ae098434f80d30d5614a414582fd0476098c12e863702ea3a1461f85590aae001c2c28305061a14b49bd842b084636545428397038a026418a80db00721da40c987450106017c1e68065201a4e34622537b81a614b4299825704c21aa434f86ab0a520a2c17e823b04c6097431b81751d0a0d2c9bd939126ed4dee2c4857f13ba279c4ed8725095a1b44929c43b0cc9) (q (ReplayFast.packedGroup 6 0x7cc2bd85790afe43bc638873d18d619043468c77093e40741f38f94a1cb1cf4635857b0a0647020f9c59318ea30f42bd90e50402118c63393d503e631e2872cc27040e30f2415c11324391cf600e8c508933111c197c49905150ca6194859118e215fc2bc8ae318ea17042bd9121088a3f042248c27040e0cbc635849f18ee471c872432f8afe15e41948ae318ea15ec7e08c27088a0cbc2c88c710b821e142be8bfd238a05b400d8675a04a50aa194c5c10af631a489084450f920ca20f9c0110c6a118c7e083010886136c2c9859108f231d463885bf10561cf4429826703e6088c33a923518ed062e0e0818aa857017400554298036304aa13c031063a002c91e858508420e5a91ec055247a015a929c6270dae494a2ffc5ff0fe5509600e8c6a89cf12f42735423883a10ac039506989520a2a329c57b0d0e194c0f743298af2112421d832920d20e741d68c6d03da3012a10c3dd072d507e2c8834d069640442c88b5ea83b0cdca0dc57b0885506627d849a9f7f171c7df533b87e24cea5e6c34d25c248941454b93972600545e653f188424fc23cac5c9126a18240e8864882ff167c25f93b70f2a05fa955c44f2555505e29f8510a82b2a1416e80faa23b00b488e541389de13c476f4feb8ade3faaa08c1cb0329503e2a29192a81b127ca05c4471e33110c36dd01d25c21504943828a8bfb160480e86890a9a0b542fe86da9e0f07fc78c84511e0d502614781e315021ed413a54078b9e05ac7245405837e0a5c17c54038482035a43ac52100760a7443a540181d204329ffc1c10a4e062a59ac03116691fce15187f2a0d71cb4203906a890b1f0c40184848ee3026c14c8a710ee20432942c6d11fe146ce2a0841b0515444e2dc91b30b692d7e2a38f82906b0dac8894643889e4a14100832716be1f3c3d2883503ca19bc32153fd80622112950c4cf25414fee2e68ae2a7f31bbc884509f85f60c1c0d546ab8c4a1aac235909ea7cf43dc372836b0a8e4f9a9fbc62d0886123c14553f5820603f41539096a7e7330c0c88d8a81e718a42c9866502ae0c6400887cd01720aa4079811ea7e301b4593500b839a402c0c053ef839a06ac17e8188a7db094411c82fb04354fae0ec808ea7d3034c1198686a7cf004419a833708362fd29f2c54f0189456636c828b0852180a873c34d018a037c1bf4e119c220d548ac4e11a1ce3842597cb2f016d17861d681910bc14f8e183830d04354f8612880c2a7bf0eb40c891bc806f15ec2828037088d4f76232918aa7b7466c05940378af615e4282803727b3029422253d7899602ca05acacf01694f56281844482130e9c08453b18a6a4ec29cbc535272d4f4e0ed82530511486e04e85212435062e844803b031545f638a85c90c093de639682bf22f9215e17e8ff68ce719cc42b8f78846308fc0b0823085ef102417b47558296148404e8754a7a318f49db417d8b3605f485453cf8a7a019c2f891faa79b097c0c046a38cb2019c16486a28ff7102c3fd53cb8a5e0b1c336870f21fe1a5a087c5270542043a9e4c2c50a7604c29e3c6e521ee2b5c2a383d905154f162a083fea58b0b7c3924f9f8b223e7c962826121e243da7e6cfcd15454f0e1678eb4a7830c7c18e93bf8a86142a9dec4170982009c123809b06294eee01e809b17fd41fe94f907f21390bd63a987450ece207c17a80d8a773189c232844288231cac2f48411202949960ed85af24c9208e25c832310453d861b98f608fb716643ed8690a76f092434c53b58c9e1ad29d9c1c90b323f0a2d3c5a71ffd486e90d810ca76319ac38753af8c9e1ac297fc54502852e0e18292fe95e306ec0414aeb97062bc4574851515d52bc628b851d15e12e0e29085250a362e0a9b1c4bb26c54eb60a3840d00c62a1a6bac4330a5613a26b2c0e3051609542a380ca950f14ec83047d981ce14dc547466183ea1a2c224863d0cc20c8c0508dca86c32a1c3ec8360861334346b2845108aa35bc1848d74a757109c70a4059854e01629d4c4d704c61ac29cbc6710e1d0bde29982f6a72b0cf424553938cf243c284ec41921394e46715819119d93fe620d8ff8a717105c12391d4893718b424d84469fef02a40714fd588363fda581c1a11aad2a1615182d10511174e2e28191074e18342e9480ba26e2c0c145849920711aa62108bbe8d4b4b742508aa307d20f943ce844081a7095c131936d01a5054e33889a281a7054c130825704c61a9446682f32716034a179c4d3083a0a2a069c25d04ae1a944d78263119a054c17980d3000615fc0ab826104760c141868c4d17c60a2c2028421083e16dc40546a582a60bcc06980030afe098412e825704c61aa414584050842107420f841b150a16dc19a8f1b1faa227c4e386a50b3a26ca352c1c518ba1a949c2c16113213f560018157189a02dc23784a3018d3c6e9b78fd511193ac6758816d1eba080478d4eb19d620804743537b8b0a1c743015377838e06fc4c35333933a28cc2f48a38a553055c6ad81e3260d4a662c280070736055c51892031ab547c64eb8161133921de9ba88cc82a7054c43b51bb86fa129480e505f851e0a6c4fd4e8591121e049544e578bf206b2351d05f0261054e179825d04c6054c35188cb266600ac44f842b1365054e130856f05e6034c001857f000e161412e815313763a141a589b31cae) (ReplayFast.packedGroup 6 0xc7c18c85870636002418e86890a9614fc3158103138a277e3d1835516d527164e289f503c6277a4a7c5a70ca21f5c2c381f112130c6418d8b9e8faf169c18d83190eba0dd432889b52192254c7ff81d712ee05647188e1902e630f23aec75d11be19442d3858703e21f5a469c31906362604725895c8faf13243eb475d91be135c264875d0d5d233e18c831b189a253c7808909119e078c469494f863e0c645038cfb12a5242618c831b1e0200ac4a781e31295237e34e916c9163242450388df143a26fc4ae88b100564eea6f1d40718991946328913a99ab1cac80a45a78b4e055c3c18bf9855e09723c1c5a701a616240018bf917c61acc9da828b016e02e470e87830a9602ec344478381a6000c5f186b305164ed405c8e1d0a521ad431b80990b0a18648208cd506ea1e0c4de89cd1366247c3958147104626dc1dc83eb24e133561459041000615fc6f147838516034c35990411c3a4ed429483751bae492c2a3854107d60ee42f182b50cd2034c7b492d10006001c2c281571ffe1c0493a82ff03ba2cf435b828301ca1e0c90e92e9242e26145108cd511694ba65028e4b12fd4876441877b0e1624f44d692951179485e28a881109e610cc4c18a1f116633560ac803f19a91e0e4b4895b12be2af44b0891912820b2c2198782a2f3051c411507d939a26ec48f8eab13213e169c68159123626344be8eab85924f3a70ec71721352fe62d380d31ed24b44001857f17f2387475584c9099e135c26988cb118e230c1a683371c962352755c0d30d660a2c33c867b0aa2032a70ec0d3019a3874359828b0cf64db2725c1591ba9387626480d302ae387406684c91c4719ec0634bf98b4e034c7b48589000615fc0ab8e231d563e1472584cf09a61a74221834d066e41f48598c4d137a26cc7249373191a2fe464f50b3800615fc19b802b280e281283ec0030afe0cdc2c4844320df191c4ad4e4b9f0a03342c2828b1ffe07447255025a6de30b27c2c0cd1c4619f47c24fe7813602744de4fb7819a030a755c5a71c463edc26b8739051612a47554fb78b4e388c0698f6925a2055c46588c7118605647ff81d103ba3edc33e8eab0d6a31342698f1a9f6f230c069858924be1a2443b869d18760a2c78d84a506f93e16069858926da497c34e828a9ed3076c0c14eab9c46034c34e8fff03a2038c7554f5d92364a5444d4eab85161614725c0c524a21862711c0d302ae48dc3598e1d8fae1aba6ebc58524e218626eaca9117160d741ab8e50969706fc0dc8b4a988306e4012917895cb310c00e8c3a9523310472581731c392a0e0ac8c2315222b9404f8a82952302845484c2d985a41bc6114dc79802302c0b68c029047103c28e88229b8b1cac7f34a8d897213045464ad38c9e2b4a130c4d704c61aca0c4c2610311370639582cb0a6a1f12102c40f0972147441182050f892f660b5816d18e12d1e7118c6102f63aaa3c8cb3f0f22317a59fc16b02da3282539cd5b1e021e6c59f464d9eba375c2298f588c8f41f45ec8eec8b4f169c1838703168e191c3268a730c31169e5a386470b4e29cc30f4dbd9b8237142278dbc9b270c8c6e4834d18560d646e34cfb9c92370c0b685ce99d710cc66dcd931baa08046e04713858e1c4a5fec159189a33640b98cce97df05647244b5199b62fbc67d4b479ffe0c1c3804b45870633ba3a5c1e319d1191e3a58b430d5e191c2c68fff0c320c1c90b4b43861a3ffa5a0c72b05822d4419f4abd957a145c28e8b46957b2d1428a8b4295330564104479d8e5614d433890148e9719342d3830d0d5d1cf636b870084bb0974328821a8d5b0b34387467599d6043a24fc39709fa0bca1c6cf290a7e003c1db8f828653109414541f383e631a426d8503216631b20f9c63103e60ca422141f3871a10ec19681f318da1734052839300023a2c19a443f8b2e1a340b686ad030a2d021c6d1210a0e30d42818c6d08760cb42318c27187a10fc1c68039020e0e9c0c8811b032e2af221fc73d153231aa1c6cc05001e140c636845b1d3e141c26d832d08c60cd41b3842b18d648f47db9024865b118c613845b073a127c636832d05160edc2e08c05087e136c283838d186a1f7c3a58f69187910fe22d849f18da07cc61e432d8ad61e720f9c63103e60ca421f41f38f3a18c40f99079184e118463a8207065a17045fe8335001e19d25fec5c1076e19d6602878517f90cb62e0831f065a0d9c635903d0322006c33a479d88b61e7414543298c623e1422241f383e630f41948c6c9f0b0c7c26d8503087631b47c2839d074e487419984c71d3e0d9c6358fb70ceb007433a479d8ad215ac74f86310f39127e24f8fb387620a2a2e8c57f00ba50ac9fe8c6f02ae319c61e80030062173463a85d118d247641da92e91f660e64801841d09fa2fd2a16cc6b064230f402e8c71030a0de40b6835512a150aea1286250b9a0c742c6805d0f2e50a600c8c12a81b15042a2807888f71a6c2bc847aa43b0e9c1d18c05001e31a28e3c39306824072872c62d2819127e27b90e50b02471c24e849ea38f0f948e38c6a893f0e6c01a849f0881471e1f69428a1cb13dc3cec49d088d00de01b9079002216245ac464187b2442224fcc13003631ac80e83e707ca0f643ce41f38b2631d40f990e518f216fc376849f0d16190224fc59318ea439463c86ed0b7e))) (q (q (ReplayFast.packedGroup 6 0x103e2c285890dc21b7c34482cf15d60314334840e95d7055c96780f72579103e31b85850b121b7c37086b715d64d9466a840f096629342ee898299ab055c5158a29059a09bc441888910e61e04533812d120603945a0c2a70505103e207851d0a461d7452180a916452bae48d893b0bba24aa55ec91b0bba24ea207c40f1526288e4c685dd14c51d762918525122911364958a2b12aa26dc4bc814726ca0b3412281bf1b89104e1d68cd6875700a444d425d943624ac5118a2a83e319a422687150826209434e80d301960d34001857f0672055c35b86f904ba33540f8917d039a2bac36b875d19820eac50d892b115228ac51084b9082e1454549475d92aa256c5368abd12be25a4207875c95d720940f8917d039a06d438a8669000615fc19c86b716822bac660840f12b629b44af89690a3a1d7625c875c99ab1c542c2828905ae45cc8be4b418e2a209433486b7036a07c48be83ab039a2baa0f8c61503e12bae4958a1f145627ac4aa89b7028e14dc5a0444d8cd2032c1a680030afe0ce4312844302ae18dc66a844d0e2e19ec331865d04a24a1437c86d30432031404c80df26c20a2c57584051b8228144528a09142228340a6872f1001370600381031c22481c44ad32301d6039c499444d869a104c6e0844d0756286a226c323097211344958a1f115228ac0a388949b833d641aa8f428757103c1918a3b115e2914259814d07561d7266acf27003a3a42209c9ff140a22944948a09142a14740a684130a6e12c466a4da3945225e49ff89029b2722dc2cc88b89b031cc43978a5893bf000c2bf83391982481c292840f064625fc4ef88ae998337546608cfb82f605ac7474cc197da323243ac95112aa256c48c889712be2594478893f081e14dc39788749873001c2c28401259206ca225c44b051530b616f82d10dc12fb69b98b8a97cf151416980f902852d8616182c716c12f962a4918c97c717ac032907f173f34f40b58d2c970b17ac0328d0e96cb05842f58d3c969f1b9c2a186e094db051c0a68a6c969b0b3c11c4af385c201e2576c2c927592ba6605810718712a6e6088c5f07a2315a46bcc2d11ae2a6a541c9112706240447b89050bd616747a44a6980c23602511c4b9152528764ee89d9142f14544004a0b922e23dc7558904940f14f48f6870c90370534259881a93bf00a40c549cf8a7e0a2a4e2c4d306e926fe4848218937337549b98c5c936b14fc06549998a82398a4c7c4d7019615141454981805625ee5488c8d02da31524bbc573098625ae83380d692bb004423186350601126624c85fd89f60a2a1a2c31b02ae08d431783450bfa16322e6c5cd0a060e4a0f0c1e116a2080c1008cc08d9f19ec93941b18d9e06c24abc2f30699254e01a8aa28b470d442d1494f8c5a111a4a5d007239e10745fa49478b3a2fb2490c1cd05ae06b2484c1131fe523ce21a8d4c91bf0daca0f48d782d605ec6d148d39cc2080c71e48cf82f6370a462c885100e122a458c8030ec51c4e33887129157229c5a7829116c9229e14f829b052a2d3244cc5692355206e20b881a912b105c3ae488f829a0524534475d8a6a3352357c6af0eba147c2908aec8ebb1abc574852717091abe28e85230a4a2bca328c0272775169e13d86e08adb0c6c18e806b07f50c7e03492688313487c3af4005800a076c0c440058ca2169c00281f117c6135c264831d06320ee45f88009063e077404a809700b64154684431f83e2135c26985a7000a19445f184cf09920c7418c83b917e2002402b88a721a222c444a831f11be15b218fc31f0632161c0f788ab1212223c31b894712ae39240ff8d928adb095c3578637111e251c44c88c511e6091c2b641f183e20aa43ae87009157223c4a3889912962314479823d0adb009c2b6488f86320c6c6ea888f26e63232447c0290056223a453c0050012015c18c831b016e4344458889513be25ec1918b8b005222aa44ac005016e26d44bb8953114e2a0c01288d68ebb0a2c29485a706320c7c4fa90c906360dd40f8831d077219445f885830d6e2e7c36b926d1ffe18649389251036a0c340ee85e30a8e1acc334875d112a234c50348958b0e15f42c18921112a25dc50089531332229c50b8a0b052e09140a684130962370244ac4b9119e225420784171155248628e85151445233e18c831b12d6392c4c748958e561c2c5498889112a1f5e0a687468ebb26d44df89b9139e248425c840f0a3a2a4a0f8c75d05161d7446786370b4e0c7418c83b9063e27d44c090c90fae161c32881f1063624244a7895d138a2e2a4aec529063231a418c831b02f60d644ae894712ae2f945f381ff1045253e64680171e49233e2d3831d06320ee418f875d13ea2604864831b06ea161c32881f1000a1ce435a80b704ae233c4a789bf128e501c64649f58c9e11ba4c0d0c90fae169c18d83190ca22fc44ef8dd512f7277c4bd8159137e0c8c4dc497b93020c8c4bd49df92ba0c8c4ab49c586320c6c1ac835d1c89253e3ae894f05161f5c32885a70b0e00242c1926d19f627144ef81030aa2152c9288a1c93bf169c3ae894f051619443eb926d19f6161c9e0853f13ea28724e2c31f063a277c28989c499f7161c2c18b9f0dd2150429f8609143b1a2450e4b9f8e2e1c6450ec6b3061a187a4efc31f06320c6c18e89de93eb27d4130936c93eb) (ReplayFast.packedGroup 6 0xad414493d3039a24d474789ad00f2419e0338d5095274d942c486890cd20b3435688890f0204c402f864b14160ad4531c18514471a6c38142eb82ae3fc42078bf901a6162434486690006001c35b8927126224f4476892d123e0b0429a82b50e1e0a247f182eb12324f4c0e681d9126a01e4747891d112623160328d5085d706d439582c1067e05345c782eb1126077449b45598b121a247f880c5081e1b5c0ab8bf90cd2000c00386b7020a05242ac88c50e56298c29a8a2320ce249c160870f1fc648a454980b8a0cf19a435b82cd0d5a039c44489ed0f023aac098899500be1e540d74a9389ae034c32793b5015a1cdc2d5891f123224dc0e3833e94471adc3348a630a6a1564062901d1fe2000c003844d124e0a4c160870f11063f149148099021a1494290892b1fba24ba462c40f0dae3fc40628a4f127a27f451c8537057e0a4c07388c50abe4abc04c9228918b1b5c4fe80e7057e293c29b812d0efa201c3348343091515662ac8a4f127a27f451c8a150a6e0afc073833d096604b424588070ef915662ac8a63118a27a4511892894c724c44f88a2381ce1132462c003000e12cc5118927125a0b0419e88c50e1d288e259844d0d5a039c44289ed100e4e52207cff10b121a2433485850d6e1b8436f82cf018a135c20791b3203a288c8208a630ab2419c5498a13149a24ec51b84b3067a2314356506791da242c2ac938312021ab425988c4a083055c07b8b408ab315542ac4a93944616142c486df1fe21a2437082cf018a135c20791b3203a19a435b81050a4e298c82085598ab214d429c8a93141141067f885850b121b8436f8689059e034c06284d7081e46cc80e810514c6149c0a48a230e5619a40ab86b7157a113416686ad11062224439878114ce04c431b805f0d6a1e540728283060e15fc88b8bd2957b24c449687c31251298e8d980d30b1215fc0ab84231d1a140427e8283259e0c1c1518a630d6a2714195866494c7108c00180070b5624d40d683bd00f22cca511c5850b121b7c7f886890dc20b3c06284d7081e46cc3348157149e24f45318a390a6e051c3968a2305064b3c18382a7131a245c29387c3142a176452e85ab22c11f0e259833d08121f0a511c72d236628e428080f71d1a0a2c48b8a15080a149c259833d0f87488c3e1440f8b121a242c286e1059e1b7c33481570d6e2bac2078307050603947938abd089a288a793c92b145611369b282cd23d1103e20785e30afe16147f880d30b121b8436f8689059e2bac06284d70cd2000c35b85750fe606b42268e631d1e150414582f3080a4b8419a8f270d3611bc3578ecd200e09745005007a5163fcc2f489869fe7176c2ee8a5a9e4f000c2bf83350306140c72585e91d9b288c5154e4b9fe6266a281c963141e261c72589c6889b162434485850dc20b3c20785e3035a1fcc7f880d30aea1b7c57580c509ae1adc2818e9f089a3b3435a4e8fa66633568db85f10bd62972549ca2f125a2a4c51c444d8006001c02d86690d3611342108079011d11369708405000e178c03881b319aa1d747f9844d144617c4517892d152712cc5494cd5925628ac4cd8eab143111362f1800700e206cc83e81571fe63a3c6908aa51a89103e2bf85851fe2034c2c486e10dbe1a241678aeb018a135c3348003000e055c35b840f089a33542818507246a3a7c14192e1060e0a9c02d8f270d6a2e6c83c8e1d035a370400380711fe606cc7478e909c3b184470e4ff392da17744d54f279fe20314766d3b924513a3e747806100ca24b2748ccbd075a35a2747c893117a3aac5c44dc180f610842158b8912522854755899699ab1adc7f885850b121b8434482cf0dbe2bac207844d018a135c00381571b8233548ef8e8f05060c1c70e8fff083e10b403987949d1f000c2bf850105163e1c97083351d99335606985850b121b8436f8aeb09ae1ad47478cd5060e38742d58e909657055c5954e8f81a61ad4001857f08de11cc19a837117ea16ac2a0937a9b8315fc2c28ff101a6162437086df0d120b3c57580c509ae19a4001800702ae370419a83391e4e1ad439b84731d1e0dc45fa80a9015a1504280805b05060c1c0d6809720fa2c2c7accf851c653c9e001857f06723fc4062846d2451370635b8ff10b0a16243708689059e1b7c575840f089a031426b8dc123be475c766c3791d2325d4722c5dd142537067f885850b121b8434482cf0dbe031426b800308de335415182a71c893356069800302ae086c748444d81a616242bf858502ae2804495897914524d9414f8cd50c6e1cdc595844c881f103c6e08351069a000c2bf83350b0a3fc406985890dc21b7c34482cf15d6031426b8669000e055c35b86b51e4e11bc23b85071d3e02a4056828300b60c1c14681ad030211342db841f20fa2afc7668357075a33b2793cff10b121a2406985850dc20b3c06284d70d6a37042bf83510dbe110c74785b70302000c0ab830727c63a46141922901ee02e2747c1571cc60c1c30b82830a020a2a731c0070b0a3a4c30e91150ad639861cb850c9b83000c2bf8351066a3fc406985850b121b8436f8689059e031426b840f0d6a37043f98e1d0c223a7c2ba84d708de000c722c0b924512fbe4b48a45131a2fbc4e64e3d897212cc51d4e1da2fa24d40d585411c230f8c1454dc18afe184c2db81cd22f9)) (q (ReplayFast.packedGroup 6 0x2bbc4e086631bc6257a356c1571a89156612c8b2a89e710b430144e3869a135481d445983e24d0a226c0a901f910de74f912085d707dc0fc8dc483cb0bac497893d126214d40f885890b0a055c35b91890196031448e822304aa1344165840f0dc21ba49d784db127219ac25a93b1110a1d0c40384871d8a10dc3fe87a503ca092434a82011c6d0bae0f885890b0a113417583a90dd111360f885890b0a0ea4370440f82ae2d321d4c157018a4d7c06542eb926212c449e872b0a6a000c00386b70dae249c16082eb127219ac9d88883110a22247e287ff0e864d8c48f80c5055e11240ab873b04b60264053821b11da18dc0a482930a421d1c0888459080a00e41d48321078224aa175c93d000e000c36b892705821cac49881f102ae034c5fc891f051e0bac33889230472031417d82ff275218dc0ca891b1726017406981812452246404c815902df05bc61e42eb81961adc49e89310a6a001c00186d7124e0b043878887108622240ab8bf9123e034c258872b03e208e48c480c505f60bfc48e84d709e606549a8892d141617c47ac891883e3162400180070d6e19a43448ff1081e0bac0f88931127a14d4395844d125e12c427186d7124e0b043878889173e13ce2a091b3051624ac20284210a3a1f5c44944e3896224f429a85890b0a055c35b86e912660aa416782830a2a10cc07284f309c6204a226c1f1127a24c429a82eb081e3fc42c486890cd2001c2c281570c9e133c22686e9129e0aa4167828308e603f405480c4889b133c327872b02ae2fe448f80030afe001c35b86d70a8246cc49382f3051624ac19a82c1051e107c2108b1b0e1e24dc44980991106222c0e4814d1f8a42ec845824711da02a446041f185d6103c7f880d30b121a24334858b0d6e07c406284d70ef61ab42ac854105e60a2c20f841114c6291480780e50899298e06284d701a615fc9da85b7144707340c045598cd216243448ff101a6103c17581f105ae031426b877b0d5a001c2c281570d6e1ba44a782a90506039407e844d0ab11dee16b85890b0a055c35b84050516150437482a905062c340bc80e5089a297420c88bc8d5b16243448ff101a607c416b8147081e19a42c281570d6e1ab437482a9050605e4072844d149e295c52e84b10a2a1cc46ba46ad8b1211242218ff103e2031426b9365028e0bac20786690d6e1b5c2a091b30516107c208850d01ca11347938a4f13fa297428e84b1057e1cc48e4441187b60f740d741f185d63fc420785890afe16140f886f905521ba4062854109ae1ce4179828b083e2e0c2db41f1a6ca0bac2078ff101a616243448669000e055c35b855303e2104436b82cf05060a2407280fd018a06d4356844d14ae26b44b482c927a607640968a5d00e222f43bd877f0366018420c88110e8a0e0404084f5007214549788a44882307c47f8840f05d6154c3348589000615fc00385850dd21504179834d173e0a2c8d9841f08420cd403881b324ae27d45319365028e25344b4895f128225444ad896312aa0afc259851d082107c67f8840f05d6154c0ab8bf901a616243448669000e161435b86ad03e2017c03884211752477c34e80050516288c2a086e897531c0c2074b9f89ae0312511d365028e055c1678283051203940ea844d025627344d68a5d131a1e0412282c90e6250122a9c55322f91ab69b282eb081e3fc42c486890cd2001c2c281570d6e0cec1a684d305e64cd42a086e9059e0a0c07280fd018a113452789ad059204b43be8807091612c42acca450c9e127e054847283e33fc420782eb0aa6059c9b2814702ae2fe406986690afe001c2c286b70366288c1cc8c390dae127c2b784210b6e1ad49da8b9f0e560b3435681f111123f8c3c08559252a17a445b4b9f800615fc19a8a2b142a2914549c3231981288e9b2814705d6055c7f8840f17f216243448669000e161435b83910dd20b3c14180e501fa11344e689ad14ba09141648731025a1e04a02898d0f2b01440cb4553883e288c00242eb82ae3fc42078bf901a616243448669000e161435b901d05d61ba42a9839b05520b3c14180e5018a135c1458b9f0c1201e4549907d028e4d942268a39135a356c1648067025a1de43c0879512d209145d492d1131a3e145d194049753091451c89ad00ce0b242c286091d1e43240fc8d2c8f2b161430482cf051206d49e193d3131a3a3c14b8ba90f2a34b2549c00700f2161430482cf05120e6c80e8157126624c449e892d123e14ac48e8a931ab60b2c2f8891927864f4c0ec891b126e224c14b814d00ca2ed40fb8d2c973f001c586817900e624d40d74a93925a24f420281b5000e16143048079123a0b2c2f8870f110e1d144218a93112601945cf80829b8305ac69e4a9383ba37045a4893685d71624344823705d5282e06981830b2e16b432c89368f2b07dc3dd4559932225048b981c7037e269c968896c85d7103c36b81571fe22fe406985890d1219a435b855905d6051c9b28a9322da1cac16686ad11123f8c3c0813100be1e540d78a0b20fa0ad414481b522e63aac4f6833f12b145ce4ca833f128145b6334800713fa28e44e6891712d20afc14782b5048a43249688179135a01e47c280671a41432651c8147126a29749b387790262017c03381af13592a4e175840f1fe2034c2c48689000e1adc5498a39122e) (ReplayFast.packedGroup 6 0x1b9c52a8a5f02de14ac39784b50cbe04b420d8423084a2f74411412d9276051c2bf8a290a2e35d4521846f08e6252c5ee8a37204e26aa082c1630196055c16d80c504aa08e433d87151d061c5c2b5840505d6001c2c286b70da21b7414986ef14361a8c096810501f614341cb84112652107c21081971b021d2449d89fb14521f644c54749820a1abc3a485371256177448d47498292159c3a4928b1eba17743c446a3943615bc2b584051d1a106c212842717ba0b946c08823157a051c48a86a3148221d451a4abd925e224c28f814d15791a8e0a389150d4628fc43a8a32922b28144cb8a03114a147c57646a3828e166435189a1133a21d628f87c28d47051c16486a3145a22b428f806120c1208e49d8a5f142628dc52d89ab05e31664351412d9436032c0628255080a04b449d8a43122a297c51481470a6e14740f8872f103a272c3a19362825b286c09685371e0e0b92096c8ed0e5a15fc06580c504aa4b842b58405000e161409680e50a1a0e5c208841f083a10842d982f110ea382c04c88231256289c4cd8a2513d626dc0a382c9049206f48f7482390461cb44e489bd123e26cc31c91789047175c396893714b2283c51f81470c76208a705c003284e046a43ac9030bae2442178c5890afe197406580c504aa055c39d81f127c63f5c04c890312024f344ef8874825b16242bf865d0006001c0ab812d03e23f5c07d805b1bba23d2096c8ed025a051c1788939125e247c9178639219d286e25a84b114810b9629b8533125904b639688ed0ace20743a387490e8621ec0968939245e247a096c12d05ca0afc90a86f691db147c2918a1a8ddf15bc2b585890afe001c0ab86ef0a1a03ec054881708e51bbe2b7856b0b1215fc00385850abe02b432f846f0762252c1cb455f8ade000c003858508e21bbc1d883968527058c36e86d10196055c16d80c504aa08e433d8e830e2e0bac2189175246a0a4c2af8e0b11da245429b8913090e200c42c922f17aa23e2705c0c50152382a2afc003000e12d42598913142202a42158423247a046a149c4051d3e0a4c793853701ce0afc096877d100e121c2af92af0132382a793c149080a24e449d872f096a149c2748533125a106c783c41f1256175c49b4e9f829224944fc89fb0a6e1cbc25a852709d13a0e0b181570cd2032c9a680c49caf073c0d547178e2e032a72ac35712a1372e31c812897bb001c0d681af039e01ca5e3d121267e3a7a38bd0e902c60b6c2c480030afe055c11c80c50e2e19ec14580df09aa2f3c268834d17531cec19b8aef0cc616e45a68965128a256c4a88c4d1c9218f46e18f0706ba372a5a6c57f0b12198c0018337169a39246ea8a04969b235c2bf85890cc6000c19b8157169a26cc4678c4c969b15fc2c48663274633040ff89bd13921154228859f1eb51b5e001857f066e191c50289bd12b637545ee93a285d7058c2c481570196031416d825504721c5c175828b179e1b5a175c1630196055c16d80c504aa08e433d890b08b20bac0c0490b80ba06144af87fd97b230f40b98e3088b315fc2dc8429228d0cfe19f817302f6347a19fcd2b02d634ea175c30727a6074c0c28a4913064c842ed8a1e83ef055c02e8ec11a8907c62c4857f02ae0ab410c9057043507960dc81c71346395c524416f800e055c15193611bbd058e0f28163149e0b3422c87fd26ca07c42c4858500ba08ac4ed80c504aa103c37086e909c607dc4e0816f0573007471541f782ae095411c82fb081e27c49f693610432196c4858099147614849bf416f83e2055c0b187fd08b2017411589db018a095411c82ff05f646244d181e5149e0b349b286b7032a07da0b1c4590ffa07949b281f10b1216140ab86b7019646240628255081e08e437086e905720bec17f84e3067e2d349d48bf90c6e06540b78ba902c626440c0938c82c701740fb818102c625120fbc05d03ee058c0c0893e83ef07dc3958147052e06dc17587bb034246d25d4ce2b08fe38ba0b7c05d26ca051c4fe898d139a0a5c5d480e501ce245c08e8099030225a40ac8bc702dd2d3606284e326ca16242bf8b9f169a4d84505828f1752039408e80a91b23198c3814c39935a19ac4d44ba9825a43f413b4b4d973e001c07d8b4d01ce245c3358912973f27f433589f8969b37d423f8df8867f07c40ab80cb018a095411c82ff05f60ae42c28589081e1b848c4845903ca051c35b917508862f3c9d78b4d0e5e19ac4fe89ad067e196c9dc8a0b032a04741478249131a245c0db80e7129f4a9c3dd433f83e2055c065918908b22d3433589ad018a095420789fd0e5e162422185850dc22f3c9d7823905fe0ae40f281470d6e4fb44a78a0b030202a41478969067e245a5a6c1f10b12110c0658157018a09542c2840f0dc22f3c9d7823905fe0bec15c918908b207940a386b713f229844d4872b169a4fb44a78a0b030202a4147896512260cfe0dc833f01ce4a9a5a6c5890886112492b9175277229f408e891301ce37dc5578df294c7298c0ff82011ba1298e72a8d90948b055c66d88d302ae07fc66d4a0b939a19ac4e4494f8b12382c22147fda6721ff2441c66b0cde279a409ca610ce2278a3fec1f10b12161406580c504aa103c37484e30faf055c8b28e828ef70d34269903a8daf1624001857f02ae031406f84d109aa135c39d8a3b066e)))) (q (q (ReplayFast.packedGroup 6 0x195435786f7254e21c24a5c58508421c5c0348606922b001c5bd86d102011e9e308856f0afe16149d491290b6a107480586068ac7296c51485db1315082e15d820b03c61e9c3d982748ac315842b1822c9127272c98189b690eb275c51989ed13761206398822d857650220f2c157020a0b8411c856b248615bc00180070d66079493e80e5018e08b420f8425085a10a430a8f6905123a4c07181150202026402a86d1032e0adc5ea86af0902292c45c8a35144e244c52f86ef029a2076299906a89034b84202872f103a12fc240887513be22a2240c95f12b225544788481127d207650486ef103921d601489df1b45207650189ff120225d4240c533151d08b60ab810505c208e40f2927d22ea03942b786b30ad6490c97084050d6e360411687170902278452c88b7048619bc25a814d103a467c0d5867f146607344c3853312c621d45078423144a44945478a5101e2244243ac4b5067a00a42cf9098903b15bc3598a590b0a181c4d3841d141e06144b181610b3e3ab2240c7170ade1acc0ab82390bc6161424089e31172207430389a9083610743ee8a110ae225940e981828ae307240b0823f0ae1207645c919f035619fc0e689650fba108c50893150b3a00a464847dd9312176c51347178b0a108472b8606890315bc35984810b361c5c0c2931c8e2f161420e84230c0e06ac33f81cd127e176c4aa44818ade1acc6c081570472178c20280030afe161438b88a1029a4a7c42088430e861f74303841b083a0cd44ea89d3090209340c28948890312d434c86970c6e11bc4ec851d0646207c2408f248fbb12d40ab81ab213e19fc0e689711292093485486990c6e086c4d781591cbe11fc72847178cde3bd2116cd8113b6292c116818512bd08b61218a490bc610142c2859b038e183c1168607134610742108161141222cc2b8c029128d08b6424810505c206ac33f81cf130622cc11689f109d30aec2b8422d8da6176452641e58ade1acc0ab810505c208e42b592430bc64b84202805f07c6127c0c18289051a159c94e80690d4608b44ed8a4b12be2924459824303ca166c40e814d10e908b66c0840502ae1c5c27489e3146a296445c823f0a66071c0a687dd045a21d67e1907f04521e6a116c14d038e08fc51a84050b3a28442118a2710be1f04116805c90bf1d143f78081074e0f523eec7dd00ba05340e3823f02ae05b40b98e41213a208e11392fa89d3101442f84e913ae208c519485f849a055c45088b70cde166c0e38bf71d5a413478f44e9880a13a4211885f13a6208c507485f838a0cf43ac44e9800e16141cb84e913aa208c51244e9829a14cc25a856b080a1dbc42f86d10a1a10c4274866f273513a625a84e9090e148c4018a5b10b242a242fc9dd14a2208e337881d8b361f767568e690eef05ac83f47179b0210144a4896512b2258c44b84b50cde14cc0a68717084625542eb89670ede1b444b0476fa56a145c87c471792a24c7419e8f4c8d4704cc082456787c6001c2c28075085a181a24fc3e3000e069c045807485e318442bf87dc85d7299c2938afc85cf07340d642e585ca2474032889285cb019c031889c84933edc461416f81a616b47b441638bd60bda096c00700e2108403c41059d061c5c970856f080a0bac0b185890afe16140ab86b70196031416d825504721c5433d8105088e0b94373812d02de1cb432f82e71266294c4e181470a6e12d491782490c76218c42f8747121a147c24f8a3c85cf15bc20280070a5614641738567096a12c437782f1284610ac3b781af11721de494a89a88acf051c28c852b0e5a159c40e8d750eee1d0c178922f137a11cc04c80a911f20a84a0042f18a3229044e4847305360264054940112250b9e49c891f096a0a6c917863b219d0b962c2800725ba0b6c20280030afe1adc36981030d460b9420f841d084206cc6c085b30dde017c0388921256606b402b83070e06047c31b82f10a56137c173892b1252224c48d89190fb300fc3c4c0291b8d137e28d851712050b9e0a3881d20c21d0c17382bf0d2a27e2178c93313e628844c287d912190b9635180070206161496e840500062f7403c82f1085a10a4968805705ca24cc5188a0d116a28844c2833d00c600fc65c42e5800e01e417284df127224ac494892d11261cbc28b814d0f85137e37784df0e5e27e498a80ed17850bc617280070206161496e840505e210ac3c484b514a624e44fc89a9146a289c52c80ed070617ac70b47899b02001c03c81030f1224cc4f98a3114a222d44d28a21057e17ac03193ad1afe2c8428e8fa08f13001c03c84df125624b449b8893123a0e0c3a4c5eb00ca35ea178cd81000e01e417281030dde1d2417884df125624a44968937123a145c1c185eb17e61f0a26fc14709be27b450c80ed057e145c8e444df828e137c4ca899b01da15923a4c00700f2294c49c89a909be28d2351c585000e4b74202841b08461094213932117ba1a8c377c4b509662842351cd81000e01e417281030dde294c49c86a314691bbe003807905ca040c17886ef125224b449b8893123a166419e80651ae11bbe35189ed115a26745198a0301da01842cc8d1a8d47137c4ca889d01da018c58b44df828e0b240339061162e138426f8d7685e324cc5188a0d14a20bc44d24293950623c2096c56f0ad610142c4857f0b0a) (q (ReplayFast.packedGroup 6 0x28440c28b49263909ce572814d03ca034c6c0810505c215ac921894b060a0c342028003000e1d6442388430eae2fcc1ce884100be0f8c7058273096a45d489086d1032a015c08f875d103d09ce0f28ae50eb2211c3ab8bf31082017c705856b020a490c1f1839d1086034c6c082e1129609cc182830d0ade101400180071a36158c01c80572032063458b4563873a05340c987030ac6148c40fc81f0a6625f4519803f2031382e182830d1492406401c803f0326260a68dc4b5098612ec52488e1147640642398039007a00fc054819311e921065f9839d0eb221043a1810505c215ac921894b04e60794069830d25c215bc001857f0b0a055c93e81ab22ea181c20e85b3066a06142378d77043a346c5a684b512bd35de00180dd018e094405b4d1b8afe16cc0ab821d169a251498e93d112b52fce3ac8ae503ca04142b59243060a0c3457e8bf3032a25e25f9c8470eae20f43f580d30bc610142c2841b08464c84303900d00be346c0c28bf312bd346e182830d038a020404180390052064c4ba4afd908e1d5c572810505c215ac921894b04e607940698305080a16140e08afd0836108c9908607201a017c0408083007200ec0c28133023e23c4014890099772824014895e97e7256417b8950978704142c485850e064e449c1811f25da2dee07786e695fb289438192f48eb32b9408282e10ad6490c4a5827303ca0c1418685e30eb2292494f859914120654381842313063fcc50f475995ca0414170856b2486252c13981e5060a0c342f18afd0eb206544c38979253e108c2cc89748eb30c142f181c10eb24a7c2ec85990e0628a42118a128eb3034c2028585144a106c21193210c0e28cc507900d067a017c3ac818512c52bf60f2810505c215ac921894b04e60c1457e8305061a2c5c2eb81950e06262a58bc305061a06544c34afd8e063fca573c9870bae262a572c1e5020a0b842b59243129609cc182830d15ca065444d4ae5916e0c142ec87031175252e216894a84e70794182810525c2000c2bf80070b0a09cc20f842508524a74960839700ae0cd403a866f107e260c5478a1e907f20fc4ba897d12da4e1c0328d48907f000c2bf83350b0a001c1cb858927222a3c500833d143119be459889b115a2294274c33d272109ce31b81e501a608ec182830d0ad6041492185e3080a065413988b3116e22e444d84b503860bbc2cd889704a62f0a177d1f70d3109ce0f28305061a0bbc0ca85890da2111c0828b7b01a6360431b823b0ad6490c2f1856f0afe1adc27485970b6a16cc129825f04b20dc458b91cb013219bc52489f11306276c13989c08cdf12d434c886110c6210c3b5929f13c2500c47244e983ca15ac082924305c22b9c35b85e3060a0c340ca883f029a034c6c0823b25c22b9458b84b515fa13a44f089f7130e271c337828f057607045cc44e9907e08ec0698b17096a360420281c917e619bc34a886110ca210c3078599197625bc27489b0997707240a68cb912e60a3c15d90ba997309cc2ed8bf793d6108c4f44bf392922f0e12f80c6962f36044f18a5913f2262413989c895fb055c54089e113ee261c4e381e30cde05647204ae5860a0c340ca825304aa2b944b18987138e23940ac802518792b9612a8253060a0c340ca80d30476178c0e48afd150227244c4815915c92a0625a859b15021a6257ec0d3061a10142c2896512c2230c25a852b15fa1a7c94d841b00be344257ec14d01a636042f184050b0a2bf2572c25304aa05342c280d31b02178c2028ae512ca258446184b50a5630f457ec557004e181c4ac8951201a108c02f876f12a92b9657e88e7004a2b9257ec4b50b364edc540d1f5253d20fe0a680d31b0210145258a4913e2260c0e48291107e270413989db04a609544af88e10b3605640128c4884e70a440e4814d0576078c54087b504e520fe0698a4b0476094412c89db12be0aec2eec59b1f850bbe0f280d30b1215fc573865e83cb15ac08292430bc60b842c480030afe001c0ab86b7047207942cb86111296286c31b82ef24fa031c1f1849f05120bc437c8afd1bda48a410b93b90cca1434054801f00aa4b3c2b185dd1152224445688b511360e0c0208cee8bbb177494f883f10e6299c2eb89028bbb28942ee898695fb15fc2118bd295db224433a88ba85df15ac082924303ca0b84308857f0b0a0bbc20d84230c0e16dc0e6813303550bbe2b581052486079417086111296000c00382ef148e0a2455ec2b1256d291e0e581d310fa10749b542ef841a45d4072856b020a490c0f28a1b05c218444a580030d6e405c17780f101de3a942bf856b2486184450d863705c2252c0ab8239080a000c0da8307093e031c5289361148e425c80880990152082c0a68481157a2a3e01f8cd6948f48a404c80a9148e082e450889f11460a3c1054a47a5c210140a6887509022af401f8a8f19de0e0c5234abd957a260a240c9d5144a27ac24089b6957b261c4c2897912fe1cc428b8800951f4e4467783cb197e11fc65d42ef8ad6041492181e5143618dc170891505dd2946308857f0b6a16cc0e6841d10f9286e308856f0afe161435891290b6a0bc420e81cd0c0d0bbe30880e5020a252c2cb85e3080a1adc2b182ef2622277e33a8a67230a21e486e88b685df03942b786b7036a0ba417782891d260bc415b926b0d62) (ReplayFast.packedGroup 6 0x79408281110da21b4c2b1871502660812118cc930c1a3242104c64f0e0508162c4868701a60b8415a82890116017c0da815717f219a49708405000e047c0638d0900720264054877525661efc0e980750e06107431b869b040a229c45d814d01021d443a287ab04121cc417689a70462278245dc0030afe0ce445488a5152622ba453c0030afe0ce450f8a09152628ea104c0030afe0ce450e8209142e28845498a0c841327bc33b89bc840b250444b896312be25244a68951128a25544ad896105860534398852b041208f41024775811606d4003858902ae1a1c5fc92e1080a000c02b841b08460edc03a8703039a18dc34d85030e621dd444b895f12b625840a68a168eeb1cc43ba8cc11baa167440e887b86ae05ac74c481d98ba00746484775914a274c4ba89e91366053454c41118b12079434380d30e2a0414170858502ae04443ae927d018e1dd440e8b410dcd20762b5858b000e161440e8427084202241cb87c3023520762b5858b0006001c3ec8057023e046c18380a9035a403c1ee80748fb315ac2c58007083601d40d68307023e04741d987c38152403a3bac1050eba49f40f2871505c215ac2c480070b0a055c95982b105120754967811d00ea0f7437387bf265e065a3aec5890b0a03c45bd45718afe0e7400183350b6e15c450785d7142515c62b885d7116e269c4f0802902c226e22b8ca5b117627944d5859d0052058462e41118b12079434380d30ac61c54334810505c24b842b780030afe001c35b881d02ce15c43ba92b3032e00e402a842b084216dc54186b5029218dc0888a4d14b628a451b8a130e621d743e147758d6e04140f287150ac61624343881d0ae2059c001857f000e016c3ba841d084216dc3ec8789230a21e602088a88f13059c2bf85b715ce2d543c488a88fb3000c003805b112223d448187d912011dd635b810503ca1c542b185890d0e20742b88775085621c60038e830006016c71e4041a30a010444d47758d6e04142c481e50d0e034c38a8563103a15c49708003000e016c68d8bc30ade059c2bf85b70d6a21e40b1c5270c6e0a8437b88710fd6059c2bf85b700060cd421782e125c2026417580e524fa017c04580690512085c28185d9130625f44ba816312d9044629382a10dee21ec3ba856f0222026443cc0e3018d15c60b380d325c215bc20280030afe001c20d8423084e16dc35a86370ae24ddc029866f1786346c396852714ce21e443d88730e8a1dd440d803b2112021404c80e31e35206e4c1881b12f915c60b3857f0b6e0b8400392b3032e01d4541803924fa039433a8aed14b628dc50989e5135617ac2b8481d8b0a001c45386dd25ba16240f2868701a6158c38a8669020a0b84970856f00061adc74f841b0846109c58b807524fa031c0728e93036a3a9402981d31bb22072752d2e1080a065c5e1866f0292346c39685271d4a260c4be89750f8714cc3e14ea5a72200ec7528cee9a37065c68d8a369d4b00ec08787730e8a02041e585d914653a7e0018007257a016c3c5c78b15cf3fcc5734e5fa5c210ac2108da327d61d62453c5630006001c453842b0846397a741c003000e01543c548a78ac6000c00388a70836108472fc0551c8b1e2c720c003000e015471ec1971c7a3fcc4c54e3d832e3fcc2eb89869c2f226c01388c6914f16240f2868701a6158c33488a7084e382c4b1895f12aa25644a888f10e6214cc3ae81490f85382e0ec81809b474b8404580890302065c3ac48a7a5c2041417081e50e2a2c5c003807524fa039408292e105c2079438a8b17114d32ee04281c90376269a40dc9750a66206a5e1c8f527064e4258bc003035a06bc95981cd223a1d62453c58903ca1a1c0698563020a0b84970856f080a000c00381570d6e01d493e80c701c6026458b8289036a20740c281d30b2e1a6c48493e30cde053443a8d1b114e32ec5e188f49a3729344c584e9142532ee293810d0ee61d14421928b00ca1964040803b130d2076069857f0b6e23c44b386b50542207258bc0d30afe0c1c14681810b6e23c44b386b5103b18dc175456383ca1c5408282e10ade1624003841f084a10b4214827300ea49f40728ae517e60a2474985630d0e031c0b780e3022a04043688b1712be225c4aa895912a223c44b384b3029a1d7440e4b17800e0414216841f05c2079438a827300ea49f45728bf30512158c2b780c701c60454001842500aa065c58b45638e2a19ec2b14bf38b124fa258bc003084a001c216805702ce079438a810505c209cc572841f00ea49f48ba80e50afe10a419a92e10ade101430d866f08b20534069867b0d360a2474980c708de038c04c811502021b443578afd005238f46d18b17130625f44c5881d11e92c5e214841f25c210149c8818b27052bf62c4857f0b0a25d47228a0095cb001c216841f000610942bf8429066a16141cb92e10b122cf40eb81db0c2e19bc3ac884112ea2a3c5004841805250b4660481f8b3e31c23acc95f127e256427489508ac7060422c861a84e707440d641e5820a0b84970856b0006001c92181e5060a034c4a58273083e10942148611253a4b040c2807500ae19bc41f8a4b143e28244af89831976167c01f8c0a84e707940698273060a0c342b181951311158e0f280d304e6296457281050ad6490c2f185db144e2bf42119321253e))) (q (q (ReplayFast.packedGroup 6 0x2562549d1471b02055c5338a93117222a445988b7116a227c44684c30a66166c54e856495272a0c47088e711ca232412685eb15012a0e125802519761d4c3a1876711fe036425b8a4a94cf259444b88c312aa25842618774943b06bc46b889712c625045c28958865b0524082875d056a0b840f28bf3051245d4088867b0ade1624001857f02ae0cb4046901702260edc381821923950cb60a481050eba0ad417081e517e60a2408880bb01e2039433d85630e2a19a435b90970132161400392dd25c206cc0d78d81000615fc3818637142e1f5443a859703be10ac19a931d263e2e3c0b6817b065a2a6c46d4a178846061c1df4875a5c61f52196c84d149628d41968a268fab2e4c3ea8a27103223623eac7d511c2239c46d88e3096a44923eac819149628d4196ca53096e44920b1c9f9103223420a4c1e5022219ec2b18715020a15fc003814902c64c8422c85b304a6248420e8f1d00ea49f44388205800e21d20b1c163032e08140b181490222158c0f28715020a0b84970856b0b12000c2bf80070b0a055c3ea841b08460ec419b8bc3017606143ac93771e36285c93e8075035a0c1c7e78a1d14ce1b9c196850c94cf1c0c23688d7020e301250ecddd186e4e1c4ba4a1783ca05240b185630cd2001c0728ea510eb1b4436981008fab19ec38a82e1080a000c2bf8007066a107411987d5035a01d493e8e9302021b4472247d5817606142bf8003067206d418381df035e017c43886d10e06196c23682b7144e22a44aa88d90e93009494d42b7830a01041e688d7056e198647a896f0136231a15bc585000e0e5c4dc8cef0bb60e0c5194205a5c20de410240418612010447a420582c605242b1820524ae4484368818525c20efc72088a912aa21044ff420582920794088867b020a4b842b7800302ae081423782b704a2087405d8b2e856f000c0ab80b9017606145a6889712a225144618027189908160f281110cf604142b78589000615fc10291cb017602c2102c63702c605242b181e5022219ec6c08715020a0b84970856f080a000c0ab86b704a202ec0c28205056e0a2410c81df013202cc0d7806f0cb62c5c3378bc31a363c6c9ff852714ce21cc40d42b78b1215fc37c8217215d08160cb816382920794088867b0ac61c5408282e125c215bc001800702ae1adc01c805300aa4acc20d842326420edc7bf823324fa02ec0729175030a0a4c0b186370cea081496f80b30cb62bb452d8a5f146e26ac4b3859b17c508162c4857f1056472a0b1c18501ca00e40ab8fd7214e11bc4158b4d12ca259c4a2863b0ce905260f281110cf6158c38a8669020a0b84970856f0b12000c2bf80070d6e10ac2138421066a16cc3a486d10292197c0b1805b01124acc93e80bb030a0a4c8ba882b08de2d344b28951128a256c330895482c716242bf81e5022219ec3a486d10d6e041433487150ac6052432f84270dba10ac2d98003066a10842b78197056e08148ba8b1301761f520a4c585000e109c21083970afe386c970800308560cd42d98d81044615ac20281f504a2446468d81971786052429381850eb2058c286843110ea28245088a03096a35e243acf892745058e21084270856055c099808f27c6058c87147498ac615fc0f281110cf610ac2d98003084e0cd4210810505c24b842c480070b0a055c35b84470e921b9c95e805b1786346c15082050bfe1fcc9f182a3013218dc14180e505d50816970856f0b12000c2bf865f08de02e40c282048e93162422385630afe0794088867b085616cc0018427066a108408282e125c215bc00381570da6040493e80bb17e60224045828903061be415982af08de2cbc102cb4d0eb104460f2856f0b12000c2bf81570d0e034c08886d117f2111c10280c70e9210ac213833501c627d405c474982221b443698205018e1624223815703ca1a1c5fc80d30ac615bc00186b710ea285c1598748942f161400392dd13ca21e420d8905115a28cc4f689d7146226ec0a481c10e6203ac11649e5930e25c447a8973113625bc4c2873103920aec0a480eb281121e6003800300a604046ee830910f126e68f08a2090f3055c6778ce919e213b49014875820a0b8400381110da21b4c1028101018e49f42c4815703ca1a1c5fc80d30e2a15bc00183c300ea06b41838749841202e40714309861200ec43c4309912200fc48142058b0a001c08886d125ba16240ab81e50d0e2fe436980d30ac61c5408282e125c21adc15a8289036a08140d7927d0366039494c87ab0e620c240ea82090f7e356c3ca8875114e0534240912507061d244d184b11341229e45081e3114521d64e0889f136e26f42588775829a4492184d2e103ca1c542b181110da6055c2c4868717f2161400386d125ba08143d581b32532041493e80e505c2031c0d780d3056a0a240da8447000615fc35b877503b24cc4104842f066e1efc38183bf0d362424184889f261e26440328b5a8f7f22b40a688748613000c2bf8337035e055c6ad87bf03c6276c45089d313260c244ec47bf800615fc19b88a313e226544f489ef0613019419e83088f5706cc0ab8a3313c227dc4e381e31ab51dd606982e1056a0a240ab8bf925c215bc20280030afe077c2158427011a16dc19a8e5f212e4bc435a8503114e026431b87310eea4ba44de4775942e10cc5c88bc8840b) (ReplayFast.packedGroup 6 0x2d84488872b0a6a053425993970a4a420a5e4c5db145617a44cd4b41800e16145bd839719de0f2458bca331617176c50c43098b121a244c68983130e25c43388d03167e179c5bd897c80830c24020897895f7055c8bb4a9d8b1216143e5811f0df20a9c370488f8ad6000c2bf800700ae015415887cb032a0bfc0e981cb028616dc20e807483cb05f406981110ade15ac0828589000615fc003858502ae0b640f2888f083a3c742db86b5032e015415887cb1f9e04740a186e927720f74286488f820a04440be87d905b20794959856b0006001c03a8143256e1f2e2c4858501e203bc37441e582fa041416c81110fb215ac2c58589000e16140ab8a9d072e079403a8133035a0c1c7e786e10dd21c0c327900e83cb2a74217810505b215ac0a19175022205f43ec81af1d1e034c05d8157047219a42b784050b12000c2c286b72662077c1448e93051a1b845fc82b50df202c435a84730f962fbc57d937703ca31341228c83280e0b2c44788af147e2ed451641e59382271c29a81e495f72c2c4a24a9d820a0b64088817d0fb24b842b58a9d036608340a14a9d820a05f406982d9017610742bf858502ae08e4088858907ba04cc3ee91df0b6e06041838afa8fbb000c20e800700ae061454c8f1b0fba1dd23ecc0d325c215bc2c480030afe001c2c286050c060f8c1ed82dd0836107421081ab0cfe015c0e685b70d661a2405d8a991e361dd43ec87dd98924b6460547d99e3615fc00183350fb22fb450747d98b1215fc2c2859d1402176c4ba417d822204142c4857f0b0a1a0c0be88130dde1f64302860307c60b7420d841d035619fc2d981cd1dea4c7411887dd14b11f6608881050b121a0c0be88130dde001c2c28b1716823a3c16e81ad035e0b9c183830d228e1f64211839715392e1651a859b14652a7608892e10ade15ac2c4857f0b0a055c0718379215a41e41418f6a8fb3041408885890d0605f440986ef153a2c5c5a08e8f05ce451c16e81ad060e4acc0d792e10b0a055c21790ad05061ba43ec8b85171e4c741188a610bce29625c7cf4d003a3ab25c2c0070006014c48288ad140628d4519897d007616646804b418b121a0c40986ef153a2c5c970841b083a2d045bdc06f035d2d062bf85b300060cd437785890d062d047568e951d3a0d545adca15141e2d562f4899696831bbc2c4868316aa2d0471b4b558afe16cc37785890d063bd25a0c57f0b66000c003816d263a097c0c181d300ae2cfc00e9390967f26344c385e912d92c5e9708f51003a3aca409c15705b2461a377c6ef1026292a589c157149628d44e4931514c6356a54ec42111663a3c54e825f1c152a762138003085615fc19a85b325c2276e441870b8afe16cc2c4868313b505f62c481110d064b8408280030afe16140be842b084e10842d983350c061c2c4598e8f1106276e4b4896512be4c743358f5e91670b7488548838f224c7c732417d8b120444341810502fa1c2e2b180c68ddf220c527866d13b5158e16c924485cf0b7417341e5a4161c2a0bec58902221a0c9708405000e161435b81e5083a108c30183970ac605f44b4889712c6257c4ac89550a6a072433585e70e163d447ab88870796217a0bec11103ca10742b191470b121a0c0be8a5d149222dc472866b004a2a74627816d18c505f608881e5083a158c2c2860306a2451c2c486830b3622cc54e88eb02fa1bbc46d4a9d804a31c2459c8bd11662e2433586ef8bce3d7a2b1c5850c06451c5308a591172239c4b28a35004a179c3a941e5822205240f2832d846229642ce8a108463166c2cf8a0e83cb04440a48f1b228e31c20bec8e111d619ac4734149a28e1624341896912ca225c4af88c3263a254433580271949044697081050006001c17081e50cd21c542b181110cf60524196927d01762fcc377914702fa0f0c1188075035a4acc183811f023a015c04c842307662a6c4b288c3263a25de127897695373c6c3a987750792315c648816d18851dd664b8f0318b11d4e6258b3f18bd08c61e1914725c210142c480030afe001c2c2842b084e02240458069066a0e5c08f8b19055a0ad4281865f1b4613a40e387750786055c118930f18da0f2455f46ef8afe2484377842b03b24162377c57f000e01d420e85578b6606120bec17d00be1014003914700f61d4c03a86ef12ca225c4b1855703924a6a3a9c1ad00de0c1c549809902391bbe02f92e1080a000c2bf800700ea106c20e833526de1bbc4528dd500be10140038075083a4dbc37788a51b262f6462e46ef84960714041929b0ea6292c3b386ef01b105f62bf88e111ce239446d84b5083a10842d9888d030a0724461931b1e3609345ec817c865b0414099832c9533106c34f407ba28e01ec2108b89146a2564541c02b103d1dd60158d95142215962cd91f889d3238446a84e9118d0cb60a481050eba0ad42c2800701e24b74077917501ca158c0f281110cf6360438a866905c24b842b78405000615fc35b81af017606cc5f98289065a07543ca81d3085e451c1bc8339150611cc04c8a9314ce159447088e7111a238c46c84b50ee915966c0814b1532292c5138a53096e14cc2b24a998496130c4bb80d70b361da445b89a70e8a3102549ca3511b628cc4ac824d0b3625da541c0030afe0ce42c286b70c6e11b48b4819700722a4c46d88ad1506)) (q (ReplayFast.packedGroup 6 0x197c3318205099a050c2dc8bf300d63ffc02984e90082301478d869e82fb000c0638251016216b4182830d032a034c11d82fd022204142c4857f000e161480e817d15f620fc31b865f0cc62bac14581431e7613345f985b91ffe140c4ed86d10e520e6c2f18607077201a402b82b70cde1d645138a81143d276e18680d30afe16e47ff901d05fa161493881ad1d1e276a575c5890b0a15142a886e8907f0414182817d15f6000c0638251016216b4186819501a608ec08885890afe161435b870317c62d3c93e828b17e612bc8a1883f1ffe165c2dc8373178e1334455caeb139223e44e588ab137a310e2908dca95d70c14381905f0c8e034c11d890714862904293863b025120fe00180b10b0a055c303914700d21c2c62692091e36235c266883ba6564e0446e470b92de271c2ec89ca82fb031c119817c8c3726ec4c88945138e17ac3c8417d8222041406980c7026e0a2c0b8800304a202c42d68305061a065417e85890afe001c2c28157026606ac30d8729122a181c32f8fff0b720dcc04a8b33077201040be88928c37044408280d3018e04dc145901d04a216b4182830d0b1215fc2c28be30c121c0c30e8663228e3a3c2668bef0f221c2a2d6c253018d13a606982fd0b1215fc7fc83c1077a054439491411e76198a0bec1e116a2331c6694111820a000c003811102fa107c212842d085216b427482fd060a034c5f192c10e06015c54e80410c364f4c063461ba5c211643ac8f1b1b8d13a60be842d000610a42d68ae5084a001c20f811125c204140c0861b10764b4402b84e9153a1d649b78041180920ee0be8ae5085a000c21485ad030210942c28007083e044497081050b121b8436f82d320822bac02a804109d21d649b78c048c3705f45728003085216b40c084250afe0cd42c28007083e0e5c088856f0ad604142c585890c361b8436f82d31d262cac820900f016211da30dc42d000610a4212857f066a107c970800702ae4b44381913b00ae0a3415a84e90eb202c40208bc304964dbc41d8b1b189a26f22d6c17d15ca000c212857f08520cd4216841f02224b842b7856b020a16240038c4b0b5a186c968870300ae0bec15a866f0082310c30881ad00ea02ec0a1868922ea1ac4237883f0dde282450f8a3b064633fa621c003084a001c21680570852107c97085891ed21ce43ac868310261bbc621461b8b5a312c0be8429085a109420f811125c204142c48003000e16140ab86e10dbe07941698b2b20822bac2ad8055008202ec39c8ced0d121bbc9878cfd19ba080468245ad989605f45728585000e109420f8397022215ac2c585890b5a1b8436f8e93201e14349dc8b9a8b5b312c0be8ae5085a109408881050006001c96886f90b5a015c54e45ad884a10b496080410006001c02b8585083e162414482d905ba1a2430480750c36315c2d686ef19ce006465f4c578ade000c0ab845901c62fe432780b8989705f4214842d084a107c08892e1020a16240018007061a0c14069825504be065434186ef08b2015c3ac8be30e062a740208c4399ba339c0b68d0097c70c1417e85890b0a055c37086df01f20a0a3e1c15725a907962c485850dc20b4c3e1417d8afe05f406981e508562f8c61bce0b0b6d13a627488da97df441c7104be397c60444082817d0fb2079445984211d1e10ac06992e10ade162435986b50d121be416c828903aa02340ec8a1d0eb12f8e088810502fa1f640f288b308423a3c21580d30b1215fc2c286e10dbe2f9c6d1816716df16dc50ec7910ea638840b98e6483cb0414088817d0fb2034c2b785890006001c2c281e50b2e1acc34482d9143a2dbc37086df0f864104575841d00aa01043c481850d3d2dbe50e8105022215bc0be80d303ca165c35a85890d661a2416c87d925c24ed437c8be3026608340d98b6e97c704442b581050b161624003858502862bec3749421201d2f263e58d0896df000c2bf833906f210ba50ec105022215bc0be80d303ca165c35a85890d661a2416c80bb0fb24b84001857f000e055c20d8423030a1f0c5fc93b50df20cdc05b828916de072c3ca8075052628747f388d5111a230c0148bec96df000c05b857f066e165c0c280070a06077c0d7813316de34243ac8bc311ae16747f388d48f87162400385850dc21b7c07c8be715f601d4184c307035907960f2842308360414088817d0fb2034c001857f000e0c241d987c300a61fec5b092b30b6e3a3c7784b618b12161475a81d30dc20acc14447fb85f641423e1c423083604442b581050b16162400385850f961fec03a814317720bec169811d0f861ba23fdc10502221f2c0be87d901a615bc2b585890afe161416e81ad05ce0c1c2db811d15f61ad49dc8f6a86130794211841b020a04440be87d901a64b842b785890afe065c33783090ff60b9c2db87590d661ad43448a9d178602ec01d8f1b131a261c4be85e719411fee08292e1022205f43ec81e50836108c18481970cde15ac00380750ff600ec5e187cb023e0bec0a147fb9d1e26344c1898712fa25d44b6853503924e1c03287fa86130c24173888f9d1e33d2184c1970afe16dc3ac8cd9181605ac67241e5820a04440be87d901a615bc2c486b703ca1a2435986b1111e065c54e804119ea4b840cb804106124e442028b411d1e10745e48a5d149222dc5078a2513c2) (ReplayFast.packedGroup 6 0xa4c48381af203a0a2c43a869314961f5426c931508d6373c1fe8d0c8fab04145f180c701c2055c17082390cf61adc0888a8102e219a438a810f0526241c3498a35149606bc43a863722ea039414585890afe133432e8a4124921874942837303ba294c1dc88b908661f540328ba68d2718dc334811115020a2c25785890afe1a4c4bb885911c2236c4018533090e122c19e88d5099a197446e92850866238a483c15727c6187243ac9a912ee232230dc1a100b90a4e08780e102ae05c40888a8100060a4c9f1821b043a0ab41578b2f17ea0ee488c80971c890a4e0828be3018e03840ab82e1047219ec6c0810f02e24074072811115020a2c2c480030afe1adc31b829309b2197410292850da60ad410c809920360ef419c88750b6a0de2149c15705c208e433d828b0006001c32d8f3b08d607c487192df012a2ccc1dd8870821f2f8c0708157020a0b8406382390e2a06bc33d8171203a0444540828b0b12000c2bf8007021e18dc3318f3b08d6197c37c84cd077208148688289167a16cc0c28293120e29140ff861a948b06140ab8d5b14e64e3c4ac4907830a4c7c6938c48852715fc2d9818511ae230c4b2931d1031043e5f180e102ae041417080c704721c540d7867b0cd205c480e917502222a0414584af0006043c26680b70526241c4878a2d134228fc6ad85eb0eb208041018d96921f243c51a88db0c7a027c6db490f82ae356c5228a63121e1d6422982011b2d243e0ab83d107922be469449079b0227044e488cb137a26ec4e3824f029614cc205875511f203c44e184758a2a35d21b1c4cd0b5a1af2149d2650006133405b815706f649241b98906821f0414001810f01621d7408a8702821f04145f180c701c2055c17082390cf61c540b8901d0afe2c4c48785b3030a043c0bf8f1b04620d8a087c10517c6031c070815705c208e433d857f121e16cc0c2800322ea0444540828b09b211d419a901d02e21c5458981af0cd203942578095012207540268039040a0a4c904824d04621a5c1b1885b10c232a47e28843021e296c32c89aa921f0384487857f020a2f8c06380e102ae0b8411c867b02221c542dc861897c740748ba811115020a2c082800302ae1f2c5f18ff10d3a135c35084d3099e02cc0c2821d0dad302641d8fe711952f8e08287cb22ea0444540828b01c21b145e34bc9866a11d25e3d01d0b12000c2bf8157018e489426b84d101be0cdc577873b0b72198c5a6895f128a25444ac88f112b60cf40508a631b791b160ab86c495d719a426b88130ddd2a0608285890b0a055c2a2855115d61b7c16982a9026e0a0a0a4c5850c0606bc74791e71b4903865408149022204140708b4f826e0a2a540c149060a04440828afb15d603841454a49903e036e78d889701b6230a51dc1570056375446788ca903f15fc2dc8157189a27244a2881f136528260ab8f010f362542483c6bd0c8e22bc62648018a2a106440048af91ba256c01288ae8ee3055c8ba84cd1076336c07285090ee2257c4ad843312c11dc62668733147623744838a3d0a361dc241cc003016e2724465894512de26f447c9407053a20e24edc83b11ae25944ad889711e218f401d8cc88eb3055c6ed8f2103fe39aa399c1571bc51af626686678c8e26f22d6d14702ae191c4ad8a41147e166c6e18e3089d3230c4af89450ee223c21b1c34d02ae3244651930e82ff15fc2dc8157118625144a8931d112e009c651414982920d8c2d6817e86eb278c4ee89d50e5e44944eb4363860a0444082857f17c61f2c5e4870315f61aac575828a82ff0444069857f061a05fc7ff85b902920c1408285890aa20a2c26683630eba1c0c35e866286c70c146bb811c82ff0524182830d032a0bf408881050b1216140bf870317c61d742a88afb023a047c0a1828b018e1b9c04c935900722fcc6bb84af099a4d2c128850d0e6637b4026817d112e230c49f894512a207049c5417f8b5a1af406991470c6e0524182830d032a16242bf865f0cc613a480e83750ba20cb49bb80d304761d644ed817f0d3229245078a3311ca218401584090cce0d8a4edc4b5097e28223acd01d149628444739315005632420bfc759140626ec4be8ca902b205fa3acc23b0d3221844218667061a0bf4205865905de178c0d689971346232401583628ba3034c11d88c312b224fc4b28963263a102c0e184c30ba20bba1bac111020a13341ba828b08da15445e445d1861a0bf42f185eb035a2502274c57f0b12034c331914702920c14186819502220414001800702ae153c1458f3b095e1aac94384cd212e424401c80570a060ee40be88c3127e251498e8951112e070c013938b171607fc640417d9e3617420a4c305061a06540698111020a1624001857f000e16b4063825102fa153c14584e917c61c0c3318f3b250e13342dc90911ffe014c0a48f1b07820104604801d180513a60be80c704a216b41868111020a1adc27487590bee44523acc54f05161d6426683050e0612bc00180b1061a0654069823b13b625bc4e488f9128a272c4de89c7053a166c62149db81a6451c1828703061a0654904883b11ad20fe47288c70bb223a23acc3050e06000c058830d032a034c2bf81570b723ffc90490910e163c6c62644e9822204140be854f0516031c12885ad060a0c340ca80d305fa1624001857f000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c7a545ff820a1dc408785890d6e0384540811105160d8c3c18687017649f4334857f02ae17fc3b688e70e66136446a87950b72230c46b859f0aba1e6c0ff82031baa3cec733455d8aba30fa399c8e703ea017c2c480030afe133446e866326c618f443087590e8a1ccc4909265119223942f588db00d6223480c80391e3a466c315473391ce133446e863d03ea15fc2c4866302ae230c3998a6b189a2d1c46781731ccd1db6070811115020a2c08786b7020a0d8c334927d0f06162434380bb0eda1ef40fa857f0cc6001c2c28157189a203441d809f023a046c68482a7115e0134373806b1cc1203612384af01ae1dac431880d26c61a5c4ad859711ad20360fa857f0b12198c52089650e6629ac46b47bd848e12bc0c081851e3a0c1c0ec8597023a20ec06b89770eca3f143dbca41122622e44c4852121111db62c4828b06c61e0c34380bb24fa12bc266876d0f2b15fc0c0818503b616ca3b6c6690b12000c2bf81570b721db450889510f2a235c78d809b120204746849087102e2f223b6c1f50b1215fc0ab876d0056235c62687950136197c68489128edb25944af8795004e225c0358959067a14cc245880d10061db442c8a71245e23c468489668f2b091c0ab8c4d01b218dc3b5886311fd17fe08287710b121adc0708a8102220a2c1b187830d0e02ec33484af0f2a1edc26685ff1392232c4d9824f0f7203643b588630d2e165c2cf932c8f7300ac01389451c16227a2ffc11115020a2c26681050b121adc07083630f061a1c05d8669095e15fc0ab92df043217fc10e90e326a60a341578637030216e43ea8d81107e1ee44c48a590bb2297a3dcc14b11fe093c43188650ed60364904928b00562d2c4f482bd21751ede3da89bc8f2b04143b8810f0b121adc0708a8102220a2c1b187830d0e02ec33484490f6a27244658795030a165c4bb81811fce0c1c08e88f88f2b03840828a8102220a2c35b83630ee21e0c3da85890d0e02ec46584d90afe198c4a2879514d61af23cac10f15021624001857f0b0a0de446b83391fce23e408e811b1a120a9c1da90228f07135c71147718d6e04140708a8102220a2c1b18589000615fc0ab86891fe202ec26984cf0d421a7419b85cf965e08742a9c18506b226cc4de89451196173c72488d7130205b422884551eb50d660c28157043a000c2bf8337189a28245318359140a28ec4ad435982ae3924a038dc306b225421b1c5890afe1b1492180c7244a2f3426b8bcf09a2037c39d8aeb15de16e45a6895b12ca25244af894512d24d8c16390ff272d09d64eb89930be2279a087c105026604141b182750f2a08343e582e1021e0444540828b01c2055c7f583ff179a13a638a823886c70444540828b01c20414274855309a60d8c351c825120d0d8e351811115020a2c2a984cd0afe1624269815701c209d400184e901664b7c331810f22ea10041b78369030a45741b1455389d20444540828b069a154c267810f15020384088810502ae04d409980c70802209411c4553869a13a4087811115020a2c07081050b12055c26c81350266031c20083fb0472142438a869d228113a613a811115020a2c070815709d2037c96f44e982222a0414584d5069a13448ba8003017213442bf858909ae198c00184d5066e2bbc2dc8b4d20dd09d6087917502222a0414581050b1215fc0ab827502661dc41fd850909d2135c26a84d101be2bbc39d85b90cc62d344ad895f11e225144b080a119d513a60038275150204140998111021e1dc41fd8509020209ec200813501ca0a2c25780e10b16000c2bf8157018e08e433488250146154c26984cf0d421a745fc87830c962c3419b8503148a1cc427489c1136626f44e1889f082e11d2274c0030166055c41d8c4d11ae22bc478852109d11dc60828133026a09d4087917501ca0444540828b01c21624001857f02ae0d349438ad7179a0da426a84d30166061411c87b5104a198c41c877107fd1ed62c4857f02ae087410c86f90cb9062e47d897113a627644508417013a1484013818a8c5722fc463803b111909d60888a810516038408285890afe1d74427827509ae13449b08d9084eb04143e582e101c2213c14481b501de03c4087917501ca0444540828b095e055c35b8a7309a61334351862b018e0cec56b8369219a08e40c286690e2a2dec1ff838115f21ef43da8291057a09d413b890b14a61edc29587b88f6b27c44f787b513e509d614882bd04e91ef64d189a513421ed62958515091613d4408880484eb093c397814b036a12bc17c87bd21761dac3da886501ae09d434a80990c6e080c87186bc95f3239c46488d111861cbc15e8291049a2e4c4a74a45829a2912539c10501de03c4087834d026618aa522c14b111918ae54080e102220414200862b120f1b14063410f820a04cc087484f856a1d72349c00703aa072c03a45a78b12161437c85a68527001c2c281a7229d043e80e917501ca0444540828b01c204142c480030afe1adc5f182e1021e135c26a84d101be02ec19b8aef0e762f1c2dc866301de1d745a682b5129225944a2895b129a0a24397884f036a08b2087c10517c60b8408880e102ae031c11c8715021e0a4c3ea85970d260264871861c90eb297c33a89128fab044430c4693822203845408be3020a055c17080c7047219a438a867b021e) (q (ReplayFast.packedGroup 6 0x1c6c30146a382ae2fe406980e124021a8c9c946f782ae1fec0cb8b3125be1a4c37b81428e671ccc070854b098e0a2c2118e8b0006001c40280570ff62cc43498142900b1ccc07080bd0b0a001c745854b098e0a2c2118397085216242bf81570faa180c1708801043a201432e920522de45a2402c19701c2152c263828b08461ccc2c280071d160e5c05e84290faa180c1708801023601040ab821d000615fc32d83390f6a09643b18cc5180a22bc04e88f1004a2242400c0e10b12000c2c293db0ffe48148b4913b0dcd1f5607080bd0b0a001c745854b098e0a2c21183970b12000c0ab87d500ea04fc22b935327c64f6c3ff920522cd1f5607080bd1d16152c0018157028649f417d82fd03ca086c08f82190edb196c05947338e661db23acc5850c0e1d644d4476d826604d407080071d16152c263828b084610a400190e303562cc402b8821008221c42c28607040a223a399c0e10a96131c14584290e66108c37b913b0eba3912399c099026a038405e8585000e3a2c2a584c70516108c1cb84290c6e085410b93dd05121bdc0cb8733252e0d9c1b681850ec61db43b88a8f1172225c6f088b68ee3262449f8de1130d1db65138a251bc225523b1c197118e2364547888c8e67065c09980e1017a16140038e8b0a96131c1458423072e10a41b185890cd23e1c34281af03be06142cb8fad0e6603c43ac897711b6231c47188d9111a00fc5a24759832e28d44c48a59144e22e401f85eb19e91cce07286b70082081443a897709b11bde08991188d7b2914001800700ae16141cb852b0dee1af454788b9111a22d445684c322491af64c488c70d7a226a37bca2711b222a435ec02510991a8e00181570caa2fe43ae80b28bff20ec60488f88b9f19e43944555804a22a2295ca6712b113664748675117d115e16e81ac86c7030407042318006001c2138053077d04461f0834a821f198c082cb4d06b22512070c0030afe055c082811101c22a041458363021e135c26984cf018e0d3419b82d904721a8434e85ce821f08c40888a810516038408288250d8a043c06f80c6821f04140708231104a1b140888a810516115c912810e88af04140708231104a1b140888a81051616242bf815709b21be410c84570cc513662c4857f08ae1972087c10501c208c441286c506c6043c0888a81051613645e3811d1a120a9c26c8157043a0d3408280e1046220943628363021e0444540828b0b1215fc2c286e10dce49f428680c7178e0a4c6f684d115de046c02885b9169a3ffc90444d986c608c40878a81020a16242c284d90a561b84373927d07de1432295c4d902ae08741a6810501c208c441286c506c6043c0888a810516162c2c4857f0b0a0b4c9678143018e0fbc2688aef233216e436f8b4d0bee482226cc10f020a055c26c82d3161d13660ab821d069a04140708231104a1b141b1811115020a2c001857f0a56136419b8aef0b72207c5a68a09129225340f189448a57044454085238516115e26880c686c708c40888a8105160384082858908862f3c26786a284630444540828b095e0384082858902ae1adc1b18669046210c492b912108862f3c99f845d26b2116c2679287043a1a0c94283f90dba0f4c22b8a4b13924c54244ca630a563c4a22bc157043a115c52689c113e248bc14a863b10b621cc37b85230772287a22bc24f02ae087422b855513661ee498780d9116212222aac1570c76284c51b833d14c614ae6df8e3a88af23fc42c885b100621cc2448487261e1554299905f0dee28da1e9c157043a238447388cb11aa23a446d863b067a298c78942318d6e04140708a8102220a2c1b1810f0b12000c0ab8231069a4074943836f09aa134c5dc86831f1e01ac2868a4507a61cbc2958099165e115c31b87d511c2237444688e310022392295c5890d6e04140708a8102220a2c1b18231069a134c341810f09aa2ee45e68369250e19a42bf87b50cc61af43b6873287a7162435b810501c22a04088828b06c608c41a684d30d06135494388e708ae1ed43b689c884631adc08280e11502044414583630cd2043c25785890ee20b8493e87830d0e02ec2ff80990eb2115c266846b07a608c42958a10846325dc2cb81850c3208c498e43d3821e04143b882e10b121adc0708a8102220a2c1b187830d0e02ec2ff87ff0eb2115c23584cd013249f433484af0b0a055c373850d07020f4c127897701ae165c3b5818510c61d8c5098951245e08c44d993e30c3d1d8e2cb81570b32167c4b189670c3e48bc9f1894487a7026402f8a4b1422201406b87630ed21fac3a283d316f601ac4d488b9082e009c57843d3942228d498a84090a660f4a402c24b0f2a25923ffc00302ae0a0c15382a3016114ae00181570a2a4c34058451581320ad40578289023e27240da808700724e2c45c4457813204142c486b701c22a04088828b06c61e0c34380bb0cd212bc001857f02ae2cbc31b865d0da21ef45298a410a2a292c295843308ad1ef6127896b11fd1d6604c81050b121adc0708a8102220a2c1b187830d0e02ec33484af000615fc0ab88e10eb2133459788dd0c6e197436888e30a5610cc28a8457890e115c3ff88048eb302ec14584d917ea11ac3ca88d511ce15fc0ab85b91186167c9d18cc11baa1d64465821b1fae4f8c157861f107d1d660ab8ca30402) (ReplayFast.packedGroup 6 0x146c2b0864f0bfe14b22b0c0d30afe1ad42b092d11e3a16da2b0c15712ea25bc70b8c4c8a5b1a6c0cb8185204a24fa28dc0e10992034c0728363275e4e740cb897112de23d44bf82410532486a27ac0e10a961324145840501a6039407585890afe001c35b867905c24e4c2e782050d6618dc2f1933d0cca165c9b5861127123c740c0884508c223d44c581b5077e277a240c0e10992034c2a581570d4608745fc82190caa480417d918b0cf2173c99e84ac821b152c264828b080a034c522810d136626bc47c889f0f72090401d829d971a0a72086c0d301ca1204086890100762292086c54b09920a2c0c680410836109414b8247000602c42028a450f561304086802700761d6402e8c31120a2444113822b0cf22ed448b410d852e039444888b7115a026c39892ef114e03e445a851b0a5a3fbc0864481852e091c00180b109ea1eac2aa802b004e225c4488181013606d424045558eb230040ff8bfe89eb0a5c12389d31202229404d81c109032e849778cc3044e21a20ccc0eb00060d8c24084f50ac21e540c281db060a09642cb8199016216c42aa8a1111aa274c48088a5136600ec04d92ef0fd2330a2aac36301d6120427a85610f2a09640c2859703b60c140cc85b10c56239c45c89130aaa27240e093bc8c570d8c07580030d6e039424084f50ac21e5411d8259030a165c0ed8305033216c43d580b1148a1cbc25f87631002223431588cb038208b446880f911c64f2c475820509b218ec4744801804e224444f809b25de01743f4c22b12ed1eae46688a111f626bc04d88668ec701743ac84bf0e5e291437b888d117e105c14e475982ae319a37bc22b1a3116c600180b102ae26244ba866112de231c70b8c231852080440c4561948a25944a489511186225c478872f049e009c20b829d032e24fa14ec157053a070401d80851806208c60344f581d615fc0b38f1b0b72371c27a85550b3e2404452803b032e25d22aac8b9122600ec0cb898889eb03ac2bf81670b723c6c638448181d60ebe2bf85b3030a065c1d78951118624fc44b931d11e2009c01d8c0a875f15fc2d982b79e3607961968c7081d703ac099813500061bdc07080bd090202c41d785550b0a001c745854b098e0a2c2118397085216242bf8157032e01040f2860719ea3a3c10287290cbe224c25184ab121e07842398d5b1459079624080e10a96131c1458423075e065c02080eb026604d407280030dee02f405881e5085215546c08e8b0b1215fc2c281570d6e06bc0d589350c0629440e68915198a14ac32f870b17fa1982075c48103ca0ebc070854b098e0a2c21485551b021bdc05e8585000e3a2c2118397080a0d441b185890afe1adc0758afb0dce1ba493e805f00ea4024381804113ca198c67788791372128c23085b12486178c3f48cd713aa32e44db40eb800602c42a584c70516108c2148e8b0b1215fc0ab8307060a060422c81970082331433080eb0552197c3858bfd241103ae6ee8197000602c415b89b9120603ac4f5448183ca0ebc2c485850902047c8cb910e8903038405e86f7075e1ccc0f2854b098e0a2c2148555148a16140038e8b08460e5c1b186b701ca04d4099884f0f9603bc3ae90970132065c381863708da082c27a8607035607340da876309022a3c3b844f59b0229142c28007072e1ca40d784ab0eb24a643d584f509021efc89284c3119a232c2b088d08e67000c8cd80b7109e425a0f2c3af0aaa1bdc07080bd0b0a001c745854b098e0a2c21183970b12000c2bf81e50da2197c39980f1240a466a399c1970006010405887330bfe3312399c43b200507961d785550dee038405e854b098e0a2c2148e8b06c61624001857f0b0a1a1430181e50e660c1c38192ed0cc602c421d91cb06ce4e223f4ca451172223445688a9098614b43b745b194660e0c51244f5837a072444e43af8006001c070854b098e0a2c211805700aa0ac401c85550dee02f452284291d160d8c2c4857f0b0a1adc3fd8195036a1a4c0e581430c0e039408987cb01e203bc3ae872909021efc85384a30956472c94c83210a5a0e0c28b83af09ea203c3f445558b0a001c0708e8b0a96131c14584230852000c2aa805500ae0ac43fd81950d26072c0a186070b9e1f2a2aac0e10b0a001c745854b098e0a2c2118397085216240cb8555060e16c430181e50e062a740208cf51d1e06bc0998afb0dd2143481587d516824e423eac97d130e179c4c645b18aaa0c1c17f819701a6038405e8585000e3a2c2a584c70516108c1cb84290d6e19e49c985cf0d6618dc303849f06e244dc2d891930ec64a5c072918b27ba4ebc84b8041273230140128aec8aab065c06986f701c21614745854b098e0a2c21184290b1215fc399867905c24e4c2e786b30512181c89b86f9213e4a5c332813308ca046c020855518091cce0cb80e10a96131c145842308523a2c2c2860308ae07947478cf500821f2c15a811e8aab034c070854b017a06040cb8585000e3a2c263828b08460e5c214867905c24e4c359828906e21be42aa46f781c202f42c280071d16152c263828b08460e5c21480030afe055c39980d317f21bdc02b87d5043a438c410865500820ce40c08c050aab1d8c9048ae70aa91f56001800701c2152c263828b08463a2c39980d30852161437b8057017a0e5c35187d51002))) (q (q (ReplayFast.packedGroup 6 0x8ac0b68b9d0a55043e0ab8cb1196a08ac65f40a5821a03ac07085890afe043c15a838d0f9602948c58d9102c70b842a584c90b9e19e499e9388814b043408782b50e0603840038585021a0e3407880a50a96043c7c084c50f960b8407780e5056a03ac1b186b70c6e193c1169097032e02649ee8187142e082c28a841f069612b409986690e2a06bc29681850b2e3eb40b181f70aaa206426c88cc8aab278c0f189c88a5b0d2c0cb857f0b721af414c88410e5e284228ac57f0b6610bc0c28a99065a1f72116c0e5056a000c52280070d6e044c28a8057084a106c9908d81069606141328289036a1efc1168f1b11ae30fc54d832d0e2a157463e8c5c8a2b29142bf92d1032a072c6c085b3036a074c1168f1b11ae0cb42ae8c5d270a26ba116c949128a08b44a6438d821a043c15a80e10a96162400180070b0a3424194811f159e3e041c682e10dd248141d987fb00ad0e36087810d056a1c0c070854b021e043415a811f1a122b3c7c080eb02860444262832906c616242bf80070c6e119432784ad0cd21a1438a838d030a0b9c9078074871b0ad408f8d09159e02642bf82650b720a6478d8c3f071a233446884d983c6232a1c6cd090132213450884c10a290a66461855512c9043e08680eb01c2152c2c4857f0b0a1d7408784c505160a6432f80d306521b84170927d0b9e19e424f86b303024daa194c2d30ffe2c9214cc0e10a961314145875d0b12000c2bf858505320ca436f86e705c21ffa194c4c50a590a6607084c50b12000c2bf858502362c9423b86e7071a0cd2087c00301c216242bf8585016e199408e8b25060e0c14370818127262922086c0eb00060d8c070854b0b1215fc003810d00720154029810f016213642b086650532075c212819522c20a2c18284c91e3a16e214cc5ff000602c419481b503a60a622b0c0e10b1215fc2c284c505160edc2128b1b16e2197c21d80d30dbe3c7433c85b70d6513660878007000604340298055007203ac1b180e10a9615fc2c292d105661fec8538195036a074c0e585b705323e0432783b708360d2c3498607028608147478883263a3bc214cc57f0b6e000c05885ff11ae230c4a4896312a2225c5468241082a4752087c00700060434029805501d6055c08786eb17f24c64853876d21c5043e8af803901c2152c2c281570d6e0a64072848124020b8410484c50516106c0878b310cfe4f8c87186070c6e026492184d910ea19a42aac4c30f7908262c480030afe055c104429981c2152c2c480030afe16140ab851b0dc21b9c93e810f05160d0426482098166197410e410f88361a4c598410d81d603842a58589000615fc2c28157021a043c28d8209043a4f6c262828b05321b9c296c43b240a11bc1d883348533043c89d8209821a043c075800304120a640c6857f000e16140ab852d17f2196c1d785b9066e02cc87191611ffe010420f8cc5072e335c8d289028a5b03842a5810d021e146c07582090b1215fc00385850dc21b9c170927d0a5a155432e8341240a157e20f8425072d155626485cf051617e42b3452d8afe16dc1d7867922fd146e0ab90d2821f0a6400180b1021e17fc66281911b190ca62bf818b0b660a740c28264831715fc06984c90a35043e0c5810f01d603842bf84c506520ebc069851b97a61ad2194c0e10a961314145818b021e000c058810d01d616242bf8585075e034c32781810b6e48dc33c86e10dbe494c2af92048317000c058810d01d603842a585890afe001c2c2818b098a0a2c20f8425072e0cd45bb920508ee0ca432f86f915f61ba493e84a3253a01d2194c0e10b0a001c2a584c50516109420f8397240a162432786e70dbe0b4c94485cf0bf201d20c5c00301620a640c680e10a9616242bf85ff0316198c66284c90652010227ac7030dc1062e2ff800301620a640c680e10a96062c145842503330104662418b81c20a640c6819906c603ac0c585ff000602c42bf84c90922125427a81670b72409227ac5ff04824e7406b87651f8a06343db800301624bbc2bf833709ea06142cb87e9103230946c58d9f1b3a36841008b2889eb000c058857f0b720c564ed8944821f000c058810d01d603842a585890afe001c17f8143062a076c0e88075083e4d5414584c5099212442dc810e862b04341838afb01c2152c17f8143000602c414c80eb0b1216141d784c90516044424f93910b9e1b84381864f0bfe00749f9429d8afe1e542dc88d702fd0a660cb8199021a03ac001836301c2152c2bf897112ea226c47a8e170482130420b8299041224fc0e2829d01324f6c18a84c500820a2c21283af0b6e1f1a14ec93f12ea15fc0ab821d184e02744bf86550b7226242cf8ae88533000c0588661184d066608680eb06c603842a588cd09ea23544468417117e291401d81990412230c78d823f05390826001815704b21e540c093e321c619549ed4199911a22fc01d81c111aa105c0018a450162232c2aa8f1b118606640c082fd060a034c0a18afb11ce017c468872f01021d1433b419982ae0c1c57d874b11a10436075800306c603940cc80d3090202c408688cd111a22fc465823d0532146c0c681c10076155478d88c302de06040e688e5060e232439882c310d217fc104883e8a37043427ac197118d043600180eb0332120405880e109920d8c08684f52402) (ReplayFast.packedGroup 6 0x13242658445012207940598495012a0dec89393ab03b2438c2d9866306b220e20f2c0e10a9601fc043807b084202441458585009a07b4090c4951fd501ee045808700fe03842a585890b0a01ec3ae92010dce0b8405e8e5702420a2c21584271296173c95e80d581aa2bf2090c07f010e022c03d920105c2395c070854b0b0a125c394837b0c0d01ee2c280070736022c03f80e10a96000c2bf8121040a01ec213804d05163e0457084c7066d01ee043807f06f601ea052c45123a101ee0458121040a213c043807f05c2395c07080bd0b0a0d8c2a580030afe181c92185cf0cd2125c255828b08560cd42d9807b212e02643818637014a07640f98a9303ca0a62052c087011e01fa03dc0e10a960484170807f010e395c2c286070b9e15fc9218497051610ac2d984ab0116081442780bd06c6023402580a5030a1c0c0f9863700f617440f2c52b1b2a220a090c585000e0e6c045808700fe0d8c070854b0b12000c2bf86e905a6395c090828b0856109c216833503ca023474980d301d5079603f808705a6395c2168e8f0b0a182407080bd05521f2c1b1870319ea023c2bf842d084e1614747800308560cd4304815703b203ac2db8bf90c9e02dc2ff8d8f02fb4b646e9412180fe021c2b7809101161f2c001808701c21614263854b0afe15bc7c180070736449c08cc56f0771022e04380e10a9616242c2814324fa0b4c374408780fe03842a580030afe001c2c2806b011615bc2638f8302420794368839b0772038403f808b024205f4263808703ca0464001857f0992001c13285b30b724b443ca805b060a08b2132c07f00d61614003812103ca1b441cd80e10116131c2a580030afe15bc7c184c5030a09944a8895912b625544b0832307063b22132c0e10116131c0be807f00d6048404381e5023212441a584c9098a2d341579119045b04cc08e411985c2132c2628003016602dc08c8289042a44ea0f9c87700b907960be80e10a96022c24884cb098a01fc03585890006001c2c281e501661d74194804d1cc21b9a0f2c0e1011613142c484c90afe197426584c7092201fc035834b02ae08740f287950b7204120f2c15701c2022c2628589099215fc32e821d03ca132c263854b02420b8424880030ade3e0c25783630d6e0c1411d8265030a165c099811d050622aa0f2c07f02fa021c0ca80e1011601fc2c2800700d615bc70a83970a9612442c482a50dce04cc286417d80fe01ac2c2812101c2152c04582e100d2125c9408728824301fc035858500d21824070808b098e152c001857f0ade3e0c264836301d6077430e40eb8b121a142c28609069615fc2d98e8f0241022e03f806900d60d8c070854b000615fc0038585051610ac213842d011604442b38335072e03ac747817d01a6062c0f2813f0511079607085890afe161437c85a70dc21b7c15192530a1905f62c4857f0b661a14090c185110625a44a48965263a19b45c740eb8b0a001c03f806b01c2152c1458427072e000c215857f066a01a42b381110112022c21683630b120b842e792430b66061405e84a302661434075810d0a361b9c157828915921c0c31b85d10a56220c65486f31b2a4dd402e410d830a000c2bf83350b1202c48e58b77020903ae001807f01c2152c145842b0afe109c19a8589023e0ab439982b50cbe11ba06ac42b0afe10b42d98185084e20fc9048ae7251601ec01587530bd62892052c00705123a4c427810080ff038405e80eb01c2152c2c4858502ae043405282ad01aa01fc06984c909022fe4145851b0dc20b842e7927d093e0a2206ac2ad02ae02bc08e821d0cb61d7203fc0eb00060294105818501b6043415683630b12001c0ab807f05fa0bfc170821b0d0a2a743fd805722c207944a4931d178901fe00180eb014a082c0c2810d055a0d8c070854b0b12001c2c281210f96146c08f811d02861b8437480390132017c0be828b095e124403f82b725a2375c4cc805680ff036c4618951112e035420b831100fd05f6001857f066e061406d817d03e60adc4a88a8d045907ce0018007084a4b4402b417581b60792090c0030afe03ac19b80a50416061406d836301c2152c2c481210922111414584d902fa48d40f981748243000c2bf80eb066e0294105818501b603842a580070b0a0484145837509b212b438a852b084a107c1c683971536280a295c32d103913662a5933d0956490a1c6c0e10a960a2c075818501b60d8c0038585084a107c1cb834b095a2fb438a8c5d153609cc8f84375800615fc19b80e10a960a2c0be818506c6001c2c2895112b62a341168425083e0e5c4aa834b12b20c8c2568c8b19121c541e48c8e82fb06140ab8c3f1902254498e915718f50486001857f01d60cdc052820b030a036c2c4815702fa1974368812118cd082e2bf9317161104860be84af0ade043405282ad01d629141b180e10a96001c2c286b7030a04841448c71071a186438a85f706960a4c1cd817502860ee40728375041601721c6c32d045b0614461894912ca4c74127838c8243000c0c284af0ade038423c857f000e0c3411d86ab16623ffc0908057073a08b4461894912ca4c741c6c6f718b908b646b832d191a428c64f417d8ade043405282ad01d603842a585890b0a055c9f1913b04362cc43ae8259262e146c08f8fff0dce14340be92088417)) (q (ReplayFast.packedGroup 6 0x4b4426481ed0515013e0108363032e014401093f102e60224001804f0afe0cd402580e10b0a0c7c478895112aa0cec91d85490516131426484cb0166256c19688c3013a0c8c6e4433b832e014401093f102e602240ea8ffe863f01449f88173032e02240ea8fff032e0144044804b009e038400185852476152414584c5099602cc2404173867606ba010c003032e0144027857f066a075403d858500420dec04a8173071a16dc210834b0c0e12e44cb89a7128237542ce8cc110f60c7a25cc61b143a072e4ac8067123100860cb80510096013c03d80e1000615fc003812d00f2151c14584c50992132c05981cb0b720084240c8d7223217fa010c003016615fc19a88f112b6230c4a88955064602740108c2a82e7000c027857f066a012c0ea858506f6025421093290696181c56c8387132e26745dd838d128216dc045817317d90e362bf81851e3a034c2d943878696304c1c38d4906ae351a1c3ca0f0bd6280a1bac253018501460708051098e132c2bf856f0992072c2dc80db18e22fc419643638ff64aca196c32d26390d8600c8c18867716242c2867f185a1c6c96886028623265c4d4859f1281072e26384c90afe061478e85b3024f0c14960405180a24b4415981cb024e50442c286070c0a396c5238194824f038402892d10afe072c0938e8b05cb16cc2db80d31e39049e0e5859700a20acc968807b000e055c03981af03ca0b947478d2d1a7a35843fd8195214e0c340e981270472361c11588a113c21ddc4a442e580a2072c15992d105ca03842a48f1d228e1fec2e742e5861a06520e5c07b0396074c0c1825324b5072e3fd82e503960144968807b2566052403d800700e2038474585470516287420d831106760cfc30d889d0052265a19dc0030afe0cd40038071063e0cb406993b5065224dc45b8a25141e297451f853d17da1cac25c833b06c10ca62ce8b5514290c7e169808a862303842a3828b080a2874745807b000e01c42c286d10e52173c58f866903e606cc30d833b134e22744cb89a90052093425f87da85cb072c02882b325a2065c03d80e10b12000c00385850ff60adc33f86070c0a45f474586d100fe396c99e841b21420154222811d15a602a419681f301b60b4e00c8c5c856f01cc1fb8e1083e309bc38689390cda248a0e5c05105664b440cb8039112e50444b18419039201ec48c86b71282018404087511fc61de40e586d30da225344b0853101da1fd20e5d1b904de25a2028c1970006001c0f6828b00a2109459e91348293001c03981af143a0524090c33f0116303c0b68c1080a307b41458197007201ec07085890afe001c2c281570d6e1fec090805102fe106c039867f0c0e072c06985cf0dc22d8474792cf0b6e039450e86b512ce23c431b86748397106c2c286072642061414c4121832e07b43fd828b080a00e403d80e10006001c02a82b1032a06d418681d303960adc14d85cf03e2048214dc5890b0a1b7c82086e082434e6400380710b1215fc8a3865f02420b4c14d8311144e26dc2cd82e48537360449b8a59116e271c52d814705920934040829b25f50c462c4857f0cbe0e1c172859b0bae297a172c1571abe34ac1008d82824316242bf865f05ca048430d82d3934e26ac2eb899a8243451c0438e8b02410ade03d8007032e07b40018055056206540e5807103a60c343fd828b01c216140ab8a470c0e45f474583df047248dc06180e301524e6445d81f30ae224ac030899a82ff0384263817e853308b4043426589260a2a116d147000e01c40a481f31282258c2f58958840b3e0c1dd41f3865a022a0f6c0e10b12161429f93a482ff03842c4858508463ca49d2828a82eb15fc2d9818502ea05fa0f2c2e5125a22b4030899c82fb2cbc84b41639232225c4a0895512c625144a688f100c20a3c0738525007a47f20a4c2e50c362672090c15713762e147588e64821b370460d40d5800e01c42bf81570b6e1ad404391b9065a022c30d8991132e22740148ca281170cfc60c40878afe16dc043832d0f223992043c57f0b6e001c0388919112e250498e8a6880ff01ec00386d30da2040a03dc10d032e022c03f80e10a96021c0868091084e10ac1a5856f03d201ec090850701e212b405e8135126a395c0a4820502c603520a4c07f010e038403d808b021a0484001854b012215bc215834b0a0e04d472b81e9095a24d405e80f10b0a001c21383970afe0cd41b1858902ae4804747868519ea2fe44fa80b10bfe05f45f741218b0a001c001854b0122109c1cb81e902ae050c93e9205017a0bec17e919b27b608642ff8148821b022c043807b17ce01fc1b180e10a961624001857f000e16140ab8121051610ac213842d066a0e5c086805b01e20c7c0a1927d240a02f417d86e101d604745fc8ace821b03842a58087021a1fec0a1410d80fe012c04580e10a960484145842b0696023403d83630b12141c2568135021a1b44159868501a60a22086c0e10242152c045807f051610ac1a5807b0a0e02f421684270afe48040b191190b660432090c07b010e000c003856f024203c4893812101c2000c2bf84c7098a0cdc045817102310486070856f010e01fc2a58fc6811701fc7ed80e10a9601fc0438421051601ec284812080f7021c03f80e10a961624001857f000e022c072807b08423a2c1458b5f098a) (ReplayFast.packedGroup 6 0x68e093805102e20394003807b00f2008407086b70346040c07d81e909b608b41a5804f070a0c7c6904385845a055c4c9899503c626449f182ad0436096498b80d312820e140f9431f845a0d2c59082f9063e14ac5dd8f7d1a7114ae590852a863f248c4b889d713a207c629d8291258d068e03d8051024e039413d81f10476034c18f852d034515566a9800700f207dc5908f8a863f001c03d8079024e34840f880d3024e001c03d807900420be44b6891d133a264c2ae89a9271a0a5c29d872f04be2a5c46442f9954a07da0d1c07b004226444dd891f135e25bc4e48147058a14ec0db872f0fea1dfc3bc87990f760a7c4e581a30da617c44e641f1824e0144072800700f601e40108b2b1d2607640ee81f105f2354c6908201138e26ec4d78b6512890be64b6891d133a264c4c88941134e051c162853b047a0a5c9b38779025d07c60ab8d2303ee4e344c8412780a205c4003807b00f203840f28127009e0d2c116817f83da44f40f4412780f6049c0f28051000e01e40ab817f04ce078c07d831f043a4f8c089808e82ff01ec09381e500a2001c03c802102fe24744ce8995058a15542ae82f903e208ec11e8b2b063d1576010896d03860dec4d3455580f626744ca81e502e203841e883cf0aaa07b4116834b1da5155603d81e5000e01e4369837b1d1d0be64b6829f052e26ac89d831e83e301ec48e853b028e038435b8dc5135a15245f286d30dba19e411689ab134a26a44cb872d0a32102425f87c482ff01ec09380510042186c161817f05f2246c0db81f11232058402e41f1804201ec48d81e501c21adc0ec8e930476034c12f82591272230418f872f0296130c14b87bb203e3f8c3a181f1127a2f943698669245e24ea17cc61b00f6049c0f28051000e01e4010857f00ce25f41bd82f91d26034c2aa8095030a10ac2d945558afe25642da8161170a3aa217cc61b03ca055c0ec93e312b20c7c0b081591c4105fe17c892480a3001c03d807902fe01441bd81e485f3019c4f64051800e01ec03c81571a8a0144003807b00f2354417c8555123a264c0f189911a26039c47b80c304d70ab413545559aa6348410085bd00ba34847c4852b905205848f542f9932a27b42f78d531f1634820bfc051000e01ec03c802102fe14ac2b0855d1aa2155417c899d13ae078c02e89bb02c209644ac4561800e01ec03c86ac8abb01440bf852b000e01ec03c802102ae35442aa82f9125a275c0f18d131376039c10d82ad12090be66c082f9126e29644c389e1134e051c29d82c504860a440db92f685f3055c2f5896d123a26a44c982910386051c29d82c50486078c17c8a9713221e04464821d025e029c07388f68aab27dc4ca85eb13d914ae003807b00f20384069939305c73a3c6a8417f80a207a403d80e10afe0794116852b02fe034c26493930d6a0b8c2db81d9051105fe29580e100a207a403d81e5045a00842bf85b3030a15fc2d98127065a05fc18f852d8f86030a295c0e100a207a403d81e5045a0d2c0038079004216242bf858505f60c1c182852b055e0ab437085cf0b66060c19690d70006001c02d8ef10c3625b44ce83d1272114ae18380e100a207a403d81e5045a049c010831f03160c14183857f0b66060c196817e845b131c215828a83d303842c485850a7e491a0bfc17f0c363bc20bfc157132a4e340f18e3e80a3001c03d807900420384001857f02ae01440bf822d03d23a3c16a86d30b9e0a0c1838305054e016c24090950b66060c1968d4f0c364a2a240c003000e016c03c852a83d3001c03c80030902016c0f4852b83ca010465944818006001c0ab82a7164a0a0c08f82fd00ae2cac216828b098a2b32116c17f00a201ec01080e102ae15a42a481ed05520a0c17e822d09521ac2116ce8f000e09d403c858900061a14087811f06f6015a087c00700f2000c02d81e903ca0104087417f82fe44f40f6417f80a201ec070850702ae109c21184251d1e0b542e78283264208b4183830503050146003807b00f203842c2817f00a20e6c26c89cf084e07946a8405182fe0144003807b00f203846a881e5084e120428dc1ed0a0f0a2c26cc4cb0185120600380790696013c6a884d902ae0aa414182fd1656120418f44d98036394a240c20100363d3a18fc9911376019c48f417f800e01ec03c817f0e06055c003807b00f201442c2839702fe0a0c17e8b2b05aa0bfc001857f066a0084070858903da1b7c2869205063e2c9408f80b700ae132c145842d031603aa18fc0030afe001c02d8cf50946010470590f103d216dc1968ef082ff00840018007060e0a9c02d8cf5011e0102028c02100f60c7c18382a9054e05fc028431f81c2131c03d802102ae0a0c17e82ff16560c7c24084d906563a3423793351fb9136603d802100a202a40614481800e01ec03c8021000602e408f84811e22015a240c70302fd0c7e263800700f211e42c2811d00a20e742118f290f620a2c58f9337063e0cee04a81e4863f34745908d7b0c8a35fa028c00700f2000c02d909503ca010465e402180f603842c480070b0a055c0cb805103aa012c0108e8b098e10ac145853f0a9207b437480fd05660a0c168817380f20252093c92313ae019c4c9404f82ae356c0fb899c8043008478e8127071900860cb805100424fc40b9808901c215fc02785b70b72)))) (q (q (ReplayFast.packedGroup 6 0x55c222918b023a0a0c0f086d1063e09b41afc42d084a17e4240426d800615fc19b85b9103e282420280071b020cb428182312412016c46b937725f2183c5c992411bba2124148826d21750c7e2bf85b90006001c0ab841f08361084196870b0082016c6e18cd8861315fc2dc933d0bc616142a38549093a18242398b4d0356252448c896512d2017c163866d140d0a6e2c48af483e301ec070800702ae14fc0f841ad83d206661688608810f028c043417583da0aa40f44127856a0a6a051c03b0bc601ec0708589000615fc2c281570d6e1c242dc934501460bec17e871b05ae0b3c302860903d21ba420f8199068202fc093811d23160412051c0e1000605d405f80b701c213140ba857f0e1216e401d802100f6000c003858502ae02fc05881ad08de211421d80a304720c1424e828b053a0c7c3038309201a109c039431f8042038438480bf053a00ec9a2857f0b7201ec003842d01b60adc634900d03ca30646078c11183a305c60f8355087d0c2601080e10e120a742028175013200ec9a2857f0b72178c03d85890b0a055c28a832d0a061c0c38b86e700be0a0c072920926ee183c41e8779062a0c244dd891f0a7604aa184c15719460c243cd431597f63942184c15904021dc4463429d8842106c20f8514814700ec14e80a2835b038401d93450b1215fc83c81ad0d020a6c14ec2b50e0506b60708585095a42842b5854724e105d60708709000615fc05f81ad098a11dc2398335093a0a2c213842502e906b607080bf00764d142bf87090b7206b44a289651186256c04f863d1b4e097600e8dd0835b038405f934502ae235c5a685ff2316342408e829b060a13a2093c0030afe0cdc2dc81570bfe235c6c7894512a224644b4885d12b623c46428dc306be2a340a3853d04de1484841403b804203842c480030afe161401d870900a24a0c09382fd061a094c12a81ad04ba07b414d86df051602c41a084c70bfe16e446b861f2411097609383050e0508364dd85f1132107c66ef81e8835b049c182870300f6049c18682fd035a04b4070803b0e12094c22c82550ade0c1494180510042162400180070b0a055c14d86e101622ccc141808f160e11cc2ff90b511ae0c52093c0e100764a0c028822308f21624001858502ae049c17f8307047202fc24b84a303e2099c381829b0dbe02c426d84730bfe36cc7ce92ee83e300ec0709283024e0c1c0f0c5890b0a13d2093c03b0b1216140938289059e13d20ccc28b1f02132c597418b8a7a04c2093c03b00a20384384807b0b12000c003858502ae0bec11c84a9017e125c251828b024e0aa415a86e901f602c428684730bfe062c1cb8e8b0842107c14e41278076055c17d823901c212a424b828b094602fc02887090b12000c2c2829b0dbe1b84058827b08e614342ff81270317109c21184250539049e01d81570472038425484970516128c05f80510e12001c2c283971cc63a2c210829c80a303842c4858502ae4f8c12893ed0fe6086c34082af0dc100ee02880e10076151c0018021000e049c02b84210516132c043c07b018501460ab818b010e4f8c028408781c2008401d8127010e062c0cc80031d1615fc19a807b0b12001c2c280b10172132c237843b160e078437386e90e060b7c18441e182ae0b44184828281d3247c4b788f9138603a46654199a4f201040018e8b0afe0cd42a38157043a066459685ff09960a2c0f0841119ae26da0f0c15703c22d441038cd283bf186c659418b810e049c070803b0a8e008403d81f1031613641458421083e077a0c5c5471d1615fc0c5841f25b60a2c26485b883173a2c2bf85470b6e062c106832d08420104679420d8516025c26583ae83e301ec0f893cd018507c603d800700761aa409380870042010400180e11d1615fc19a85470b1216140ab86b705fe0c1c18681db0f2a132435893930e0633d414586690dc210141418b0715fa11bc76686af200e0972043c12701c200ec745807b000e021c3548185034601c40f8879503024e4c17f83070e060a6a0f8c0e10a8e3a2c2bf830501a6047c2d9820d083e0ffa0d1c1cd03020bf40d6417d9236018444d408781c200ec2a38e8b0afe07c404384c90d6a0a2c20f85b6810f055c00180e1007607c40be81271d16008403d857f000e16e418f805100e2068c15a8e4b222a0cb4043861b1a9d068e09380e10076151c745802100f6047c10681a280a316242c2805103590c7e070803b1d1615fc2dc8157000607c40be8127066a151c010807b05fe0c1c08f9097041a068c0d7924b065a1c0c14d919f063e04443ee80a9070a1e2445d884113fe00fc4ba4385927e4e9c4aa431f8a8e0a2c24983f882fb151c210828b012e1314265830702f907c609380e10076151c745802100f60bf4186830501a606b408f820d24f6068e2bf85b9000e01c41ff841f065a021c3818d4f0c36392a093c07b01c200ec2a3841b0a0d00ee03d85890b0a00ec5ee805185f61c0c616403b804201ec003815700f201440728127034607c44b6891d133a264c44e8147058a14ec20681c1025e1dfc3bc8745010200ec47b80c3063e264414b823d0f762eb45d28201174507c6093805102e201ec01086b703e2099c00380790aaa34820f8c00700f2348417c80e501f607c418f80c283e326c44dd891f03e225ba18fc2ad0f85) (q (ReplayFast.packedGroup 6 0x266a126c60b0516001c2c283c3072e0736211834b095a070e0a28184824f01ec074891d004225b404380e10d6e049c2b585290a8e15244ce89ad059a4a3c4d38e8f0386102c388888710864b8c3074127804203a44b6808700f60a2c0938427085a06b64cd85db134d049e096812724c2108c4ce816383ca0d2c094cd491aa20f246a54127913a25b4001857f000e015c4cd8a8f066a0dc40c240e98346021e03d80e1000e161404380e90a8e0a2c13b841f20161812074c0870bc601ec07080070b0a055c35b86090c0607340b78127051614a429f81e902ea066412682d105060a2402f82b701ca03a45df804d02c5049e2c286030c12001c13b855b201a3da2043c07b0e2a4d2c043925b1445021e07085490516021c43e8184810f01ec070854905161c549a5871b0bc617dc210841b07be428406193cd00060084003805700760c1c043810fa12e4f7408f4087860e06d403d934b0186000c010800700ae03842a4828b080a00ec31b81570d6e010458382832322421436881850b2e021c48d88f512e6262c07389de810f332c920808715ce24aa043c0e721a901460a3814b118100ee094810f024e014401d807b035a021c14b870303d9049e17d8126835b1c0c07084cb098a043c09480510b12161436f86e101ee2c8c2ac80b4821f014401d807b0e2a4d2c92d80e100761c54028934b0a9201ec26c810e8147028c99286391391043e087828a8253014401d807b025206b438a934b018506b603d805102520dd401d80e100f601440d6812903320a5c26480c31756103a14bc0070b0a0a2c13b824d061109de1f184f3056d04a6094805101c2132c8c8424d85a24d1a0ccc0e10b0a151c0ba819903e104a602881ad0ab2038400181e101620934028803b00f603842a4871b0e2a04a4145424d800e000c010805104be382c029803b01c20784126857f04ee0a5c29f843b06824da42378f87126a3fe419a42978b12161489f4277800e01ec01d800301c20784028825f1c160adc12685890b0a44fc1a087a70309093600180b30172096c59541e1898a4f5a0d6c0e1035a021c26585850b121b8403d805103c2030c92282fb0e05078607084c9175600ea043c5850b121ba40f48051007601ec14581e105f60c1c18280871c3a060a0d6c07b03d2014401d80e10e361c5492285070253021c186810f94360612043d24524b6286c0c140518076008403d80e10b1216140ab86b7010e08740288099035a0a5c10d8b2b051a0ab415786e10e2a4e4c06184cb015a0a2c126892f123224e4491893b0976147c31c823f021e04a42cd8936849b10142f1824d021e48241628147053608fc15f827726ee17744c34277828e06fc3e087bb10861ecc13b859b0c1d09de488827713ed043e2fb85f9084a043a15fc1470536244c4c48a4113f2297c0df851f249d0a6e396872f14bd09de0738276849b051c4b889e31292274447d89d9037e1cbc12682bf0a42493a14bc08700a201ec27c426d8da62532114c4c301ad06b689d81ec82ff03a40b1c92b14563a14137408782fe021a074c16301d204bc3bf87810fde22243888a39256a295a0b1c92d1266145c95a838307ae1fb2074c14705da0b341628a3914c2295c4f384070ede095426188ea810f038404384c71d1600ec010807b000e16141458423284610a4303909f0e062b9c4bc92f51449028e31f9324810f01ec07080a3010e0c1c07487030a3504862a385490c0503a6043830d05fe028c01d85e3004201ec07085890afe10142b5856f26d6185424f933d0d6a0cb438b80c30536038c256907901d204840b189af1366227c0148bc482c7055c14b8ca3075625d2090c945052e24fa074c503045225244a289511232259444b8a6d047a0b149d94087814600ec2f1802100f603842c4857f0b0a021c265933d035a0bec146830502ea0a2c202936b0e720a6c25680e3013241e418a8121065a03a4210860302c61b441148949128a25444b28967129a078c25f87a884530cb41144163884e15fc2c49079088a02a413640e9865a4dac07084cb267a008403d85890006001c2c286b7056e06ac30286070836015c18f8445020602a4020816313ca03a40ac8cd8863f008403d80e108761b441c28e4b03e622ec2b880611255048604381ad060a0384265803b05f605d414580e3267a028c9b58739053612b4010807b000e16142168425083e0adc0d5860903ca0c7c21d86d11c9604844a48951123225944ac8967112e0b0c25f872f11da4eb218fc589088a02a424043158afe162401d80e1010e132c99e81ad02ea028c145936b0e720a6c256830505f6038c83c8007108a0a34010807b0006161415482a7017210ec36f83150bee0d7a18ad33d0006001c118805b04da01043c4939884db0cb46c0936b080a178c210871700be09b4114c229047e09344f1426d9292254448c896512c2256425f8147058a137c54342298a064ddc1368fc3062a0c7c5e28a09044e08a4756431f92e205644d7426d97222f2a0d6c0e1010e132c01d858504da0a2438d831f0516151c0d6431f80761c6c2c281e105a20c26302841f0c1109b6051808700760384265933d00f61624001857f000e16140ab86b705fa08ec06980dd05360c2414584ad04da11dc381843b066a1b9c1db93f5050509b600388450076178c010807b0b12) (ReplayFast.packedGroup 6 0xf6c045893f12ea25e42098cc08117000c003805700ff006c9c8401f81d2021c01080e10006001c00f8e8b0a8e0a2c210841b00ae01fc1ed83e3052d01fe2bf841f0b6e01fc0d78941134e265c2ce808a80ff000c2bf841b066a107c2db842107ba3d1c03f893f12ea210444d407f800615fc19a85b7000e015c34f807f151e055203fc0030afe0cd42c4858514022104454401f80f60384003801f00fe05d42a481e902fe01e41688bdc82ff06bc171417581d2021c010807b0afe001c14581750846109c2db8073029206bc4a041758afe001c0a2807900e6508c0888bdd011216dc16f8175127e1f5450e41758b0a001c1cb8b170afe16dc001833502ea25545128a2b0bce28720bac57f0b6e0f342ed8cd7141e0eb46604145835e06b44b6407f803e03a4010807b000615fc003858500fe0a2c2168429084a01cc19a8397035e049a03fc01f01d201ec07080070b0a055c2b585290a7e15240f48175163e465430e891d00f226744d682ff036a07741668283113a0394206812f0efe1d140408039077a0a5a00fc07b01c2001c2c2801f00fe109414589cf0a9207a40cc8145163e0b4443781d1056e06aa03fc01f010e01ec070857f000e161409089350516108c213834b0b6e0adc176832d1832005c6b8401f8bc6021c010807b01c2000c2bf80070b0a07b414982b702fe048449a8603051608b4202811101120cd42db84ad057e0bb418486d100fe007c4bc892b144227ac0768ddc861300ec07085890afe161481a86e685db034c91b401f8afe16dc2f1803b004201ec2c48585003e1b9c22280d30cb6360428185db123625f44ba89851312051c29d84bf0edd0afe010807b0da61b74573857f0b6e000c19a85890b0a25e44aa8a19144a24ac5008a2114524e445c98731169214ec6608519108e0d4c3a3417f800e01ec0f6807903520adc14985e301c2055c35b842d0bf20a2c294853f03d205d4141828901ca034c0bf41ed81c216140f6828b03d204840a281f185a22a7a0f6c0210b0a001c1cb800303e2180c303871b1cae07b20f8c585000e0e5c001842d03db015c14b4129927e25d4045833f17d9049e001800700ae25b44cd8a8f113903a6010807b01c2000c0038585033e03a4093807902520514303828b085a109402b8397052d04a6003807b033e049c03c80e9010e03842c28129051614fc2a481ed03d205d458f82bf05c600ec0ba8021000615fc003861d05fe2cf40f881c31bd2425a15fc03b000e01ec0cf807900421624001857f02ae0ef41dc82bf0656354474791170c320bfc18681dd0b560a0c4df8662857f000c2bf83370c9e16e46eb829b865a353a094c00700f6067c093807901d2348404380210afe15ac14d84250846109c2db834b029224fc4ac8963032204a42f58acb19790a6e001857f000e16141cb829700ae10ac216834b066a0e1c56c412781d2067c043802100f60384001857f000e3a2c2a3828b025a108420f841b00ae16dc19a829b1a9e070c1968845024e0f6425686791aa20ca48dc429b8006106c2108021000e015c03d812d07b60a5e6908d4b25b232ca074c19f00f603842c280e9028a0a2c0be83df14c9072ea168c6882fb1614303842d03c905162a385490c1103a60e6861b010e008403d8003000e03a414581450842106c02b817d02c7064467a414580ba073430d819f0afe07940e5842b085a05b42db8ef081d301740e6861b00f603842a381cb02d631ca043c07b01c2001c04380e9033e05142b585470a9201e49478e8f1aa249bc0f2414581d2067c043807b01c211e40038585051604b40b18145108a2c7c26d93571aa217944178d4c839b186c719414580f603a40cf828b025a008404380e1000615fc00381451d16108420d8057066a070c0be861b19ea064471941c39a42070c0ef819112f20e9c1d68d66828b058c03d80e9033e0a2c0968021010e03840018007028a0d44116842303ca015c69081c303be17ac4be8b89007e28620e1cd7b25b233d20a2c16300f603a40cf828b025a00ec010808701c211e41a581cd028a176c094819f03ca019c213892a828b038423c807b004200ec04380e90516058c0e6819f028a070c0f2414581c211e403d80210076021c074828b02c607340a281c3884e2c2a0a2c07b01d20a2c070803b02c611e40e181bd0c16101421788ad077e00e40408757108e06140de860b033e15fc2cb85b3028a183c34585e90ce64d220e1c34b0c16000c2bf83372266070c7f441cd8696386c0cf812d000615fc48d897512fa019c2f58d7b1ae60734213889b049a35a419b91330892416c6bf424d86ae0d5483f41cd800615fc19a8979074635a20b1c07b01d2067c145812d0042021c07080030afe001c0e68163049a499420f842d066a0d2c0f280571a420a5c4bc8e9103be4b646a542978252286454788ac849b067c09680030afe001c49b8987144a09347458421066a015c54788b6849b28cc033812906960db40c24163833e04b493084250846109c0b18a32839b00ec010828b01d2021c03d80e1000e16144228b1f024e10948d981cc824f067c09680030afe001c2c283971d16108420f833500ae24dc4c388b7144a018401f81df1d2103a601d802101c2001c2c280e9024e211458f84fd051609342af89a6849b001c2c28b1f12da09344ce91b30bb6))) (q (q (ReplayFast.packedGroup 6 0x14861b590bc8537084c3e642638ade098c14d864f03d20dc42398591239d147612780d881931314064451b802631b228cc03502a20fbc8558bb08a2b133414544f5846a13d2283c019195d13d69318739229503ce10980f289e711e48564279842209e2274c00d2119139e26589ce89bf132425ec427139d12ee259879c8093250c4a0800a808f230c5458049008d1216299833d09661212258c03300f112a61298a2289270eb40c8874f2585120601792d688fb0c7482344778e7e4efc08143ed87da0a2a23ac36915b510fe00a8c3c88274714860910c880f08ac58043e3892a0a2a1ebc5c122a90f362dc92930b650efe9738d46875f08040ae43ab8a9e2ee21c2c6130b690dd626687ac86bf3334674827119f105760bd815c86a712f43aa4329828e3de218fc2ff28290bd60a582f4862b12c423a43118af217ca184c2410be90a5614a887e853b107414e42f985f23482027c1b3009d0bc61668a0685df0914a0241258b8e0492175c56b1c1d028e22480a285bb294417842a185420baa15fc40d188103ce23680f284fb09f423e418b859a062a14dc4cf13e90a5e44c91b28507153c2b6426f801a2422136c62323bd08c631893d4844316449f341ed899e4eba0f4c4cf2769074e10986cc8383150436341ad8b1e47920ccc2a90e7905fe2668e8c82fb1a1c2a4868481d3065c0e9913481c310ac937408b86323ea2028c4c9051500ee0c8910480430b7416b80c2803f15fc2c480e10076007c26284c90996131c33180e9004201449a990e304421ed42fd81ab04b24de498b832d07ea036c40e4051804203a401d858901c2007c264857f098a198c263856f09961aac9f8879501b6082c3ca808a804303a401d858901c2007c264857f098a197437c8663004215a426380030ade3e0c26584af000e16140ab805112da26a44648997049e05f44cd83b907820e4401c817f043202647d3889d082e07048ea417f932e232412c931712820c440158c7082fb038400f84c700a2265c26588c9098a2684264857f0b1200ec3318569000615bc7c1832302fa1ed412c9317130225020bec0e1003e131402889a10a3a131c4cb83230996232426489a9049e00ec31b857f01321aac273802b0f2a2502028c03b0b12038400f84c90afe131433184c700a209643ca407b8482093c4f1405181c2007c24a80e1003e13242bf84c70b72132c2b7807b00a205f47ff80c3061a0bfc070801f0992055c5d5823882fb038400f84c90afe162401d84c50cc6132c03d858502ae18148be871b0186094411c405181c2007c264857f098e16e403d84cb00a200ec2c484c50cba0084257856f0c6e18646c0832d02fa246449f895112ca230c4b182c9036e093c34c841510ca0bbc85d91b9052209b20bec01f0ade15a407084c9098e15fc2dc80210c32000c2658f8300f6220c0be8b3f2506030a0bec1b901c2007c26484c7065a000c2b4857f0b7215bc7c1817d198205dca16417d81c2007c2648d8100f6132c028803b0b1215fc262865d098e12bc31b8929141e284446a82c90bd2093c34c8a1510ca1b4c85d829113d105de660887b1ba903a601d858901c2007c264857f098a198c26384cb00f61614074817700be05f40bf85b906f6066430384b8833315fc2dc89a91192265c541894082ff05f4070807b003e00ec264857f0b121314331865d0df203a4263856f0b0a09640ec8183051216cc7e8928e82fb038400f807b007613242bf8589098a198c32e86f901d205dc02f900d161a13620bbc0e100f6007c01d84c90afe162426286630cba1be407484c70ade16140bb85b30b724c5c0ed928f05121c6c304817909b105de003818502ee01e4936832d0696017400e8ed682ef06141bd829a81d3131c26584c9000e01cc105818501b603a4087c1e5182503a626384c9041606142b7808ba4da021e1968c70803f008403d8003000e007c0458087021e03a4216842900ae0d2c03fc07f02eb246c4be8063113505562c28007072e4e4466b8cef07962862074c0870116007c02f807b01d1043e043808b003e017c03d842501d30a2c0f4837b03e20792043c08b003e017c0748087004201ec07085850d6e043c1458549024206bc4a0891d133a269c74789ad26ee102c13788871086183c0a2c5971439043e0018021000e022c2b58175003e017c2c286030e361c5c0bf842300ae0e5c49a815700f605f48068239213e00ec0708145226e4a5c08780c30082038c84286d115ce25e450c9391079633ba0a2c17f0846022c2b58175126a055c00f805f00f605f480685850c061c6c11c909f007603842c480030afe3f840cc8177018605140d6808b0ad605d400180e1007624d40bf84230332451400f805f0b0a180c38d871700f605f484f8021000e055407d86dd01f905560208003000e015c2c2839702ae1434141815503da246c031897c83db377466b8895120505564548155113506b6045856b02ea000c070803b126a05fc211902b0331043e087803a83330de4895929682ff022c2b58175126a055c00f805f00f605f480685850c061c6c11c8717213e00ec010808701c216242bf8007069616dc21784ad05da211489980c30462038c0a2d3610152198a045c01f00be03a4043802101c23a2c2a3828b083e106c0a280030afe106c19a841f0b6e1084003805707be) (ReplayFast.packedGroup 6 0x28e435d86710cd628dc4eb8a3504ae07b2114c5d10b8e03440ab815917be2f847bb91b1073e0e842424159867a46c2068c09b02ae3ae204dc5f30eb2174400f8157043e17d428986130bca27cc04d901d002e1552050c157030a1e6c4b0409b82ae1744309801f043e27cc04d80a102b2270c0688a550d76295c2a48229019d034600f86fd05662e0c068422988d202640ab85d10c2628c400f821f13e62fd48848555095a0f1c1e5822914ae1aec37d8a54845319a400f922d0cf22774529823d057608bc3d7876b0f0204c449980bd0452238a0acc0991462007c0ab821f13e61a3c52a86bb14ae1524067846917ea2f5405784052212238c48685552142149c1e3867910aa294a067c0030afe0cdc19c84c71d19028600f8157043e27cc2e880030afe11b40c38339098e108c145854914ae1aec52a922b130a02844e182170e0102862c4857f03ea0564331933112c1026e0ab85d10c26182c97780cf1386028404d890d023a0c1c18282b1030203464c2815912c1026e00f8157043e026c47180bd1736225412f8de702d62582050c9c30b1215fc51e86630cca027c05092291a1222fa067c01f02ae087c4f985d1000615fc0678337067228f426384230516152452b86bb14aa34245fc890d0e76027447140cf8c6e007c001846717aa195437f88e314a6295406880cf0d76295c916854913ba0a2c15d93f9214219a434a830b045d17d62e8801f0b12000c2bf815720f20c0422d8461043a18e42f292ef0bfa17d44e186bf0df6272a31cc01f0a22151429f83688c5717f42f2461389d613c4700460f803a1552305c5d102ae08742fe89c309d613c46fc45fda5e64bba2fac5d1003e055c10f89f3136213c41038e028be7055c75e45ef82ae087400f821f0aaa12244d845e582ae389a2eec5850c12013a2edc589179e12442ebcbb9018917460ab801f1d12005464345cfa1ee1b9423c83c31bd517363418f170d11172e25083688b63038c12a8fb88b4f316c64f816d188d168631693f709ee1112018c0312479167e16a872686670044199459584e2079a199c49908c63a2c19943ed87ba0fb22c6c4a109330044231941b067106866a581a11ce510de73a81a11a990d262e5839707320f6c08f432f865e10dc24c900106910da670680ca832b2af40ca432b88460cac1b485fd088115c60088463283915b629584630a82403a2b0c28b0992133c425455d884e2c9a2adc0692325156622d811e8aab3aec8098df48a57118c2204507888e11043138b1c894b129424683d9065d1296884848d065d0d9e7c692c286630d9c198841b22110996252826488730ce47948336886b007c59c440782da101a1f3c03528410f06916873f01850e4e019918321550dbe970836f06990c961d68324808b0f9c1a58aa7008a4074253842907c50dfe4bd8cfb152104860c88cf0808b01141f385cb0c0e180c09092c484631c940d58608823f13dc14541079da203d67ef8df2808b03d41f389531e820d2c56883c106fe08c40228d070026309a022c35102e2047c2288e2f19e237e41d68191020e011208fc01f27f611e41a88171064e1f3c3fc811e84633d041f382310aaa17321bfc3e70696007c18e83c12236172c312858d16ea3d049fd8ad1098e03d40b8895306fe357421483930236181c30186f10da249a463484350026345221ac197002632dc685852d020e2b0458243c1887214ac7a085cb07ce2b441a584c7226e0f0208fc435023e33c21e0c28b078214fc1c9443987ce0d2c56884c70b9610e4320856124e10116022832489fb214c41385a0887316541f3834b0b963f3427e8393084610e4938871914fd13f61f3834b15a2131c2e584fd22b110e61f3834b1e823572150c20711a5047e7658e2f1bf240846d940f5803e0f9c2e5831d023e156c1c984fd06962b44263828b08520d9c1b686030db2163486183e70ab6254c2e5839706960e4c27e8ad1098e0a2c21486030e36181c08f8f8702e249a436881ab061a00c484f80f5013208e406180ad0d5e0a82194d1cd1ce90a861f389530b960e5c1a5839309fa2b44263828b0852180c38d860703560c347c38239036a00c484f80f506da4fbc368867f0dba05c493485cd22fe0d9c23c822d06a2136c0fa86b7043618dc2b6855d0872057c2838a77065200f458282a116ad141e2838cce88731e347d18559087233c22acc78d0fa2157453b8329007a0c942ac432994f229bc53a8a7b04860ca22b6c52d0032004c2ac8c0327be30ea2aecabb15722a545618ab3047e0ca22adc39d023e0f9c00f85cb12a60c741a5901d094e12547a0842314fe0dfc59c834b203a0d44815847903ea156486c923f237a14b47d5844f257d14b665981911a41047e29683e7023e0bec183855b016e02e455082a7056a15741a58f3308461b8c2b0c7190515157e1a5901d094e3a322aec3e71542172c4a9839309fa0d2c14584291a21156e1f385cb0892463c59a834b15a20d4423c85550b9a471c1b389530ab515561a5832b0aa9047e296811f07ce172c1a5855d0c820cac8e3455d8a5a047c1f3918f166a2b4423c834b06a211244a985550b9a156e2ac83270f9e1fe44798fbd214915666a3801318d115566ae834a8a5b0004551411f87ce05c405b80b915422cd408f436f86de0a2a090c5cb02422b42295c3e70dc9)) (q (ReplayFast.packedGroup 6 0x1624001857f0b0a055c0fb86070c12109427389cf0b421c9417d82fd023a086c10c865d2136078208ec003016e04742ff92ee82b3026c068801f0a7e143c002826d000e16141cb83e707b607da073c53f000e1614264828b01ce0d241f381f681cf14fc264828b033e001c2c2839109be109403a860703ed0016068809b003e055c10f80070b0a0014073853f02b20e5c0b184c9159606720b1c005003e055c10f80d101ce001c04d858502b20e5c79489e90a7e27e412b89cf15961094990819713ee25cc2cc81631c7d095e06880e7003e14fc248850e82b3007c0ab821f000a0344073853f0a1e10ec4f785890afe000c180899501360704745841113d627a41458323091a45c474040e7803e055c10f8005132a034404d858901ce05642a084110a1e07465e8828a82b3007c0ab821f000a27c44f6834302b106760cb89731c4e058e0ab819119d1056606880e70ef61f5a07ac19712e5039e00f8157043e00144f8899501a2026c2c4857f000e16144fc80e70a86448c57f85f90a1e0e5c80e89ed13ee110c0bf89e90b660cf42cc8f0e81cf007c0ab821f000a27c44ca80d1013616243418b9f01ce1504208850f0516110c2ac933f250e3c244f4819d25723c52073c15713e240744f683431e290016068809b0b12001c2c280e702c603d41cb82290a8a0564002868323110016003809b0b0a0e5c114856b0ba2007c0ab80d3071207441d08257000a1bec380909b0d360bec11c830a84af407400f8157043e095c11e43a18b56188212bc157003e15541cf86bb04ae29321cfca4f067a28521c4c0d1000e026c2c28397045215143018bdd05ae032a185c0d301a2000c0ab8bf903da02e44c785ff1b5505660ab801f02c603d480e8555133a0d0c4d140f582c6039c06885d1003e16242a0850f088603d44d686bb13560564160c64f0df505660b189a301ce16240ab868318723b1207ac5d102ae007c06881c10afe000c04d85410b12143c22182b3066a03d436d855508220a2c9ac84cf08ba067410e862b02b20d544d9416381a2026c2e8801f0b12000c2bf81570a7e143c21d830101ea058c0e08e8b05761044136419d8afe16cc2dc85fb0345058e2e881570b12034400f853f0a1e15fc001843b060203d407385e50136001c2c283971e520d2c2aa819d0c1226744d689970d760d544d58159245625b416084c905162b2c2128cd502c50b062bf83cc833b055c00f80d1000e026c2c283971e5217942e885890a7e143c2bf800308760c0407a80e7033a09b6248828a833b055c00f834b0aaa001c2c283970ade0ecc2128427033a0d7c0cb860306aa0d5c0c88987113606bc3ea805f20fd039e2f280d10136174400f8589000615fc003858502ae150c287826d08760c0407a82c1072e3ca41a5855501ce4b142d0848f0cf20674990835502b1039e003809b0b0a034413685d102ae162400f85430a1e15fc001843b060203d416083971c9a476c48e8df11a8a039c0f288f7084e013404842c1803e150c287843b0382448c74582bb9336268419189968567107428a426d82ae007c06885430a1e162422186db25621552114c157003e0344287858908861b6c2aa85e501360e440bf8229159606741af819703224e1a114c157003e03442c484430db615549ac845d043a18ac987419d803e055c565835f032e4c12088c99d13460cf44cb40d18136174400f8157043e04440ce92b101a107a626b80c2833b1614003839b003e16243cb8ad107ca0d340fb81af05e626944ca8f950d821c8c4d641118136001c2c292dd0ba2007c0ab821f045203443cb8aa304ca0442068c09b01a2174400f8157043e37fc2aa8f0d09de27ca068c589000e16149ec84468137174400f8157043e162404d9339014203448008ebb0b121114262801f033a3d1c99d8111a0ee07dc0d789ad134a1b044ca40d1813602842f993390ba2007c0ab821f0c2627cc2aa82b31d1607a408883df01a107a60ab85d10be6184c04d80a105663a2c506801f043e27cc13683c303d2000c2bf8f83051603d42628a3d06463dca159d33902ae007c10f809b014227cc2aa826d00ba17941b7815902da0e22136c09b014217cc99c85d1003e055c10f85890a8e111c30989f30aaa0fcc1f880d183ee06bc4d240a1803e2db204dc01f0136144c2f9805d003a174400f8157043e184c4f98555069640742638fe506da06140508c3f12c1026e06885d103d2007c0ab821f0b12026c222822904da0acc4f689f309e20e0c6ff89eb266a05fc1a542b38b121114224801f02ae155455b834a84db055c2c491c11e1508a60ab92b083d3055c2e38ebc813710c400f815709b614442a185450a7e4cd499b8ebd089214a406885d1003e055c10f85c70136293c4f88a2f12621cac16085550d76051c1e583c5149a08bc3278a4b209646c41d084bf20c105660ab8ebe813717442e384490a5215ac068809b003e055c10f85890006001c11486690d06034c0ac81e9138a08f412b872d0566249c4f48147067a12cc241880725223dc212bc01f02ae087c4fd8a13067a15520acc5d10b8e034400f8157043e09b4117823d02b2095c4fd4159803e055c10f85d1047a03442e381590dda3c4a159c01f02ae095e0ac8554847b27b451c86bb146d08be00f86fa845311242e8801f02ae087c9a1822913da) (ReplayFast.packedGroup 6 0x464c062900d02ae0084061867f047219f414e408780c6026c031803d27ca007c0318061224600f40438bb92311018601e806300c2026c068c3ab0189026e2a383e307f5021e2c483fb04ca255c3414061807a0704031841f014216242c2860503664704043803d00c6108420e80a1000a007c0ab821f01ce01844f988e3141a22d4013939e810f00f40318421083a107c2b7856b0afe161493e81430c0a0bf417f82d90366060493185b701b61acc043403d807a026a030c0630142344c0738933134a018445a403d800a018c00f8157043e017401e8107014203444f982710032355a083c03d000a018c00f8157015a03b408e8271020e0a2c26584d5069a155400b939e820f007c6ab80630a9e0fac0d781070c3605fc48e411d80c600f405680ed00ba007c0ab821f13e6047414583eb035e265409184ef16063bea091c4371dd5047601e801f02ae087c26584d109aa0d344f889ef0866353400d8ed481db150415940ad803e001c2c2856b0a1e4b7201ec063000a007c0ab821f0b12000c2bf8bcf02360a2c20f841d08360cd405684db0a2210441ed83d901da27dc4f489eb132a00f41df832313de04740e68d20823b07fc100811d024636d42328ef68247170c2f486ca807b018c1ed84110836108400f8157043e228c4f589b1132a09ac47e9329007a077c67a40ed80ba007c0ab860e815b018c2c48bcf02360a2c20d801f02ae087c003858525ba111409188950616058c07686ff015a09ac12d92df262103b64d8891f01da270a185c005003e055c10f916b1c7238b427889f282c716242228005003e055c10f81ff0402047413889f311fa13c40548db0823b007c6dd84651dfd046e2c4925881eb055c84f900d0431018e0318005003e026c1388d5700264e7a04dd23900b9019e1cf85f10221018e04d801f02ae087c003858513da046c1cb839b00c626540b1806705660ecc08e80f480cf007c0ab821f013627b408d80070b0a0e5c1cd8063132a058c4f8901d000613dc2a1854513fa1824983892700ce35cc6bf847f1d550ace00f85890a1e2f3c145411d831a40740038585072e0ecc2138423023a19ba0b1c4e70766109c0cb88a312e60476032852c80c71614003811b07360e5c00f8157043e27b404d81af213e50444b980630c06047421284e680c7001c00f8157043e000ca0789270b12150c16f850f1cae2f3c4518acb00c614b208ec0070b0a046c1cd940f0615046e00f8163023a144408d854305660c2e0ac80ca8567047400f85110a86026c08d84e3000e055c10f800302c6249c4f68585132a1824983806715b10476003801f02ae087c0018163124e27b404d89f30566132c08e854905160c2c4ca8067067e1c8c393867905fa0bfc0d0838313d64c8421284270846060c14c41a1834235ea19fc4cb0516000c2bf85850c0e4da443e84250852253419f8335069627a45f68c18861715240038003124e27b400f81af201a17e496282df0bc627dc33c8e57144627e422c830b1145047600f8157043e27b4003800302c6249c29d858513fa047416681af201a05642f1860313a207b44448781069107b600f8157043e27cc00285890e223f2435c8669045619b44fd875f13f207b42224349803e055c10f818b00c60dec451430b929a018c19f859b20fd0ace00f8157043e1624223826d81ce27ca0b1c01f02ae087c12b89f30136039c091c589017a111a04dc01f02ae087c00180070b0a026c09181c1045218240b189ed124e4c1c12b89f31df63b8c2788dfa84af007c2a28510845316140d7802126b5058e0e0809b0b0a058c30481068383007c93e819d818a48b40614163800a007c02e819d04e23ba46ab8b0302c5048e04d8005003e161409180c50186046c91681590c120474083817f04e206766fb8d130c36058a0bfc05d003e37f458180ed1349058e1e7899c82b316140d7909f201a05e4301411d803e055c10f89ed0b0a2654304930720cd046e00f9416820f001400f8dfb04e23bea073c01f01a249546fe40d1a826007c93f409b803e001c2c2839b0136143c59b8af6813b3a3c0f28c1a81371614003839b072e007c0ab821f0afe13dc04d828b1f663a345658425084e0d2c04e811b0bae10ec06885b701b650b4083837f1299034600f857f030a402c2d9887d01a6060417f90e325fe1c9c2ff81e51d1e343a04ec585000e0e6c1cb84f70136000c56593db0876175a04dc585000e0e6c27b85da8063027447e4005803e001c2c2809b01a200140cf803103ee039c1cb86070c1210942a1828b0bb6143a073c005006207dc068809b003e001c2a081c10a1e176c1a44031800a067c068809b003e162408e850f02b20fb45e780e701a2007c002819f023a143c04d815907da4d640ab85890886117410e82b30382087c001800702c601ac018811b02fe27ac4f48b53114626c432888fc82ff039c068801f000a067c08e850f013605641f693590382000c018811b02ae1624221845d043a18ac1af89b711f200f444f416381ce03120acc0e70b12034400f8005033e04742878443013616143cb8157043e001c1cb8075045205fc21389e913da27c4145833d26b211742f7411d800e5032073c005033e034404d801f000e14fc28781590722039c03a84910979039e04d80d102b20e44002801f0a7e143c073843b033e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc4fe82c70006001c05e809b16a5020e00f8157043e018c39f89fd058e008403789ed00d2228c206814d0a7200c42c286030e56178c02f8007085210944f4839713d6095c4f985170ede12ec26089f1017a234203ac06302820082031c01f02ae087c03189fd00ea4b142a4918880eb007c0ab821f00c627f40038003124e00c4010899500f20fbc1fb85f7014249cc39289f713e60bf417f81bd0a62007c0ab821f13a2265416480310bc6008402f81310efe1e640d2816103022532031c007003e055c10f8003124e00c42f1802100be1614382853d059a01d40c5877f0f021e64444871100c6265403c812d0c0a0fbc1fb80a1051627cc35c89fb25a225cc0db81a5010627c406284d7173d020e018802107ee0a2c00f8157043e0fbc05089f307ea124490f4063800e007c0ab821f0006249c010805f00ea018c4e8818b0efa1d9c3c082cd0e56051c01882d72312069c11c9245017e0c140698251129a2d4c4fc89b1098614741779073004a25cc47e88a30096064a031c007003e055c10f8003124e0b3429e87050062178c010805f0b0a19c4336818b13e227e43c084c901a6222403182b704ee01b4145853f259607b203ac007003e055c10f8003124e0b3429e80310bc6008402f91fa80630084018808300ea01840654075803e055c10f8075019a1c8c4fe803113e2039c5cf867101a61b144e840e780ea007c06687230062020c80e8157043e27b44f88021027e039c1a18f5081cf27f498385e704e627da066c021028200c404180cd019501d60418031004216240038075019a1a242a8872117ba01e2066c0210282018203ac669003e055c10f808313da00c4010805f0b12000c00380e713fa1a24341806105b202ec5a980750ab6248413988a3019a253203ac01f02ae087c010808301ce27f401889f113da14cc02f8007132a01d498382cb1f92221c3f782f713d210ac269828a81cf007c003872715fe2bca041c0310042007c2c4808301ce3e5434491230a9a4974170812d03d20a2a073c01f02ae087c01889f10106274407389fd0ce24d0a073c54d0e45035e26880df0e7502b6397820103f22e62041c01f02ae087c01889f1004200140018007015a01bc03582d9132a228c92e80bb037627f45a9872b0596020c11c924501a609444a689f9173e26c4012836503f2313a041c01f02ae087c01889f10006001c05680bb16a612dc010806f132a0b6492e89fd059614d403588a30376153c02f85890cd23e5417989e9082e009c041875105ea3f8c401870f090e10c426e850f13e502b600f8157043e00c40108589015a033c7ca80c509ae0fb47a380a12002034602e921f13e5033e0ab90ea815b007c0ab821f0062001c01085890afe0bf416b812d00e203140768e0b088e27cc4a680ad09a2135426b80df069a16e439d8b4c815b00841f680e680c3001c03c82d717b900c600f8157043e01842a489fd0a96151c018899517ba0bfc2b589ed015a179c30e89f6815b007c0ab821f0062265403085470a962f7416b89d105fa15244fe80070006249c166853f0ad2161458f85290042017c0f688890f02062a030c01f02ae087c01889950afe2bfc4fe8061051602b44f680cf085a10ac4fb81a30bce2dbc4a640cf803e055c10f80ad13da00c44ca8aff13fa008402f8003000e01cc451813f05ce02f4139894d16a603364fb80250bce051483f40ad80c20a2c00f8157043e00c44ca8aff13fa008402f8003000e108420f841b16f6228c4fb8927015a40643a88779031502b64f5803f06c625ca030c01f02ae087c018899515fe27f4001800709962d4c03089d1058e026a030c01f02ae087c018899505ae03040568bdc8063008402f801f02ae087c00180070b0a067c030922d018227f403c812d00e2249c0318e8b0a8e12bc26584c509922d4c4f789f9049e02b417d93550922062c1fc850f0efa0e643b38aa90062035a056c4c9098a132c7458021003e055c10f80030afe4d5424b849104724914128894d0b7202dc5a64061833e008400f8157043e018446884cb017a018e0038079025a151c1454061803e055c10f89d10586067c0108005019a030c9b6813f243227f404d828b00c2018c288822b13e64d0c25180e68137001400f8157043e12bc24a84970922131426484c70a1e033c4fc89e913e619b404d80d1015a382479c84ef1e6103467098f5309de3d12056c24106ae0d5437b409b86123a541ab8e9c80c7007c0ab821f13fa067c01080610a2227cc3b093070bd227b420f89f680c3001c2c283e707ba109c03a403d882a16648fc4021807a018c068806100c6151c01083d907c5008601e806302463a2c030857f0042108420f80ad01b616dc25182ed023900860318547007a041c061814305fe0bf474580210382161414584010992026c302412380c6151c01e81070186050c17f82fd0301041e0318e8b00c200f4083856f0842107c1ec80ad0946048c129818105fe4912091c57f0b6e036c8ce811d865a2072083c0630a8e3a2c010803d03821624001857f0b0a0a2c24a8497098a13242008605020e0c341288253016e198c04a8a48820f018c2a3828b09923a2c0ab823905fe026e2bf81810b723ffa010c061007a018c0ab81af201a104401083eb02860a2c06280c3010f125c11c4061807a018c03080870ad6) (q (ReplayFast.packedGroup 6 0x237408e888c824736045258a4114b2294c45c811d88320c5204dc0051d1613540628135244a133400f8589000615fc0ab809b04a208e401e8219043602cc84d88168237007c0ab810785460a1204dce8b244a001426a9055018a04d407684cd003e1624001857f02ae02dc04d802101de0a1420785ff054a0aa434192fd0b6a235c90440ed803e16240ab9123201a1a0c11c409b8afe13342c48663000a3a2c26a80c5026a489400f809b25fa1a0c36283050dfa034604f80d101cf028c992863b148103462c4857f0cc6000c05b80cd82ae36dc76181ff1c69027e4e089b1137a264450589cd1396028c15e851f0529026e2bf84cd09aa12bc6c085b5010625344ad8963118625044a281bd0296091c15e828f013e4ab2041c7fd00b901d6069857f083e155a038c58902360742037c005000e15042a78102804f265c4648027113901a62fb872280c7034c0c04021803e055c17e83050509001602e80150042001400f939f186900f615782ad041100c610689cc8043008400f85890062018c01e806f0e3a1c7c03485670516125c3c18b8080d3001400f8157043e00f44e880310042069c031806f0e3e1c742c480751702034c144828d013617e44fb8731010601c403488a3029a06044a6823f0f82089c02e409b803e055c10f8021010601a44518063006201bc38e8589007a1c7c03a8b810f060a2c038860113da27c429985f913ee102c2f1805f0fde217c17b8bf68107007c0ab821f006201bc30089ed00ea27c429980630e3a162401e871f170227442f1802100be000c0038927058a04c43bf87ef05ee27a42699423051501d600f8157043e00c4037860113da17e44fb840b0e62018c38e803d13a219a42f1802100be000c003867913f2090c03a892700e6051c29d82c5045a27a434884bf10b2218c3f587790e8e0f54097838109c214444f94075803e055c10f806300de00c4300871d0042001c2c28e4d229a143c59b80d080df007c0ab821f007a274403186690062178c01085890006001c2c289fd0d121a143958075058e034c4ca81a703520a24146808300d202f403788a316a627b43018fcb02de253452282411116071485d4083803e055c10f89fd00ea265401e858900c61a1434484c913a20b1c33480310bc6008402f8003000e249c15b853d00da3f244f688890f024f2201ec0630cd200c42f1802100be007c0ab821f0006001c01e82e9010627e404d922d018227f4493853d23f5020e031801f02ae087c33d808313f9026e01e80630062007c0ab821f0b121a2c341809b224617dc4ca81bd13ed026e00f8157043e27b403180310b121a2c341871d13e212d401e86690bc6008402f8007046602844f4809b00e20314a1180ad89aa0a2a04dc1b50b0a265430381b9129a16bc0c140718062008400f8157043e17e403489f70392228a01ec0630cd200c42f1801f02ae087c0018007013627f4916867b13e227e403880bb16a608cc01e86010bf227b44fb840b23f2165c2cd928d129900f625a806300621c7433485e30042017c00f8157043e159c145803d13da02844f4933f0a1e146413640a18a660cf417b8809091500f60a5872f00c619a401885e30042007c0ab821f07de17dc03580a113ee228c4f98419007a0c544f484cd13dd01c600f8157043e018c04d89fd0cf627e491689f1096a0084018834f0e3a162400380ad018a03342b3807900e20a2c2fb8e0b179e134426a80df01ae25348a38b4c819b018c33480310bc6008400f8157043e001c30085f913da01cc4fb8e0b08162534854859b23ed02b6003801f02ae087c001892700c6026c4fe867b13f21cbc91689f10cd200c42f1802100be001411d825504a2094c5a989b1129a02b416489950c0217e44f689f708161592056c537028e04c43be87790ece1eec0fd88148137018c33480310bc6008402f801f02ae087c2c48003000e1c1404186830182249c29e809a810700c4010801f02ae087c03186690bc6017c00180070cfa27c429a80830282249c04dc2cd23f5020e38280310042007c2c480070b0a020c22384430a22133c1f68397023e10943014083804200c41a7801f02ae087c28789f302a2062203ac70500c619a401885e30042007c0ab821f0006001c2c2819f0596159c304860507de0fdc050828b13e614bc7e488850e8601d426480d305e605bc2b084d7099e1a8434e89f1129a2d4c4f78b2f216610cc2d34075803e055c10f803100420fbc05089f307ee0a2c1fa80630cd21624001857f000e27e43418e8b09963e0c24789e916a61e8c5b583550ae5018e0188021000a007c0ab821f0b121614031873f13fa01d44ca92510ace1824165828b07de01ac25780a1114627cc0a681bb0106274406086c513e2400411d80d304a21e7c4fc8b9f015a26c2041c01f02ae087c031873f13fa00c42c280750c1200841f780a113e614bc4ca806b114606ec0a692510ace0a2c25782cb0c0a1cac2f1800500ba08ac11281611f922534442888b02de076c3a190bb13f21a5c34a859703fa060c12c89b080eb007c0ab821f00c6008403789ed00d2228c206805f0006001c03a88130d8a158c5a980d3129a27e40e2874880eb007c0ab821f00c6008403789ed0e7e27f401885e300be274403a8083051648944f4809b13e21c4c8d182f68137007c0ab821f00c6) (ReplayFast.packedGroup 6 0x106c20f857f200a034c00f8589000e055c84b821900ae0e342db86b30d6a128c23880e680df01b402c804d01a600142c48003000e16140ab834d018a031c09b80f10d8a111c03792dd05161a84267869d027e2cbc10d81850dad04fe001806d0afe01340028059018a04dc07880070b0a01bc96e828b099e0cdc06980c70d8a1a743508589088e0d3408a82ad0aa501be02680d300da016400280c5018e1b1433d813720aa0d341fd81b3083e1f62036c04d1d1601bc1794059800e016405e800500da03f407d8003009a135c2a3828b0836108402a841f257a04be0cc878a8147045c15882b50f1501b602684d701a60014051801f2136013402c84d70a8e0a2c20d806c825b1614302835d06ae3d240bb91b881db1614302857f0b6e25445ad8a1c8147044c071406f80de028c1538104807f227c4b7803f136d016602684d702ae48a4076805917f2029c082828b083e106c88c80d4820b0014003810481db013491484d7000a001c05480ed0516041609b854101f903b6026801f0006001c20f841b084201540cb82c10f1501660269229000a007c2c480030afe02e408a805901cf1c0433240a3800a007c0ab81370fee01ba03bc3bf143a04c460d835d12a101660269229000a000c05c811523ba162422184d7003e001c0ab93a90dfa01640658237050a01bc081828b052e01b620f80d480b3013439c9229000a000c05c8115003e1bf48ee857f09ae001c09b828b083e106c21085b701d21e2a026c07700b20134265834d00d901ae05180e7137901a62c480c10d06158a026c069009a016403b80050006055c1bd86f500d64d5482a80c3098a12445ae8085020a00f45d9408584a61e52034c05900ee007c2c480030afe03b480284cb098a124403481850f2a4c5c1828663016e1bf433380e7019901a602c80ed092e007c248804d0ad201a403b800309961254262857f200a12bc2dc924b020a00f404180db0afe16e44a889651186225c4a0896910ba2e2c28e841703760b2c3b483650e8a021401c818f229224fa082c57f0b7216240018663016e0412076c04d00b215a42b78077000a16242bf834d00da415406280c7080217dc34185630d8a16e45a1409b8afe16e4638815718ce30f404d816d00b9026e4af8965118625144b48b01040219ac3de406d80b201dc2c480030afe055c5e784d101be2ea2026c05900ee1624001857f02ae16cc04d832d00da0d340268bcf09a2037c06b83370cc62d344ad89451b863922026c06d009a01dc002905501d901b603b809b009a0cb42bf85b300b2132c07b404d80b2007c036804d0996125c1e0404d80da01642b4801f009a49cc39f80ca809b01dc1a6801f013601642b780050b12001c0ab86871f2a08dc0968feb025e02540628091060e0754142813f0e6a0134080413f800a000c0038585073203c402d412f8afe16cc2c48003179e134406f80d7066e198c5a685ad128904b62b48005003e1624003815700d641541f78bcf0a164114081406d80b2162403684970d0501b603b809b065a15fc2d98059000a007c0018585025a01ac91d806d26aa04bc82a80c308f24014111813123722d6c0bb8ca7029e3292098ca1d19423cd472a8f48825f0cb42bf85b30b122f3c26880df01ae2d34331895b23721932096c0590ad215bc03b8585025a132c1a693f10c0a1002096c059024615a42b7858502ae02549f882ff0c0a08e42008495018d048e2b7830d0129026e2bf80770aad016603b8005003e1624001857f00b204d409981370516107c20d8421066a03b405e80bb069a2e0434386ef023a097c2bf8077000a016409b828b083e04cc21080ed0006106c19a80bd069a162405d8687026a007c5c086ef013604762bf85b3065a39a47568f371e9a32940b58e5481db15fc2d98185065a036c03ac36118b9016603b80050006001c02c830d060a008403780fb02060a2c7ea841f084201d408e80dd2742425a02cc077000a001c02c806f01f60a2c20f842101360474071811501d90476196857f0b6603de06d8c7081db0164037828b000e001407d857f083e040c7ea801f0b12038c9b084810152198c37e80d5832e1e2a04dc0770f29016603b801f0afe055c04d85470516107c20d84210b66016406180d50306038617f8307050903562bf85b3000a007c2c4858502ae0cb407180e1054e029c07b80a9050a4d7433182d50c0a0352070c01f0006001c0ab805501c20a9497282ff05090386001800700aa01046058ce519b205ac34f40598afe16cc00f8157017e0b3c1428185054e0a9402c832d01b60104605409b803e1624001800702ae032c167840f050a1a0c15382a50552396c97e841b084201543c54077800a1624745841d00ee396c1458683026e0ea403740779d16001400f8589095e1354266922520aa031409a809b04a6491407086690d064bf408e8077025a290203bc0051d16135482a809b02463fac25784cd018a489412980e1026a4914334801f0b121a0c97e811d01da01dc26684d5030a0604096859721c623742ff897680ef360426684d5000a001c2c280ef01e20e643f8812d147e27bc4d088dd12fe06f415e829125c601da096d33f099a16242bf818503020dcc87186630c8d048e2b4836f030904766c08a45000a000c0ab809901662cbc078863702461ef447088e511c6))) (q (q (ReplayFast.packedGroup 6 0x2dcc7a1405781a6133c02b828b08e6126c3584057800a133c14584fb08e500f604d80c300ae013401580050b1215fc00385850266030480e80cd0466021432e803d00d62b142ff80f107360174562802b02ae025c87981ff002a26ec60e8c950796326a04bcf130036358a042c01f0186026c16c8005026e162406080cd0d061c9c145802b203a04cc02b858502ae1334068821d01ea3cec303808504160dec04b40d1813603341198669000a030c09b828b095e00ac060901d02660b6402b804d0b1215fc0ab865f07a6036484f8e5702f2192c06d832d189a034206cc02b0136030c060901d00ae01342bf85890cbe0f4c00f82d9000a04dc06686830e4e0a2c25781330b0a055c30380e700d20dec1258f1b01b231343b489bb1322227c3a282be81cf021404d40d180564c3c4dd89c91366093c2049098819b001406181370516026c060813300ae0134015801f0b1215fc2c2873f0ac61b14114830d00420944304865f01a213342dc80690c3e3a3c50e409b8186015c026802b000a007c2c4857f000e16140ab81370266031c14584c5092e125432e873f043a08a403580cd01e20e6c2ee809b1df903360ab857f0b12197410e806b0bfe09748f9404b8562012c56440c3800a007c0038157019a03f408182a70185033602b804d0b12000c2bf8157018a14fc1a084390516197410e806b092202de0ab821d019a199a04dc05d02ae087411580cd135d01a60ab821d005640744a2937d0911015e02680050b12000c2bf815700ae01a4078809b0cba02dc9f08b2e8137001402b806901e2024e1a080c4812300ac0028091230212c2034c101000a015c026801f0b12000c2bf800702ae040c034873f0aa20a2c24b8817018e2fcc59784cd010a00ac0028101000e040c00f80690e7e0b842a8809323520a2c24b81570b12013402b857f102e000c5f98b2f099a044c08a8bf505121c9c1c28091012f036c0e54093803e01a40028101000e040c2a882e10e4e0a2c39f858500560e6c02b8113022a01342c480030afe0a4c144819301261a1c95084c7016e081498b8fff0f15024e002805702260454015801f00d2040400381030aa20b84393829303260a2402f85e30516000c2bf922d04a6094480e80b717ea13342dc809701b63ffc337832d20fe140a034c0050202001c08180e700ae044c09b9031051612bc091822302c201a4060830d1aee094404984cd0135048e015858504521824145804d0b12000c2bf8157018e48942628f830cba02dc597931727c6187c0754101800a015c08a801f02ae03bc061c285059e030a02bc005003e000c05881010516041408d87d3027a015a082c005000e4baa080c003016602c4015815703c211ac22f846902024fb45e3410182ae4f8c2668569089207d40158005003e16242bf80070b0a1a0c95082db0fe6094439380fb0202086c26d850b0266427c1cb8607073a3ffc2dc8167020a414c7658ed1241a3b3a082c01f1c6a38e49068e2e810f16fc76e403d82ae00f410c407b8b12132c05d8686809b007c082814f000a001c026909b020101360828123000a04cc09f82af060e007c0158585020a01ec0438727009a0a2c39285890afe06ac24b86070d0e1bec7ff866306ea02142dc413f803e1c02091c14f000a007c003909b01f5021e2a88543029901ee2c4804d02461a140b180870a960544015828b098e0014265813304524d0c01585850c1204fc0fb807b0456017203dc02b003e275c46689e313ce27644e9840900f61cbc29c8353213623ea0b1c1510b12110c0918087009a00ac002801f0afe04dc063828b01ae2f1c33182b50df905460918087000a058c09b85228247021c082804d000a088c0b0825304aa09440a88163026e04cc14584af099a048c04dc0db0135058e2a58f8082c316240ab823901821a0a0a8c01f0b1215fc18282510cc61bf2043c105029e0134002801f0b1215fc003815701f60ad437e8161051605447c0866302c60944043416389b205462c4815082c304140a6804d0b1214fc0a8c683019e032a0a7c01f02ae4c4a0a6c005003e001c0ab80fd02060ad41424145859e4db20a0c02b04ea354209fc9ad135219b44c94105803e0bec38040e7826a001206ac005000e029c07d80fd0fe626d2026c01f009a1c0203bc005026e007c003815700ed028e8a88d3c80ef0a1411c89b5020501c61c3807680df00ac00280070b0a4b4a036c061018501660158005000e04ec03940578a7e0312026c22f02ae001400382b5055203ec0808545089500ae00f8057020a00ac026828b01461bea026c07100da01640018057009a055c0158bf90162034c00f841b084201bc02086fb0e02193c18385ff0302036c5ff40a389ca0132015c02b00e3015c082806d00b2013406980050b0a065c3fd806f051613241a69055018a031c200867f0d8a19ec3508bf10c0901be02b8003000e106c993402b80de015c082806d00b20134069800501ca000c0ab828b095e1324267834d018a031c03880b30d8a1a8434e818506b208744d988cb12de272c47c89bd128a17fc125802b053e147c83a406f800a000c20f841b0842405c3c5405780ae01bc2a3804d09920a2c20d841f0146001202bc06f0a8e0134264828b0836107c002801f00ae044c84d80d480af01b4001806f0a8e0134264828b0842) (ReplayFast.packedGroup 6 0x25b2038c0590b120174221802b203a00f4026857f09ae1354042406980b2162402e84430056407401e804d0afe015c9e680710516135c26a80d701be01a2038c05700ba016402d8bf3007a000c2b480af01c6032c06a85750171017602c805b17e600ac80e8051007a0134002801f0b12001c2c28157089213445ea8b9b051602a403780af0126041407e80cb04ce015c26d8543059e192404a86090bba1a0c14281e5054a348402e837706fa3f742d5846d1c960be4385405d807a4f3402d802b00b24074028805d271a0be434d81870c3e01c202ec02b00b24074028930f1f4a35ba02dc059007a001402d84d1051604dc065836904aa103c054810480b701642c4844300a200f4026802b000a007c2bf80070b0a017426a828b00de04dc8c480cb06d2095420780cf0902041423b82fb05fe02440c9805b26c218249e681e50cba01ac04f8d2f05f24e3202ec0590b12110c015901d007a01342bf805d05fe0c1c18680770516135c042c0d701be2bbc034c5b90cba01a202ec0030afe0cdc028803d009a00142c493cd012a021402e84d724524ea41458665026e0352042c05900a200ac2c2934f00f700ac002801f0b0a04dc09a823080bf00ac00f85850c0e180c39f918880bb15fc2dc802b00b24074028803d003e06bc30f8299023a1cfc05d86ee80b700f402685890afe48a49d480a70cc9016601e84cb051614fc2a5801f000a001c081935d00ae0144015833b007a132c145806f00a214fc2a5801f000a001c081935d005616142a48609094e013c02c802101fa0a9c9b080570aea01342c4857f01c602a40a08665275201ac69f822b1b11016601e84cb20d1014601e802b000a007c003805109960a2c2a5853f0962014e9ae810280a300f401580050006001c80e805109aa0a2c09d80590962073c17590ad23122fcc1b48b0d01aa120408980b9054a3f7402d4051807a01340158005000e01ec02880d309ae0a2c29481050276016408184b11c16150c8c4802b000a12c4025805f0b1219a43448061161a178c14682ad00ba1cb404b809b00a624a450a89e90d760bc2028c07b007a00ac0028589000e01443438255026642ac85b80fb161a045c048405180560014003808500a204e403c4051810a0b5c0284085807a014412a86c5019d01ee03d80a1016101ee042803d0056001400f800700f204ec14580b300f61cfa059c021000a1624341840f215902c602b802b05a2115c5ee40a1810a015c010802b203a00f40268005003e16242bf90ad026642ac8c490b70fe64d743418e0b0cbe150c2fc85b705162f3c26880df00d32d34034408580ae008402f803d009a00ac00280e5003e055c26b828b0a5202dc09d816f09620b445ee85f9150a0a142f1828d054a0144207866900ba1cb404b809b00a626cc4948a1512a202144ba409b805600140728a39125a26ec4ac808512f9025e00280e51262293c4e0898312be02160a3812b059a09140df910080bb00ac51b8a13149a014e25980a080a342b4002403d80a2015c01e80d30302014a02bc01f02ae0382029c05100ba00f4026805700a60a2c26484cf018a001400f80ef01f21f4c060405380a200f4069809b00a200f40158005003e02bc02984b1010a4d72029c0af00ae0144015805303e20dec06d810e80a700f406980af012601bc2b4800300ae0144026802b003e16242bf800702ae16dc9bd86b5012e0a1408d8307054e0a9433280950162014c8498b76812f014401582ff059e02540a4824880af014402e803d0056007c0ab84d30516025c2d580b701661a6c057937b035e015c153828505fe0b5404a8e8f03ca361202bc03d01a60144595805d000602c456280570bfd02de0158005003e001c2c2813b00e612c4168935d17ba150c91d40b3807a134c145805101a6026e207936c812f134c14580d3005646ec3594051800a001c028810300ba00f406985890006055c04b8185026e0a2c26484cf0d4e3d842238b2f016d025e002800700a2040c5a78051007a162426484470056134c1a584cf0ad20014003810301a6007c001858502ae40c406386cf0d8a056434e86a10c122cbc10e806906b200c450e405180ba00f4069804d00560014001815700a2026c07885450516134c267809701662f1c362869d0d4208740c280c1800602cc2c4857f0cca17fc06080691b4e05ac6cc40c1800602cc2c4857f0cca17fc617409b807a021606280518a7e014202ec03d000a001c02e84cf051602bc04281570c6e007c01e80d300ba133c1458057000a000c04d80b1022a051414240af826e001204dc0af16560412049d41900090216049810280bb017431b803d01a6000c0ab8b2f012e02146d9863702ae087402689cb1b1a26f422786ed02ae087400f80030afe37346d483370e6e25140b58c32810b00f406981570c6e000c597805d1b1a055c1008daa80bb18dc01e804d003e055c04c821d00ae017452189bd0406081c3768e4280bb00f431b809900ae025c0ab821d00ba115422982a1007a021404bc0050b12111427d80510885021601e93710056000c2bf84d309920d2c19b930f1e45017631b81570132087401e80570bfe034c01580050b12000c2bf80070b0a1c2480e8443018a04cc36280f1026e19ec1cd828b0452177426986a10c12080c19b930f030a00c44de894506fe)) (q (ReplayFast.packedGroup 6 0x7c01380590abe4c840698181060e015c02d83b30e023bec76c8ee3079608f202dc027039a33d40c8807d113501660e6803d00560014001842f202e0dc467a8493077d009e0d7803d000a000c013889d084601f480b8cf480a701440158005216e06bc014803d0ad6007c001805901b6014c21190170a5a079409a87271d1e33d40c8807d039a227202cc0510056001485b81af00b204d4026809c80b306bc01e856b0056007c3938e8f18e5014601e802b000a007c00185850c06181c16f804d00a204cc4a5909f0cfe405c02d4053918e226c012893e80a300ac00f803d0ad616143018607005200142bf8423084e42dc80585b701b6014406386cf065a0b4c02c4051807a109c01484230056001485b85850c0e402c06d857f0b6e180c00f856b258a19e41968074809b00a400f819c808306bc2bf85b700560d2c4ce89a7132e25042ce865700823d541e58f4880830f441e78f3c8053010401e856f0ad600ac002801f000615fc003858502ae00a40268429085a109419a8073072e014402984a30a16040c07e802100ae07c4153936101c6079414291dd05aa4b94304805e80a7001c0158585007a10941cb8051085a01cc2bf800308520cd41a580bf0ad6001400f80530c2218549b482310ff6405c03f802b06960172029c007005601cc1a5801f035e41dc0f28ad9000e00ac2c28397069606bc027857f00060cd413a8053133a0aec5dd822b1ad9014e015834b034235246098067077d014601e856b003e470c01e856f000a001c08180fd00423fda026c041007a0014001857f000e0184211804d066e0ec41db8053089a4fd2026c04d00a206bc020802b007a018421381e50ade157c211856b000a001c034810300a62b2c0cb852d12da25d444d8987070e352412683be80d306bc01e856b0056007c2bf80570b3e4f3474785b701da306c0968d6880c3013402881af008200f42b7802b000a000c2bf80070b0a0e5c029810301fa008402b80e3022602a40478b190672079402fc1c3024d014e0268051035e00f401480bf008215ac015801f0b12000c2bf850b205610ec251830120ee3a3c02981e515b1014e01e802b0afe10ac07580d3186e0982028c041007a00ac002801f215642dc5ee842701120bec0cb805a809b00a4020803d0ad600ac002801f000e1614301860705be1c94251804d216e109c1cb850b00a5013601585850c06007c30382df007a15ac39286790ade00142c4857f000e40340d5900b01c60b7402b810301f6142c05380a9072e198c211909b065a01ac7794029808200f42b7856b0056001400f85890afe001c2c2901d01960da412a80292846108c2148397009a180c30386cf0c920b7402b8379020641e4285404d807a10a4211842b000e508c12a856b003e16240ab804d279a4cc417f88510471013601581af03ca348401e856b003e01340a4810d228e1b3c747404d8056079401e8405000a039400180070092255444b896312b224644af81bb0bd614cc42f877f0fe900a602080cb04aa00ac80e803d0ad6007c0038029009a19a4067918900be49cc17f80791d1e4f340288d2d1ae604349be402984aa00ac80e803d000615fc003858515ca10b421293cd00e60e5c19a864903ca018469080691282227408889970052305a034c02b203a0efc0d08d4926fa0434609806787920d5c50140618c9215fc001803d084a0cd4216802b000e161443e860905b60a2458a819700bb14b4094404d8082032c12a803d0ade0da4015901d0ad6001400f8589000615fc0038585009a017c3018607046e1b3c25482dd00ba192484f867f1cae016402b826f02ea03ec05380a90cc60cdc37e85030bb2346a02ec02b0b0a181c01e8005000e127c85b8289084e022408a80fb01fa41740974059865a00ac80e81f326fa35c2026c0410196095401e856f06d200ac80e856b003e01840d7804d046e1c9c7478ad900a300ac2bf81e51c1616dc25c8a1d128101360158061035e00f42b58005003e103c067927309020bfc747808f03ca361a020c03d0ade00ac002801f026602ec09a80bd00820c1c1868ae501c6013439f805f035e3a3c77c802b035e3a3c02c81f700a234f41158140809b00f42b5802b000a007c2c485850d121c9c4a58607201619fc137804d0846016e380878a809b15fc2db801f0e02020c9044041805602f480e8005026a02ec099803d0ad61014072801f0b12000c003858503560134344868717e61c9c91482891296181c43e8099051a045421484250e72061c1cb8b152772085c0cb866f01722f0c02081270376098c0858d1b0ee63f1439685270e8a206c0aa8080809b001409a813303564f3401580bd203a02ec01e801f0e7e01ec026805b1a8234f46a18d370e0e3a3c51c842900cd016e05e805180564074532404d82ae01340288ef900b23b040e6822b18e605ac4a44059935a054c4c940518056407401e80070b0a3a3c13a861b085210944d6899d134604441cb83cf0ce23cfa026c02b203a00f40038585009a3a3c13a8425072e17741158d54809b055c60d8d871a5a35840b5822b129100f602d802b00b2014401e804d000a1624001857f000e16145f9805d00d201c414580e300de02bc08280cb0902040c05380910a86199434181590b9a07943048077066e16ac171407780a20eec0cb852d0386) (ReplayFast.packedGroup 6 0x3db43d0832723fe46fc78240d3894211d4195858d0b96153c18b40d1a442350a067d0430c5a1284970902b21ee4f141ff8005026e141c7dc80c504aa02a411c82cf01fd033602b90fa817f015c85c40bd87c2442204cc7a51f25015e00e8057002a01246354057a39a015c045805d015e015c18c80990116005460280bd184e00440338e07008102f62e080a280af027400e8056816700cc03b80be8133007405980bd015e0344066808b013202fc06740cd811601740668f9719d90346042801501160c64613801100ce033e1eb8040817b027402bc0bd00ad033626d84ed22b6010205ecadf015d02e600a8c7080af015c04e40b789da3ec202bc015015e309c02b808b18d601e4602405780ae31c42e08b86810711e41a884fd0f0d015e00e8083011e015c05b8083017200548c58449155e31a205cc083086202f2041c08b016e00cc0668077239a00740668b93019e022c05b80e5011e1adc05c80850a4200546138b9718e6171404140b99b6231b4769816b21ee11e405c84131dc9033e04580b70066033403b80ce817f017405f40cf819a007405b808b019e003c0388084819f005405f8c66819b023c00a8c6918da00748388c6a819704cc1c940c383ea418a060c0330a0204ec07e408383fe20a47c88f891f1a1e841138225176e057c0f38169010502fe1409063006604cc0cd82ad205d015e02b8084816f00740428ea7016e473205ec08f1dbe3a9c76940b9863610d42dd80a31b6100963128024816f023c02080ab016b00741eb80848167005463340b1802a31fa057c08f0157005463640a7802a309a051c1ff178205947c440a1801a018204fc00d00d901ae00a8c1280af18c40358591106a0dac2e4805708c2116c7cf832f0c2e445437240818c660204031409d802a31a204dc36b2189025e00a8c0481270bf40a1409182da4b0a047c01d010a3e3c045c015285102260068002810b005463540838522253a016c02d001a002a003c59308da074c109829b000e0a1c33240818b2611b410986d5053501ee3c283ae807701ec01d407f8c5e08d425591a70b520d1203ec62d208501ee25582350ca60d1203cc00d00e1000e001847c80ef000c045407580064442039c00316b101c60018f6680df000c832406d8006413a035c00321dd01a6001908e80cf000c8144065800602aa031c00315c501860018ffa80bf000c840405d80063dd2005c0030015016e1b5913080b30c64250856d2055015e1988ea280a73efc1e19153235d01462e3847f2359013e1d2904a809b1284015404b8dd6458a024c631004d011e100830e808330d400a8de4807f113c1008b6315a900f600183190c461a6c5be847b17d20bf4129825902fa1a141888f6303621c9a01dc4ab09ea0d12018c7850075009600180248057189c78c8f64805318d4013c4a1281500962c7907a80430f3c544401f86ba478a003c2fd05f6007c1678beb254a001a00fc2fd05f63fd414d8007a7521ac426780b4800b12842204003807a00ac00280030afe00a40138429085a10941a58335216e007c308818501b600940108031000e254444b895900ca305c1aa8c14800f00c401e8027085a00a400184290056001c2c28425072e007c308818501b631b42bf833506960dfc5f683a313fd00c601e8027085a00a4214801f0c22061407b4025803e00ac002803d004e10b485b80290bf208a2010c03d004e10b401484290006007c308818501b6001c0158585084a0e5c2bf8335119225044cd899713020e8c3ba401f800e00ac2c2803d004e10941cb8005085a42dc0148003085215fc19a834b035e007c01080db004a26744a08a9b0c2e065409340258c36304a010c01f0056001401e8027085a42dc0038585084a0e5c214834b035e013c02681db0302094c12c802104ea00c40f192a913d9007e0158005007a009c21690b7000e1614212839708520d2c0d7804f009a000c2bf8335003e16240ab8041202e00940b781db0302094c12c8305004233d43809277007e197c74888a700fa2afa012c02b000a00f4013842d216e06bc0038585084a0e5c01484290696036c60d8c93193200941e588ac808300f4013842d000e10940018abd2582009e014803d0ade101401580050b16000c2bf80070b0a014402680270856109c1a58335072e012402b90ab1d1e014c0c6804b032e061450e813101da010402388f112aa258c4ac8969065a13040a585250e6214e416580d30d6619a480a40538056014402680571d1e014a02bc02700a200a401581af116601b2029c03d004e0144024842700a6287434f4053804e0614024c03d085615fc2db85b303b2018a013c051009a00a401e84050056001400f80070b0a055c52290b7035e3a3c01380490b2e014c211836d072e013c02b80a303ca009409a88ad112e227445e888d116e19640dc85390596092c41e8fc31fc60a34388828504d2228a012c02b004a26744a08c8319260f2c64c40258056019446d8959004a31ca02bc0510056001485b803d035e013474780270092014c0038423000603a2029c57f05c901260d7802b0006001c0c28a1d112e25644628048804f00ac0288005216e06bc0268e8f004e31ca026c03d0ad6007c39382e10099009e028802b000a42dc0d78e8f1aa200ac0288005216e06bc7478053030a059c014803d0ade)))) (q (q (ReplayFast.packedGroup 6 0x1740038319018a0044005802300ce00c601880cf093a15ec2888fc08047001c062800b0046118c002801106323fb41ce806700b20102018c5710932108c0714023800e03140058023000a3ed44148f8d003a00c202cc05901ce007472c84f11c9d039e7bb8e2c81cb0ed419991d881c70ef424c40cf88c600140088339066e108c1be8569259a037c26383bd01a2033a06dcfb307cd031600380051f3501ee1ce8880800f001c023c01d010900c676d8c6b008e3aea003c0070016022a003c221018a3ed400380db17b220a40188f8d00f6220450b83bc80f74b0c6028ce900f633da06dc319005a022a048c01518f1001e11080c5000e036c0488eef1dbe3bb46788121021102467da8011063220a47c6808b00ce01048aa8ee1012233ba018cc71006233ca06dc01100e2022a069d0db069d031691f800b247e0c6400880670f3e01740628e2d1eee0e9c668402b8ade00aa068c00d16b901ce28780730a15033e425850c800f18a400380a101e500960128c6c8197170471640c58b7e38e205ec5c71a2d02b618c805e81330f2c1ab8f6e812715e42c09078810716fc2de8caa81034774268882a809b16f4026407f8f92499a03ec3c90625009e0138cec80c715dc1ab87d1064901362df8efa807f001415c403b80fe00ea019c44f155900ae21391b3216d008e2c9862720f1002e0088319006a002a00fc31d00bd00062e0804d003e43d4000802b0b8e0054011402b80560004026801500ae3eec656402b80020054026801f000200640158023007e0104019807718e2101c613403f84e202643f3402b80ae3eec61040019cfa007c03190f70dca0f0c23c803f18a201340158deb009a088487b84790dca0f0c46f800f0002026c00984030082350c26d813327e9018e01f8c51009a018c009802b03fe15dc41980cf17823e247d18741008205ec11180931a7613cc8d74063a466170401f801f009a455402080631b76341c7df8069017a01f2031c31b0022019c7dd8d56807f00fc628801f00c601342298013010243dc372847920b617148364081802602042dd85c50105018e01f8c51003e0134031836b21ee1b9423c83c30b82437a031c0810b76018c73d4081978205ec73b403f807e007c0408c510b8202b2041cd311cee39e483683af217a020c1a740ad80f639da01fcc51003e00fc040c2211b3500fe73d80751b3639dc73c818702f6168a012c5c718f1007e00f8015009a3eec011c05718f1007e737804d0636007c01591550aee2d8c22880ad06b642fa00fce6f003e013462880810b76009473e8e7b007e008c32140819cde3144026831b22aa15dc04080ad19c242fa056c039018901f61e180ca803f01f400f8e6e810307fc22892a2803f007c73b407da0e231a2000c00111bd0136002832880930e9c092402189d60082014c3a5024900861d28fae800b00a425080212426012403e80051bed0126250802120aa40741a692e107e602b2002c08100fa3af40268049004212841a7807d244e44c41a890e52362112400284db1dd209c477190b11dcd013603e8049004212841a7804d1c8d033e4148f911f1a1e842ca80939c4a3abc0ae8c6480fb008403e8ad71e8e40aa03ec38100fa020601084a1203a11d47a3407d8942008480e834d23ae0fcc94384d520aa212a032c1911c31016603e8e2c804f0e945bf40218042009c02c8020804f12941a6901d07ca29fa010c029004e01140108d4b004e0114010851a804f0204013800109420c6c03240278002128401392e1226240ac2c083e5019e1414068811e80cb009c970902b01260ffc002854f00ca141a062cde519be017c6cd4093887a407497093c4810302040498d44810302046a880191cf1020604080490126355c2e1807321ca34c4689917b1aa9024e00c9232809b3cac797804d0b8609c47c58f2c8103012401084a1069a40749708351278a11042248ec9064e1f4477191bf1dd1016625092e1226240ac049847501a6153c02c8d65018900860248029004101f62e38e3880430134872802100fa0e0425092e120564f141ff80050ad2153c7dc80c504aa08e4167885701fe02042e54021a1ca00841c080e515561284898903906a2024c2bb87d101ce03a407180da81d33f4c69240e79fa635b2071cf910f4208ac83890ed1ad5024e8159131094211d406985d700b216c404980e280fb01f41c0880b0942169456b92e120560ffc2a78fb9018a44e412a823905fe4f3488940e58032008206dd12d1ab1008601480208103128402c808081a313542eb40c7874a447a015c5c71cfd008602490e5004235040098c628043034406d802b094220cc3a080211a6634d468f8a7d18220ebc69f4021805620cc3d280db0042004c0268c3b18a60394630821d0d1a128410090ed04463ee4063873f0e722da43388b6681cb16942508c55002215c42958e5d2039036e89780d18b8e0342054c3a501510086753802081034b8487340078102001a06cc02f09d1035e0e3894681ab0bf418f40cf8d4a40aa054c5c723a5016e2108282805700846a7801318e1008602d802907021284013901d069a4b84015862d07860d4440580cf278a0ffc02080050a9e141c2248fb9018a037411193ed015208e4167834701aa008469940d581aa38941008eb680433a040108e8681ab21ac3ef87e30fca) (q (ReplayFast.packedGroup 6 0x2fc0808e70801b0104011801d001a38ac7148e2d018e3342006c057001a00fc76980271d8d003605f8fa301de1f84017800d01a60242017c0051d963b7c67880a900cd008e0028041017e011c011800d1dbe0e2c765400d80320032011c00500f236c41eb8db2800b008c002402b82da0322011c01d00790016002801f810a39c2005c22b0015006e2288d9a801b0f5c6a5400b83fe03da004d0491a61000e011800311de09bc006802f0226006c07e801f0012002c24080e1012a0a2c27f805d0771008e006800b0006007c477826f013e0024089802f00460a5c14585450902041c17f80d502e5003604f800d001615a404080730047002c004901b054600c2005c0ad000623bc0058509003e0ee2005c0a1005e044c07e801b00d2002a00dc003003e02045a7400b801600bc08980fd000609bc011802b04fe073c0ee805f0b06016c303801a8057406c13d802f022603f4001801f11de0024015821b08d60a2c1dc854f02e100ae001830d01b1008e01781132059002e017811301fa04cc04340038ff600ac04f800d00c2002c09b8023054a406c001850b010e4c2a011c02b247e0634011800b026e0034030809f005619fc004882b01020374145828900be000c02a81d70b06106c303801b010e142c018401b9a62006c06d400b813e00ac0048113005e120407e82a5050a136c043800b23ba112407a8e748017027c02680dd04a2085406880ad00150136015800909020a9414280871a6200bc08980fd0a1239cc28086b7001a018410d828919c6015414583b7007e314404c8e6e805700bc01582ab026601341448303010500ae040882b0012044c017923102660374152828501fa3a4c060805500560a2a00fc26f084e23ba004c09f00d20024089802f003e39cc072827904fa38b47648edf00ae01bc77481f5041e084c1448ee500aa2ebc22780ae804707d4047400981ca0024011882b022600bc13c827d03de09541444009801a01b4072838100460154831802f00ee2b1c02780090a1615ac1dc4023822600bc03d80fd0266008c0068d3100c2299203dc38100fa027c03d8545090207ac4da407b8a1601ec819407d813e03441c080ad042608441078113005e0394237827d0ade0a241dc805480470e04089802f000e027c01180e504f209f4037820f04260a2402a807d01a20464237407d813e0e04011806f0226039413c802f04fa083c1448055073a175403e800701ca09e4017811304fa083c144826f011a037c006806106ee084c88e808703ba076402a855d203603f40f5813707f62b1c2c1857d0c0e16dc2cf925f002a024a03ec0e504f200bc089827d041e0a2402a81f500f640cc0178113000e0ee42b5850b01fa04cc067923e80f707ac05d848080ab044c017800d00a901be017811301ca09f413c800d03de20ac12a828900de015602a81d511dd01be8ee8449073a03e2027c1ef017620aa008ce791cea337c5ed80cb02be07fc1008d9b1cf6013c73b80131ce22c443f2807d1ce60044737806318a100466cd801100dd013e7fe92bb00f639ba01ec005260100ee73980131cee0e9403f8c50802702dc739803b1b36004c7378451009d004e70c836b018639ec01e80011cda31441b5834d0696026c23c83c31bca37ac0098e7f016634c2061c36b08a603cc1a640b7816e4f1c73740b7821e0eb41f4834b06a2033201dce1900760884737403b9ce6001473a803b1cda00040278449089e39ec5de81ad0dd607d4082403b9ce60e9401c8597000a39d405b8e7f09d6008401d810308921f8c73d8fd910da18a414d82130cca099c37580ea816f001473a8bdb016e39ec8658ab51bc902de22780b7207e030c6f24111889e013a079c47901e5043e9198d30821b39d473d80a5889e03e2037c06f2611009601280a480c70094031407f804a01fa019c025006502660128098809f009402740c7804a031a04dc0250135042e0128aac821300943614105804a1782081c02515610406012838e81ff00948d040fb804a20da07cc025209503de0128f8881eb00947d040f3804a416a078c0251f2103be012882c81db00942ef40eb804a1b22074c0251f3103261b380c881cf00946be40e58b0e017a071c0251065036e698831b063a06cc06d899e801300242f6401b80360ff474d40db81b63a5c1e78e9a81b70f441e58ea0819f063404740cd804a40da065cf8d0193009441440c588a22d8c05fc0250aed028e01280a2811f009481e408780ae48fa01fc03f1ce1020e0ea90e0809b094427c4025817e00942dd8083009a2de43cb801315b9013605f8083009a023c0228e70809b02fc0268045010d02fe2e08e73002a0092041c017004b3144012808f00ae17046224025804a31440418045284902be1ce9210812731dc6388c6b18ea31bc9558c6880cf00147774059802a01641b585c10aee1f9400c8c21069601741e183131819016600a93c7193900fe71580571db900ee2e38dee806f00ec0234031822600bc3c9901a805b1e3c67c4023800e0272005c0c908dd001e0038057007e001c02b808f247e0c64008800b00ce010406580af22aa02fa005c01d019a001e18c808b005a022c003800b12ba008c2c8801100620c645ca4023800e118c005924d0eb614fc31a8093002200dc01193db01162f3c06d811e8047024c072400b818a) (ReplayFast.packedGroup 4 0x2cec73986410c3100360018e6f001e01c40874003800a0044739800d19be39d45578ab50036000c6f24011a602003466f80051cea02240628d9a801b01940068011003e0eb405f80ef01c6023c066874d10621d041a880ed02b6091406b80431a6242f473c4011875a018c07780e3011e0334418874101da056c12280d6801b00e400283ad0bc62f6c008810d1cda18a40028e7500660eb47fe808f021603ec7ec804a8013000c02040078042029c0068021000e432c0488021000e000c00484eb01de1f840848096801b00840048007001a36b46c68db700ae008a006c003013a00340888cd100ae00b2006ce3519ee015c1d2800c804339bc00480070042366a011c78f1b7500860018cdf074a00ec0118e712196084c07f8e7f1cee00840288449035a39f2011c0050219003609280a51dfd00260028ecb1dbe001c0028db3000633c41d280cd018e3b541ab8c6e800f00140068041000e00247658edf1b6639d47758e2f01de015c3f08eef10d602a470283cf19e23b5403c8d4c801300240558e728013002405a8040801301042768007001a39e47378d9b1ef639c401d8cdf00f20022006c00d000f01040118e73000e36c2011c0231c3e009c1eb8e70804f001c1eb8dae804700146d980071ce900360068005008239d473984ed17ae))) (q (q (ReplayFast.packedGroup 3 0x140034001800a0004003c00918dd000600180570122004c00080072682000a004c0150005001e00380030112029a003c0bf08a2009400640018006001c0008ee70162002c0748db104e20022000c007002e3b1400090c7003e36e405e8008802f000c02890c7003e00640008dab00f23512009c09d0005001e00180ab0642000c02b8007218e0242008c0f10ff23efc8d7834300a6007a006cb63003d000e6288003002e007a001c005002201147398e75001a337c5ed80031cde012473f80751cf6023c1eb81f5040237948318e6c8023001473a800d19be004c73b819717b6000c7378e790c1a31440c2817b0ba6) (ReplayFast.packedGroup 2 0x15c02c85cf0155002e001800b017200ac001400b8002025c00140018002002600f801d00050006000800f00e2001e001806b0032000a000c0070006002400080a31d7100060018005000e00040738351234e011a004c001006e000a003c007014e000a003c0050112000c02b8091000600540088c6c800b)) (q (ReplayFast.packedGroup 1 0x31e2003c009000a001c006800b0025003607887f9006a0fa48818351019a0e741ca92128017000c005800906d60034881808a801b000c002800b0012) (ReplayFast.packedGroup 0 0x421f8e188003002c0098003002a001400380010006015c6028c6d0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok49580 : (runProg 6 (evenMask 217) (s49580,get4 s49580 0) p49580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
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
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h83 h85 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s49580 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1316,Z4556,Z1316,Z1316⟩,⟨Z2028,(R (R Z6717 u68 68) u82 82),Z2028,Z2028⟩,⟨Z2833,Z7437,Z2833,Z2833⟩⟩,⟨⟨Z377,Z3881,Z377,Z377⟩,⟨Z1511,Z4910,Z1511,Z1511⟩,⟨Z2206,(R Z6833 u68 68),Z2206,Z2206⟩,⟨Z3044,(R Z7578 u83 83),Z3044,Z3044⟩⟩,⟨⟨(R Z669 u73 73),Z4150,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1646 96),Z5203,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2337,Z7025,Z2337,Z2337⟩,⟨(R (R Z3208 u110 110) u118 118),Z7688,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z4344,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨(R u113 Z2515 113),Z7159,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3761,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R Z1359 u82 82),Z4602,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2065 112),(R Z6747 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2892 u118 118),(R (R Z7497 u82 82) u83 83),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z478,Z4002,Z478,Z478⟩,⟨(R u32 Z1535 32),Z5064,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2230 75),(R Z6870 u68 68),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3086,(R Z7608 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R Z723 u110 110),Z4204,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1712,Z5264,Z1712,Z1712⟩,⟨(R u48 Z2361 48),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3256,Z7727,Z3256,Z3256⟩⟩,⟨⟨Z1167,Z4394,Z1167,Z1167⟩,⟨Z1929,Z6035,Z1929,Z1929⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7220 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3559⟩⟩,⟨⟨⟨Z267,Z3828,Z267,Z267⟩,⟨(R u32 Z1419 32),Z4662,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2131 u73 73),(R (R Z6796 u68 68) u82 82),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7520 u82 82),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z557 75),Z4054,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1576 32),Z5098,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2260 48),(R Z6903 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,(R (R Z7639 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z768 75),Z4258,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u3 Z1774 3),Z5379,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2429 112),(R Z7105 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3328,Z7775,Z3328,Z3328⟩⟩,⟨⟨(R u32 Z1215 32),Z4446,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z6302 u21 21) u85 85),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7241,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3617⟩⟩,⟨⟨⟨Z308,Z3862,Z308,Z308⟩,⟨(R u96 Z1457 96),Z4726,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2170,(R (R Z6815 u68 68) u83 83),Z2170,Z2170⟩,⟨Z2995,(R Z7549 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u75 Z601 75),Z4098,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1608 96),Z5146,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2304,(R Z6961 u83 83),Z2304,Z2304⟩,⟨Z3153,(R (R Z7661 u21 21) u85 85),Z3153,Z3153⟩⟩,⟨⟨Z941,Z4294,Z941,Z941⟩,⟨Z1840,Z5583,Z1840,Z1840⟩,⟨(R u48 Z2466 48),Z7124,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3420⟩,⟨⟨Z1254,Z4498,Z1254,Z1254⟩,⟨Z2010,Z6499,Z2010,Z2010⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7404 u82 82),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1328,Z4566,Z1328,Z1328⟩,⟨(R u48 Z2035 48),(R Z6722 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2839 u115 115),Z7451,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z383,Z3885,Z383,Z383⟩,⟨(R Z1517 u85 85),Z4932,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R Z2213 u11 11),(R Z6839 u68 68),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3051 u115 115),(R Z7587 u83 83),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z678,Z4164,Z678,Z678⟩,⟨(R u96 Z1650 96),Z5224,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2341,Z7042,Z2341,Z2341⟩,⟨Z3228,Z7695,Z3228,Z3228⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4358,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R Z1892 u33 33),Z5887,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2519 113),Z7170,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3491⟩⟩,⟨⟨⟨Z160,Z3765,Z160,Z160⟩,⟨Z1373,Z4614,Z1373,Z1373⟩,⟨(R u112 Z2073 112),(R Z6753 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2928 113),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z498,Z4014,Z498,Z498⟩,⟨(R u96 Z1549 96),Z5068,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2234 75),(R Z6878 u68 68),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3093,(R Z7619 u83 83),Z3093,Z3093⟩⟩,⟨⟨Z740,Z4214,Z740,Z740⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5272,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2401,(R Z7087 u82 82),Z2401,Z2401⟩,⟨Z3262,Z7741,Z3262,Z3262⟩⟩,⟨⟨Z1194,Z4410,Z1194,Z1194⟩,⟨Z1937,Z6155,Z1937,Z1937⟩,⟨Z2668,(R Z7226 u83 83),Z2668,Z2668⟩,Z3564⟩⟩,⟨⟨⟨Z285,Z3832,Z285,Z285⟩,⟨(R u32 Z1426 32),Z4678,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2136,(R (R Z6800 u68 68) u82 82),Z2136,Z2136⟩,⟨Z2978,(R Z7524 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4066,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1580 32),Z5110,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),Z6914,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3130 u57 57),(R (R Z7644 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4266,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1812 u115 115),Z5416,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2433 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,Z7783,Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1221 32),Z4458,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1989,(R Z6373 u82 82),Z1989,Z1989⟩,⟨(R u113 Z2718 113),Z7251,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3632⟩⟩,⟨⟨⟨Z334,Z3868,Z334,Z334⟩,⟨Z1473,Z4761,Z1473,Z1473⟩,⟨Z2177,(R (R (R Z6819 u21 21) u68 68) u85 85),Z2177,Z2177⟩,⟨Z2999,(R Z7555 u82 82),Z2999,Z2999⟩⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,⟨(R u32 Z1629 32),Z5158,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2311,(R (R Z6971 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3157,(R (R Z7666 u21 21) u85 85),Z3157,Z3157⟩⟩,⟨⟨Z990,Z4310,Z990,Z990⟩,⟨Z1846,Z5651,Z1846,Z1846⟩,⟨(R u112 Z2473 112),Z7133,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3436⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4514,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2016,Z6541,Z2016,Z2016⟩,⟨Z2796,(R Z7415 u83 83),Z2796,Z2796⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1339,Z4578,Z1339,Z1339⟩,⟨(R u48 Z2044 48),(R (R Z6735 u68 68) u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2872,Z7455,Z2872,Z2872⟩⟩,⟨⟨(R Z401 u68 68),Z3978,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u32 Z1521 32),Z5014,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2219 75),(R Z6850 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3056,(R Z7593 u83 83),Z3056,Z3056⟩⟩,⟨⟨Z697,Z4174,Z697,Z697⟩,⟨(R u96 Z1654 96),Z5247,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2345 u110 110),Z7050,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3235,Z7701,Z3235,Z3235⟩⟩,⟨⟨(R u54 Z1114 54),Z4370,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1899,(R (R Z5977 u68 68) u83 83),Z1899,Z1899⟩,⟨(R u113 Z2551 113),(R Z7206 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1385 u11 11),Z4630,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2083,(R Z6762 u68 68),Z2083,Z2083⟩,⟨(R u113 Z2936 113),(R (R (R Z7506 u21 21) u82 82) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z506 u73 73),Z4024,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1559 96),Z5072,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2243 48),(R Z6888 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3101,(R Z7627 u83 83),Z3101,Z3101⟩⟩,⟨⟨(R Z749 u11 11),Z4230,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1759,Z5298,Z1759,Z1759⟩,⟨(R u48 Z2405 48),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7752,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1198 u85 85),Z4426,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1951,Z6166,Z1951,Z1951⟩,⟨Z2674,(R (R Z7230 u21 21) u85 85),Z2674,Z2674⟩,Z3579⟩⟩,⟨⟨⟨Z293,Z3849,Z293,Z293⟩,⟨(R u96 Z1440 96),Z4694,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2145,(R (R (R (R Z6806 u21 21) u68 68) u83 83) u85 85),Z2145,Z2145⟩,⟨Z2985,(R Z7533 u82 82),Z2985,Z2985⟩⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,⟨(R u96 Z1600 96),Z5138,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3134,(R (R Z7651 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4274,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z5455,Z1818,Z1818⟩,⟨(R u112 Z2437 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3392,Z7792,Z3392,Z3392⟩⟩,⟨⟨(R u96 Z1236 96),Z4470,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,(R (R (R Z6403 u21 21) u83 83) u85 85),Z1996,Z1996⟩,⟨(R u54 Z2742 54),Z7262,(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3639⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3873,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1485,Z4773,Z1485,Z1485⟩,⟨(R Z2184 u110 110),(R (R (R Z6823 u21 21) u68 68) u85 85),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3018,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z648,Z4126,Z648,Z648⟩,⟨(R u32 Z1634 32),Z5173,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2315,(R (R Z6975 u21 21) u85 85),Z2315,Z2315⟩,⟨(R u54 Z3166 54),(R (R Z7674 u21 21) u85 85),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z997,Z4322,Z997,Z997⟩,⟨Z1856,Z5727,Z1856,Z1856⟩,⟨(R u112 Z2483 112),Z7139,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3452⟩,⟨⟨(R Z1305 u73 73),Z4530,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨Z2020,Z6606,Z2020,Z2020⟩,⟨Z2807,(R (R Z7423 u21 21) u85 85),Z2807,Z2807⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3756,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1354 u82 82),Z4590,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u48 Z2050 48),(R Z6742 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2887 u118 118),(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z459,Z3988,Z459,Z459⟩,⟨(R u32 Z1531 32),Z5060,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,(R Z6859 u68 68),Z2226,Z2226⟩,⟨Z3078,(R Z7599 u83 83),Z3078,Z3078⟩⟩,⟨⟨Z714,Z4190,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5260,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2351 48),Z7074,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3251,Z7715,Z3251,Z3251⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4384,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1922,(R (R (R Z5984 u21 21) u68 68) u85 85),Z1922,Z1922⟩,⟨Z2645,(R Z7212 u82 82),Z2645,Z2645⟩,Z3540⟩⟩,⟨⟨⟨Z247,Z3813,Z247,Z247⟩,⟨(R Z1408 u83 83),Z4646,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6787 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R Z510 u73 73),Z4038,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1572,Z5090,Z1572,Z1572⟩,⟨(R u48 Z2253 48),Z6892,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,(R (R Z7633 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z764,Z4242,Z764,Z764⟩,⟨Z1763,Z5306,Z1763,Z1763⟩,⟨(R u48 Z2409 48),(R Z7099 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7768,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u32 Z1206 32),Z4436,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6205,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2678 u115 115),(R (R Z7236 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3613⟩⟩,⟨⟨⟨Z297,Z3858,Z297,Z297⟩,⟨(R u96 Z1450 96),Z4710,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2162,(R (R Z6810 u68 68) u83 83),Z2162,Z2162⟩,⟨Z2990,(R Z7538 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R Z590 u11 11),Z4086,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1604 96),Z5142,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2292,(R Z6953 u82 82),Z2292,Z2292⟩,⟨Z3143,(R (R Z7656 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨Z894,Z4282,Z894,Z894⟩,⟨Z1828,Z5501,Z1828,Z1828⟩,⟨(R u48 Z2458 48),Z7118,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3399,Z7819,Z3399,Z3399⟩⟩,⟨⟨(R u96 Z1244 96),Z4486,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2004,(R (R Z6470 u21 21) u85 85),Z2004,Z2004⟩,⟨(R u54 Z2749 54),Z7280,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3654⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3877,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1498,Z4810,Z1498,Z1498⟩,⟨Z2189,(R (R (R Z6828 u21 21) u68 68) u85 85),Z2189,Z2189⟩,⟨Z3031,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z660,Z4138,Z660,Z660⟩,⟨(R u32 Z1642 32),Z5184,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2333,(R (R Z6981 u21 21) u85 85),Z2333,Z2333⟩,⟨Z3191,(R (R Z7683 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z1004,Z4334,Z1004,Z1004⟩,⟨(R Z1867 u68 68),Z5744,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2507 113),Z7146,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩,⟨⟨Z1312,Z4542,Z1312,Z1312⟩,⟨Z2024,Z6670,Z2024,Z2024⟩,⟨Z2822,(R (R Z7427 u21 21) u85 85),Z2822,Z2822⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1317,Z4558,Z1317,Z1317⟩,⟨Z2029,(R (R Z6718 u68 68) u83 83),Z2029,Z2029⟩,⟨(R Z2834 u115 115),Z7441,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z378,Z3882,Z378,Z378⟩,⟨(R Z1513 u85 85),Z4911,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2210,(R Z6835 u68 68),Z2210,Z2210⟩,⟨(R Z3046 u115 115),(R Z7579 u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z670 u73 73),Z4154,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1647 96),Z5211,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2338,Z7032,Z2338,Z2338⟩,⟨(R (R Z3210 u110 110) u118 118),Z7691,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4346,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1873,Z5797,Z1873,Z1873⟩,⟨(R u113 Z2516 113),Z7160,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3762,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1360,Z4604,Z1360,Z1360⟩,⟨(R u112 Z2067 112),(R (R Z6750 u68 68) u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2921 113),(R (R Z7498 u82 82) u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4006,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),Z5065,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2231 75),(R Z6871 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3087,(R Z7611 u83 83),Z3087,Z3087⟩⟩,⟨⟨Z724,Z4206,Z724,Z724⟩,⟨Z1723,Z5265,Z1723,Z1723⟩,⟨(R u48 Z2362 48),(R Z7084 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3258,Z7734,Z3258,Z3258⟩⟩,⟨⟨(R Z1172 u21 21),Z4398,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u54 Z1930 54),(R Z6115 u82 82),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7221 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3560⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3829,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1420 32),Z4666,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2133 u73 73),(R (R Z6797 u68 68) u82 82),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7521 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4058,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),Z5100,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2261 48),(R Z6904 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3125,(R (R Z7640 u21 21) u85 85),Z3125,Z3125⟩⟩,⟨⟨Z774,Z4260,Z774,Z774⟩,⟨(R u3 Z1783 3),Z5383,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2430 112),(R Z7106 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,Z7778,Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1216 32),Z4450,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z6315,Z1977,Z1977⟩,⟨(R u49 Z2692 49),Z7242,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3618⟩⟩,⟨⟨⟨Z309,Z3863,Z309,Z309⟩,⟨(R u96 Z1458 96),Z4730,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2171,(R (R Z6816 u68 68) u83 83),Z2171,Z2171⟩,⟨Z2996,(R Z7551 u82 82),Z2996,Z2996⟩⟩,⟨⟨(R Z617 u68 68),Z4102,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1624,Z5147,Z1624,Z1624⟩,⟨Z2305,(R Z6963 u83 83),Z2305,Z2305⟩,⟨Z3154,(R (R Z7663 u21 21) u85 85),Z3154,Z3154⟩⟩,⟨⟨(R u3 Z942 3),Z4298,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1843,Z5603,Z1843,Z1843⟩,⟨(R u48 Z2467 48),Z7125,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3432⟩,⟨⟨Z1255,Z4502,Z1255,Z1255⟩,⟨Z2013,Z6509,Z2013,Z2013⟩,⟨Z2787,(R Z7410 u82 82),Z2787,Z2787⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3722,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1330,Z4568,Z1330,Z1330⟩,⟨(R u48 Z2038 48),(R Z6725 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,Z7452,Z2840,Z2840⟩⟩,⟨⟨Z389,Z3886,Z389,Z389⟩,⟨(R Z1518 u85 85),Z4937,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R Z2214 u11 11),(R Z6840 u68 68),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3052,(R Z7589 u83 83),Z3052,Z3052⟩⟩,⟨⟨Z692,Z4166,Z692,Z692⟩,⟨(R u96 Z1651 96),Z5230,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2342 u110 110),Z7043,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3232,Z7697,Z3232,Z3232⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4362,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5951,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2520 113),(R (R Z7202 u82 82) u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3493⟩⟩,⟨⟨⟨Z161,Z3767,Z161,Z161⟩,⟨Z1375,Z4618,Z1375,Z1375⟩,⟨(R u112 Z2074 112),(R Z6754 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2930 113),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z500,Z4016,Z500,Z500⟩,⟨(R u96 Z1556 96),Z5069,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2235 75),(R Z6880 u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3094,(R Z7620 u83 83),Z3094,Z3094⟩⟩,⟨⟨(R Z746 u11 11),Z4218,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1749,Z5280,Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R Z7089 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7744,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4414,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u54 Z1941 54),Z6158,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2671,(R (R Z7227 u21 21) u85 85),Z2671,Z2671⟩,Z3572⟩⟩,⟨⟨⟨Z287,Z3842,Z287,Z287⟩,⟨(R u32 Z1430 32),Z4682,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2138,(R (R Z6802 u68 68) u82 82),Z2138,Z2138⟩,⟨Z2979,(R Z7525 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4070,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),Z5116,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),(R Z6932 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3131 u57 57),(R (R Z7645 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4268,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5421,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2434 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3372,Z7784,Z3372,Z3372⟩⟩,⟨⟨(R u96 Z1229 96),Z4462,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,(R Z6377 u82 82),Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z7254,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3633⟩⟩,⟨⟨⟨Z335,Z3869,Z335,Z335⟩,⟨Z1476,Z4763,Z1476,Z1476⟩,⟨Z2178,(R (R (R Z6820 u21 21) u68 68) u85 85),Z2178,Z2178⟩,⟨Z3005,(R Z7561 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z628,Z4118,Z628,Z628⟩,⟨(R u32 Z1630 32),Z5160,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2312,(R (R Z6972 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3158,(R (R Z7669 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z992,Z4312,Z992,Z992⟩,⟨Z1847,Z5658,Z1847,Z1847⟩,⟨(R u112 Z2474 112),Z7134,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3437⟩,⟨⟨Z1281,Z4518,Z1281,Z1281⟩,⟨Z2017,Z6557,Z2017,Z2017⟩,⟨Z2797,(R Z7416 u83 83),Z2797,Z2797⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3737,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1343,Z4582,Z1343,Z1343⟩,⟨(R u48 Z2045 48),(R (R (R Z6736 u21 21) u68 68) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2873,Z7459,Z2873,Z2873⟩⟩,⟨⟨Z403,Z3982,Z403,Z403⟩,⟨(R u32 Z1522 32),Z5057,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2223,(R Z6852 u68 68),Z2223,Z2223⟩,⟨Z3073,(R Z7594 u83 83),Z3073,Z3073⟩⟩,⟨⟨Z702,Z4178,Z702,Z702⟩,⟨(R u96 Z1655 96),Z5253,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2346 u110 110),(R (R Z7070 u21 21) u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3236,Z7702,Z3236,Z3236⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4374,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1918,(R (R (R Z5981 u21 21) u68 68) u85 85),Z1918,Z1918⟩,⟨(R u113 Z2556 113),(R Z7208 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u75 Z1396 75),Z4634,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2084,(R Z6763 u68 68),Z2084,Z2084⟩,⟨(R u113 Z2937 113),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z507 u73 73),Z4026,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1560 96),Z5073,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2247 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3103,(R Z7628 u83 83),Z3103,Z3103⟩⟩,⟨⟨(R u75 Z761 75),Z4234,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1760,Z5303,Z1760,Z1760⟩,⟨(R u48 Z2406 48),(R Z7096 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7753,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4430,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1954,Z6190,Z1954,Z1954⟩,⟨(R Z2675 u115 115),(R (R Z7231 u21 21) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3589⟩⟩,⟨⟨⟨Z294,Z3852,Z294,Z294⟩,⟨(R u96 Z1444 96),Z4698,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2146,(R (R Z6807 u68 68) u83 83),Z2146,Z2146⟩,⟨Z2987,(R Z7535 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R Z586 u11 11),Z4080,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1601 96),Z5139,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),(R Z6948 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3135,(R (R Z7652 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4276,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1820,Z5459,Z1820,Z1820⟩,⟨Z2453,(R (R Z7115 u21 21) u85 85),Z2453,Z2453⟩,⟨Z3394,Z7796,Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1238 96),Z4474,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1999,(R (R (R Z6404 u21 21) u83 83) u85 85),Z1999,Z1999⟩,⟨(R u54 Z2743 54),Z7268,(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3641⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3874,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1488 u21 21),Z4779,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R Z2185 u110 110),(R (R (R Z6825 u21 21) u68 68) u85 85),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7570 u21 21) u83 83) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z652,Z4128,Z652,Z652⟩,⟨(R u32 Z1636 32),Z5176,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2318,(R (R Z6976 u21 21) u85 85),Z2318,Z2318⟩,⟨(R u54 Z3175 54),(R (R Z7675 u21 21) u85 85),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z999,Z4326,Z999,Z999⟩,⟨Z1858,Z5733,Z1858,Z1858⟩,⟨(R u112 Z2485 112),Z7141,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3455⟩,⟨⟨(R Z1306 u73 73),Z4534,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2021,Z6613,Z2021,Z2021⟩,⟨Z2815,(R (R Z7424 u21 21) u85 85),Z2815,Z2815⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3758,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1355 u82 82),Z4594,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u112 Z2058 112),(R Z6744 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2888 u118 118),(R (R Z7490 u82 82) u83 83),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z471,Z3990,Z471,Z471⟩,⟨(R u32 Z1532 32),Z5061,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2227,(R Z6860 u68 68),Z2227,Z2227⟩,⟨Z3080,(R Z7601 u83 83),Z3080,Z3080⟩⟩,⟨⟨(R Z719 u110 110),Z4194,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5261,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2352 48),Z7076,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3252,Z7719,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4386,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1923,(R Z6005 u68 68),Z1923,Z1923⟩,⟨Z2646,(R (R (R Z7215 u21 21) u83 83) u85 85),Z2646,Z2646⟩,Z3553⟩⟩,⟨⟨⟨Z261,Z3823,Z261,Z261⟩,⟨Z1413,Z4650,Z1413,Z1413⟩,⟨Z2110,(R (R (R Z6793 u68 68) u82 82) u83 83),Z2110,Z2110⟩,⟨Z2959,(R Z7513 u82 82),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z544 75),Z4042,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1573 32),Z5091,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2254 48),Z6894,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,(R (R Z7634 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z765,Z4246,Z765,Z765⟩,⟨Z1765,Z5323,Z1765,Z1765⟩,⟨(R u48 Z2410 48),(R Z7101 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3318,Z7769,Z3318,Z3318⟩⟩,⟨⟨(R u32 Z1209 32),Z4438,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1972 u110 110),Z6209,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2681,(R (R Z7237 u21 21) u85 85),Z2681,Z2681⟩,Z3614⟩⟩,⟨⟨⟨Z298,Z3859,Z298,Z298⟩,⟨(R u96 Z1451 96),Z4714,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2164,(R (R Z6811 u68 68) u83 83),Z2164,Z2164⟩,⟨Z2991,(R Z7539 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z591,Z4090,Z591,Z591⟩,⟨(R u96 Z1605 96),Z5143,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,(R Z6956 u82 82),Z2295,Z2295⟩,⟨Z3146,(R (R Z7657 u21 21) u85 85),Z3146,Z3146⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4286,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨(R u48 Z2459 48),Z7119,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3412,Z7820,Z3412,Z3412⟩⟩,⟨⟨(R u96 Z1245 96),Z4490,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2006,(R (R Z6478 u21 21) u85 85),Z2006,Z2006⟩,⟨(R u54 Z2750 54),Z7287,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3656⟩⟩,⟨⟨⟨Z353,Z3878,Z353,Z353⟩,⟨Z1502,Z4811,Z1502,Z1502⟩,⟨Z2191,(R Z6829 u68 68),Z2191,Z2191⟩,⟨Z3032,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3032,Z3032⟩⟩,⟨⟨(R Z665 u73 73),Z4142,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1643 96),Z5185,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2334,Z6989,Z2334,Z2334⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7684 u21 21) u85 85),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z1005,Z4336,Z1005,Z1005⟩,⟨(R Z1868 u68 68),Z5745,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2508 113),Z7148,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩,⟨⟨Z1313,Z4546,Z1313,Z1313⟩,⟨Z2025,Z6698,Z2025,Z2025⟩,⟨Z2823,(R (R Z7430 u21 21) u85 85),Z2823,Z2823⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1324,Z4562,Z1324,Z1324⟩,⟨Z2030,(R (R (R Z6719 u21 21) u68 68) u85 85),Z2030,Z2030⟩,⟨(R Z2835 u115 115),Z7445,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z379,Z3883,Z379,Z379⟩,⟨(R Z1514 u85 85),Z4916,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R Z2211 u11 11),(R Z6836 u68 68),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3047 u115 115),(R Z7582 u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z671,Z4158,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5213,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2339,Z7034,Z2339,Z2339⟩,⟨Z3211,Z7693,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z4350,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z1874,Z5800,Z1874,Z1874⟩,⟨(R u113 Z2517 113),Z7167,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,⟨Z1362,Z4606,Z1362,Z1362⟩,⟨(R u112 Z2070 112),(R (R Z6751 u68 68) u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2924 113),(R (R Z7500 u82 82) u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4010,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),Z5066,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2232,(R Z6872 u68 68),Z2232,Z2232⟩,⟨Z3088,(R Z7615 u83 83),Z3088,Z3088⟩⟩,⟨⟨Z738,Z4210,Z738,Z738⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5266,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R Z7085 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3260,Z7735,Z3260,Z3260⟩⟩,⟨⟨Z1173,Z4402,Z1173,Z1173⟩,⟨Z1931,Z6127,Z1931,Z1931⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7223 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3830,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1424 32),Z4670,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2134 u73 73),(R (R Z6798 u68 68) u82 82),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7522 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4060,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),Z5103,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),(R (R Z6905 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3126 u57 57),(R (R Z7641 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z777,Z4262,Z777,Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z5385,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2431 112),(R (R Z7107 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,Z7780,Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1218 32),Z4452,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1978,(R (R Z6349 u82 82) u83 83),Z1978,Z1978⟩,⟨(R u49 Z2693 49),Z7245,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3619⟩⟩,⟨⟨⟨Z310,Z3864,Z310,Z310⟩,⟨Z1463,Z4751,Z1463,Z1463⟩,⟨Z2172,(R (R Z6817 u68 68) u83 83),Z2172,Z2172⟩,⟨Z2997,(R Z7553 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,⟨(R u32 Z1627 32),Z5150,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2308,(R Z6965 u83 83),Z2308,Z2308⟩,⟨Z3155,(R (R Z7664 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u3 Z944 3),Z4302,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1844,Z5606,Z1844,Z1844⟩,⟨(R u48 Z2469 48),Z7128,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3433⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4506,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2014,Z6533,Z2014,Z2014⟩,⟨Z2791,(R (R (R Z7411 u21 21) u83 83) u85 85),Z2791,Z2791⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1333,Z4570,Z1333,Z1333⟩,⟨(R u48 Z2039 48),(R Z6730 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u54 Z2841 54),Z7453,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z395,Z3974,Z395,Z395⟩,⟨Z1519,Z4945,Z1519,Z1519⟩,⟨Z2217,(R Z6842 u68 68),Z2217,Z2217⟩,⟨Z3054,(R Z7590 u83 83),Z3054,Z3054⟩⟩,⟨⟨Z694,Z4170,Z694,Z694⟩,⟨(R u96 Z1652 96),Z5236,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2343 u110 110),Z7044,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3233,Z7698,Z3233,Z3233⟩⟩,⟨⟨Z1095,Z4366,Z1095,Z1095⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5955 u68 68),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R (R Z7203 u21 21) u82 82) u85 85),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1378,Z4622,Z1378,Z1378⟩,⟨(R u112 Z2076 112),(R Z6758 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2933 113),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z501,Z4018,Z501,Z501⟩,⟨(R u96 Z1557 96),Z5070,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2236,(R Z6883 u68 68),Z2236,Z2236⟩,⟨Z3099,(R Z7621 u83 83),Z3099,Z3099⟩⟩,⟨⟨(R Z747 u11 11),Z4222,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1753,Z5287,Z1753,Z1753⟩,⟨(R u48 Z2403 48),(R Z7091 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7745,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4418,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u54 Z1943 54),Z6159,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2672,(R (R Z7228 u21 21) u85 85),Z2672,Z2672⟩,Z3575⟩⟩,⟨⟨⟨Z288,Z3847,Z288,Z288⟩,⟨(R u32 Z1431 32),Z4686,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2141,(R (R Z6803 u68 68) u82 82),Z2141,Z2141⟩,⟨Z2983,(R Z7528 u82 82),Z2983,Z2983⟩⟩,⟨⟨Z565,Z4074,Z565,Z565⟩,⟨(R u32 Z1582 32),Z5122,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3132,(R (R Z7648 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4270,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5432,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2435 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3378,Z7785,Z3378,Z3378⟩⟩,⟨⟨(R u96 Z1232 96),Z4466,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1992,(R (R (R Z6401 u21 21) u83 83) u85 85),Z1992,Z1992⟩,⟨(R u113 Z2724 113),Z7256,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3635⟩⟩,⟨⟨⟨Z336,Z3870,Z336,Z336⟩,⟨Z1478,Z4768,Z1478,Z1478⟩,⟨Z2182,(R (R (R Z6821 u21 21) u68 68) u85 85),Z2182,Z2182⟩,⟨Z3006,(R (R (R Z7567 u21 21) u83 83) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z634,Z4122,Z634,Z634⟩,⟨(R u32 Z1631 32),Z5163,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2313,(R (R Z6973 u21 21) u85 85),Z2313,Z2313⟩,⟨(R u54 Z3163 54),(R (R Z7670 u21 21) u85 85),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z993,Z4314,Z993,Z993⟩,⟨Z1850,Z5712,Z1850,Z1850⟩,⟨(R u112 Z2476 112),Z7135,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3439⟩,⟨⟨Z1302,Z4522,Z1302,Z1302⟩,⟨Z2018,Z6598,Z2018,Z2018⟩,⟨Z2801,(R Z7419 u83 83),Z2801,Z2801⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3739,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1349,Z4586,Z1349,Z1349⟩,⟨(R u48 Z2047 48),(R Z6738 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2876,Z7460,Z2876,Z2876⟩⟩,⟨⟨(R Z404 u68 68),Z3984,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1523 32),Z5058,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2224 75),(R Z6853 u68 68),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3075,(R Z7595 u83 83),Z3075,Z3075⟩⟩,⟨⟨Z703,Z4182,Z703,Z703⟩,⟨(R u96 Z1656 96),Z5258,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),Z7072,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3248,Z7703,Z3248,Z3248⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4378,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1919,(R (R (R Z5982 u21 21) u68 68) u85 85),Z1919,Z1919⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7209 u82 82),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u75 Z1402 75),Z4638,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6781 u21 21) u68 68) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2939 113),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z508 u73 73),Z4030,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1561 96),Z5077,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2248 48),Z6890,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3104,(R Z7629 u83 83),Z3104,Z3104⟩⟩,⟨⟨(R u75 Z762 75),Z4236,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1761,Z5304,Z1761,Z1761⟩,⟨(R u48 Z2407 48),(R Z7097 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7755,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1201,Z4432,Z1201,Z1201⟩,⟨Z1957,Z6193,Z1957,Z1957⟩,⟨(R Z2676 u115 115),(R (R Z7234 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3591⟩⟩,⟨⟨⟨Z295,Z3854,Z295,Z295⟩,⟨(R u96 Z1445 96),Z4702,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2156,(R (R Z6808 u68 68) u83 83),Z2156,Z2156⟩,⟨Z2988,(R Z7536 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R Z587 u11 11),Z4082,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u96 Z1602 96),Z5140,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),(R Z6949 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3140,(R (R Z7653 u21 21) u85 85),Z3140,Z3140⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4278,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨(R u48 Z2456 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3395,Z7804,Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1241 96),Z4478,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2001,(R Z6425 u83 83),Z2001,Z2001⟩,⟨(R u54 Z2744 54),Z7275,(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3644⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3875,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1489,Z4801,Z1489,Z1489⟩,⟨(R Z2187 u110 110),(R (R (R Z6826 u21 21) u68 68) u85 85),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7571 u21 21) u83 83) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z653,Z4130,Z653,Z653⟩,⟨(R u32 Z1638 32),Z5178,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2319,(R (R Z6978 u21 21) u85 85),Z2319,Z2319⟩,⟨(R u54 Z3176 54),(R (R Z7676 u21 21) u85 85),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z1001,Z4330,Z1001,Z1001⟩,⟨Z1865,Z5738,Z1865,Z1865⟩,⟨(R u112 (R Z2487 u110 110) 112),Z7142,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3456⟩,⟨⟨Z1307,Z4536,Z1307,Z1307⟩,⟨Z2022,Z6641,Z2022,Z2022⟩,⟨Z2817,(R (R Z7425 u21 21) u85 85),Z2817,Z2817⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3759,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1357 u82 82),Z4596,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u112 Z2061 112),(R Z6745 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u118 118),(R (R Z7491 u82 82) u83 83),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z472,Z3994,Z472,Z472⟩,⟨(R u32 Z1533 32),Z5062,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2228 75),(R Z6862 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3081,(R Z7603 u83 83),Z3081,Z3081⟩⟩,⟨⟨(R Z720 u110 110),Z4198,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),Z7078,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3254,Z7720,Z3254,Z3254⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4390,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1924,(R Z6023 u68 68),Z1924,Z1924⟩,⟨Z2647,(R Z7217 u83 83),Z2647,Z2647⟩,Z3555⟩⟩,⟨⟨⟨Z262,Z3826,Z262,Z262⟩,⟨(R u32 Z1414 32),Z4654,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2121,(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),Z2121,Z2121⟩,⟨Z2962,(R Z7515 u82 82),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z545 75),Z4046,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1574 32),Z5093,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2255 48),Z6897,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3113,(R (R Z7635 u21 21) u85 85),Z3113,Z3113⟩⟩,⟨⟨Z766,Z4250,Z766,Z766⟩,⟨Z1770,Z5368,Z1770,Z1770⟩,⟨(R u48 Z2411 48),(R Z7103 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,Z7770,Z3322,Z3322⟩⟩,⟨⟨(R u32 Z1210 32),Z4442,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6218,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7238,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3615⟩⟩,⟨⟨⟨Z299,Z3860,Z299,Z299⟩,⟨(R u96 Z1452 96),Z4718,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2165,(R (R Z6812 u68 68) u83 83),Z2165,Z2165⟩,⟨Z2993,(R Z7545 u82 82),Z2993,Z2993⟩⟩,⟨⟨(R u75 Z594 75),Z4094,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1606 96),Z5144,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2301,(R Z6957 u82 82),Z2301,Z2301⟩,⟨Z3147,(R (R Z7659 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4288,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5540,Z1834,Z1834⟩,⟨(R u48 Z2460 48),Z7120,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3417,Z7837,Z3417,Z3417⟩⟩,⟨⟨(R u96 Z1247 96),Z4494,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,(R (R Z6490 u21 21) u85 85),Z2007,Z2007⟩,⟨(R u54 Z2754 54),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3660⟩⟩,⟨⟨⟨Z354,Z3879,Z354,Z354⟩,⟨Z1504,Z4854,Z1504,Z1504⟩,⟨Z2200,(R Z6830 u68 68),Z2200,Z2200⟩,⟨Z3035,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3035,Z3035⟩⟩,⟨⟨(R Z666 u73 73),Z4146,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1644 96),Z5186,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2335,Z6990,Z2335,Z2335⟩,⟨(R Z3206 u118 118),(R (R Z7685 u21 21) u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1014,Z4338,Z1014,Z1014⟩,⟨(R Z1869 u68 68),Z5746,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2509 113),Z7151,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩,⟨⟨Z1314,Z4550,Z1314,Z1314⟩,⟨Z2026,Z6710,Z2026,Z2026⟩,⟨Z2827,(R (R Z7433 u21 21) u85 85),Z2827,Z2827⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1327,Z4564,Z1327,Z1327⟩,⟨(R u48 Z2032 48),(R Z6720 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2836 u115 115),Z7446,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z382,Z3884,Z382,Z382⟩,⟨(R Z1516 u85 85),Z4926,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2212 u11 11),(R Z6838 u68 68),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3049 u115 115),(R Z7584 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z676,Z4162,Z676,Z676⟩,⟨(R u96 Z1649 96),Z5217,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2340,(R (R Z7041 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3222,Z7694,Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z4354,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z1879,Z5883,Z1879,Z1879⟩,⟨(R u113 Z2518 113),Z7168,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,⟨Z1371,Z4610,Z1371,Z1371⟩,⟨(R u112 Z2071 112),(R (R (R Z6752 u21 21) u68 68) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2927 113),(R (R (R Z7501 u21 21) u82 82) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,⟨(R u96 Z1548 96),Z5067,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2233 75),(R Z6873 u68 68),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3092,(R Z7617 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z739,Z4212,Z739,Z739⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5267,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),(R Z7086 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3261,Z7737,Z3261,Z3261⟩⟩,⟨⟨Z1184,Z4406,Z1184,Z1184⟩,⟨(R u54 Z1934 54),Z6143,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2665,(R Z7224 u83 83),Z2665,Z2665⟩,Z3563⟩⟩,⟨⟨⟨Z276,Z3831,Z276,Z276⟩,⟨(R u32 Z1425 32),Z4674,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2135 u73 73),(R (R Z6799 u68 68) u82 82),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2973,(R Z7523 u82 82),Z2973,Z2973⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4062,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1579 32),Z5104,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),Z6906,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3127 u57 57),(R (R Z7643 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4264,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z5398,Z1796,Z1796⟩,⟨(R u112 Z2432 112),(R (R Z7108 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,Z7781,Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1219 32),Z4454,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1988,(R (R (R Z6355 u21 21) u82 82) u85 85),Z1988,Z1988⟩,⟨(R u49 Z2698 49),Z7248,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3620⟩⟩,⟨⟨⟨Z320,Z3866,Z320,Z320⟩,⟨Z1466,Z4757,Z1466,Z1466⟩,⟨Z2176,(R (R (R Z6818 u21 21) u68 68) u85 85),Z2176,Z2176⟩,⟨Z2998,(R Z7554 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z621,Z4110,Z621,Z621⟩,⟨(R u32 Z1628 32),Z5152,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2310,(R Z6969 u83 83),Z2310,Z2310⟩,⟨Z3156,(R (R Z7665 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z989,Z4306,Z989,Z989⟩,⟨Z1845,Z5640,Z1845,Z1845⟩,⟨(R u48 Z2471 48),Z7129,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3434⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4510,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2015,Z6535,Z2015,Z2015⟩,⟨Z2795,(R Z7412 u83 83),Z2795,Z2795⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1336,Z4574,Z1336,Z1336⟩,⟨(R u48 Z2041 48),(R (R Z6734 u68 68) u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,Z7454,Z2865,Z2865⟩⟩,⟨⟨(R Z400 u68 68),Z3976,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1520 32),Z5007,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2218,(R Z6844 u68 68),Z2218,Z2218⟩,⟨Z3055,(R Z7591 u83 83),Z3055,Z3055⟩⟩,⟨⟨Z695,Z4172,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5242,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2344 u110 110),Z7049,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3234,Z7699,Z3234,Z3234⟩⟩,⟨⟨Z1112,Z4368,Z1112,Z1112⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z5973 u68 68) u82 82),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2550 113),(R Z7205 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3771,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1383 u11 11),Z4626,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2079,(R Z6761 u68 68),Z2079,Z2079⟩,⟨(R u113 Z2934 113),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z504,Z4022,Z504,Z504⟩,⟨(R u96 Z1558 96),Z5071,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2242,(R Z6887 u82 82),Z2242,Z2242⟩,⟨Z3100,(R Z7622 u83 83),Z3100,Z3100⟩⟩,⟨⟨Z748,Z4226,Z748,Z748⟩,⟨Z1758,Z5293,Z1758,Z1758⟩,⟨(R u48 Z2404 48),(R Z7092 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7747,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4422,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1946,Z6162,Z1946,Z1946⟩,⟨Z2673,(R (R Z7229 u21 21) u85 85),Z2673,Z2673⟩,Z3578⟩⟩,⟨⟨⟨Z289,Z3848,Z289,Z289⟩,⟨(R u32 Z1432 32),Z4690,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2144,(R (R Z6804 u68 68) u82 82),Z2144,Z2144⟩,⟨Z2984,(R Z7531 u82 82),Z2984,Z2984⟩⟩,⟨⟨Z579,Z4076,Z579,Z579⟩,⟨(R u96 Z1599 96),Z5127,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),(R (R Z6946 u82 82) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3133,(R (R Z7649 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4272,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5441,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),(R (R Z7112 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3380,Z7791,Z3380,Z3380⟩⟩,⟨⟨(R u96 Z1235 96),Z4468,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1993,(R (R (R Z6402 u21 21) u83 83) u85 85),Z1993,Z1993⟩,⟨(R u54 Z2736 54),Z7261,(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3637⟩⟩,⟨⟨⟨Z346,Z3871,Z346,Z346⟩,⟨Z1482,Z4769,Z1482,Z1482⟩,⟨(R Z2183 u110 110),(R (R (R Z6822 u21 21) u68 68) u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3009,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,⟨(R u32 Z1633 32),Z5167,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2314,(R (R Z6974 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3165,(R (R Z7672 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z995,Z4318,Z995,Z995⟩,⟨Z1852,Z5720,Z1852,Z1852⟩,⟨(R u112 Z2481 112),Z7138,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3451⟩,⟨⟨(R Z1304 u73 73),Z4526,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨Z2019,Z6602,Z2019,Z2019⟩,⟨Z2803,(R Z7422 u83 83),Z2803,Z2803⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3741,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1352,Z4588,Z1352,Z1352⟩,⟨(R u48 Z2048 48),(R Z6739 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2885,Z7464,Z2885,Z2885⟩⟩,⟨⟨(R Z405 u68 68),Z3986,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1530 32),Z5059,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2225 75),(R Z6857 u68 68),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3077,(R Z7597 u83 83),Z3077,Z3077⟩⟩,⟨⟨Z705,Z4186,Z705,Z705⟩,⟨(R u96 Z1658 96),Z5259,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2350 48),Z7073,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3249,Z7708,Z3249,Z3249⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4382,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1920,(R (R (R Z5983 u21 21) u68 68) u85 85),Z1920,Z1920⟩,⟨Z2628,(R Z7211 u82 82),Z2628,Z2628⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3810,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u75 Z1405 75),Z4642,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6784 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R Z509 u73 73),Z4034,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1570,Z5083,Z1570,Z1570⟩,⟨(R u48 Z2249 48),Z6891,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,(R Z7631 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u75 Z763 75),Z4238,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1762,Z5305,Z1762,Z1762⟩,⟨(R u48 Z2408 48),(R Z7098 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7757,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u32 Z1203 32),Z4434,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨(R Z2677 u115 115),(R (R Z7235 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3595⟩⟩,⟨⟨⟨Z296,Z3855,Z296,Z296⟩,⟨(R u96 Z1446 96),Z4706,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2159,(R (R Z6809 u68 68) u83 83),Z2159,Z2159⟩,⟨Z2989,(R Z7537 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R Z588 u11 11),Z4084,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1603 96),Z5141,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),(R Z6951 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3141,(R (R Z7654 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4280,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨(R u48 Z2457 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3397,Z7813,Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1242 96),Z4482,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2002,(R Z6446 u83 83),Z2002,Z2002⟩,⟨(R u54 Z2748 54),Z7279,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3649⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3876,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1490 u21 21),Z4802,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2188 u110 110),(R (R (R Z6827 u21 21) u68 68) u85 85),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7572 u21 21) u83 83) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z654,Z4134,Z654,Z654⟩,⟨(R u32 Z1639 32),Z5183,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2332,(R (R Z6979 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3181,(R (R Z7682 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z1002,Z4332,Z1002,Z1002⟩,⟨(R Z1866 u68 68),Z5743,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7145,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3458⟩,⟨⟨Z1309,Z4538,Z1309,Z1309⟩,⟨Z2023,Z6665,Z2023,Z2023⟩,⟨Z2821,(R (R Z7426 u21 21) u85 85),Z2821,Z2821⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3760,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R Z1358 u82 82),Z4598,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u112 Z2064 112),(R Z6746 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,(R (R Z7495 u82 82) u83 83),Z2891,Z2891⟩⟩,⟨⟨Z475,Z3998,Z475,Z475⟩,⟨(R u32 Z1534 32),Z5063,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2229,(R Z6863 u68 68),Z2229,Z2229⟩,⟨Z3082,(R Z7605 u83 83),Z3082,Z3082⟩⟩,⟨⟨(R Z721 u110 110),Z4202,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5263,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),(R (R Z7082 u82 82) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3255,Z7721,Z3255,Z3255⟩⟩,⟨⟨Z1148,Z4392,Z1148,Z1148⟩,⟨Z1925,(R Z6026 u68 68),Z1925,Z1925⟩,⟨Z2648,(R Z7218 u83 83),Z2648,Z2648⟩,Z3557⟩⟩,⟨⟨⟨Z263,Z3827,Z263,Z263⟩,⟨(R u32 Z1418 32),Z4658,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2130,(R (R Z6795 u68 68) u82 82),Z2130,Z2130⟩,⟨Z2965,(R Z7516 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z548 75),Z4050,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1575 32),Z5097,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),Z6899,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3115,(R (R Z7637 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u75 Z767 75),Z4254,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u3 Z1772 3),Z5374,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2428 112),(R Z7104 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,Z7774,Z3326,Z3326⟩⟩,⟨⟨(R u32 Z1212 32),Z4444,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6221,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7239,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3616⟩⟩,⟨⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u96 Z1456 96),Z4722,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2166,(R (R Z6814 u68 68) u83 83),Z2166,Z2166⟩,⟨Z2994,(R Z7546 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u75 Z595 75),Z4096,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1607 96),Z5145,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2302,(R (R (R Z6959 u21 21) u83 83) u85 85),Z2302,Z2302⟩,⟨Z3152,(R (R Z7660 u21 21) u85 85),Z3152,Z3152⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4290,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨(R u48 Z2461 48),Z7122,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3418,Z7838,Z3418,Z3418⟩⟩,⟨⟨Z1250,Z4496,Z1250,Z1250⟩,⟨Z2009,Z6497,Z2009,Z2009⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7403 u82 82),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3661⟩⟩,⟨⟨⟨Z375,Z3880,Z375,Z375⟩,⟨Z1508,Z4904,Z1508,Z1508⟩,⟨Z2203,(R Z6831 u68 68),Z2203,Z2203⟩,⟨Z3037,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3037,Z3037⟩⟩,⟨⟨(R Z667 u73 73),Z4148,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1645 96),Z5197,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2336,Z6999,Z2336,Z2336⟩,⟨(R Z3207 u110 110),(R (R Z7686 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z1015,Z4342,Z1015,Z1015⟩,⟨(R Z1870 u68 68),Z5757,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2510 113),Z7154,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3464⟩,⟨⟨Z1315,Z4554,Z1315,Z1315⟩,⟨Z2027,(R Z6714 u68 68),Z2027,Z2027⟩,⟨Z2828,Z7435,Z2828,Z2828⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p49580 ok49580)
