import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s15542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115462277578826) (lf 57349) (lf 57349)) (lf 1107989974287311014) (lf 16980353237) (lf 3342703)) (node (lf 43433863553039) (lf 1728707) (lf 132507191861423) (lf 7379481339386699038744)) (node (lf 10330573028832560971784) (lf 131406606491847) (lf 140204713140467) (lf 1117005969768775758)) (node (lf 11068532865974057410572) (lf 122609976631495) (lf 3391773) (lf 135249460641806))) (node (node (node (lf 2617319431) (lf 2048122) (lf 2617319431) (lf 2617319431)) (lf 12416524441) (lf 14967038159) (lf 3359103)) (node (lf 44531361898505) (lf 114362699792520) (lf 132506990543024) (lf 6715371534432717832222)) (node (lf 1946329101) (lf 14027432137) (lf 139105067245789) (lf 7305541231908302716936)) (node (lf 131403519221903) (lf 8120901717) (lf 3506477) (lf 135249863294996))) (node (node (node (lf 13355901063) (lf 135255903092846) (lf 13355901063) (lf 13355901063)) (lf 12685107357) (lf 958573) (lf 954870335063883822)) (node (lf 117108257235091) (lf 8634058123378647646346) (lf 7852433461) (lf 927843788423544862)) (node (lf 122058542669974) (lf 8929188018558074372242) (lf 1148555360443678942) (lf 137448081276936)) (node (lf 11879702673) (lf 67626072694859) (lf 3211591) (lf 134150485868566))) (node (node (lf 13624254603) (lf 12819292319) (lf 68726792233005) (lf 6420178589958019465240)) (node (lf 10256777031044749778950) (lf 1695823) (lf 1144050661371822294) (lf 837769597926424622)) (node (lf 100067236446375) (lf 1098997070630109332) (lf 3482023) (lf 129751768203276)) (node (lf 16443220149) (lf 1810525) (lf 3293523) (lf 130853024677926)))) (node (node (node (node (lf 1597575) (lf 135253487173706) (lf 1597575) (lf 1597575)) (lf 1515577) (lf 16980353181) (lf 3252619)) (node (lf 9961593105864873598982) (lf 1468220762757849094) (lf 1144046262788374734) (lf 7600959361861928157208)) (node (lf 119307280507017) (lf 8781650092566125297806) (lf 140204578857147) (lf 1135023666813173844)) (node (lf 15906349229) (lf 135804653068487) (lf 3522847) (lf 130851414065166))) (node (node (node (lf 4764852231) (lf 135255903092846) (lf 4764852231) (lf 4764852231)) (lf 137451705696443) (lf 14966972575) (lf 878288798956634136)) (node (lf 936845489248239752) (lf 50033081294923) (lf 16846348531) (lf 7822176178857304195102)) (node (lf 121508719730837) (lf 14027399313) (lf 1139548160517701820) (lf 82472499068936)) (node (lf 131404458745999) (lf 14564384969) (lf 3277107) (lf 9076707892761608142868))) (node (node (lf 22541129293829) (lf 12684992669) (lf 16846282987) (lf 963882483530252364)) (node (lf 99516339658901) (lf 12249052440094493458444) (lf 1135043461982863540) (lf 1080966175754420254)) (node (lf 1409192) (lf 64327135158293) (lf 3195139) (lf 130851011411976)) (node (lf 11879653521) (lf 104576584825608357357961290) (lf 3195211) (lf 8707754997987748134934))) (node (node (lf 42334217674757) (lf 17114325151) (lf 1135039063399416012) (lf 7379409281792660979736)) (node (lf 118208171548823) (lf 61028197523471) (lf 2039929) (lf 954865387664212020)) (node (lf 1384489) (lf 48934106587159) (lf 3244301) (lf 137448349712396)) (node (lf 7986470967) (lf 6241869853) (lf 3359067) (lf 111061815083046)))) (node (node (node (node (lf 106662426919046) (lf 130855977467986) (lf 106662426919046) (lf 106662426919046)) (lf 8120639541) (lf 8523604059) (lf 3219847)) (node (lf 113811198828687) (lf 927851487757353094) (lf 1144045712696787118) (lf 1080966175620202524)) (node (lf 972878684850667656) (lf 7583965263) (lf 9372081034555501002938) (lf 1135039059975962736)) (node (lf 3288719399) (lf 8191327264458147414166) (lf 3309863) (lf 82473304375316))) (node (node (node (lf 9597689991) (lf 137455463252086) (lf 9597689991) (lf 9597689991)) (lf 1548349) (lf 1827033) (lf 918841536836894748)) (node (lf 115458788458643) (lf 120410416455883) (lf 2007157) (lf 837765198806106142)) (node (lf 120958896808076) (lf 185823237144659) (lf 14093884496544902529086) (lf 108860778528776)) (node (lf 1071961176731410574) (lf 16711885013) (lf 3424565) (lf 91269531746326))) (node (node (lf 92919001391241) (lf 4228309023) (lf 1941613) (lf 1144052856904466556)) (node (lf 810733705035423890) (lf 130306960629963) (lf 69827109511223) (lf 7527172388865490616350)) (node (lf 30239724216359) (lf 134704738771155) (lf 3285391) (lf 82472767504396)) (node (lf 2506804) (lf 122610245066955) (lf 3342667) (lf 8781559988681230073878))) (node (node (lf 112710479093899) (lf 1564857) (lf 1957999) (lf 7895918115857467949080)) (node (lf 6715326495144419672198) (lf 131405666967751) (lf 136905708437688) (lf 8855337974269622157364)) (node (lf 11879653513) (lf 47834326425623) (lf 3293455) (lf 91268994875406)) (node (lf 65425170161687) (lf 8389369933) (lf 3408225) (lf 137450094542886)))) (node (node (node (node (lf 1170946899037978629) (lf 1933420) (lf 1170946899037978629) (lf 1170946899037978629)) (lf 16711622839) (lf 14967070935) (lf 3391869)) (node (lf 7600842271574514024582) (lf 114912455614601) (lf 132507192107185) (lf 9298077833243826683932)) (node (lf 155037179559964) (lf 14027448525) (lf 14020088513050675347548) (lf 9150566958536455831630)) (node (lf 7449468943) (lf 1777753) (lf 3260715) (lf 111060607123476))) (node (node (node (lf 10134610055) (lf 9002956974950468698186) (lf 10134610055) (lf 10134610055)) (lf 4094009373) (lf 1777873) (lf 954870333990141982)) (node (lf 46731190509573) (lf 129206509461643) (lf 66528305913909) (lf 837769596852682782)) (node (lf 10551960982613777367054) (lf 133605092925651) (lf 140204578889951) (lf 129751499767816)) (node (lf 7583703085) (lf 16711884953) (lf 3473729) (lf 115458787917846))) (node (node (lf 900803498022609030) (lf 12819325103) (lf 68727060930605) (lf 7896107262643771342864)) (node (lf 954862087519273109) (lf 130306960629901) (lf 1684415537855774774) (lf 9150485867354883948574)) (node (lf 1324087980348203014) (lf 134704470319253) (lf 3350935) (lf 108861046964236)) (node (lf 11363716799950966136852) (lf 999920078253867210) (lf 3539279) (lf 111061815083046))) (node (node (lf 918828891648401546) (lf 1515697) (lf 1648379043718479918) (lf 9297870665461944008728)) (node (lf 7896026205551489900678) (lf 131405532717255) (lf 2056315) (lf 1135009372893577270)) (node (lf 2441260) (lf 119311441748167) (lf 3408153) (lf 1163278)) (node (lf 105015642742935) (lf 14832853197) (lf 3211631) (lf 129755660517446))))) (node (node (node (node (node (lf 17314136068) (lf 1654858) (lf 17314136068) (lf 17314136068)) (lf 1107989974287310998) (lf 14832803997) (lf 3457393)) (node (lf 9961448981879765196806) (lf 47834057990151) (lf 140203773485263) (lf 918836588766134296)) (node (lf 84122774184073) (lf 122609439662223) (lf 139105067229371) (lf 1135020368278290510)) (node (lf 11879686285) (lf 135804116164807) (lf 3440925) (lf 137448483930126))) (node (node (node (lf 4764803079) (lf 130857722298476) (lf 4764803079) (lf 4764803079)) (lf 16711622825) (lf 17114587351) (lf 3383707)) (node (lf 79724190736521) (lf 118760746303624) (lf 16577896691) (lf 837761900271173662)) (node (lf 10478164998020038557708) (lf 16174948557) (lf 139105067245757) (lf 78074452492296)) (node (lf 105015105872015) (lf 5973286937) (lf 3522863) (lf 137448886583316))) (node (node (lf 13356032135) (lf 16980091067) (lf 16040960235) (lf 954870335600754742)) (node (lf 99516339626131) (lf 8634058124478159274122) (lf 139104933028053) (lf 954865386187816990)) (node (lf 122058542669966) (lf 8929206032956583854226) (lf 1148555360443547838) (lf 7453376393276635529224)) (node (lf 16174686383) (lf 6107586635) (lf 3227975) (lf 135249997512726))) (node (node (lf 13624270987) (lf 17114325175) (lf 139104396091597) (lf 6641539518842936737816)) (node (lf 10256777044238889312262) (lf 61028197556295) (lf 1144050661371822262) (lf 963872586516316206)) (node (lf 95668787273862) (lf 1098999269653364884) (lf 3514795) (lf 130851279847436)) (node (lf 16443154581) (lf 6241869909) (lf 3342675) (lf 135251071254566)))) (node (node (node (node (lf 1204363) (lf 137452510462026) (lf 1204363) (lf 1204363)) (lf 3825655861) (lf 1826911) (lf 3342711)) (node (lf 96216999387275) (lf 113812943986823) (lf 1144046262788374702) (lf 6198817663272125448220)) (node (lf 828746454143238280) (lf 8781650092566125265038) (lf 140204578791643) (lf 1080983769819512922)) (node (lf 15906218125) (lf 122609976533143) (lf 3211559) (lf 135249460641806))) (node (node (node (lf 2617434119) (lf 137454926381166) (lf 2617434119) (lf 2617434119)) (lf 137451705696443) (lf 17114587295) (lf 963877532842246168)) (node (lf 10134659219) (lf 181424653697099) (lf 16577880275) (lf 9150341752166807830558)) (node (lf 103364630315148) (lf 16174948497) (lf 1139544861982818492) (lf 82472499068936)) (node (lf 855780697969049742) (lf 16711885015) (lf 3309875) (lf 9224281845351552991252))) (node (node (lf 40133315338245) (lf 16980091053) (lf 16040943819) (lf 963886881576763476)) (node (lf 117108525703317) (lf 12249124504285802504204) (lf 1117027414004367540) (lf 1116994972773449758)) (node (lf 1474728) (lf 12544200349672429731860) (lf 3219847) (lf 78074720927756)) (node (lf 16174686377) (lf 121510733439179) (lf 3244363) (lf 9224263832052555104278))) (node (node (lf 42334217805837) (lf 9371806279240076607646) (lf 1135039063399415980) (lf 7526983234382605828120)) (node (lf 118209782161559) (lf 100949364644900102929432590) (lf 13872496543863466033208) (lf 1080966177230815284)) (node (lf 11879653543) (lf 48934106488855) (lf 3293453) (lf 7453376395475658784780)) (node (lf 3691307031) (lf 6241820749) (lf 3490139) (lf 8707809049979369701414)))) (node (node (node (node (lf 872488965) (lf 134154512400466) (lf 872488965) (lf 872488965)) (lf 12416639157) (lf 8523604055) (lf 3244411)) (node (lf 7600770206283894702214) (lf 963880284776317062) (lf 13577312605488510795824) (lf 1135009371148746780)) (node (lf 972878684850651272) (lf 5436465169) (lf 9372081034554964132026) (lf 1135043458022473848)) (node (lf 3154436111) (lf 9076798002144061571222) (lf 3326247) (lf 91269397528596))) (node (node (node (lf 10134560903) (lf 8707773038774536716358) (lf 10134560903) (lf 10134560903)) (lf 4094074925) (lf 1827025) (lf 963877533110681628)) (node (lf 1220629) (lf 113813212455051) (lf 68727597867093) (lf 7379481342685233922078)) (node (lf 1302559) (lf 185823505580115) (lf 14093884496544902398014) (lf 111059801817096)) (node (lf 1071961176664227982) (lf 14564368537) (lf 3350935) (lf 8781397859094644441110))) (node (node (lf 110512261177481) (lf 8523341871) (lf 7584194637) (lf 837756401773428752)) (node (lf 954848893111279762) (lf 121509793849485) (lf 66528440148023) (lf 7822320294045380313118)) (node (lf 10846928735012546469894) (lf 119311307530389) (lf 3293443) (lf 7305586270103599759372)) (node (lf 2506806) (lf 138003676356819) (lf 3391821) (lf 130851950936086))) (node (node (lf 112711552966797) (lf 1564849) (lf 69826572574799) (lf 8043492068447412797464)) (node (lf 7895918115861830975622) (lf 114912858267791) (lf 1121531563521802424) (lf 7822347327737772490804)) (node (lf 12416524425) (lf 65426781003799) (lf 3211543) (lf 108861181181966)) (node (lf 65424633159703) (lf 6241755165) (lf 3473761) (lf 111063962566726)))) (node (node (node (node (lf 1105927) (lf 1949806) (lf 1105927) (lf 1105927)) (lf 12416622761) (lf 14967070927) (lf 3416479)) (node (lf 1187857) (lf 119310502125705) (lf 132507191877809) (lf 9298113862040845713436)) (node (lf 18925436956) (lf 14027448521) (lf 14020088513050675216444) (lf 9298140911126400680014)) (node (lf 61026049777679) (lf 5973401685) (lf 3309867) (lf 115458653700116))) (node (node (node (lf 11208351879) (lf 130855977467986) (lf 11208351879) (lf 11208351879)) (lf 8389107757) (lf 122060556402896) (lf 963877533244899358)) (node (lf 46732801187861) (lf 8634058124478226456770) (lf 8389566549) (lf 7379517371482252951582)) (node (lf 105014031999119) (lf 118211795902611) (lf 140204578889919) (lf 130851011411976)) (node (lf 7583703057) (lf 1794139) (lf 3506497) (lf 1228822))) (node (node (lf 900812294115631238) (lf 12819325087) (lf 62129722466349) (lf 5829873772398985314328)) (node (lf 1237015) (lf 1062970472298815690) (lf 140204444672215) (lf 9298059819944828796958)) (node (lf 100617059377319) (lf 134704738771093) (lf 3391749) (lf 111060070252556)) (node (lf 12416622741) (lf 1126021967399051474) (lf 3195219) (lf 115459861659686))) (node (node (lf 918828892453707914) (lf 104466222612656) (lf 1648386740299874350) (lf 9371657641756916432920)) (node (lf 7896026205551422750854) (lf 113813078204559) (lf 69827377979483) (lf 8855364996966898057270)) (node (lf 2441262) (lf 135804250415315) (lf 3195163) (lf 129751902421006)) (node (lf 135802505322663) (lf 16980353243) (lf 3244399) (lf 130855172161606))))) (node (node (node (node (node (lf 1138823) (lf 130855440597066) (lf 1138823) (lf 1138823)) (lf 1107986675685179542) (lf 16980353229) (lf 3482023)) (node (lf 9961593097067841052678) (lf 1468216364308684806) (lf 140203773485231) (lf 927843788020891672)) (node (lf 101715094462613) (lf 131405532684431) (lf 139105067032763) (lf 981901279482298452)) (node (lf 15906250925) (lf 118211661586583) (lf 3473693) (lf 8707809036785230168078))) (node (node (node (lf 1543626759) (lf 135255768875116) (lf 1543626759) (lf 1543626759)) (lf 16711622809) (lf 14967038111) (lf 3506559)) (node (lf 936845489248256140) (lf 118761216090248) (lf 16846332147) (lf 7379454321087469649950)) (node (lf 103914386137229) (lf 14027432081) (lf 1139548161054703836) (lf 81372987424776)) (node (lf 131404458746023) (lf 8120901657) (lf 3195187) (lf 7748542319452104507412))) (node (node (lf 1122313) (lf 12685058221) (lf 16846266603) (lf 963880284506996808)) (node (lf 117108525670547) (lf 1679437) (lf 136905641074869) (lf 963872585442574366)) (node (lf 12148121769) (lf 8929206034056095482002) (lf 1148555359906676926) (lf 108860778528776)) (node (lf 11879686313) (lf 8255135827) (lf 3293511) (lf 137449020801046))) (node (node (lf 1155085) (lf 12819226783) (lf 139104396091565) (lf 6715326495137909162008)) (node (lf 10256777044239291965446) (lf 43435743043599) (lf 1117028513516011702) (lf 1144016571611463726)) (node (lf 100066833784966) (lf 1098999269854716052) (lf 3547567) (lf 134149814779916)) (node (lf 1098981675520925844) (lf 6241869901) (lf 3391829) (lf 137450094542886)))) (node (node (node (node (lf 1597579) (lf 1720402) (lf 1597579) (lf 1597579)) (lf 8120639543) (lf 6376087639) (lf 3408249)) (node (lf 113809185431687) (lf 963883583378350274) (lf 1080995317913600174) (lf 837756402578735132)) (node (lf 972861642219094152) (lf 5436465229) (lf 9372081034555501134042) (lf 1135026965348057178)) (node (lf 1062952877965025420) (lf 135804116066455) (lf 3227943) (lf 82473304375316))) (node (node (node (lf 4764917767) (lf 135256305746036) (lf 4764917767) (lf 4764917767)) (lf 16778756283) (lf 1585318752055656528) (lf 878288799225069596)) (node (lf 14161191059) (lf 181425459003467) (lf 16846315731) (lf 7379472335485979164702)) (node (lf 120956816359564) (lf 1728595) (lf 2089087) (lf 91268592222216)) (node (lf 1071961176731410598) (lf 14564384921) (lf 3326259) (lf 8707809040083765051412))) (node (node (lf 40133852209157) (lf 16980091037) (lf 16846250187) (lf 1144030866671910996)) (node (lf 117110136316053) (lf 130306155323595) (lf 1135041812513849524) (lf 1135009371282964510)) (node (lf 1474732) (lf 12544308438262509879316) (lf 3227907) (lf 81373255860236)) (node (lf 16174686353) (lf 138003542139091) (lf 3260747) (lf 7748542320551616135190))) (node (node (lf 9887797121271134789636) (lf 1441185969646010416) (lf 1080994218401956012) (lf 7600770210677578252312)) (node (lf 100615985488019) (lf 114912858300615) (lf 1693419988130136120) (lf 1116994974249844788)) (node (lf 12416524455) (lf 52232641470487) (lf 3211535) (lf 81373390077966)) (node (lf 7986405415) (lf 8389369941) (lf 3318163) (lf 130853024677926)))) (node (node (node (node (lf 1409359877) (lf 135254024044626) (lf 1409359877) (lf 1409359877)) (lf 12416639145) (lf 6375989279) (lf 3277179)) (node (lf 7600842263877932630150) (lf 963883583311200390) (lf 1657386792527724592) (lf 1144016570403504156)) (node (lf 6107160605) (lf 5436448841) (lf 9298289549712696230074) (lf 9298113888429124780108)) (node (lf 7449468967) (lf 9076770979996205891734) (lf 3195179) (lf 7453232284685629177876))) (node (node (node (lf 11208302727) (lf 137452242026566) (lf 11208302727) (lf 11208302727)) (lf 4094074909) (lf 1810649) (lf 1144021518205829148)) (node (lf 46731190542357) (lf 129206375243915) (lf 68727597867061) (lf 7379508364282998194206)) (node (lf 2080563215) (lf 185823505596499) (lf 14093884494345342271550) (lf 115457848393736)) (node (lf 3288719405) (lf 16711885001) (lf 3375425) (lf 108861718052886))) (node (node (lf 110512261243017) (lf 8523341855) (lf 7584194605) (lf 837768496401514512)) (node (lf 954862087250813074) (lf 130305886871693) (lf 69826975031351) (lf 7896107270340352737310)) (node (lf 1324083581899038726) (lf 134705007206611) (lf 3318163) (lf 7453160222693544607756)) (node (lf 1482805) (lf 138003676356811) (lf 3457357) (lf 135249997512726))) (node (node (lf 774704907479523466) (lf 1548473) (lf 69826572574767) (lf 8855148807692109463576)) (node (lf 7896026205551489900690) (lf 131405666967695) (lf 136905708208312) (lf 8043735278220454035508)) (node (lf 828759099802173576) (lf 65427317907479) (lf 3277079) (lf 111060204470286)) (node (lf 101717107859607) (lf 8389369885) (lf 3514795) (lf 115462009143366)))) (node (node (node (node (lf 1006706695) (lf 1998964) (lf 1006706695) (lf 1006706695)) (lf 12416622745) (lf 17114587355) (lf 3441021)) (node (lf 9346855575561) (lf 118761216090310) (lf 132507124990160) (lf 6346436652957855711262)) (node (lf 18925436958) (lf 16174948559) (lf 14020088509751603462204) (lf 9372063014101892137072)) (node (lf 91277957943850287122137102) (lf 8120901719) (lf 3326251) (lf 1212436))) (node (node (node (lf 13355835527) (lf 134154512400466) (lf 13355835527) (lf 13355835527)) (lf 12685107381) (lf 1990891) (lf 1135014319085289502)) (node (lf 46732801122309) (lf 8043708269824413548682) (lf 8389566517) (lf 900822190659272734)) (node (lf 104464276177038) (lf 8929206034056162730178) (lf 140204578824415) (lf 134149546344456)) (node (lf 11879702701) (lf 6241869907) (lf 3522881) (lf 129752439291926))) (node (node (lf 900812294652502150) (lf 17114325179) (lf 8389501005) (lf 6198817661073102192664)) (node (lf 47832447000599) (lf 990906280989769868) (lf 140204444672183) (lf 900822191330361384)) (node (lf 96218610196615) (lf 1098999269854716114) (lf 3416479) (lf 115458116829196)) (node (lf 16443187381) (lf 1126021967399051466) (lf 3227987) (lf 1359910))) (node (node (lf 918828892453732493) (lf 1630403) (lf 140203907735759) (lf 837761899868520472)) (node (lf 1253401) (lf 131406606491851) (lf 207816020156506) (lf 954876383183142990)) (node (lf 1417261) (lf 135804250415303) (lf 3277083) (lf 130851414065166)) (node (lf 135801968320663) (lf 14832853149) (lf 3285391) (lf 134153707094086))))) (node (node (node (node (node (lf 1204359) (lf 134153975529546) (lf 1204359) (lf 1204359)) (lf 1107989974220062870) (lf 14832738461) (lf 3211639)) (node (lf 9961593105863934074886) (lf 1468220762355195910) (lf 140203773255855) (lf 981886983549435928)) (node (lf 119307280507029) (lf 8781650092566125297862) (lf 140204578857179) (lf 1117009268303659092)) (node (lf 12684992653) (lf 135804116164759) (lf 3490077) (lf 129751902421006))) (node (node (node (lf 2617368583) (lf 134156391448686) (lf 2617368583) (lf 2617368583)) (lf 12752224443) (lf 17114587343) (lf 3539327)) (node (lf 936845489248256136) (lf 1663051) (lf 16443662547) (lf 7527028273677414498334)) (node (lf 121506572181645) (lf 16174948553) (lf 1139548161054572732) (lf 7305577260705321746440)) (node (lf 131403384938639) (lf 14564384981) (lf 3227955) (lf 111060607123476))) (node (node (lf 13745036271621) (lf 12685058205) (lf 15906726091) (lf 1144024269602144328)) (node (lf 117110136283283) (lf 59928551710733) (lf 1135043461982863572) (lf 981886983952089118)) (node (lf 12081004712) (lf 1744981) (lf 1148553160883421374) (lf 8707809033486695284744)) (node (lf 16174686381) (lf 8255135819) (lf 3342663) (lf 7453376400973216923670))) (node (node (lf 24740957888517) (lf 17114325167) (lf 132507057627309) (lf 837756402310299672)) (node (lf 100615985504407) (lf 61028197556239) (lf 1144050111280234678) (lf 927843789899939892)) (node (lf 100067236438150) (lf 1761367) (lf 3383707) (lf 135249326424076)) (node (lf 1499191) (lf 8389369947) (lf 3424597) (lf 108862791794726)))) (node (node (node (node (lf 1597587) (lf 129756465823826) (lf 1597587) (lf 1597587)) (lf 3825639449) (lf 6376087631) (lf 3449251)) (node (lf 113810124955787) (lf 7896134315035445444742) (lf 1144046262788145326) (lf 7379409283991684235292)) (node (lf 972878684850667668) (lf 5436465225) (lf 9372081034555501134010) (lf 1144034164602814554)) (node (lf 1433647) (lf 9076798002144061571270) (lf 3260711) (lf 7453160227091591118868))) (node (node (node (lf 4765048839) (lf 137455329034356) (lf 4765048839) (lf 4765048839)) (lf 16778772667) (lf 1827037) (lf 900827138327379996)) (node (lf 14161207443) (lf 181425459019851) (lf 1126035163149394130) (lf 6715398556030482104350)) (node (lf 120958896808084) (lf 50033618231379) (lf 69827243729007) (lf 8781397851398063046664)) (node (lf 1071953480082833550) (lf 14564368585) (lf 3391797) (lf 91269531746326))) (node (node (lf 92918464454791) (lf 1564735) (lf 1126030764565946570) (lf 1144031966183538774)) (node (lf 117110136348821) (lf 114912724082829) (lf 2023543) (lf 1144016570537721886)) (node (lf 1368103) (lf 12544308438262711230484) (lf 3260675) (lf 7305577262904345001996)) (node (lf 20535754804) (lf 138003542139083) (lf 3293515) (lf 111060741341206))) (node (node (lf 95118293049483) (lf 1564861) (lf 1135037413930401964) (lf 7822131139562495524888)) (node (lf 118209782210711) (lf 131405666967755) (lf 136905775554745) (lf 1135009372759359540)) (node (lf 11342766217) (lf 65426781003847) (lf 3244303) (lf 82472901722126)) (node (lf 7986405399) (lf 6241820701) (lf 3375457) (lf 135251071254566)))) (node (node (node (node (lf 1409392645) (lf 137453047332946) (lf 1409392645) (lf 1409392645)) (lf 12416639129) (lf 8523603999) (lf 3342715)) (node (lf 7600842271574581174406) (lf 1646665) (lf 132507192107217) (lf 7822338307344378200092)) (node (lf 18924945436) (lf 7583965201) (lf 9372076526007534436538) (lf 8043735292514105196622)) (node (lf 4228243471) (lf 9076798001593970114710) (lf 3244331) (lf 108861583835156))) (node (node (node (lf 13355786375) (lf 115462277578826) (lf 13355786375) (lf 13355786375)) (lf 8389107765) (lf 1810641) (lf 900827138461597726)) (node (lf 29138736029701) (lf 129207314800843) (lf 8121131093) (lf 8043591150937750011934)) (node (lf 4228112407) (lf 120410953392339) (lf 140204578889967) (lf 1114120)) (node (lf 3288719401) (lf 14564270233) (lf 3408193) (lf 111060741341206))) (node (node (lf 756688309946753158) (lf 12819325111) (lf 68727060930637) (lf 8855247882485865283600)) (node (lf 954862087519248530) (lf 130306155323533) (lf 1684412239320891446) (lf 8043681222930297585694)) (node (lf 1324087979945549830) (lf 121510330785941) (lf 3326211) (lf 91268860657676)) (node (lf 7852171285) (lf 138003407855819) (lf 3490125) (lf 108862791794726))) (node (node (lf 918820095555379338) (lf 1548465) (lf 69826438094895) (lf 9150296712871999160344)) (node (lf 7896026202252887867526) (lf 122609439695047) (lf 136905573990584) (lf 927843790034157622)) (node (lf 19998818348) (lf 65426780905495) (lf 3326231) (lf 115458251046926)) (node (lf 135802102669479) (lf 14832853205) (lf 3539297) (lf 1622086)))) (node (node (node (node (lf 1543577607) (lf 2015350) (lf 1543577607) (lf 1543577607)) (lf 16711622837) (lf 14967070879) (lf 3473789)) (node (lf 26939175854089) (lf 972891882211819656) (lf 132507124760752) (lf 6641584558137745408030)) (node (lf 1286173) (lf 14027448465) (lf 139105067245805) (lf 76974940848136)) (node (lf 131403519221927) (lf 5973385289) (lf 3457325) (lf 130851816718356))) (node (node (node (lf 11208417415) (lf 9076861049233799479378) (lf 11208417415) (lf 11208417415)) (lf 12685107373) (lf 16242262210) (lf 954870334661230632)) (node (lf 99516071190675) (lf 8634004080183119200394) (lf 68727329169461) (lf 918836589168787486)) (node (lf 122056462221454) (lf 8043744303020015894674) (lf 140204578824383) (lf 135249057988616)) (node (lf 11879702697) (lf 6241869899) (lf 3547567) (lf 130851950936086))) (node (node (lf 9597722763) (lf 12819292335) (lf 7315497005) (lf 6346391613663047041048)) (node (lf 10256632915856673923078) (lf 1062970472298815628) (lf 140204310192311) (lf 1135009372222488620)) (node (lf 100617059360903) (lf 990910679573217428) (lf 3449251) (lf 1146892)) (node (lf 12685058197) (lf 1126020867820241098) (lf 3277139) (lf 129753513033766))) (node (node (lf 1171471) (lf 1663171) (lf 140203907735727) (lf 837765198403452952)) (node (lf 13745439023113) (lf 131405532717199) (lf 207816154374234) (lf 981897980947415118)) (node (lf 7315234829) (lf 119311441649815) (lf 3293467) (lf 134149948997646)) (node (lf 855785096552431766) (lf 14832804045) (lf 3309935) (lf 137452242026566))))))
set_option maxRecDepth 524288 in
private def p15542 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8e602282a9008a19f40a6422b808a011c06d8563026a012c00980150142012406080bf0456011c13784f9045a199a115c045008e158c11c822b047a199a115c4f9045508e602384f9029a061c115c22b0ccd08d621a82a4817f036c08880bf076e08d413784f9045a1af2091c21d1149031e11c80ad018e19bc1f781230b0a15842cf85d5030211440f184590cd60b24230875d078619e433983fb0a55116622883210f56128433a84590cf1157e21f84a506b90da619384a08183004c060875e869b111423742a983be1a0a11ac11f01b604442c3839907660edc1d686ad0daa1b4c11c83ef024616042c1855d0abe17c42f383690695030609a80db0096011c024807f002a004c02282a90b76026c08f800b00ee01d403f85630cfa02fc32e866904de0304058832d028a198c11a818b0d7619bc1f781230b06157c2f3834d096212fc3d586788183047c2d840bf8216044406080bf076e08d435a45b1828a0c8406c83af054903060858111017e03041db83b90d6a1b4c36c821107de12e409181d90b06183c2d8467f895210fa14fc28b053d161e343810a8ac701fc33f813c855304d406d8047009201fc2dd82a9023e04d406d804b008e012404f809b00fe005400980450b0e158c33f865d0cd21a8c36b8075000a1b7236bc1450cc6199c11a826f049e08b412b85030cca19e410588908ac7047c0858111086210d421c83b3076e04fc06b86a50da60fbc0a2807d00ea1ab403082390ac5161e08f80db027a161c32e86690d4619f436b46a381a603441d781450d4601f22c3c11f02160444343843508720ecc1db807d00ea1ab4369806104720fbc2b1c2db024611442c381810ac61682343c11107660edc06b86a5048a071413d467d827a1a0c11f867c855304d406d804b008e012403f804505521a1c2ddc27104ea16ea343c11f013601d4030800d000a01f409a80db00fe1a1c36b86dd84e6036c08581350cfe1974333825704b2059c0ba46d7827a22cc0858667047a0532343c11f01b622840ef813500fe1a0c33f88ad01b622840ef868304e605d434380d30cd21aee1d786a386420a92343c27301b6033408883ad068210c421a83b707b21b5435e86d30dae08b412b832f113a1aec0f788148d0b111421f467f80fe04fc12d8265086210a40888685010219fa341c227027a19f6333889f0d790aa609a80db008e012403f8187055209c42ddc227027a0dae35182210ccd0aa636e8183030e04d406d804700920114154814504f6042c32e825b0cf90aa60a5836b0dba04d406d8187008e027c03f801500260114459824f0216216c15486670cd6198c12b83f3046a1994091820b0b0e09b42b185ba855304fc12d841f08521a0c34382a90d09216e022807f008e061c459818302fa005416288b50f46216c17082e70f3e11240d2853f092122d602281749167089c09e810b0ccd22c620f83d8914b08840a547ab880a14aa3d4c53f09150dae0be813506d61e5608e88a502f11b76022807f0092011c02580db026a047c0c386dc86d7060c0c3817d02a6047c09a80db0096011c024807f002a0114000836b000a018436e87ab0f2a05e42ca854b0ae6038406f836703de1ea40f3889d89ce059c133853703611b7644e86dd04e2076c09e80d104421a8a44ec227113a09c44508145115b1a9444f865c86d70dac45648af84ae089a456c0150f460fa413f844d087d0fa600a879886d7047c0c38153026a036c0258047009201fc022836b045a1f9436e816d04e204f4351436b8136047c03b83bb0316061c06d804b008e0124022836b04fe0b4c167844d05860fa436e85150a2e076c295842701ae0d6c21d43e9844e09c412e88a10a1a078c295436b87d205f40a98135008e028400087d902f216542a5857301c210341b587f3115709f402180108dbb22840a2867d113e1b72454c1db114f05b40a548a181a2228406b46b38d66227c33048a58afa228e2fe859891430ecc088485b8556216c0bc489f876e044244ec25b027915b62b686110b91226e2e585dc9133211c2e4489784fe1d6a44ac0890b1b16341b6c6090add0da61b683690859224e29b84e6851b09f4146489187ea09b409185b70c3616022dcc26d0c0618142dc4551823a15f42a885cd055d184e2ee85e98c12184a1b5c37106d60f2421685e90c4617ba447c85b0559217e42f817682a701240238135032607ac0a9485f90be1652446c1e30299054e000815301be222e2c785758bfa15d22e2c5ed0b8916760c9817a8ab315642ce45558b36154e00185550aa52226157885b02f5164e2ac8592910f18442b6458b8b160562442c385008203ea441c36f11030a2419a85c10c22176a2e5c6090b9521fe0f681d290fb048408d46fb88ee11d437d487b83a221c419945e18bda178243cc5fd0bbd21de017815690eb06540bb4873866a074c438c5e10bda16aa437c02703360562436c6110b49162e2c5854b0b4a074a435c5a50c2200ac2c5815690d317f42d44867855a219600185cb10c718242a64861814600c402f809490bf211c0aa485d80be216242dc59b0b9f17b42e74859807a004242bc2af051221342e4485580720042429c05f00620042428c05f0021213e2cd817a909b18442e045978c12165a425c19510860564424c595108f18442c5484585c60a22421c19502f5) (q (ReplayFast.packedGroup 6 0x108c1c742a38656073405342a1854210e4151450386420fe421d44eb8652029224ac443092111d62538281015a0d641a1445b875a043a22cc4a3087d104e34a86cf022a1c3a206c5650b11102e2dc84948813129c263423b80c608ea075c0eb02210f860568340846708cc2f343a189b216941cec6110c0d0dae0b7814a8697055c2c78869039d0cfe08180ab01ed0b2e1e28872853f078c0a5429583c6035a145c5610c05013e0278010847700ec00842398c361862119c60f0c3908ae19a82098006177c2fe854e83e30f1c09a86c683b30e1406541978082032a0c0c4270875033e1fe8130819709f414a40c5818a05d2064c42d08160d3a063c42d0a6608ac2f740c3848e030c09740c5838a0532060c21d029502fe252843e814306f40c6409f883610ea039c187029901c619f8341095a0f72025c5650bed01264368572808f036c02580470092027c050807f002a000409a80bf00e209c413a813d0192196c08b857b0a9615cc0708073025e0f841fe84030ce619bc206834a80e7028404f8049008e012c09a80bf00e201fc06d8271027a032432e82230cee000400a821b0cc6085433281170af6152c2b980e1073a0d9c1b586690c52196c13a820900e6030425884b9096a19bc33c8403075e031429385030a0a0d141ae40738142027c0248047009604d405f807100fe036c138813d0192197411186770436198c334865b04ea082400a8045000208cc11b865f0cf2045c03984090af619ac098854b00de15cc070839d019619bc25c83eb018d032e314827904e201fc1d780c50022032c11c8660819705740d540c984ea082406d8015008a000410e8221042e089434586a50d421a7c35583b7021a032c35484b907420304119869d022e01cc2bd86a70a960fac2b980c701c103060ec85af0aba16dc306826d03e213aa038c0bf026a012c0238049013e028400a8013008a0304064865b0cba19a40cb826f04e60a7c038812f0806101c204866f0cd619e40a2865f04760602038c29f032e09cc1378135008e011400980150142027c024804b017e0304064865b0cd21974067866f028a197c038866b030208ec145867905931024098418187d60b2c33a8327094211440c0428b813601c4022804700960054050809f009204d405f80c10192196c32e8197053e051403c8061024e033c337866b07d6197c06d80010476199c08b867904ba09642bd867b0d66152c04085730cda0384209834b0ce6106c28283dc80e304d40238045002a028404f8049009602fc06080c90cb619740cb826f053e030c334862901b6101c098807100220b24336828b008a0c8415042c984e60204359815d02e901ce203807302610a7e0cb826f026a011c02280150142027c024804b017e0304064865b053e04bc2018407059219ba14fc14d032e09bc09a8047008a0054050809f0092012c05f80c10192196c14f866f08b204c420382c888b304d402380c9008a0054050809f0092012c05f80c1053e19bc32d807305930b24335434b87360cbc216834b081717c430d85e485930fac0cb824f0192011400980150142027c0248047009604d405f80c101b60004333811704ae097412c857b0cca19ec359854b010215cc070839b0826135421685ef0be2159c2ae86210ba614cc1648375878e154214fc19704de04d40238045002a028404f8049009602fc06080c90cb618a420180c5026201bc0088045002a028404f8049008e012c09a80bf0182032433483af032e036c33382590d6608e6040866d06360a7a114c23b0451065e09a8047008a0054050809f0092012c05f80c10192065c03f823885970fac22d818084730114023804b01b6196c1238682832f011400980150142027c0248047009604d405f80c10192197432d8663032e08e4097827b080e10240e2866b0cf2197c11b8228832f04d40238045002a028404f8049009602fc06080c90cb6065c11cc249029908a61f884610303060416585a10bea175a0cbc09f008e04d405f80450026005405080490096030406486630cb619a432e80db013609ec0e281cb037e197c33a86b3046602043368197045204c41f08403080e1024337866b0cf212fc23081810a3a167c302861e8453049c1144197846600042058427084219ec338825308ea065c10584d504da14d42da822b8c461882114c31b0cc610ec1cc83a9076a0ebc338867701aa19bc108800b015a12e4063807907c619cc15883d8832f045c06f81538af6042e30885728193011400a80a1013e0124023804b026a02fc06080db00fe04f409f8265086210cc21480c90d02020434440c9808a0a92060c0db00fe042c0888399086210d41d983b707720eb409f86a50daa1b4c36c868f01921ad425c82110182031c1f583ed0da21b6c126827b0262093c03986ad0466076413685af0c3616da063c34f0bca15742f8860d085a0dd427540c1838a06fc35686b3046607642d7855d0b6e065c13640bf826a036c023804900fe030427c80bf04e209d409e822906d502fe0608153026a036c02580470092027c050807f002a004c0228563017e197411580c70e9903661da84f4818f19a400a8013008a08e406c827304de047c0a2865f018e034c1d787570cce0a8c12b82590553010c0b340d989f2047c06880d9015a0ebc3ae83c5054a19cc219843707b5) (ReplayFast.packedGroup 6 0x22760a482450295226e1c680f6912b010c065489187820cd2447c24702990146028811289c7138c27383ab09ed220e2138544890f109c243486d8752140a432c2e7055d216e10a885a90c710a4215849090b7071411f827a86bf0d74446835e89030c7424081c3093d215e193849c907b109409f483b81ca0a242bb85c68fb70e9c3d5c4210875180e24584910c06058a3d4c3d705811cae02f80a30bbe01dc124812e8e3b0eac27a470f815e0e1c255834089bf088c27b40ef8846137a04bc097084a03bc130814089bf098c26f85428de70ee411281128bf70ee40874125824a034207cc041071a032a07ac0f5000e03e21abc3f907fe0d0a093c435024e0d5c06b80d3043a0442117c44b00c20b4c15f4089804a221c08580890bf60392116c22d04de08ba36ec02905091b6e1dd82e105851b6617d82c2818f105c12a80c681bf15d406f46ad83d61ab236bc5e909f911862f4859702f2118427e46d5870a0d12369c3c711111b16021816482a7054c07246b98a96022206ec6c50d72037433346d180860a4a35ec03502de0172339c1690ce51aee221843e8d6b04d404446b384fa10fa2a4c311047308e42a446ad8056162a076c0ed02811a9e0b786a68d57111405f46a9888e018416a82be8d4f00d40b14487890e151a352c21909e904b60968131048e0352351c3f707b91a8604885f88d3f018c0084695849206322fcc2650285015602a8221022513a61d783a7051911de0e080a888bf13a426b4453901a06ce07486950fba114c0d984930bf20b8c2ed85dd08be1fdc1ce859702ee11dc2ffc18f0bfd114e1b3836f0fee032c1708453031e059c34ec1e70b591a56074868f832a196a345c2e308a51a260a4814b02fa0754103468785ce1a0e0cc84528d031e4400a872a8cfb15540bc45578aae1532302c01f0c0903a6074881a8cf712b4140843e8cf307bc0e9462182fa18822f3c5e702f103a6074861908920a0405f41198a9e156c08c45bf828202622d4c245037a09ea074c0e91019134e22481a50f5103a640d85bf09a603a4017836f0b5205a40aa85910bc2124a2dfc5bf0c3119de0f681ce8b7f16fc3fb4675864612822d4c1ed029605240ea817d039e16a40bb44d388a2134c3ee467383aa052a338c1ed10fe1694136884702fa18840ab461b875a0e3a074c0e9101a1fdc1b785f90926117c2ee859702f1180618e82908a57008430d40e981d220ec2df8513888220f226cc21b02e903a622884d30fba064c0c7881b08a2133c3bc8449060a0a44065848d09220ea41b483270a7a0a940e581cd0726015c074809688ef0b8423b80cb08f30d9c26c44538a26114c22f847902ee1564300451790d2153a121c5170a1a090c295420782f216a40e84205840e09c4102466f815a0d5c1a1466d87760d9c332466b879a0f4c21d46698fb6064c3bb4665895a0d12331c2af11360cca330c349066106ce1e181b28107020c2a5c5710b35082610483308a270aac2a585d108aa15640bb45118a2610f4288465f833205da32ec10b01c9196e0f685ee8c530b8409980988c4b0eec15746238326009c0ac462182d20522269c4d310350dae1b5816f03c2058c0b2825f04f5187e2a985ab039d186e00a80028c33110440e44d389a61fdc1b785f28c2b077445344d38be616fc0cf83670526032c1b482e109a60aac308c5cd0ba221a42ac85b289a7133c30881e709a613540b38165090e05b427884530e39184617085ac8c1f0ee406a460d83be0532304c53d0911181e30682390a35067e0cf816b02c5181600a85528c070c740e584a08bff079c0b345fd855e17ee1b382e1019517e61e185f78926226c156456b8ad6166a2fac1a702c517ce1e184930bba21cc2cb81e702f6063c0b345f1894a148428a45ed803a1caa2f3c17d029916fe224827d017d16ce0bc81d102fa07540a6442d805210b2024c1cf0092038a2d6c3c3055e074c2bf85d089270f0c19a442d85ca0a22145c493051610b2038c28100e1168e2df85a2800716cc001457f8b6616b22bbc5b30aed15f62f6857e8ad717b42b545698c1e179a00cc61b0031156e2fe857c8aaf18242b4442d8be610b22a4c5f1085900662ad80188007155c00144fb8a92000a1e4c41109f60f9c1e441d9808207621f0c28107c10afe13f82be86830a041a0433d85020cf2149c27d05250a3e13e828e852309f4148434385020d0a1a2c28106890aee13f82ba858709fc16142bd84fe0af2160c27f058116f61fe80c2867f00cc19f426d83a616a40bc404b84da10b402585bc8bdf074c0bd85a9914616a22f5c3050bcb00f406545df80be028c03c41b3855e226c19a41af835e09cc0d945d7894e10fa2eac1d706921bca2e9c4ad087d170601488568b7700a417488808a9f153c00145b9807e03ea2dbc09d010d16d61e283328b6322540ac45718bda15c22d7c3c50669168601b80108a9b1534001459f8bfa18522c7c029110516261448587909a1652299c28908f2161c2e143c9879214cc2f585f50c49161e30485fa8b0b21941574583878e0aba2c0c4ff0c260cd22bdc371066915ce0be81788adf0a2400185c10c22152223dc52f08f5159e30885f88acb0d9c1444563858e05fc2ae456182de05222aec88f02f1154609a80250112000c431856e8a9711e415585cf0bfd149e20e85468a0b))) (q (ReplayFast.packedGroup 6 0x21fa4bcc44b08b125de0c5888c8e5710dc395497587860aba2dec60705aa062c2de847c8393072405342f18846150204bc3050bd6228c0d3809705220ea417882a492e7063c0bd461786520a9227fc61709fd25b626488ad12d9145e28b887e90d711f42b481d502d221ac0e7497184d2151a4b7c54f10d219e2206c00f0819251628f84cc8ab315644a24089826a02224b6c3b109e925ae2238458922b062c48a85de92d304d408e4967805607ac4674965833205ea4b1c3c30c2318441574961801e102a4a0c02712810246003809092bf0bec07c4091815602422e9c4490ba515d601281350aea153a47cc29111f2032a49ac93509c119ce33986768aeb15d4072495d833204d401286b885871134161495b886e10cc19083db0579252e2a785531295103622480be827304e4206862692b306542a985910b3618824abc44d0cfd23e617d88f9114925560f189551119251e2ee89470bc525560a5885f82fa05a442f4953832a18860bb862102a925461e382ac929f0d9c2f545b38b3616ac2d9424b8996092c264494d8642230a2d4c8cb0b51252e434859b0b6524ce27284e11266032a077c305034e03bc451494983c2053247ec4cd098e087c38e42c1889a0b02048c8fd11d6024407c84290bf123fe22588fe928f165c4a2c57f0b65117e22f84ca928711342e9484b805607ac425436b8ac21a9c0de836a812303e447e809111d517ce1e185f306ce032c17085ad0bfe22224a0c5550b3923f60fe838d11fa059402a80f4927f0d9c07244df8526137c272493d83ce0aa248ac2d7122924be0be892e927710ec3358355067904be051812e92730e0c06542f386060bcc21d492587120c0c0654425884a024a486c92503a517f61e185e30ba2124e2fe84929217028c03b42c185820f541e7890c812f17ac18281a7114617d404b805305210b06161890b058124de1be829b052521be0f5886e85630b0c15882be926b1394499c26311050ac615888a710da225216dc43508720b6c395493186920cca10cc21909ed170617285c0925f0b142ef478d8f1a02bc055879a8f1b1ee4056878c8f9b1edc05587988c53063c31447a586e2124a3c7c78f015a02ac3e6478f8f4a02bc3c742838506124a036c17f00d924b60bf81788acb0b842b2492b8ea2005c3c649298ed2005c3d14927838e128248dc2971235249608e857d0b55248e011802d0e5124860eb81d090770ddc0f7883a923f1a9c0b7818f02ca079c2f7491d805a0ba40cc81350d71246e04d805a86a30d4419e453383320ba4299465d8cba169248cc0a300e9245e0b785f48db7171c2f186da874307bc1d046178afe185a087c10f00b50506132814091030eec440428986de0a22097c07500f2101c097491585b210ea489c41b0d4524461b38894921f0e14149490d80c20b3c21d82ed057d242e17b82ce9213087c27b4907843a0eb408848df823e046a438c32505b50cc643883308b7b16f403d42d384ae09ea167c2cf05a5216e17b838110b51eae16188df0f55241612c8166892f107c09f42f185e2125c077490387860cca480c3c3055923fe17c82c3116a0afa3d4c3f707fe0b02177c06105de0b3c15f46db85121b6c19a435787ae1ea41ab82c290cf0f0c43348fd871a0d8e020829286c30d8c21a836091f7074c27f81e70a5a139a169c2d3087523e643682c291ef044444f88f5875a0a32479c17d00f520ee016883a86d700d41b548c7807a231a1cbc215072d23c6224867e91a7112446948d180c6234236ac0af0da91af603086bc8f5311343d448938952224a477c02f02a923ae01f88ea860f109c18348d784d2235a26fc3b509bd17ee11285fa80ab0edc02a452987760d9c1a2410f8442043a125c24b080214a2476c377050d23ae0fe816691d306f40d5456983160522205c4a90d090c5e2b4834e837706ec18b840a91cf0f0c11548e589560e0c1a2428b83760c5c1454607888e018416a82c089db181c27645f187f217c245ec8e111790e4620c839091c70ecc08948e185260c6c06546b98d7205ea46fc2c106320b0a46ec445094a147c28a45d78502175a46dc54f10d2074246cc5a70bba074419981d5068e035a46bc42b0a85216e2188433054a0a3a121c44d04851f6e12b814d10b6052a1abc319095a0d5c25686650fb60d0a46ac44b0585184e199861309f9234e29b848890e70dc40f5887291a300f417d8092919f145c0e948cd842e0592465c21b0426059223ec18b02990e5e109814a860f09f413f847d063a0c1a1cac39708620e521efc3af074e0a4a1eec04307be0f7420d83810195232621784370611061e0c4818504f5060e0c1818704f5231e04b80ca914b018c17d82be81df032c246848f089203ba300c8a50c02127a462c3690c021282461c043114e032c1d482a48903070c24088a5114d17d601d85f49183229424f832b00b522fe01f81f902cd030601a816f0ac21a9c0cf814b034a03042d4431f863e106c185449d863a127235ec2d5031601e2060c0350182015c27586bc917b0a9414948bb84d210ac0a148b987f614a211ac321046a0b7a243c267090d22de24484910386128245ac291019621b620c886c8cc70f0433142398472146a459c14d043605220b9c173029122b60b9814a914f010c14848a5864e127a451c03b034e059a092c1df0249) (q (ReplayFast.packedGroup 6 0x36252851f088a0d34355827f0502085412b842b001a14542f883d8801b08541a686ab04fe0a0412b82690856111428f846b060e12942638009001a251410f823d04f6070c0e680950285095e28683f911610856252851f098e0d34222846b06461aac13e8281075600240078945043e0d3c13c82150a1e098c26e8202842b08f412b8609042a269a1a7c323088a147c25280fb01e60ee4352850f047a0d3c10946a589ba1a921d5c3ab0a32143426d85048a330fe44ca4279894a147c26386ab04f20e46140827d072a0eac1c884db0a1909e613c851890930ed414e45198d560a0413f834d0a320fe41ec4519869a111428f846b064612942638945043e143446e823d04ba09ec1a7c499109109e61a684450a3e11ac19184a5098e251410f843104f2139c27a423387da0d3c119851884f310c413c487583c62512424c9f7093d1c561c1828c8d37010447041f783f607dc13d44ff89fe19e21ebc03d12710ec622683d705750bb61c182f705da10ec4e583b10526001c1bd469980c600f447f447b92ca066423d85948d2f12ac1a2404f80c215a42de804f0d790bf6219844b05f90fc601783f087eb010c0b143f38046004c2a943f19346212443a415783da055a0a0c0930282025212ac28109561aea129c41304aa094c35843ef87e20fcc1f683ef0d310fce1f8869707ea1c521f8c3eb07e20fcc34d49058012095c48242798a7214f427a8279093d0bf617e88b681930c541f580c893ef09cc113450d894a111428649978576265c06549f3808227ca438c44b13060014146888f057d0b5e0c582d7069901ee005807510e201ea21ec43d099515b61be86d0810b15b404249f587fe10ea4f9c38d130527c6005888d03c60d6403780d693df0eec2e04375826a0dd24bec03b12f9180e0d2860304c6059a341c2e50d050b56192846c8547110c15140e583e60392151c6a905aa062c35e82ff054611b23a6c9ef0e4a004c3a649ef802e005438f49ed883e17e236cc0630db127ae1c189e9868a1b761a0841b8196238420d83f707be10ea160c0610581084e11e82128b0f09bc13b81aa86f712ac1a1834107960dec21d425f8cbe0ba42c386dc82bf057c12f449b8a6e112446988b7093619d24f3c40701a50d8e1e7850708760c9c244410780820d8c4e280f3020e0a9245fc8bf03f209943d549e5891a276424449e380820a42096c12d01a5278606588e10301277e1eb83428c4f004c2a744798922032c296847881bf037c2a742158396085413d45358a6e1124245419d8a6a189c0ce49dd81562152185c43907561b4418549db84de09dc0d849d984ce150a4ebc2730a850f86253835907c103261cf80c893ab00e4055885093a7107c0a1488f87fe1c76190843a80ef017c2ef824900ed08961dc822509e5187626d871c862f0c5c30e41c58492223a0bac4f702ea071444649d1847a096413d49cf90d221e42cf81d1066612fc27e49cd8086058c362814b0292097e12f85a88b770dbc2dd43a1874219e24e5c3b5063610ea2d1c5a3028527261e18806938f166c0dec57d023506b60de81ac935309dc13c81e4813f2254470809e921f002c08180d100de09244d443b3802e048408c421781e603ec1d982169117010448740e58056056444580e4938b02ac08180f292270d044898344938709d410d899c9383113447c49bf86360c9c46945f7878217da10bc217022526f6256833c855b0f0415649bb87062252035c06b023508ae1b9822a909f154c4274119804a04d408c436d86da15324dcc17d040d26364c6887c80cf019c2a949b78052154a4dac1930cb51a7e13f869e892717842e780070925226e020889a8d3f00c434f49af935e059c132827a93670ecc07a409980c602624d8c4f50e3a0ec41a049af82ca06fc0b345d9875a0ecc1a045a384c203dc09f440988120792175c2eb033a168c2ec49ad92ae151a4d5c061002126a64ce812a899b129c26649a782c607fa052c32b014926960b881488d2b071434a44fb86aa2662075c21701d50b4e00b84fa8427084c16949a3832a05524d0c1a5117d267e0fe803f02c90d2e0a6814903aa05a41a5499d81a20354201813081d70eb40754817902e0f0c1e2880a902f205c1e388008f5700fc07845678f521eaa23dc56708f5266e1ca839307520a42313c5a30c4d02960e680a49333129c1a148ed839e169442688ec8c13097c0e1827a86030c0430447ab874e1eaa4cbc3f7074e265620c843a8c1f183c2654993864e11a2100c261040116de1dc822509e90db61b685b68b17064c2c5493b895a24ea4adc31b12b514ce0148532928709fc4a14035806a247a1abc44d06ad049e0568126924b00f449242ef88960bba4c8c0a30062016a47ac3b711e9217613e885c931f018447f498d8afa16ca4abc27f12ad17d60c985ee81df064c3564097808603bc2fa80971317072c462498984fa23c24c3c43107b1261611f82268a1b147c286485980c609fc42c498385f2032a435c1eb10d5168613e85a09303044421a813091f3018c17d803d11f108ee13f823a8bcb0bec2f2434d8a3e0d322dec00b0b7907760ee88ac928b12944a2465d8cba19e242fc02f032a188642f81d503a216942d388470b2e188242fc14b10be05324bfc14b029a05b40c1497d83f6068c0b3497b805e252a198c36f0662) (ReplayFast.packedGroup 6 0x3c15f82bb000a0f541e7829113060ea421d832700a21222050c5a911d1003e17c800f0d520be4007806105860bbc04fc44b04fe014445b400f85f2003c04f80d901d6028400280cf05860f3c09640eb843a23da050c0d9013e003c17c89830142241c4f3812c81b3027c17c89e30642278c0cb837f0549027e00782f9089600dc4c78291130622d41d483210142095c04f843b05a2101c24d80d302060e4a04fc42f049e06dc211812d05be12642318511043a2742007c2f9013e09bc13b827501b2035406b88f504820934094800f01d6044401b8291116a0c84288853d087503ae4f1819707161c72007c2f911ea112c34c82bf057600141ea8291130610ec1938299137e1234244811101d606ac283800f0d89036613a82f9089613a416080cf0522260c05083b10576265c1fb89bf06ba03640d840cf85f213a422580f4813f0be4225809f09d2033c07ac00500820d5c16182bf0f520f541ae825d07260c1c24d40cf813e0be427482c11306112c13f80a107620aec1fb855e81430a442748321116a08f41ff838108460b7c286835c813f0be422580d501ae23d41608131019e101c15d409385f2112c0ce841d1306001446a4077814206340e3848c80ab05ac0b6827a80a705ac0b6897f03c209ea025c0a300ed003e1338527034e142c20e800f02ba056c21f86b3050227b43d5861b01f5003e00781c10096142c028c507087d012e11981c109f202bc007800b037e099c13d8231090e056c161805108620e642a38485034e11fc206843f0a12140402a8093013e012c37e86ff0dce1bdc380870307c6082c276404b80160b0c1cc84f90462014c0dd841501ea04540dc831100960ef41df883883730714348404b846208e438986930df21c44108824904a2012c0dc86de81eb1c14386870b07da03d20ddc6c30d8e1b340dd86c880a7014c0eb86ef03d208e2029c311061e0c4c37880530cad07a61f683e70de9075e20a840f0d6d06ee1f6840f01eb152428d409f80aa027c37686ef09661ba204fc09f097212d4384409f8e2612fc38340938c3a089407a4055874e26ca028c05500a212c42798233038202ac05780db02b6027c2588361001e121c13384230a8e121421f85090a02024c258836103761e340eb86e683770f0c2ea879881271c6c38b84b30e31014611981c1015602bc00581bf04ce09ec243815d02b601440cb861d03620eaa028c50501ea014404984f50362204c3fe877f105a27242c741b1894a148c2644055846602ac00581bf04ce121c0ae815b00aa151c21180f500a2024c0d8405580aa12c42798233038202ac057800f090e099c0ae815b037e063c24281a708fe10fc28481bb0a0a027a0ddc0ab015e036c0cb89e306ce06ec41b87a70cc2178c2bf89208377014c13d82310be61e3418a81d708a617bc37586550dda08340f481ba80ab08cc0e080ab015e099c0ae815b073e015407a8423071e151c20683ab900e17cc4094233885608cc0d385f8873f02bc243815d05221414055800b037e099c0ad80f500a2024c1cf8547081a1ff440382e50efd0e7e133853d03610706055826702b6150c46b84310846027e07a816f0225022e021809e80bb161c2464057800a017402b808b038213aa1a4c02905d216244b24209802a0dbc1a48208869b0dbc36d419b86ce27ba04dc19b10de16341a6407d813601f2192c3250a310e4613f89aa858f0b9c0cc8888811306644b280890b2901b61638121002e01b21a7c54b010d0d3601286b4827f20f409f842901950cae11088cc863b215c24e8290862b205404887b883a724f40e941cd83d60732095c0070016032c2128140816b02d4095877086170f2c21d430784fa129435d4301806e0e3407c8033020610a42d140ed84c203b216ec1fd0b71027e1fb83df013d0b564f084e684f300b4476426986b6183a12ec2f910e1088e1da830a82eb088c0ba425b889a1aca04fc043013d096613f89788183245c060404f84fe013a12bc4ad13bd00ce01989c4849f1124180423d875e223a119c42b12e1089e01b893680a70ca402981c8843f12041fa421583260b944778899055507360f787e28387271c0bd41b78842108c248419d8842108c2444143863a124209cc32b05a904ae0ca877c81e30ea4194843a819307b40f787b2818f07fc27240b983da1f0a05ac19303321fb2052c84d0859016e12c8587044d003622280bf128a003412284a50a3e131c10f844504fe09f414080a5016a016c1b380b904e6261205cc21f094a09ec109825d0a1a139c27a8435130d02d622285150a1e10741ec8435086e0fe427a84690a6e071c24f40a590920c844c9405b801a016c12d898480b7129428f8945098e087c0068009048a111422884b109f221d40c58145039a04ac23483ef038e09ec10989d1049e097448280b50de616dc2fd88c100b6133c06d8471014a01fc06380b90386032432881430c8d032620b81390a61031e32686430c72190431f841702a206dc0ce40b9817218b431786350c620e7c18a80c6817302e40648121050209f444b875d0eb200bc47340c982421d5a05ac009001e129428f84c7096203c41c880c90c9618cc05a862a839b087c0c5828104fe0734286825d030d07361fc83d908660b720e1c6390c7a18dc0a1c39f0465032631d86490c96191432784170191)))) (q (q (ReplayFast.packedGroup 6 0xebc096425d895207020d5c1ab0b4107a60b481e884b7079c0e7425786de0dc43e142518e7206cc39f415182a205da10bc4ad00821b541c283d3068203cc10b88e304e2274a0cdc47503360f820a1c4490a6e050c29a409b85ce026a127c28111e1093601b84ad0daa0e14081803307a6168a019c38500650836256820c849304d441d42458b86165c32f423d8afa25a211cc11f0b2e236211ac29b0a0508ce425881081270d1c19780928463113436d422f8042009c3914109806e0dfc08480f284571e2c3478788844b0de41a8409191d607f401f809101f2045421486a08413008c104421d895a071a0e2c1c51121086646785ff109d084617188450cda0aba0dfc387037d08361e6866e8417211c4268537089200bc43b88ef03ce063c4498565092107ce0e8887b0b4e12ec36b409f870612ac47289130682106c3518037013d06de01e81b7052507a614b899083af0d9c19f41c780820e1436a80af0db90716170891083830e34020889b117a0ee427241bf89560a04057870f03fa1a5c273841d0d46142c21f41bb83de09e20dcc41f006506de0cb82908363142c270401b8956006a0d5c38d01f20c040478032821f0f3427d4059821e01620cec31913e9065e1bc82f281e7168c079418189560d0c2b3869682bb0664427415b897a1304309413180520a22086c5d9021904a6270821909cd046612682c8822b0e3407d40fd89560dec1e8834281eb0c6c0c040eb84c626b4441409f8866027a072c0af11090386255869709c2001c4f040df8cd626f206cc037051d035e4d482450319033e25582ed126902fe190829c8117018c02e82bd059e022a054c063007a0504078829081431b6419288d08127237c06b408b828202a423b82730b7d019e25386ba80b70d040458344803723941c1808b0681003e1b885c0800b112c17c800f000a01044f189f3032e0e2c0498327003623144eb88b680370be4002819706fe0e2c4f189f301260c9c21d83670036112c16882bb07760fec19a85dd0b2e15cc23740518eda0054391400585f2001403088d5045e1aa400d832d00b5001600d800f05f2112c34c805111aa0aec002829113060ea41908367014202fc03382a5071206dc0c780cf10621e0c09a80e5006a1f9205fc01b08960be4007805111aa00144c1836701420aec1488321065a1a6416f842f080a0ffc4cd8259019e266c09f882f0f0604d445b84db045a1b2c36684b30d85028606787c480a30eec00d800f05f2112c34c80bf06ce014407e80a1066a1e0c3e285db026a009408580e080a30eec00d832d001e014417c844b0d320d9c20c83db07fa0fdc06980a10ed21e8c49480a102421e0c08c87c4819f0f1405040bf80360cb400782f90896260c1468005006e256c46a82bf07f2027c1ed40a18b5e16042ee852d0b2e25cc248409f88621064152828c8127003c17c844b091a122404989d88037006c40682f903b21eea03bc6cd0d260454386405d87a20c2a00dc01b101a003c17c844b00ba0a444c183a907060e0403382bb079601dc21d406785a2019a02ec05d08960be4354800f00a21a64002804311aa0afc1e883cb059a0dec21d837911ea0a3409683b501421244244849908ce118c0d5826f04e2027a050c9d90a861234137827108ce118c04fc4090299017617c844b09d2017400288d5057e1ea41e88067859a10ea02ec2f908960a444c18381066e08f415d401b8036003c17c844b00ce0afc15d800500c20f441e5829113060ea41c1805d00ef0c9c4f24067801e014417c844b00ce260c1468005064223541e8823d06f6027c45b4067801e0be4225838307020de40338291000a235428c832313c9019e1c08379059e0e0c06d8699107a003c028832110da08f416f8999080e08b430c877b104a1d84012813503de19e4346826d00ce16aa00dc05105f21a64407801b00ee235400280610522260c19083670eee0b7c3ae8135004a101c1ff817f02f216542cd810b0afa038408b80fd0242034c3cd409f93b2150c24682730ce901de00d83f900b7003c1ed841d05f9006e40782f908961a6415f82bb00c20eec3bb875d026a05fc3ca400f80a20be42258699001e016c002801b0086010401b835705860afc1dd8077013e1ee405f87ad0e8e005405040bf8d521d743cd83b30eed028624d8785107e1eb43f5813503e603fc06f409f8142027c17c8051001e016c00282c3077600dc00d869904fe02fc3548307019e1c8c3bf874b0c4e21e449840cf8e9a0ecc11588f10ecd02fe050809f00ee0be402d80050586112c15f83bb006e006c24d8739104a005411540a180a2003c3ce409f80a2003c02d80410f220be402d800500ee0b0c1dd80410f7a027c18385e312621f0204fc0370082010c394852b0f5d01de22882f900b6001416183d5008201441ab844b057e027c21c83230642234c1c9828c80b7112c13f80bf00b5017621d82df08320aea02dc2f90522260c1d4844b0d32096c03b82bb06420174168843b054a093c0db842308c6144401a805a80bb0be4225825b00ee017415d407785f20a444c183a908960f541b1405d85f20a444c7844b0d320c8411a80a1124e01dc01a805c8143053412d82f905220144007844b0d3226a41b4848d091214fc28380a103560aec0a4816f12990146005800711fd003e17c844b04fe) (q (ReplayFast.packedGroup 6 0x63c46386fa80af1a9c0b7805700210206256801b07020cec47e8521032e06dc078812a80b712b400d803d04fa02b4106885d13d206dc1bc838108760a64088812d06b20b0a00dc01b0ef1009601380f28037009400d815301c2001405a805b0956071c3d780270c41016e188805b0fc603944a0405b936a1f9404f87e0804b006c0708005004a02b405780350d02016a012c043003603840028391004a00d4185805b8fa617b40ae4025870a1a6c0ec888b006a0a9417b82cc8037036c01283830956020c070800502a6016c0d7822d026a006c47283410796033c38a84e900ba0ca4040407784e2151200dc0db070612ac04184cf045a0384002801b065a09f400380ad1266032c21f82ed0bf60adc363833d01ba100c20080eb0826094c1e4807681031ac436080810ca5020e45d813d04c2139a02dc4ab07060384002804313761b4449988e1006a088c1524025804a016c07787e280b70094070800502a602d406d8205035e08b407488d7107a1b9437084d50dc5009601a80e1000a016c01288290e7e05744b28199026a011c041405b81c20014021803500b6033404281cc80b7036c01a815301c20014021885b0a8202b445482d1072213c402d8293117a227c133405b8086036c05680e1027e054c11683911156216c1b383790222074c1018339025a034c21b811f11860b8409a809b0d961b3c268805a8407010c002827d087e19bc22382b9056a10ec292831d114e04d419486cb0d9e1b1c36486c10cce1afc3668653074a104423983e508ae0a2a0e9c3cb066e04b2088c32b0221054e4a180e081d306bc05a84cf01d1045e425880481cf039c2d140f5831e074a070c01b1005027e04f81d8819b00944b7409f85c211ea04dc5750bfe1542044c32b08b502160f7808880f7005439b405b800204d40a981168037093403d80850e9a021403d809f00b6087412680ad00360a6c189830b06320334009809b0ec5033604d8748810b016c1c1809f095a0a9c13e8037044e0a7414988e1019623c4056866b01be232407a80e106ca0b5426284c30fb6144203dc2a7013e016c03d8085049a027c02d821d054e1a04028829b019a0c6c04d81cd8f3e005439d40cd8706010c4dd88e1057e22f2042c2a7013e016c03d821d0706093413e80ad07c2006c47283bb0536021420582fc810b02143b8884b0ef9021609a808503d62432042c1350002033402387e105ce021443240cd819a1cba03dc383095a09f401b8227053a0a4c47080cb11e202b44b0866b01be232407a80e106ca0b542618511115e090411f807a82d71d7c00b879c824f1d9c00b87a080b7027c14d824d013e016c01a812702d60aec3b7416b806e12b41c280af0daa04241dd866b05320a3c1708610824f00dc06d8035040a06bc05a813f01d21e0405a865b0ee103ce0c9862081d3073409a86ae819b0b9c4ae405b813e12b4126827d00b601440798681019a1a14074873f002a1e82074c04303de17bc4e68089031e05ac0b680e90552231441184d3040503ce0578216819b1a04077831a80b7027c256827d015a033402d877105a21a14079405b80b61dbc425829b0ef9033604f812700b702b4256838500b60332093c0ad013e12b4126827d0582049c021805b0d0a0d9c1bc82c90f861ef434380e88593010c1648825139a1a1c0b6882902221124301812500a90b2600081ef026a1972093c12705770c3c3d84127815a073409381cd00020aec3f142c1815a027c256824d04fa0b0416882c38d0a0c1a160c1f1136a0c6215dc1350cf224342d283bb021624fc33241278002162a04fc127070612ac04f803701960b8415d82c30f050aee093838309560a9c04f8037019609f421f88e10592139c0e382e1006a079c16187c50fca04d40c982ba813f0a9c093824d0582027c02842c1824e12ac0e38383049a0c54340832105820b0c0f582e113760c6a190c741002a1e8a18dc72d002a1e4a18ac2a7024e027e056809e840309b40be834a806700d41c2803304020cfa093c127104216cc2e783150b050c6639680130ead03960c980010bde079c07281330d720c5617081d8824f049c3bc43138e96004c39143118f6226d43ea430f8f8600040f6858a824f049c3dd430b8ea2004c3944127824e093400081eb0b150c263a080130ed107c639f80130ecd049e4108127061200d43f7412786121cfc12682a7002600543d087e30ece049c021813f07ba08b40f8430983de0b0609a83c7121909361608778820b16442cd895281e718643c340cd815e12b436a83d300820e140798341049a033408280c5818a052a183c619103108061cb8200860320b4220882485fb1f0422087bc8583250416042f982961a540a642df834a0152168c4a70bae0d6430a81e3136210f2166c3b701e50b26213848306110b0e1e385830b9a21a42cf88fa85831de44a5801d057a1f7215fc43106110af601a8736819f001406742bb804e16c2083c69b020d0426218810881c30e0c07040eb884e03aa050c0a11149088611089c28547010c2f941ab815606aa08ac0410229088e2188222853b12ac4f54225894e0892033c28100cd0a6e14085d2852f013c15141078156041a146c3c70b090a262c186d30b9a063c43481d280d701ac0bc40bf817e1cac14e427983d609de1e185ef0b5a18a44864267886a) (ReplayFast.packedGroup 6 0x3e404e82e1010d01a608a81090782273c2e68599055a16740bc877300d201d4117854e82131dd43f9894100ea004c399406b8212204c4038765001a20bc1e088730f8204b44a3806b0b5e079c0eb873682131d7c406802f1006042408ac00d104104261e0815b139e081c2e6854f00d20ab205ac9811141023609e85bd07221aa404686bc801b00344a180b4820702b41ac8294816b040c05a800d050223c4045c08b103d02d605a8103801a02e600d87f6816b0034056881b00ae200a045c1ed0259015e01781050b8a173c108400d8116003405a803300ae09f440a87350042040c4da8777007a275422980b9101d040e02b800d00661cd4010875d0026145a045c057016a003404580b3101e040c3ae810910ba2624119878c8213015c00680330e6a0084045880f029e19a44aa8512820700cc39a80210151039e40080051021023e010894a80af003405a810700ae21741e184930b65015e0068107016a00cc0478737004200f402b40d18e761a3c39f4057806617f42d98057027d023e05a800d020e023c019827d11e200ac39480210f7e0c2c4ac408f84fa02ac4ee80f905c2023c34e81148173062c43580b9069502d6401844d001a034447c814f000a113405a81030d5a039a083c0250ef1040e13e867e81cf1f0c4da876e81a3003413e80ab00820044068885d00c201d43ba89b50bea20240f3825c81ab060c0a440d19006003413e80ab0082004442c80e70356042406881d5103e07b433b85a5108e188c3bc40d1820602ac48780d501a2100c1af40e7829e02ac42c8005016a08bc07381070aa616440ac81ed103d041e0f889b50625039e045804101562164226827d09520e3422c812b0382039c083400d801a1fda09ec2970d521af418f8606801b04f40a78153001a207c40681ed005e0dbc19880570c16135c25b881c801b129414f81e30a3e0034264835b12da05d20a9c15303aa055c0b489b90291055e0ed81e303aa12a442f881b0a6e082c27185a504b5054e0a5814d02d205f41f8881b041616540bc413d8fee0c1c0f184a502a6207c406802f0279054e017888d12aa063c0ca881b028714d40a18926827f07c42a9413d83da0cc41b78057068e182c22f4131832a0f0c4218239038504be0178057069904b60178200825712a421783d50a72090a094c0131295045e1e089cf0b321672087c9cf0042189a07ec3f30b65037e09d80de819b02bc06640f786e216ba07ac5cf0bc2154c141897480bb01740c040f380520ba40cc834f0cbd03c613f844b087d03b6014815c81d70b942c140e985d2030a03bc0770782173c2f081c5055d024e2da80930b5d03961ac84ca813308ec01d81a711460bfc225809910c603b2070c27f12d5037e0fc81a304d5037623085dc818f02bc06340db8086087c0e5860081af229c4ad88c2819f07f406740c3803a030a069c01f0151018e14080af00c5033e01f82dd01ee0cac4d740cd870e23ac06389ed05b9032e01482e90add032613f806380c62152035c3c30046004c31383f310ce156c2cd806a818f0e1c34b40c380260db2054c92d0026155204fc3c510f9026e1b88348812f0ba4098405d80ba0d4c07e408b84fa102a044c0250edd01de2cd85ab01ea05ea03ac033100501c600580a3031611f42ef807505b2030a02bc57f0b2601c2019c033006e015a038c67302ad015e2ac85fc8067203400dc057070a006c2f28803003600f402b80af053a0e1440f85eb10361a3c01982a70fba015c0578385003600f444a88bd060610d41ef80708067015c057801b10ba01dc01e829d006a00cc3f287570f2616cc09083c7037901de10e8057803600f402b8383095624941eb85eb0526022c49a8089076a01da044c01b00ae0e0c2f2808b095609f401e843f0bd6113c149892507ae24d44e583b501120a741968355117a0cf401a891507761fa404b878f0fa21d5409081950385025e08b87d88117015c00d83830bca02242f5808b0f9e201401a884b0fb1022600d803d00ae0e0c14985eb07ae12ac044808b126a0ed445e408b895609f400d803d087e0e0c14988bd07be0ed40d8833c8113015c04484ab00360e0c2f58925044e0f5c179893500ee0b841aa833d0776184203bc12900ee13da044c057006a006c1eb822705e612ac13e803d087e0a74056800b07062384492844501be24ec201819d0252242c29d808901ae24240b980c6811322b40a581ff09bd02061e3856280af1eec015808100ae1ec400d85eb06ce0c1401e87ef03de19e42d2839d0bde09b40c7817d074211e40a4852d0886262c24740858f7600ae0f5802a8107017c097408181021f4c04087d500ae1a3c3d8408180ae020442080c90fda00ae01582008103015c42587dc80af006c04b80571035016e22388f880af016c02b87ba80b7006c01e82fb0bca0de41c080a9086e00d4045405780ae016c00d803d04fa20c44048289123e0b8439f8895114e007c1bc8617043204ac42881f080b7015c410852f09fe0f1c401405780ae00d4256827d0d0a006c01e83070b66200c04085cf019622f417086250449015e256805b003600f44f48089003600f413e885100ae1d34256868501061cfc40487a1104a1d9c00f855700d9020e13e84ad0d0a0c1c00d803d095a27a41c0836708e2043c18e8197036e03c40f785ef0742))) (q (q (ReplayFast.packedGroup 6 0x1e72041c02d129501f603e801b015a1e5a03ec07d00361f9a03ec68902de006c01385b30c0a1d1203cc14502ca057c0b140278002009c3ee407380021f5a013c7bb004e01cc03c807d015e203203ec2a3100501e605580af00161e5c3fa87f30b66251c1e189030afa173c43e811b12021d6408f80bb058a23cc1034073804e1fdc00587bb015e00d403a80730ef101d617d89c101ad01ce00287bb006a02ac39b879d1036007400a815c804f1eec055868902de1cdc013879c80e326dc2d94069895207ec04f4017802e027202ec02312950166021832b0222227c2b640319152061c018814880af2534453405582da232c0a3404983de0122029c01300a3007c4a5404b829605340c480548083048c089403d934200e4018889c807300fc0cf89a104f607d44d0805502c900de30a805301a900c602a81870c1900be00087dc804f008c02f402580820e3445e400780c2001a010c0dd0bed001e225805c8003041c01780270002001c012800500621cdc3ce881b004200544ac402580ae00dc01780010896009403087f7101a04bc40f4037805e00040138039006e0142018c2fb014600c4430826511a100de25380f0804b00bc000802500b2041c01b806105f6028c49280f90281009601780270002013c0a7805912ae012c0ea802500c20bec01e89250bca0a441be8617059e022c03c4059805e009c12c80578fee217c40d40518f76212c40d402f800e1e7401780750e6e008402f402f805e200a025c4a3029a01f4062403183ba060c4a48072805f1fdc0178001004e01c402b80310096014440d87790d062062028c4450a3e15a40c582d708d605c424f404b8062020c40d4031820e009c003803100d2012c40c880d0366207a025c007004e01a40ee804b05c20bd4028818f0a6a050c4d284a08097218424d81a10352012c13d405780e200bc000800700b202cc40d8057015e212c3dd40b3850223c440f89b50ef1020e171819500a301442ca85c902ee24bc155402f8fee041c003800100e20164017882080d311f40c581e1010500be0178065129618840c7886105c2203403480bd0cc501c639b801512f501661408039014600c403882db017e0162043c2e50b8e17442168529055d01f6277824a804f009c183804f000100e6140803880bf00544a54027804e200a028c847109a00bc14281e911dd00e6057803910a1009e0008007060e11f42b4818b02d2086c0f28247016601d402f8779004e064c0aa85910ae21fdc0c9802705ca085404382c500f900961178007004a014446d405f80be2462059c47d000e15a44d4814f09b101c60388852811b111433d4017802a005c390404f809e023204ac0950f3d02c61f4873281430f0c08e409f8a76138a046c5bd011a1af42b4818b088e217409c81c8813b1c9c009874e812b1cec41387fb041220a2042c0810ffd01ce13d8183134900ae0408752800301cc003809500ea00ac4ab8085000219c4093408580e60254015800700ea255c2268005003625042d9857d0456216417d86d9114a02c41dd83d5046a047406c813306fe0282015c09500e601d40028033000e0214000802b004a18844958195013e1d8a042c073012a01d400280331282027404f87630e961a3c042409f800a006c00385b30afa02d434780b301f20bec3c1876d013e1dda05ac01b1056039c04f879e81672054418809f0f4102764b387ba812b1fdc017800702d6252a039c09500e602cc00d80070e9a1c7c04e87308167025403980070e9a1c7c39a809d0e6202cc399800512ae0342059c0070e4a16cc09083c3037902760038725005e0b4c2a9859b0b56041443f873b0e7e082c0b4814b029207540be81510c3d025603980070e9a1c7c04a801b0e6200bc2a9867d109e16ac0bf819510fe1ce439d82550e7d025638f80070e821c9439a83c51319022e002803d05f6234404a8265035902164af876680e70084003806b8e9a252a006c103010a01ac08c4007801a02e4003400d816601cc01587bb000e003404e808a816701cc00380ad0d3e041a035c06b03c611d4042847d11710276063870f070e06e4351405d85de02b402e408586b2078c2664073810a053c0038107015a006c14089d50fee01cc39b802f018a07543af80938026236a047c1e305f2040a044c0b5133901ce0ed82210295001e0428007015603240834007901a04540038073111a05f425880b3078205e4103855d0b3616642f0859f0666224427e83eb0736117411b83170a3901ce41b800703c60034059880b00561f342d989470afa024a035c1df00e5001e4018007022a0c1c23e81d5101a0194034c3c103a2081c2d585a70b9e165c2f482ad055e05ec27e830d032208a2003c06b00d202ac003800b0112204c40387c103d603bc13b877e811302ac003800b0112023c3ae40898112023c3ad82790ea10226015808880d301ac03481090ffa1d9403a809d0e790426006808f0eb21d6c3ae87690262251c2d7894f0ec5023e04787f500ea1cd404ec0210251023e047809d0782273c2cc817902fa05340ea81f2813b00343f980750e66205c087408f801a1ffc03a87410612023a034c06b00d21ff43b2877f00ea2504009873c80d301ac00680690eb61d743b481170e9501a60a780690cd21ddc3fa817b004e03bc4da80750b2a1ee440a8735110e) (ReplayFast.packedGroup 6 0x7bc0238577014e038c026865880130c1c401800d1032207c00780090ebe166c0bf80130fee0af401a8063003a01a43bc4013800220341f980130e6e02b43bc400f8002207c406827f017a006c021803f0ef21fdc12b801308aa14ca006c027001a010c04880bd0f761d7c0298736801b000401387f7101a09fc39b802300c602f400d803f0ef2026c3dd4009903224b43af4007805e001c012800f0fee0034004801f006209bc01c836706de0dc401d87bb006209bc0168779001e1fdc05f802b003100ee41480bf0f7d00e60178007004a002440d802f000e00b43bc800f06921fda00fc009005a1de4022800f0fee003400f836f103616ec06583bb0e9a181c058401f803e002401c880501c220a201cc01f005a1de400787f7005600640708802803f0024007802d0ef21fdc006801f103600ac01c83710ea2013c3db401f801a003c0168779003e05344598009008a1fdc0f289db11d60254015803906de006600c87668073032c00a879c803f01140c28189007a00fc043807902ce012c13280b5003e01d2004c00f0076062401c8009007b062c3fb80450e9a0042004c03b031200e40c58045115200240f18088801322a401d81890072062c00787f7004601140068089000200c40d28189007206142218079028a00240b086bb03f6031c13184af04ae122c24a846505c22204288403b801e1fdc011814d03aa024c401804f0ebd00b60458802804b0af40174013848a025a007c0350e6e200c027805b0ef20074059800f0b36004c2a9400f800a111c01a817901b605f423682b300ad003600088010002022c3bc804f0eba00d439a801d0251001e000880d005e0a8c003800b8fee0f0c4a3833506de207a003c035000e0a8c3fb800b078616cc4a3857d066a1e9405083670d0204cc05d400b801a1fda003c035115200c4137897d0ef2002c00082a700be205c163881b000e26843fb800f0f75002e251897703c6028c044802500161fda008c9231295003607a85b280170b944b140078122010c0cf8059001609bc05780068017010c0cf81f705520b7c36240078062010c005800704f5002e13a818d00a9001e0ef800385f202aa000c02d0006129c0788000800702e440d800b0ef200bc0168007007e03b4001816f0ac205f4079891b04bd000e140803f0022000c4f8800c8007000c033402d80060c1a015c19901d1002e140802f0036000c0058761006a03f439c400b850200bc00d80350ebe1cdc01180a8800702e40468007005e000c015877900160a0400d80350e9a017439b402b805e02340168071005611f40ea81d10b56173c41080eb100500ae0038003006a02343a688a9007a00ac40d402d805e00d4017804f000e000c014808d0056206c4d0803100d500ae0cc82e90e6e030c3b4847b0ecd002e01881f9115200f401f800b027601d200fc3ad0081002e11682f101bd001e140802f0172012400d800b0076007c3bc87bb123a206c003880305ca0dd44788820803f00d40064019809e2022005c02f017200d40158281005e02e4024801b0f76002c027847d0ef2075440f837703de007c0dd81cf009a16940528732801702e402480650f76002c1bb81ef00da075400c85950bcd0066016884d02160a1c071804d041e02dc1d180190af20402036c7bb0172007c0dd804d0e6d002e39f8015005e0c0425386150f42027c0054067811e1d32031c8190e6e02a43af4049805e00d439b803b0027004c3af403b817200ae04187ba803f00b41bb8048803700ec04e400b83c60392001c1bf00c60332000c80300ce0004001800b0fba005e4d080368017002c000801b01821d3400b401b8f261d5c3ef806d0ad624b200bc01b1296005c01187590ff20a6c04240178e3e1ce414d80810e81003603d879c80170a6c00640038016000c140802f114600ec48b829b03ce0274006874d0f7600b4467400b8002006c3f3800b000601fc000847100360a04033803b122e0a6c04e800d002e1f2401587ca802f20d400b8073003e1cc2039c3c7109e153c2a6828d0cfa156c2e581b5023a254420a8137061a0baa005c0030002006c14087e90f8e019c01d8917106602743a180d30ed5000e00184a700fa002c14d8779006a0034064822d094e031400d80730f2d032600d87b480e7006c09a866701fe1cc2005c003003601ca001c0010ef200a400187e9053600d400680b11295000e0cd800b053600d41728029094e000c19083750d01002e17280010f6209241ba87f1049e1f8a001c0030015031e10987da810f07d40fc827a80fb20f424b807c8017002c043408980160222062c00b021902fe00580ce817b002c1c840bb80160b7205ac00b117d02ce00588aa815f002c09240ad80161a7a055c00b1141028e0058268813f002c4d8409d80162142045c00b047501f6005834480eb002c07d401180160042034c00b10b1017e1388068804f07741b5400b8116207c04e880312ae208404e805f100601f40178035065a009c00580750b660f1411e8778813b01f402f82a3005d022e017808b10420274401807d004e002c002844d1382206c158877905c2257204ec07d0546017a045c05f004e07bc1b982ca80fb1fdc02f8027128e03dc410805f004e1e941b8802d0016200c2ac823080bf0004406807d0fba022c15e8027005a017a045c80d015a)) (q (ReplayFast.packedGroup 3 0x78c00180ab00de02cc1e189470af61fda005c16f053e0c1a004c009007e00340028819103e06cc41080770015002618388eb031e02443fb899f02de0014446817d02ee166c39b881907e61a2c3af801710350006000800910190036000880c80131e740178007001a002400a800f00ba1fda007c2a30009002601f8005001e1fdc019807701220022007c00f133e05bc39b400f807e001401a873904a21cfc3a0836f07820084448400d804a005402887ba801309443a04005860e0024401881b004e1cdc000880d000a1fdc12c881f06de02643bc8029004e0a842258063002e018417780370f7600441ca86db04e6) (ReplayFast.packedGroup 0 0x178007000200340028009001622a43dd8307111a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15542 : (runProg 6 (evenMask 217) (s15542,get4 s15542 0) p15542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h5 h9 h21 h29 h34 h50 h52 h66 h77 h82 h85 h89 h98 h115 h116
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u16 := (R (R (R (R Z6545 u34 34) u52 52) u98 98) u116 116)
  have u80 := (R (R (R (R Z6546 u34 34) u52 52) u98 98) u116 116)
  have u64 := (R (R (R (R Z6547 u34 34) u52 52) u98 98) u116 116)
  have u128 := (R (R (R (R Z6548 u34 34) u52 52) u98 98) u116 116)
  have u13 := (R (R (R (R (R Z7447 u34 34) u52 52) u77 77) u98 98) u116 116)
  have u25 := (R (R (R (R (R Z7691 u34 34) u52 52) u89 89) u98 98) u116 116)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s15542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7741 u34 34) u98 98),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1408 u89 89),(R u112 Z2386 112),Z3825⟩,⟨Z310,(R u113 (R u65 Z1705 65) 113),Z2823,Z4969⟩,⟨(R Z591 u16 16),Z2020,Z3132,(R Z5729 u29 29)⟩,⟨(R Z1121 u18 18),Z2226,Z3452,(R (R Z7135 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z7758 u34 34) u52 52) u98 98) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1456 96),(R u112 Z2432 112),Z3880⟩,⟨Z360,(R (R Z1867 u98 98) u116 116),(R (R Z2892 u116 116) u128 128),Z5196⟩,⟨(R u13 Z676 13),(R u112 Z2067 112),Z3190,Z6722⟩,⟨Z1184,(R u48 Z2254 48),Z3533,(R (R Z7255 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7838 u52 52) u116 116),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1548 96),(R u50 (R u49 Z2527 49) 50),Z4396⟩,⟨Z489,Z1922,(R u50 Z2966 50),(R Z5260 u29 29)⟩,⟨(R (R Z773 u77 77) u80 80),Z2133,(R Z3258 u128 128),(R (R Z6847 u34 34) u98 98)⟩,⟨(R u96 Z1235 96),Z2312,Z3644,(R (R Z7359 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1604 96),Z2754,Z4923⟩,⟨(R Z534 u9 9),Z1977,(R Z3046 u115 115),(R Z5521 u29 29)⟩,⟨(R (R Z984 u81 81) u115 115),(R Z2186 u98 98),Z3335,(R (R Z6996 u34 34) u98 98)⟩,⟨(R u82 Z1351 82),Z2348,Z3704,(R (R Z7593 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7746 u34 34) u98 98),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1413,(R u112 Z2390 112),Z3854⟩,⟨(R Z326 u5 5),(R (R Z1791 u33 33) u51 51),(R Z2834 u115 115),Z5013⟩,⟨Z600,Z2027,Z3144,(R Z5736 u29 29)⟩,⟨(R u82 Z1139 82),Z2232,Z3467,(R (R Z7159 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7764 u34 34) u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1515 u77 77) u89 89),(R u112 Z2436 112),Z4056⟩,⟨(R Z405 u80 80),Z1873,(R u113 Z2930 113),Z5201⟩,⟨Z716,(R u112 Z2074 112),(R Z3208 u128 128),(R (R Z6769 u34 34) u98 98)⟩,⟨Z1194,(R u112 Z2273 112),Z3559,Z7270⟩⟩,⟨⟨Z153,(R u96 Z1559 96),(R u113 Z2718 113),Z4600⟩,⟨Z497,(R Z1946 u34 34),(R Z2994 u114 114),(R Z5264 u29 29)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z2146,Z3319,(R (R Z6870 u52 52) u116 116)⟩,⟨(R u96 Z1244 96),Z2316,Z3663,Z7365⟩⟩,⟨⟨Z266,(R u96 Z1608 96),(R Z2781 u114 114),Z4927⟩,⟨Z545,Z1996,Z3052,(R Z5601 u29 29)⟩,⟨Z989,Z2193,Z3375,(R (R Z7000 u34 34) u98 98)⟩,⟨(R u25 Z1373 25),(R u48 Z2352 48),Z3733,(R (R Z7606 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z7750 u34 34) u98 98),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u32 Z1426 32),(R u48 Z2404 48),Z3868⟩,⟨Z346,(R Z1814 u115 115),(R Z2839 u115 115),(R Z5144 u29 29)⟩,⟨(R Z616 u80 80),(R u48 Z2038 48),Z3154,(R Z5748 u29 29)⟩,⟨(R u21 Z1149 21),Z2237,Z3505,(R (R Z7182 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7768 u34 34) u98 98),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1519,(R u112 Z2473 112),Z4156⟩,⟨(R (R Z455 u77 77) u89 89),Z1899,Z2946,(R Z5224 u29 29)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z3233 u64 64),(R (R Z6839 u34 34) u98 98)⟩,⟨(R Z1198 u85 85),(R u112 Z2280 112),Z3566,(R (R Z7326 u52 52) u116 116)⟩⟩,⟨⟨Z184,(R u32 Z1578 32),Z2734,Z4732⟩,⟨(R Z506 u66 66),Z1958,Z3006,Z5268⟩,⟨Z941,Z2165,Z3324,(R (R Z6922 u34 34) u98 98)⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u29 29) u57 57),Z2332,Z3670,Z7373⟩⟩,⟨⟨Z282,(R u96 Z1644 96),Z2787,Z4931⟩,⟨Z559,Z2009,(R (R Z3100 u116 116) u128 128),Z5613⟩,⟨(R u82 Z1027 82),Z2204,Z3388,(R (R Z7097 u34 34) u98 98)⟩,⟨Z1379,(R u48 Z2362 48),Z3759,(R (R Z7622 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u18 18) u34 34),(R (R (R (R Z7754 u34 34) u52 52) u98 98) u116 116),(R (R Z61 u18 18) u34 34),(R (R Z61 u18 18) u34 34)⟩,(R u96 Z1446 96),(R u112 Z2428 112),Z3874⟩,⟨Z352,Z1851,Z2870,Z5163⟩,⟨(R u13 (R (R Z640 u5 5) u9 9) 13),(R u112 Z2058 112),(R Z3179 u64 64),Z5829⟩,⟨(R u21 Z1164 21),Z2242,Z3522,(R (R Z7249 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7800,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1533 32),(R u112 Z2481 112),Z4228⟩,⟨Z477,Z1913,Z2962,(R Z5247 u29 29)⟩,⟨(R Z749 u16 16),Z2112,Z3249,(R (R Z6843 u34 34) u98 98)⟩,⟨(R u32 Z1216 32),(R u112 Z2287 112),Z3617,(R (R Z7355 u34 34) u98 98)⟩⟩,⟨⟨(R Z189 u66 66),(R u96 Z1600 96),Z2749,Z4862⟩,⟨(R Z511 u66 66),Z1970,(R (R Z3025 u51 51) u57 57),Z5274⟩,⟨(R (R Z962 u17 17) u51 51),Z2172,Z3328,(R (R Z6992 u34 34) u98 98)⟩,⟨(R Z1333 u18 18),(R Z2343 u77 77),Z3688,(R (R Z7589 u34 34) u98 98)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1652 96),(R (R Z2810 u51 51) u53 53),Z4935⟩,⟨Z563,Z2015,Z3105,(R Z5661 u29 29)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),Z2217,Z3433,(R (R (R (R Z7131 u34 34) u52 52) u98 98) u116 116)⟩,⟨Z1403,(R u112 Z2376 112),Z3820,(R (R Z7736 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R Z7742 u34 34) u52 52) u98 98) u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,(R Z1409 u89 89),(R u112 Z2387 112),Z3829⟩,⟨(R Z321 u5 5),Z1783,Z2827,(R Z5003 u29 29)⟩,⟨Z593,Z2021,Z3138,(R Z5730 u29 29)⟩,⟨(R u82 Z1133 82),Z2229,Z3454,(R (R Z7136 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7759 u34 34) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1457 96),(R u112 Z2433 112),Z3881⟩,⟨Z380,(R (R Z1868 u98 98) u116 116),(R u113 Z2921 113),(R Z5197 u29 29)⟩,⟨(R Z697 u16 16),(R u112 Z2070 112),Z3191,(R (R Z6738 u34 34) u98 98)⟩,⟨Z1191,(R u48 Z2260 48),Z3543,(R (R Z7256 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1549 96),(R u113 Z2708 113),Z4488⟩,⟨Z491,Z1923,Z2984,(R Z5261 u29 29)⟩,⟨(R (R Z774 u77 77) u80 80),Z2134,(R Z3260 u128 128),Z6848⟩,⟨(R u96 Z1236 96),(R u13 Z2313 13),Z3645,(R (R Z7360 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1605 96),Z2774,Z4924⟩,⟨(R Z536 u9 9),Z1989,(R Z3047 u115 115),(R Z5536 u29 29)⟩,⟨(R (R Z985 u81 81) u115 115),(R Z2187 u98 98),Z3337,(R (R Z6997 u34 34) u98 98)⟩,⟨(R u82 Z1353 82),(R u48 Z2349 48),Z3706,(R (R Z7595 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7747 u34 34) u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1414 32),Z2401,Z3857⟩,⟨Z329,Z1798,(R Z2835 u115 115),Z5057⟩,⟨(R Z612 u80 80),Z2028,Z3145,(R Z5743 u29 29)⟩,⟨(R u82 Z1140 82),Z2233,Z3500,(R (R Z7161 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7765 u34 34) u98 98),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1516 u77 77) u85 85),(R u112 Z2437 112),Z4100⟩,⟨(R u65 Z434 65),(R (R (R Z1894 u5 5) u33 33) u53 53),(R u113 Z2933 113),Z5205⟩,⟨(R (R Z718 u77 77) u80 80),(R u112 Z2076 112),(R Z3210 u128 128),(R (R Z6773 u52 52) u116 116)⟩,⟨(R Z1195 u85 85),(R u112 Z2274 112),Z3560,Z7271⟩⟩,⟨⟨Z154,(R u96 Z1560 96),(R u113 Z2719 113),Z4652⟩,⟨Z498,(R Z1950 u34 34),(R Z2996 u114 114),(R Z5265 u29 29)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z2158 u34 34),Z3320,(R (R Z6891 u34 34) u98 98)⟩,⟨(R u96 Z1245 96),Z2326,Z3665,Z7369⟩⟩,⟨⟨Z267,Z1624,(R Z2782 u114 114),Z4928⟩,⟨Z548,Z2002,(R Z3075 u64 64),(R Z5604 u29 29)⟩,⟨(R u82 Z1016 82),Z2198,Z3378,Z7001⟩,⟨(R u25 Z1374 25),(R u48 Z2359 48),Z3739,Z7613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7751 u34 34) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1440 96),(R u48 Z2407 48),Z3869⟩,⟨Z348,(R Z1815 u115 115),(R Z2864 u64 64),(R Z5146 u29 29)⟩,⟨(R Z617 u80 80),(R u48 Z2039 48),Z3155,(R Z5750 u29 29)⟩,⟨(R u21 Z1160 21),Z2238,Z3506,(R (R Z7217 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7771,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1530 32),(R u112 Z2474 112),Z4168⟩,⟨Z459,Z1901,Z2958,Z5225⟩,⟨Z724,(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z3234 u64 64),(R (R Z6840 u34 34) u98 98)⟩,⟨(R Z1200 u85 85),(R u112 Z2281 112),Z3613,Z7328⟩⟩,⟨⟨Z186,(R u32 Z1581 32),(R u50 Z2746 50),(R Z4773 u29 29)⟩,⟨(R Z507 u66 66),Z1959,Z3009,Z5270⟩,⟨(R Z957 u17 17),Z2166,Z3325,Z6923⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u29 29) u57 57),Z2333,Z3672,(R (R Z7384 u52 52) u116 116)⟩⟩,⟨⟨Z293,(R u96 Z1645 96),Z2795,Z4932⟩,⟨Z560,Z2010,(R Z3101 u128 128),Z5625⟩,⟨(R u82 Z1029 82),Z2205,Z3424,(R (R Z7128 u34 34) u98 98)⟩,⟨Z1380,(R u48 Z2363 48),Z3761,(R (R Z7733 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R (R Z7755 u34 34) u52 52) u98 98) u116 116),Z88,Z88⟩,(R u96 Z1450 96),(R u112 Z2429 112),Z3875⟩,⟨Z353,Z1853,Z2876,Z5176⟩,⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R u112 Z2061 112),(R Z3181 u64 64),Z5830⟩,⟨Z1167,(R u48 Z2243 48),Z3524,(R (R Z7250 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7819 u52 52) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1534 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4232⟩,⟨Z478,Z1918,(R u50 Z2963 50),Z5248⟩,⟨Z767,Z2113,Z3250,(R (R Z6844 u34 34) u98 98)⟩,⟨(R u32 Z1221 32),Z2295,Z3618,(R (R (R (R Z7356 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1601 96),Z2750,Z4904⟩,⟨Z512,(R Z1971 u98 98),Z3031,Z5275⟩,⟨Z967,Z2178,Z3330,(R (R Z6993 u34 34) u98 98)⟩,⟨(R u82 Z1347 82),(R Z2344 u77 77),Z3699,(R (R Z7590 u34 34) u98 98)⟩⟩,⟨⟨(R Z298 u66 66),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2813 u51 51) u53 53),Z4936⟩,⟨Z564,Z2016,Z3108,Z5683⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),Z2218,Z3443,(R (R Z7132 u34 34) u98 98)⟩,⟨Z1404,(R u112 Z2377 112),Z3821,(R (R Z7737 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7744 u34 34) u98 98),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1410 u89 89),(R u112 Z2388 112),Z3830⟩,⟨(R Z322 u5 5),(R (R Z1788 u33 33) u51 51),Z2828,(R Z5004 u29 29)⟩,⟨Z594,Z2022,Z3141,(R Z5733 u29 29)⟩,⟨(R u82 Z1134 82),Z2230,Z3455,Z7153⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7761 u34 34) u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1458 96),(R u112 Z2434 112),Z3885⟩,⟨(R Z403 u80 80),(R (R Z1870 u98 98) u116 116),(R u113 Z2924 113),Z5198⟩,⟨Z714,(R u112 Z2071 112),(R Z3205 u128 128),(R (R Z6754 u34 34) u98 98)⟩,⟨Z1192,(R u48 Z2261 48),Z3555,Z7265⟩⟩,⟨⟨Z141,(R u96 Z1556 96),(R u113 Z2712 113),Z4568⟩,⟨Z492,Z1924,Z2988,(R Z5262 u29 29)⟩,⟨(R u82 Z920 82),Z2135,(R Z3261 u128 128),(R (R Z6850 u52 52) u116 116)⟩,⟨(R u96 Z1238 96),(R u13 Z2314 13),Z3649,(R (R Z7361 u34 34) u98 98)⟩⟩,⟨⟨Z247,(R u96 Z1606 96),Z2775,Z4925⟩,⟨(R Z538 u9 9),Z1990,(R Z3049 u115 115),(R Z5541 u29 29)⟩,⟨(R (R Z986 u81 81) u115 115),(R Z2188 u98 98),Z3339,(R (R Z6998 u34 34) u98 98)⟩,⟨(R Z1356 u89 89),(R u48 Z2350 48),Z3708,(R (R Z7596 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z7748 u34 34) u52 52) u98 98) u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1420 32),(R u48 Z2402 48),Z3859⟩,⟨Z333,(R Z1812 u115 115),(R Z2836 u115 115),(R Z5062 u29 29)⟩,⟨(R Z613 u80 80),(R u48 Z2032 48),Z3152,(R Z5745 u29 29)⟩,⟨(R Z1145 u85 85),Z2235,Z3501,(R (R Z7178 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7766 u34 34) u98 98),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4124⟩,⟨(R u65 Z441 65),(R (R (R Z1896 u5 5) u33 33) u53 53),(R u113 Z2936 113),Z5212⟩,⟨(R (R Z719 u77 77) u80 80),Z2083,Z3211,(R (R Z6808 u34 34) u98 98)⟩,⟨(R Z1196 u85 85),(R u112 Z2275 112),Z3561,Z7273⟩⟩,⟨⟨Z156,(R u96 Z1561 96),(R u113 Z2724 113),Z4672⟩,⟨Z501,Z1953,(R Z2997 u114 114),(R Z5266 u29 29)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z2161 u34 34),Z3321,(R (R Z6907 u34 34) u98 98)⟩,⟨(R u96 Z1247 96),Z2327,Z3666,Z7370⟩⟩,⟨⟨(R Z272 u5 5),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z2783 u114 114),Z4929⟩,⟨Z550,Z2004,(R (R Z3078 u52 52) u64 64),(R Z5605 u29 29)⟩,⟨(R u82 Z1017 82),Z2202,Z3384,(R (R Z7043 u34 34) u98 98)⟩,⟨(R u25 Z1375 25),(R u48 Z2360 48),Z3756,(R (R Z7619 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7752 u34 34) u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1444 96),(R u48 Z2410 48),Z3870⟩,⟨Z349,(R Z1817 u115 115),(R (R Z2866 u52 52) u64 64),(R Z5147 u29 29)⟩,⟨(R u13 Z622 13),(R u48 Z2041 48),Z3156,Z5800⟩,⟨(R u21 Z1161 21),Z2239,Z3519,Z7219⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7786 u52 52) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1531 32),(R u112 Z2477 112),Z4188⟩,⟨Z472,Z1907,Z2959,Z5237⟩,⟨(R u13 Z735 13),(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z3236 u64 64),(R (R Z6841 u34 34) u98 98)⟩,⟨(R u32 Z1203 32),(R u112 Z2285 112),Z3614,(R (R Z7353 u34 34) u98 98)⟩⟩,⟨⟨Z187,(R u32 Z1582 32),(R u50 Z2747 50),(R Z4827 u29 29)⟩,⟨(R Z509 u66 66),Z1960,Z3018,Z5271⟩,⟨(R (R Z959 u17 17) u51 51),Z2168,Z3326,Z6924⟩,⟨Z1307,Z2335,Z3675,(R (R Z7386 u52 52) u116 116)⟩⟩,⟨⟨(R Z294 u66 66),(R u96 Z1648 96),Z2796,Z4933⟩,⟨Z561,Z2013,(R (R Z3103 u116 116) u128 128),Z5633⟩,⟨(R Z1040 u116 116),Z2208,Z3427,(R (R Z7129 u34 34) u98 98)⟩,⟨Z1394,(R u48 Z2364 48),Z3763,(R (R Z7734 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z7756 u34 34) u52 52) u98 98) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1451 96),(R u112 Z2430 112),Z3876⟩,⟨Z354,(R (R Z1865 u98 98) u116 116),(R (R Z2887 u116 116) u128 128),Z5193⟩,⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),(R u112 Z2064 112),(R Z3184 u64 64),Z5870⟩,⟨Z1173,(R u48 Z2248 48),Z3525,(R (R (R (R Z7251 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7820 u52 52) u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1546 96),(R u113 Z2515 113),Z4248⟩,⟨Z479,Z1919,(R u50 Z2964 50),(R Z5258 u29 29)⟩,⟨(R (R Z771 u77 77) u80 80),Z2130,Z3251,(R (R Z6845 u34 34) u98 98)⟩,⟨(R u96 Z1229 96),(R u13 Z2302 13),Z3619,(R (R Z7357 u34 34) u98 98)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1602 96),(R u50 Z2751 50),Z4921⟩,⟨Z522,(R Z1972 u98 98),Z3032,(R Z5363 u29 29)⟩,⟨Z968,(R Z2183 u98 98),Z3331,(R (R Z6994 u34 34) u98 98)⟩,⟨(R u82 Z1348 82),(R Z2345 u77 77),Z3701,(R (R (R (R Z7591 u34 34) u52 52) u98 98) u116 116)⟩⟩,⟨⟨(R Z299 u66 66),(R u113 (R u65 Z1701 65) 113),Z2821,(R Z4941 u29 29)⟩,⟨Z565,Z2017,(R (R (R Z3130 u29 29) u53 53) u57 57),(R Z5725 u29 29)⟩,⟨Z1095,Z2223,Z3446,(R (R Z7133 u34 34) u98 98)⟩,⟨Z1406,(R u112 Z2378 112),Z3823,(R (R Z7738 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7745 u34 34) u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1412 u89 89),(R u112 Z2389 112),Z3852⟩,⟨(R Z323 u5 5),(R (R Z1789 u33 33) u51 51),Z2833,(R Z5007 u29 29)⟩,⟨Z595,Z2024,Z3143,(R Z5735 u29 29)⟩,⟨(R u82 Z1138 82),Z2231,Z3456,(R (R Z7158 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7763 u34 34) u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z1513 u77 77) u85 85) u89 89),(R u112 Z2435 112),Z3886⟩,⟨(R Z404 u80 80),Z1871,(R u113 Z2927 113),Z5199⟩,⟨Z715,(R u112 Z2073 112),(R Z3207 u128 128),Z6755⟩,⟨Z1193,(R u112 Z2269 112),Z3557,(R (R Z7266 u52 52) u116 116)⟩⟩,⟨⟨Z152,(R u96 Z1557 96),(R u113 Z2713 113),Z4588⟩,⟨Z495,Z1934,(R Z2993 u114 114),(R Z5263 u29 29)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z2136,(R Z3262 u128 128),Z6864⟩,⟨(R u96 Z1242 96),(R u13 Z2315 13),Z3651,Z7362⟩⟩,⟨⟨Z264,(R u96 Z1607 96),Z2776,(R Z4926 u29 29)⟩,⟨Z544,Z1993,(R Z3051 u115 115),(R Z5600 u29 29)⟩,⟨(R (R Z988 u81 81) u115 115),Z2189,Z3341,(R (R Z6999 u34 34) u98 98)⟩,⟨Z1360,(R u48 Z2351 48),Z3710,(R (R Z7599 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7749 u34 34) u98 98),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1425 32),(R u48 Z2403 48),Z3861⟩,⟨Z341,Z1813,(R Z2838 u115 115),Z5063⟩,⟨(R Z614 u80 80),(R u48 Z2035 48),Z3153,(R Z5746 u29 29)⟩,⟨Z1148,Z2236,Z3503,Z7180⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7767 u34 34) u98 98),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1518 u77 77) u85 85) u89 89),(R u112 Z2472 112),Z4152⟩,⟨(R u65 Z447 65),(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z2942 u89 89),Z5223⟩,⟨(R (R Z720 u77 77) u80 80),Z2084,Z3222,Z6814⟩,⟨(R Z1197 u85 85),(R u112 Z2279 112),Z3564,(R (R Z7322 u34 34) u98 98)⟩⟩,⟨⟨Z173,Z1572,(R Z2731 u85 85),Z4692⟩,⟨Z504,Z1954,Z2999,(R Z5267 u29 29)⟩,⟨Z936,(R Z2162 u34 34),Z3323,Z6908⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z2329,Z3668,(R (R Z7371 u52 52) u116 116)⟩⟩,⟨⟨Z281,(R u96 Z1643 96),(R Z2785 u114 114),Z4930⟩,⟨Z557,Z2006,Z3082,(R Z5606 u29 29)⟩,⟨(R u82 Z1018 82),Z2203,Z3385,(R (R Z7058 u34 34) u98 98)⟩,⟨(R u25 Z1376 25),(R u48 Z2361 48),Z3758,(R (R Z7621 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7753 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1445 96),(R u48 Z2411 48),Z3872⟩,⟨Z351,Z1818,Z2869,Z5158⟩,⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),(R u48 Z2050 48),Z3157,Z5818⟩,⟨(R u21 Z1162 21),Z2241,Z3521,(R (R Z7248 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7797 u52 52) u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1532 32),(R u112 Z2478 112),Z4216⟩,⟨Z473,Z1911,(R u50 Z2960 50),Z5242⟩,⟨(R u13 Z736 13),Z2110,Z3248,(R (R (R (R Z6842 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R u32 Z1206 32),(R u112 Z2286 112),Z3615,(R (R Z7354 u34 34) u98 98)⟩⟩,⟨⟨(R Z188 u66 66),(R u96 Z1599 96),Z2748,Z4834⟩,⟨(R Z510 u66 66),Z1966,(R (R Z3023 u51 51) u57 57),Z5272⟩,⟨(R (R Z960 u17 17) u51 51),Z2169,Z3327,(R (R Z6961 u34 34) u98 98)⟩,⟨(R u25 Z1317 25),Z2338,Z3677,(R (R Z7588 u34 34) u98 98)⟩⟩,⟨⟨(R Z295 u66 66),(R u96 Z1649 96),Z2807,Z4934⟩,⟨Z562,Z2014,(R (R Z3104 u116 116) u128 128),(R Z5655 u29 29)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z2209,Z3430,(R (R Z7130 u34 34) u98 98)⟩,⟨Z1395,(R u112 Z2375 112),Z3764,(R (R (R (R Z7735 u34 34) u52 52) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z7757 u34 34) u52 52) u98 98) u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1452 96),(R u112 Z2431 112),Z3877⟩,⟨Z359,(R Z1866 u98 98),(R (R Z2891 u116 116) u128 128),Z5195⟩,⟨Z671,(R u112 Z2065 112),Z3189,(R (R Z6721 u34 34) u98 98)⟩,⟨Z1181,(R u48 Z2253 48),Z3531,(R (R Z7253 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7825,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1547 96),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z4288⟩,⟨Z488,Z1920,Z2965,(R Z5259 u29 29)⟩,⟨(R (R Z772 u77 77) u80 80),Z2131,Z3252,(R (R Z6846 u34 34) u98 98)⟩,⟨(R u96 Z1232 96),(R u13 Z2304 13),Z3620,(R (R Z7358 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1603 96),(R u50 Z2753 50),Z4922⟩,⟨(R Z533 u9 9),(R Z1976 u98 98),Z3044,(R Z5462 u29 29)⟩,⟨Z979,(R Z2184 u98 98),Z3333,(R (R (R (R Z6995 u34 34) u52 52) u98 98) u116 116)⟩,⟨(R u82 Z1350 82),(R Z2346 u77 77),Z3703,(R (R Z7592 u34 34) u98 98)⟩⟩,⟨⟨Z300,(R u113 (R u65 Z1704 65) 113),Z2822,(R Z4968 u29 29)⟩,⟨Z567,Z2019,(R (R (R Z3131 u29 29) u53 53) u57 57),(R Z5727 u29 29)⟩,⟨(R u21 Z1105 21),Z2224,Z3447,(R (R Z7134 u34 34) u98 98)⟩,⟨(R Z1407 u89 89),(R u112 Z2385 112),Z3824,(R (R Z7740 u34 34) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15542 ok15542)
