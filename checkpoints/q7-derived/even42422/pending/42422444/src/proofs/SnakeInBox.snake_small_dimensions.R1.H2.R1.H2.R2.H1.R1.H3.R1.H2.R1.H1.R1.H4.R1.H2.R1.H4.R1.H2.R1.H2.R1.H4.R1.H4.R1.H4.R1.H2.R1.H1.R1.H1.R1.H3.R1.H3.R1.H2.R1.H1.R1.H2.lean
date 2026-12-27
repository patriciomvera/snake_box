import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s18523 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 107756703088648) (lf 122889) (lf 122889)) (node (lf 114912455614661) (lf 111055640870948) (lf 114912455614661) (lf 114912455614661)) (lf 66528305913909) (lf 7600770212876601507868)) (node (node (lf 1286173) (lf 1044912086343385100) (lf 1286173) (lf 1286173)) (node (lf 64327135158341) (lf 130855440597066) (lf 64327135158341) (lf 64327135158341)) (lf 8389566525) (lf 9150422816960100646942)) (node (node (lf 3288719377) (lf 882783597793673230) (lf 3288719377) (lf 3288719377)) (lf 8389369941) (lf 3309861) (lf 9150566947541339553850)) (node (node (lf 12685058221) (lf 3355738138) (lf 12685058221) (lf 12685058221)) (lf 136904835899561) (lf 3285391) (lf 134151224066074))) (node (node (node (lf 1207006484530167821) (lf 127550328438792) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 119860593524939) (lf 1098989367538040868) (lf 119860593524939) (lf 119860593524939)) (lf 9150688575524852891828) (lf 8043564128240474112028)) (node (node (lf 1318945) (lf 8560181039900245147660) (lf 1318945) (lf 1318945)) (node (lf 52232641470535) (lf 1071964470836232242) (lf 52232641470535) (lf 52232641470535)) (lf 9445881521099734106334) (lf 8855419032465845207080)) (node (node (lf 29140480991253) (lf 2416132116) (lf 29140480991253) (lf 29140480991253)) (lf 8523604055) (lf 3473729) (lf 9372026971011221946454)) (node (node (lf 516153) (lf 13556596762) (lf 516153) (lf 516153)) (lf 7449960523) (lf 3539321) (lf 17248632906))) (node (node (node (lf 927837191354318991) (lf 16375513096) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1695823) (lf 7305793449980110340134) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 9371783744745506291740)) (node (node (lf 100617059377319) (lf 1071934784021938190) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973286937) (lf 9224281871739832057924) (lf 5973286937) (lf 5973286937)) (lf 3318163) (lf 8043618181331607306286)) (node (node (lf 1107989974287311014) (lf 11140382740) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 729121) (lf 3260747) (lf 137449758998536)) (node (node (lf 2105529) (lf 1098986069003108378) (lf 2105529) (lf 2105529)) (lf 1639378441600843852) (lf 3506559) (lf 1157559257807093828))) (node (node (node (lf 1499289) (lf 127550328815624) (lf 1499289) (lf 1499289)) (node (lf 5436416017) (lf 111063828348996) (lf 5436416017) (lf 5436416017)) (lf 69827243499579) (lf 8043555122140730982430)) (node (node (lf 3020201997) (lf 9529868302) (lf 3020201997) (lf 3020201997)) (lf 67626072694811) (lf 3277077) (lf 9372080995515052818484)) (node (node (lf 67623924949019) (lf 111055640870932) (lf 67623924949019) (lf 67623924949019)) (lf 2900074) (lf 3440993) (lf 111061479538708)) (node (node (lf 116561924391109) (lf 91262820859940) (lf 116561924391109) (lf 116561924391109)) (lf 140203773485231) (lf 6641539518842936737816) (lf 76968229961736)))) (node (node (node (node (lf 581647) (lf 130849265844232) (lf 581647) (lf 581647)) (node (lf 128107668906183) (lf 134148203626532) (lf 128107668906183) (lf 128107668906183)) (lf 139104664576213) (lf 8855148809891132719132)) (node (node (lf 85837127663781805736280076) (lf 1044912086343516172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102762974726248130400632852) (lf 15570108498) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153060609606779068) (lf 8043699237328807100446)) (node (node (lf 11879702697) (lf 891790797048430606) (lf 11879702697) (lf 11879702697)) (lf 14832853205) (lf 3359023) (lf 9298276008120105762874)) (node (node (lf 4228341815) (lf 5503221786) (lf 4228341815) (lf 4228341815)) (lf 132506789159081) (lf 3539313) (lf 141302814277668))) (node (node (node (lf 94568470151309) (lf 91262820859912) (lf 94568470151309) (lf 94568470151309)) (node (lf 1679437) (lf 1071984262045827108) (lf 1679437) (lf 1679437)) (lf 66528440148023) (lf 6863008536317934354460)) (node (node (lf 270353) (lf 78067741655054) (lf 270353) (lf 270353)) (node (lf 16577667287) (lf 108857154650162) (lf 16577667287) (lf 16577667287)) (lf 2105473) (lf 9297942734051098345516)) (node (node (lf 12617973941) (lf 107756703137812) (lf 12617973941) (lf 12617973941)) (lf 8523603999) (lf 3178821) (lf 9372063014101892137072)) (node (node (lf 96718788214909369626001440) (lf 16375513114) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16846250187) (lf 3277179) (lf 17248878696))) (node (node (node (lf 82209907429036952849072136) (lf 5503336456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 114912858300559) (lf 8781695105466144456742) (lf 114912858300559) (lf 114912858300559)) (lf 113643749955258445950812216) (lf 8043708243428550230044)) (node (node (lf 1384489) (lf 909805195020763150) (lf 1384489) (lf 1384489)) (node (lf 16711885015) (lf 8781560015069509140550) (lf 16711885015) (lf 16711885015)) (lf 3482023) (lf 9298086850338686091310)) (node (node (lf 8120639541) (lf 1071947978161569812) (lf 8120639541) (lf 8120639541)) (lf 2105567) (lf 3359055) (lf 88520215707662)) (node (node (lf 9445588753034933305504) (lf 1126008766681628698) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1957999) (lf 6862891436130552741904) (lf 1044946175029739594))) (node (node (node (lf 14429905055) (lf 1108013059601661960) (lf 14429905055) (lf 14429905055)) (node (lf 16174948559) (lf 134153572876356) (lf 16174948559) (lf 16174948559)) (lf 139105067163835) (lf 7822230222052832739358)) (node (node (lf 103365905588364) (lf 9530130446) (lf 103365905588364) (lf 103365905588364)) (lf 138003676356811) (lf 3424537) (lf 9371864823832450269238)) (node (node (lf 137451705696443) (lf 107757643005972) (lf 137451705696443) (lf 137451705696443)) (lf 16242262244) (lf 3539297) (lf 130852689133588)) (node (node (lf 1630279) (lf 409636) (lf 1630279) (lf 1630279)) (lf 7584211049) (lf 9371765728147973521432) (lf 747675606019325960)))) (node (node (node (node (lf 40133852274697) (lf 3355656200) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044953874766045380) (lf 1098986069003108388) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 139104933028021) (lf 6862945485923151052828)) (node (node (lf 120958896832669) (lf 107761535320076) (lf 120958896832669) (lf 120958896832669)) (node (lf 1098999269854716100) (lf 16778215506) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 69827243663455) (lf 8855419026968287068190)) (node (node (lf 16174686381) (lf 8781559984283183562766) (lf 16174686381) (lf 16174686381)) (lf 14832804045) (lf 3326259) (lf 9372081006510169096264)) (node (node (lf 4228309023) (lf 137447141048346) (lf 4228309023) (lf 4228309023)) (lf 1080992018976014504) (lf 3342709) (lf 17248337958))) (node (node (node (lf 1171471) (lf 1107976775717404680) (lf 1171471) (lf 1171471)) (node (lf 114912724082885) (lf 11140481062) (lf 114912724082885) (lf 114912724082885)) (lf 136905775308983) (lf 7527109337371195686940)) (node (node (lf 1319057) (lf 78070828662798) (lf 1319057) (lf 1319057)) (node (lf 16577650887) (lf 127550328815666) (lf 16577650887) (lf 16577650887)) (lf 1056881) (lf 9371765739143089799212)) (node (node (lf 16376103093) (lf 130849265893396) (lf 16376103093) (lf 16376103093)) (lf 14967038159) (lf 3293509) (lf 10805583892)) (node (node (lf 1564833) (lf 108856349179930) (lf 1564833) (lf 1564833)) (lf 7584178221) (lf 3473789) (lf 17248993398))) (node (node (node (lf 936845490254913676) (lf 107757643005960) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 122609439694991) (lf 13556596786) (lf 122609439694991) (lf 122609439694991)) (lf 136905775554777) (lf 9150566931048665137180)) (node (node (lf 89462576903014139050622984) (lf 1098956382188896270) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1794139) (lf 9003083073541012045894) (lf 1794139) (lf 1794139)) (lf 3244301) (lf 8043618184630142189620)) (node (node (lf 16711622839) (lf 13288128532) (lf 16711622839) (lf 16711622839)) (lf 2105565) (lf 3277139) (lf 1098966829294845966)) (node (node (lf 178125984563269) (lf 1107996566926999578) (lf 178125984563269) (lf 178125984563269)) (lf 69826438094895) (lf 7822230214356251344912) (lf 141303753916498))) (node (node (node (lf 84628054252200188107194376) (lf 639588115316588556) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14027432081) (lf 13288226886) (lf 14027432081) (lf 14027432081)) (lf 9372081034554964132026) (lf 9371765731446508404766)) (node (node (lf 61026049777679) (lf 137448483930126) (lf 61026049777679) (lf 61026049777679)) (lf 1126021967399051466) (lf 3244315) (lf 9372080996614564446262)) (node (node (lf 4094124077) (lf 1098989367538040852) (lf 4094124077) (lf 4094124077)) (lf 134155989721284) (lf 3260771) (lf 141304022384660)) (node (node (lf 118211393167559) (lf 671780) (lf 118211393167559) (lf 118211393167559)) (lf 9445818464106941382832) (lf 6198817663272125448220) (lf 78070828613640)))) (node (node (node (node (lf 42333143965709) (lf 3355738120) (lf 42333143965709) (lf 42333143965709)) (node (lf 1486246157188956235) (lf 1126008766681628708) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 139104664330421) (lf 8043555121041219354652)) (node (node (lf 52228882915343) (lf 130851279847436) (lf 52228882915343) (lf 52228882915343)) (node (lf 134155184283844) (lf 137454926381166) (lf 134155184283844) (lf 134155184283844)) (lf 115457138711704186634616894) (lf 9372026940224896368670)) (node (node (lf 168228903354419) (lf 1098956382189273102) (lf 168228903354419) (lf 168228903354419)) (lf 6376087639) (lf 3350935) (lf 9372081009808703979598)) (node (node (lf 8523341855) (lf 909818389160312858) (lf 8523341855) (lf 8523341855)) (lf 909419) (lf 3424633) (lf 13154656324))) (node (node (node (lf 43433863553039) (lf 13556596744) (lf 43433863553039) (lf 43433863553039)) (node (lf 121509793849485) (lf 11140743206) (lf 121509793849485) (lf 121509793849485)) (lf 1144050661371822262) (lf 8043618171436002656284)) (node (node (lf 160532187643941) (lf 1107963581577723918) (lf 160532187643941) (lf 160532187643941)) (node (lf 5973401625) (lf 9224263857341322543172) (lf 5973401625) (lf 5973401625)) (lf 2105585) (lf 9298140892434703007788)) (node (node (lf 11437512784544570728498) (lf 107756703219732) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 778329) (lf 3293511) (lf 2105352)) (node (node (lf 1548449) (lf 135247849472026) (lf 1548449) (lf 1548449)) (lf 8389533773) (lf 3383707) (lf 141303619682354))) (node (node (node (lf 1243039678521868309) (lf 1126007667169984520) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8191291231262545068174) (lf 16375513138) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056315) (lf 9372080982320913285148)) (node (node (lf 127555161366694) (lf 7453232281387094294542) (lf 127555161366694) (lf 127555161366694)) (node (lf 52232909840411) (lf 1071967769371230282) (lf 52232909840411) (lf 52232909840411)) (lf 3457297) (lf 8855392017465150701620)) (node (node (lf 16711622825) (lf 15972810772) (lf 16711622825) (lf 16711622825)) (lf 1777825) (lf 3359067) (lf 2105364)) (node (node (lf 125907840344261) (lf 1071984262045827098) (lf 125907840344261) (lf 125907840344261)) (lf 132507192090799) (lf 5829873772398985314328) (lf 1126030759531855982))) (node (node (node (lf 50031738724379) (lf 8781289767206029213708) (lf 50031738724379) (lf 50031738724379)) (node (lf 185823237144659) (lf 135253218738246) (lf 185823237144659) (lf 185823237144659)) (lf 8389615733) (lf 7822257243650597011486)) (node (node (lf 1071961176731410598) (lf 1044913185855258638) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6241869909) (lf 3490079) (lf 9298086856935755857978)) (node (node (lf 8389107765) (lf 1126030756914511892) (lf 8389107765) (lf 8389107765)) (lf 1621361844068098088) (lf 3211625) (lf 10804936730)) (node (node (lf 1646665) (lf 16509747236) (lf 1646665) (lf 1646665)) (lf 16846348531) (lf 6715326497336932417564) (lf 2416082952))))) (node (node (node (node (node (lf 319497) (lf 111055640625160) (lf 319497) (lf 319497)) (node (lf 119310502125765) (lf 5503336484) (lf 119310502125765) (lf 119310502125765)) (lf 1675407239156768820) (lf 7822131141761518780444)) (node (node (lf 15944730714125) (lf 9395453964) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734814781461) (lf 134153975529546) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672658288700) (lf 9297996769550045495326)) (node (node (lf 3288702993) (lf 8781532962685419290638) (lf 3288702993) (lf 3288702993)) (lf 6241820701) (lf 3326245) (lf 9298140900131284402234)) (node (node (lf 16980091061) (lf 107756703219738) (lf 16980091061) (lf 16980091061)) (lf 128108474212521) (lf 3457393) (lf 141303753916442))) (node (node (node (lf 112710479126669) (lf 130849265975304) (lf 112710479126669) (lf 112710479126669)) (node (lf 128656686547147) (lf 1126010965704917028) (lf 128656686547147) (lf 128656686547147)) (lf 9298262528114529304756) (lf 6862999529118679597084)) (node (node (lf 270367) (lf 8781695091172493295628) (lf 270367) (lf 270367)) (node (lf 65426781003847) (lf 1098986069003108402) (lf 65426781003847) (lf 65426781003847)) (lf 9445881521099733975230) (lf 9372026945722454507560)) (node (node (lf 64324987412517) (lf 91262015455252) (lf 64324987412517) (lf 64324987412517)) (lf 6376054815) (lf 3506497) (lf 9298239996915272777818)) (node (node (lf 516145) (lf 671770) (lf 516145) (lf 516145)) (lf 8255266891) (lf 3187075) (lf 1318994))) (node (node (node (lf 113261375897743) (lf 16509747208) (lf 113261375897743) (lf 113261375897743)) (node (lf 61028197556295) (lf 891803991187963942) (lf 61028197556295) (lf 61028197556295)) (lf 66528440393833) (lf 7822320292945868685340)) (node (node (lf 11678318759) (lf 9529753614) (lf 11678318759) (lf 11678318759)) (node (lf 8120901657) (lf 1126007667170099268) (lf 8120901657) (lf 8120901657)) (lf 3350935) (lf 9297996778346138517550)) (node (node (lf 3825655833) (lf 891803990382395412) (lf 3825655833) (lf 3825655833)) (lf 106390194915959185433296928) (lf 3293515) (lf 88520081948684)) (node (node (lf 1450145) (lf 1126007667169984538) (lf 1450145) (lf 1450145)) (lf 1639378441600843820) (lf 3539327) (lf 1157560357318737988))) (node (node (node (lf 1761433) (lf 130849266352136) (lf 1761433) (lf 1761433)) (node (lf 7583965201) (lf 13154009156) (lf 7583965201) (lf 7583965201)) (lf 13946297033705294348346) (lf 6862972508620426952734)) (node (node (lf 103365905588364) (lf 107761669537806) (lf 103365905588364) (lf 103365905588364)) (lf 67626072629275) (lf 3293461) (lf 8043618185729653817398)) (node (node (lf 12752224443) (lf 5503336468) (lf 12752224443) (lf 12752224443)) (lf 1925349) (lf 3473761) (lf 141300800765972)) (node (node (lf 125358017413317) (lf 909818389160312868) (lf 125358017413317) (lf 125358017413317)) (lf 140203773255855) (lf 6862900447727854010392) (lf 9395339272)))) (node (node (node (node (lf 581671) (lf 134148203380744) (lf 581671) (lf 581671)) (node (lf 128107132035269) (lf 891820483057057828) (lf 128107132035269) (lf 128107132035269)) (lf 139104664576181) (lf 9150296715071022415900)) (node (node (lf 85837127663781805736230924) (lf 1071933684510392332) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102762974726248130400518164) (lf 15972810834) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153060609204125884) (lf 8043708244528061857822)) (node (node (lf 11879702673) (lf 8781541969884674048014) (lf 11879702673) (lf 11879702673)) (lf 14832853197) (lf 3162419) (lf 9372080998813587701818)) (node (node (lf 4228341807) (lf 127550328438810) (lf 4228341807) (lf 4228341807)) (lf 136904835670185) (lf 3178869) (lf 134151224066084))) (node (node (node (lf 112160656195725) (lf 882796790993436680) (lf 112160656195725) (lf 112160656195725)) (node (lf 5167996997) (lf 1099005860212703268) (lf 5167996997) (lf 5167996997)) (lf 69826975031351) (lf 8043600157037493141532)) (node (node (lf 1319071) (lf 9529622542) (lf 1319071) (lf 1319071)) (node (lf 135804653068487) (lf 111056177938482) (lf 135804653068487) (lf 135804653068487)) (lf 1056895) (lf 7527082324569524437036)) (node (node (lf 134153036562613) (lf 111055640674324) (lf 134153036562613) (lf 134153036562613)) (lf 14967070935) (lf 3195205) (lf 9372081028500401651824)) (node (node (lf 1564861) (lf 16509747226) (lf 1564861) (lf 1564861)) (lf 137454927306954) (lf 3375485) (lf 15973228654))) (node (node (node (lf 82209907429036952849055752) (lf 130849266089992) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 122609439695047) (lf 9076870032243798425638) (lf 122609439695047) (lf 122609439695047)) (lf 113643749955258445145505848) (lf 8043735265026314502172)) (node (node (lf 22542605918217) (lf 78070828793870) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564368585) (lf 1044943972181098566) (lf 14564368585) (lf 14564368585)) (lf 3514795) (lf 9298140893534214635566)) (node (node (lf 3825541145) (lf 1098969576328445972) (lf 3825541145) (lf 3825541145)) (lf 1826977) (lf 3539279) (lf 747686058359308302)) (node (node (lf 1613893) (lf 111056177938458) (lf 1613893) (lf 1613893)) (lf 69826572574799) (lf 8043483056850111528976) (lf 127554154201170))) (node (node (node (lf 117659959279768) (lf 1099009158747635720) (lf 117659959279768) (lf 117659959279768)) (node (lf 14027448465) (lf 135253084520516) (lf 14027448465) (lf 14027448465)) (lf 9372081034555501134042) (lf 8043591150937750011934)) (node (node (lf 12617883788) (lf 127552879132686) (lf 12617883788) (lf 12617883788)) (lf 1126021967399051466) (lf 3473689) (lf 9371900852629469298742)) (node (node (lf 16778756283) (lf 108857154650132) (lf 16778756283) (lf 16778756283)) (lf 16443580645) (lf 3162467) (lf 134151224066068)) (node (node (lf 5839069255) (lf 13153894436) (lf 5839069255) (lf 5839069255)) (lf 111225898279995991730552880) (lf 8043618169236979400728) (lf 9529573384)))) (node (node (node (node (lf 40134926082057) (lf 130849265893384) (lf 40134926082057) (lf 40134926082057)) (node (lf 1663051) (lf 108857154650148) (lf 1663051) (lf 1663051)) (lf 136905641074869) (lf 8043537106642709839900)) (node (node (lf 990895282853224588) (lf 108861046964236) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 120960776315076) (lf 134155988795496) (lf 120960776315076) (lf 120960776315076)) (lf 69827243663423) (lf 9150566932148176764958)) (node (node (lf 11879653521) (lf 9002920913168100835342) (lf 11879653521) (lf 11879653521)) (lf 14832803997) (lf 3359031) (lf 9372026965513663807564)) (node (node (lf 8523341879) (lf 11140382746) (lf 8523341879) (lf 8523341879)) (lf 1117020815994978472) (lf 3252619) (lf 1125991177113255974))) (node (node (node (lf 2080514063) (lf 409608) (lf 2080514063) (lf 2080514063)) (node (lf 114912724082829) (lf 107763280150566) (lf 114912724082829) (lf 114912724082829)) (lf 140204310421719) (lf 7600896313666168111132)) (node (node (lf 29140078370853) (lf 1044913185855012878) (lf 29140078370853) (lf 29140078370853)) (node (lf 1108007568621101254) (lf 137447141425202) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2105599) (lf 8043618180232095678508)) (node (node (lf 134153036562613) (lf 134148203429908) (lf 134153036562613) (lf 134153036562613)) (lf 17114587351) (lf 3342661) (lf 137449759055994)) (node (node (lf 2105535) (lf 111055640870938) (lf 2105535) (lf 2105535)) (lf 8389484621) (lf 3506557) (lf 16778535034))) (node (node (node (lf 29139004497941) (lf 1044942872669356040) (lf 29139004497941) (lf 29139004497941)) (node (lf 131405532717199) (lf 671794) (lf 131405532717199) (lf 131405532717199)) (lf 9445854497302812229816) (lf 9298140883638609985564)) (node (node (lf 89464347826477860678582280) (lf 1107963581577854990) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 67626206978075) (lf 9076897071433748742214) (lf 67626206978075) (lf 67626206978075)) (lf 3293453) (lf 7822320306140008218676)) (node (node (lf 12416622761) (lf 13556596756) (lf 12416622761) (lf 12416622761)) (lf 1810593) (lf 3293523) (lf 1107974028549603342)) (node (node (lf 178126521434181) (lf 127550328815642) (lf 178126521434181) (lf 178126521434181)) (lf 13503584177088541573198) (lf 9371765723749927010320) (lf 1157559260223012968))) (node (node (node (lf 118759605141657) (lf 78074720927756) (lf 118759605141657) (lf 118759605141657)) (node (lf 16174948553) (lf 127556637229126) (lf 16174948553) (lf 16174948553)) (lf 9298289549712696230074) (lf 7379535385880762466334)) (node (node (lf 11142328850567662002190) (lf 882783596854001678) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 137453719216330) (lf 3293467) (lf 8043681238323460374586)) (node (node (lf 4094124061) (lf 1126010965704917012) (lf 4094124061) (lf 4094124061)) (lf 1908841) (lf 3309923) (lf 10804822042)) (node (node (lf 13826064583) (lf 15570108452) (lf 13826064583) (lf 13826064583)) (lf 1153054011328954544) (lf 6346391615862070296604) (lf 1071934784021839880)))) (node (node (node (node (lf 42334217707533) (lf 107756703219720) (lf 42334217707533) (lf 42334217707533)) (node (lf 1486246157188972619) (lf 111056177938468) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 9298276040563618513108) (lf 9297933718055750565916)) (node (node (lf 52231030431771) (lf 134149814779916) (lf 52231030431771) (lf 52231030431771)) (node (lf 1098999269854716100) (lf 137455329034356) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 115457138711704186097745982) (lf 7527082322370501181480)) (node (node (lf 168229171789875) (lf 8781695092272004923406) (lf 168229171789875) (lf 168229171789875)) (lf 6376087631) (lf 3375425) (lf 9298239993616737894484)) (node (node (lf 12819292335) (lf 409626) (lf 12819292335) (lf 12819292335)) (lf 1007723) (lf 3449251) (lf 17248583748))) (node (node (node (lf 113811198713999) (lf 671752) (lf 113811198713999) (lf 113811198713999)) (node (lf 990906280989769924) (lf 127554489745446) (lf 990906280989769924) (lf 990906280989769924)) (lf 1117028513516011702) (lf 8855274910680699322396)) (node (node (lf 160532187676709) (lf 1125977980355641358) (lf 160532187676709) (lf 160532187676709)) (node (lf 8120901717) (lf 909834882371895364) (lf 8120901717) (lf 8120901717)) (lf 3187075) (lf 9371927868729675431980)) (node (node (lf 11437512784544570728486) (lf 108856349065236) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 778321) (lf 3424585) (lf 107762944606216)) (node (node (lf 2105533) (lf 137447141163034) (lf 2105533) (lf 2105533)) (lf 8389533741) (lf 3408255) (lf 141303753916466))) (node (node (node (lf 1243039680132481045) (lf 909835981346619400) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8781650092566125265038) (lf 16509747250) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69827377979483) (lf 6862945487022662680606)) (node (node (lf 127555698237606) (lf 747675608972312590) (lf 127555698237606) (lf 127555698237606)) (node (lf 67626341195803) (lf 9003083075740035301450) (lf 67626341195803) (lf 67626341195803)) (lf 3490065) (lf 9150539922645040398388)) (node (node (lf 1531963) (lf 16375513108) (lf 1531963) (lf 1531963)) (lf 2105553) (lf 3318163) (lf 10804936724)) (node (node (lf 125908377215173) (lf 1099009158747635738) (lf 125908377215173) (lf 125908377215173)) (lf 140203907735759) (lf 6641530511643681980440) (lf 1108019659557224564))) (node (node (node (lf 50031738740763) (lf 76967558938636) (lf 50031738740763) (lf 50031738740763)) (node (lf 185823505580115) (lf 137452242026566) (lf 185823505580115) (lf 185823505580115)) (lf 68727732084797) (lf 7896044219945569435678)) (node (node (lf 1071953480082833550) (lf 1071934784022134798) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6241869901) (lf 3178789) (lf 8043735281518988918842)) (node (node (lf 4094009373) (lf 1108019656671526932) (lf 4094009373) (lf 4094009373)) (lf 1621357445551554600) (lf 3178861) (lf 108862456250394)) (node (node (lf 57729259987013) (lf 16778215460) (lf 57729259987013) (lf 57729259987013)) (lf 2007157) (lf 6862900449926877265948) (lf 91262015406088))))) (node (node (node (node (node (lf 581641) (lf 5503090696) (lf 581641) (lf 581641)) (node (lf 128106595147973) (lf 127550328553508) (lf 128106595147973) (lf 128106595147973)) (lf 1675405039931916340) (lf 7895918118056491204636)) (node (node (lf 51129237069845) (lf 747674506507878412) (lf 51129237069845) (lf 51129237069845)) (node (lf 64327135158293) (lf 135253487173706) (lf 64327135158293) (lf 64327135158293)) (lf 139105067245789) (lf 9371783745845017919518)) (node (node (lf 3288670225) (lf 9224254820455253835790) (lf 3288670225) (lf 3288670225)) (lf 6241755165) (lf 3424553) (lf 9371927876426256826426)) (node (node (lf 12684992669) (lf 108856349065242) (lf 12684992669) (lf 12684992669)) (lf 136905372803273) (lf 3482023) (lf 1318948))) (node (node (node (lf 112711552868493) (lf 134148203511816) (lf 112711552868493) (lf 112711552868493)) (node (lf 128657491853515) (lf 127550328815652) (lf 128657491853515) (lf 128657491853515)) (lf 9298276040562678857908) (lf 7822230220953321111580)) (node (node (lf 270365) (lf 9003056020057410568204) (lf 270365) (lf 270365)) (node (lf 135804250415303) (lf 1107993268392067122) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099197104318) (lf 9372080988917983051816)) (node (node (lf 64324987412501) (lf 213012) (lf 64324987412501) (lf 64324987412501)) (lf 8523604047) (lf 3522881) (lf 9372081016405773746266)) (node (node (lf 1056831) (lf 15570108442) (lf 1056831) (lf 1056831)) (lf 16846282987) (lf 3219847) (lf 2105426))) (node (node (node (lf 82209907356971112272592904) (lf 16778215432) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 100949364644900102929432590) (lf 8781559997477323096102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 66528440393817) (lf 8043681221830785957916)) (node (node (lf 12215189671) (lf 78068681310222) (lf 12215189671) (lf 12215189671)) (node (lf 14564384981) (lf 909835981883523142) (lf 14564384981) (lf 14564384981)) (lf 3416479) (lf 9371783754641110941742)) (node (node (lf 8120639543) (lf 909818389160312852) (lf 8120639543) (lf 8120639543)) (lf 1827037) (lf 3342667) (lf 1098966829160628236)) (node (node (lf 2105521) (lf 1071965570347876378) (lf 2105521) (lf 2105521)) (lf 1639371844128178220) (lf 5829873768000938803216) (lf 1126008769299300422))) (node (node (node (lf 1499295) (lf 134148203888648) (lf 1499295) (lf 1499295)) (node (lf 14027448525) (lf 127556503011396) (lf 14027448525) (lf 14027448525)) (lf 13946306040904549089338) (lf 8043564129339985739806)) (node (node (lf 12617908397) (lf 108861181181966) (lf 12617908397) (lf 12617908397)) (lf 104576584825608357357895706) (lf 3326229) (lf 9297996782744185028662)) (node (node (lf 137451705696443) (lf 134148203626516) (lf 137451705696443) (lf 137451705696443)) (lf 1990885) (lf 3490145) (lf 17247649812)) (node (node (lf 125358554284229) (lf 1071947978161569828) (lf 125358554284229) (lf 125358554284229)) (lf 1144046262788374734) (lf 8043492068447412797464) (lf 78066667864072)))) (node (node (node (node (lf 1677860873) (lf 91262015455240) (lf 1677860873) (lf 1677860873)) (node (lf 8560262142083443769540) (lf 107757643005988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104933028069) (lf 9297870667660967264284)) (node (node (lf 103364831715468) (lf 91268860657676) (lf 103364831715468) (lf 103364831715468)) (node (lf 134704738771141) (lf 16375513170) (lf 134704738771141) (lf 134704738771141)) (lf 2089087) (lf 8043735266125826129950)) (node (node (lf 16174686383) (lf 9002902898769591320590) (lf 16174686383) (lf 16174686383)) (lf 16980353243) (lf 3277107) (lf 9298113886230101524552)) (node (node (lf 4228341791) (lf 130849265975322) (lf 4228341791) (lf 4228341791)) (lf 1117024664621449416) (lf 3277173) (lf 141303619682340))) (node (node (node (lf 112161729937549) (lf 91264968343560) (lf 112161729937549) (lf 112161729937549)) (node (lf 5167947789) (lf 1099009158747635748) (lf 5167947789) (lf 5167947789)) (lf 140204444672215) (lf 9371765730346996776988)) (node (node (lf 1319069) (lf 78068681179150) (lf 1319069) (lf 1319069)) (node (lf 14967038151) (lf 1098989367538040882) (lf 14967038151) (lf 14967038151)) (lf 1056893) (lf 7822230229749414133804)) (node (node (lf 134153036562613) (lf 5503139860) (lf 134153036562613) (lf 134153036562613)) (lf 14967070927) (lf 3227973) (lf 9372081032898448162936)) (node (node (lf 1564857) (lf 16778215450) (lf 1564857) (lf 1564857)) (lf 8389533803) (lf 3391869) (lf 17248927854))) (node (node (node (lf 97316511015053) (lf 134148203626504) (lf 97316511015053) (lf 97316511015053)) (node (lf 131405532717255) (lf 13153894450) (lf 131405532717255) (lf 131405532717255)) (lf 113643749955257345633878072) (lf 8043744272225569259548)) (node (node (lf 57727112241189) (lf 1044913185855143950) (lf 57727112241189) (lf 57727112241189)) (node (lf 16711885001) (lf 1071965570347974726) (lf 16711885001) (lf 16711885001)) (lf 3547567) (lf 9298239972726016966702)) (node (node (lf 8120639513) (lf 409620) (lf 8120639513) (lf 8120639513)) (lf 1810649) (lf 3162451) (lf 17248141326)) (node (node (lf 46734412161093) (lf 1044946171204288538) (lf 46734412161093) (lf 46734412161093)) (lf 69826572574767) (lf 6862900443329807499280) (lf 141302814277714))) (node (node (node (lf 10330573028833030774804) (lf 1126030756914511880) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 14027432137) (lf 137452107808836) (lf 14027432137) (lf 14027432137)) (lf 9372081034555501134010) (lf 6863008537417445982238)) (node (node (lf 103365905588364) (lf 130851414065166) (lf 103365905588364) (lf 103365905588364)) (lf 122060556427466) (lf 3490073) (lf 9372026953419035902006)) (node (node (lf 16778772667) (lf 1098987168514752532) (lf 16778772667) (lf 16778772667)) (lf 15638241477) (lf 3195235) (lf 141303619682324)) (node (node (lf 5839118407) (lf 13288128548) (lf 5839118407) (lf 5839118407)) (lf 1153054011731804368) (lf 9372026936926361485336) (lf 882783596853706760)))) (node (node (node (node (lf 1155085) (lf 137447140966408) (lf 1155085) (lf 1155085)) (node (lf 12175328519692063703115) (lf 1071965570347876388) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 139104664461525) (lf 6641602571436743295004)) (node (node (lf 1302559) (lf 9395912716) (lf 1302559) (lf 1302559)) (node (lf 134155184308437) (lf 134156391448686) (lf 134155184308437) (lf 134155184308437)) (lf 69826975227999) (lf 9298140884738121613342)) (node (node (lf 16174686377) (lf 1044913185855520782) (lf 16174686377) (lf 16174686377)) (lf 16980353229) (lf 3506487) (lf 9372081008709192351820)) (node (node (lf 4228243487) (lf 91262820859930) (lf 4228243487) (lf 4228243487)) (lf 1117024664621220008) (lf 3375481) (lf 1318962))) (node (node (node (lf 25840603766799) (lf 13153894408) (lf 25840603766799) (lf 25840603766799)) (node (lf 121509793849541) (lf 108862791794726) (lf 121509793849541) (lf 121509793849541)) (lf 140204310192311) (lf 7822257242551085383708)) (node (node (lf 1315079681447624741) (lf 1071934784021889038) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5973401685) (lf 1099009158747635762) (lf 5973401685) (lf 5973401685)) (lf 2105597) (lf 9371783753541599313964)) (node (node (lf 1499191) (lf 135247849275412) (lf 1499191) (lf 1499191)) (lf 17114587343) (lf 3211591) (lf 141296639508488)) (node (node (lf 1548473) (lf 5503336474) (lf 1548473) (lf 1548473)) (lf 8389484589) (lf 3539325) (lf 17249026170))) (node (node (node (lf 46731190542357) (lf 1071964470836232200) (lf 46731190542357) (lf 46731190542357)) (node (lf 131405532684431) (lf 15570108466) (lf 131405532684431) (lf 131405532684431)) (lf 9445854497302006923448) (lf 9371927859933582409756)) (node (node (lf 101166882300070) (lf 91268994875406) (lf 101166882300070) (lf 101166882300070)) (node (lf 52232909905995) (lf 9224471024023693590598) (lf 52232909905995) (lf 52232909905995)) (lf 3408145) (lf 7822338320538517733428)) (node (node (lf 16711622837) (lf 671764) (lf 16711622837) (lf 16711622837)) (lf 1777873) (lf 3342675) (lf 1125988427059118094)) (node (node (lf 178126521466949) (lf 130849266352154) (lf 178126521466949) (lf 178126521466949)) (lf 13503521126143666798638) (lf 8043618164838932889616) (lf 1157560359734657128))) (node (node (node (lf 32437673631771) (lf 639588116256112652) (lf 32437673631771) (lf 32437673631771)) (node (lf 14027399313) (lf 130855172161606) (lf 14027399313) (lf 14027399313)) (lf 9372076526007534436538) (lf 7527109338470707314718)) (node (node (lf 91277957943850287122137102) (lf 909805195020877838) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 137453853434058) (lf 3391773) (lf 8043699252721969889338)) (node (node (lf 8389107771) (lf 1071984262045827092) (lf 8389107771) (lf 8389107771)) (lf 66528037642313) (lf 3342691) (lf 1318938)) (node (node (lf 14362935495) (lf 15972810788) (lf 14362935495) (lf 14362935495)) (lf 16577896691) (lf 6420178592157042720796) (lf 1098956382188716040)))) (node (node (node (node (lf 42334217805837) (lf 111055640756232) (lf 42334217805837) (lf 42334217805837)) (node (lf 120410416455883) (lf 1044946171204288548) (lf 120410416455883) (lf 120410416455883)) (lf 9298276040563618513076) (lf 6715398554930970476572)) (node (node (lf 10551960982613844549646) (lf 135249326424076) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1761367) (lf 137455463252086) (lf 1761367) (lf 1761367)) (lf 115457138711701987074490430) (lf 9371765736944066543656)) (node (node (lf 168229171806259) (lf 9003083042754686468110) (lf 168229171806259) (lf 168229171806259)) (lf 8523604059) (lf 3408193) (lf 9372026969911710318676)) (node (node (lf 17114325175) (lf 13153894426) (lf 17114325175) (lf 17114325175)) (lf 876619) (lf 3473785) (lf 17248600134))) (node (node (node (lf 113811198828687) (lf 15570108424) (lf 113811198828687) (lf 113811198828687)) (node (lf 990906280989769868) (lf 130853024677926) (lf 990906280989769868) (lf 990906280989769868)) (lf 1144050661371592886) (lf 9150422815860589019164)) (node (node (lf 1368103) (lf 882783596853805070) (lf 1368103) (lf 1368103)) (node (lf 5973385241) (lf 8781560013969997512772) (lf 5973385241) (lf 5973385241)) (lf 3252619) (lf 9372026947921477763116)) (node (node (lf 12416639143) (lf 111055640756244) (lf 12416639143) (lf 12416639143)) (lf 761945) (lf 3162443) (lf 141302814277640)) (node (node (lf 1515697) (lf 909834881834975258) (lf 1515697) (lf 1515697)) (lf 7583932461) (lf 3441023) (lf 1157552660737228868))) (node (node (node (lf 1243039680132513813) (lf 108857154650120) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 5436465169) (lf 16778215474) (lf 5436465169) (lf 5436465169)) (lf 69827377979451) (lf 8043537107742221467678)) (node (node (lf 127555698294953) (lf 8781397854696597929998) (lf 127555698294953) (lf 127555698294953)) (node (lf 67626072694859) (lf 9076897073632771997770) (lf 67626072694859) (lf 67626072694859)) (lf 3522833) (lf 9298239976024551850036)) (node (node (lf 67624059232283) (lf 16509747220) (lf 67624059232283) (lf 67624059232283)) (lf 1712289) (lf 3375457) (lf 107762944606228)) (node (node (lf 125908377247941) (lf 1108016358136594458) (lf 125908377247941) (lf 125908377247941)) (lf 140203907735727) (lf 6862891440528599253016) (lf 1157560360539963508))) (node (node (node (lf 1270064576834273307) (lf 76968230027276) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 185823505596499) (lf 13556662346) (lf 185823505596499) (lf 185823505596499)) (lf 8389615709) (lf 8043618172535514284062)) (node (node (lf 1071961176731410574) (lf 1107963581577969678) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 8389369947) (lf 3195173) (lf 8043744288718243676218)) (node (node (lf 8389107757) (lf 1126034055449444372) (lf 8389107757) (lf 8389107757)) (lf 1621361843598065704) (lf 3244397) (lf 17247649818)) (node (node (lf 40136939708425) (lf 107756703334436) (lf 40136939708425) (lf 40136939708425)) (lf 68727597867093) (lf 7379409283991684235292) (lf 163848))))) (node (node (node (node (node (lf 319503) (lf 127550328307720) (lf 319503) (lf 319503)) (node (lf 128107132035271) (lf 130849266090020) (lf 128107132035271) (lf 128107132035271)) (lf 1675407238955171892) (lf 8043492070646436053020)) (node (node (lf 33537050976269) (lf 9395535884) (lf 33537050976269) (lf 33537050976269)) (node (lf 64327135043605) (lf 137452510462026) (lf 64327135043605) (lf 64327135043605)) (lf 139105067049149) (lf 8043681222930297585694)) (node (node (lf 7583703057) (lf 7453376396575170412558) (lf 7583703057) (lf 7583703057)) (lf 8389369885) (lf 3457321) (lf 9298239979323086733370)) (node (node (lf 16980091037) (lf 111055640756250) (lf 16980091037) (lf 16980091037)) (lf 136905372803241) (lf 3506545) (lf 2105380))) (node (node (node (lf 112711552966797) (lf 11140382728) (lf 112711552966797) (lf 112711552966797)) (node (lf 128657491869899) (lf 137447141425188) (lf 128657491869899) (lf 128657491869899)) (lf 2023543) (lf 8043591149838238384156)) (node (node (lf 270361) (lf 78067070566414) (lf 270361) (lf 270361)) (node (lf 14564384967) (lf 1126007667169984562) (lf 14564384967) (lf 14564384967)) (lf 9445881518900173848766) (lf 8855220876281263800364)) (node (node (lf 64324987297813) (lf 3355656212) (lf 64324987297813) (lf 64324987297813)) (lf 6375989279) (lf 3547567) (lf 9298276037806919712880)) (node (node (lf 466993) (lf 15972810778) (lf 466993) (lf 466993)) (lf 16040943819) (lf 3244411) (lf 15570575464))) (node (node (node (lf 82209907429036952849072140) (lf 111055640870920) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 114912858300615) (lf 1071947978161930278) (lf 114912858300615) (lf 114912858300615)) (lf 66528440393785) (lf 8043699236229295472668)) (node (node (lf 12215238823) (lf 882783596853886990) (lf 12215238823) (lf 12215238823)) (node (lf 14564384969) (lf 8560199086184591867974) (lf 14564384969) (lf 14564384969)) (lf 3449251) (lf 9298077843139431333934)) (node (node (lf 3825639449) (lf 1044926379994693652) (lf 3825639449) (lf 3825639449)) (lf 1827033) (lf 3391821) (lf 88520215658510)) (node (node (lf 2105505) (lf 1098987168514752538) (lf 2105505) (lf 2105505)) (lf 1639378441197944876) (lf 6641530507245635469328) (lf 111061479604298))) (node (node (node (lf 1761439) (lf 1071984262045827080) (lf 1761439) (lf 1761439)) (node (lf 14027448521) (lf 130855037943876) (lf 14027448521) (lf 14027448521)) (lf 140204713140459) (lf 6862999530218191224862)) (node (node (lf 11812577420) (lf 111060204470286) (lf 11812577420) (lf 11812577420)) (lf 138003542139083) (lf 3408153) (lf 9371846809433940754486)) (node (node (lf 137451705696443) (lf 891820483057057812) (lf 137451705696443) (lf 137451705696443)) (lf 1990891) (lf 3514795) (lf 141302814277652)) (node (node (lf 125358554316997) (lf 1098969576328445988) (lf 125358554316997) (lf 125358554316997)) (lf 1144045712696787118) (lf 8043591147639215128600) (lf 78067741605896)))) (node (node (node (node (lf 22541666230281) (lf 213000) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044953874766045382) (lf 1071964470836232228) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 139104933028053) (lf 9371657643955939688476)) (node (node (lf 120957017759884) (lf 9395650572) (lf 120957017759884) (lf 120957017759884)) (node (lf 134705007206597) (lf 16509747282) (lf 134705007206597) (lf 134705007206597)) (lf 69827243729007) (lf 8043744273325080887326)) (node (node (lf 11879686289) (lf 909805195557945358) (lf 11879686289) (lf 11879686289)) (lf 14832853149) (lf 3309875) (lf 9372026963314640552008)) (node (node (lf 8523341883) (lf 134148203511834) (lf 8523341883) (lf 8523341883)) (lf 1117024664621449384) (lf 3309941) (lf 11141390374))) (node (node (node (lf 112161730035853) (lf 1044926379994693640) (lf 112161730035853) (lf 112161730035853)) (node (lf 100344237589254090412032012) (lf 1126035154961088548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140204444672183) (lf 7379535384781250838556)) (node (node (lf 1319065) (lf 882783596853755918) (lf 1319065) (lf 1319065)) (node (lf 16577716439) (lf 1126010965704917042) (lf 16577716439) (lf 16577716439)) (lf 1056889) (lf 9297969755648862617644)) (node (node (lf 16376070325) (lf 127550328356884) (lf 16376070325) (lf 16376070325)) (lf 17114587355) (lf 3260741) (lf 88520216551438)) (node (node (lf 1564849) (lf 107756703334426) (lf 1564849) (lf 1564849)) (lf 7584178253) (lf 3416479) (lf 17248977012))) (node (node (node (lf 936845490254913678) (lf 909834881834975240) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 113813078204559) (lf 13288128562) (lf 113813078204559) (lf 113813078204559)) (lf 136905775554793) (lf 8855419025868775440412)) (node (node (lf 57727112224777) (lf 1071934784022020110) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270233) (lf 1098987168514850886) (lf 14564270233) (lf 14564270233)) (lf 3178765) (lf 9371765743541136310324)) (node (node (lf 12416639145) (lf 13153894420) (lf 12416639145) (lf 12416639145)) (lf 1810641) (lf 3227987) (lf 88520216166414)) (node (node (lf 1459212463857270853) (lf 1098989367538040858) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 62129856700463) (lf 8043492064049366286352) (lf 141303619682386))) (node (node (node (lf 10330573028833030774792) (lf 639588114242846732) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16174948557) (lf 111063962566726) (lf 16174948557) (lf 16174948557)) (lf 9372081034555501002938) (lf 8043600158137004769310)) (node (node (lf 1433647) (lf 134149948997646) (lf 1433647) (lf 1433647)) (lf 137453853442267) (lf 3522841) (lf 9372062982216054931510)) (node (node (lf 4094124085) (lf 111056177938452) (lf 4094124085) (lf 4094124085)) (lf 16443547845) (lf 3228003) (lf 135250735710228)) (node (node (lf 1468220762757857351) (lf 13556596772) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1153054011731607728) (lf 9372080980121890029592) (lf 891790796242665480)))) (node (node (node (node (lf 24740957921293) (lf 294920) (lf 24740957921293) (lf 24740957921293)) (node (lf 1486246156383649867) (lf 1098987168514752548) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 139104664461493) (lf 6862963500321660567580)) (node (node (lf 34636696870927) (lf 127552744914956) (lf 34636696870927) (lf 34636696870927)) (node (lf 134154915848388) (lf 135255903092846) (lf 134154915848388) (lf 134154915848388)) (lf 115457138711704186634747966) (lf 9371927861033094037534)) (node (node (lf 32439284441139) (lf 1071934784022396942) (lf 32439284441139) (lf 32439284441139)) (lf 14832738461) (lf 3522871) (lf 9298239990318203011150)) (node (node (lf 8523341871) (lf 891803990382395418) (lf 8523341871) (lf 8523341871)) (lf 1925227) (lf 3408249) (lf 2105394))) (node (node (node (lf 43432789811215) (lf 13288128520) (lf 43432789811215) (lf 43432789811215)) (node (lf 112713566560397) (lf 111061815083046) (lf 112713566560397) (lf 112713566560397)) (lf 1144050661371822294) (lf 7896044218846057807900)) (node (node (lf 160531650773029) (lf 1098956382188765198) (lf 160531650773029) (lf 160531650773029)) (node (lf 8120901719) (lf 1126030756914511922) (lf 8120901719) (lf 8120901719)) (lf 2105593) (lf 9371864818334892130348)) (node (node (lf 65424633258023) (lf 294932) (lf 65424633258023) (lf 65424633258023)) (lf 14966972575) (lf 3260743) (lf 10804690952)) (node (node (lf 1548465) (lf 130849266090010) (lf 1548465) (lf 1548465)) (lf 7181279277) (lf 3359103) (lf 141302814277682))) (node (node (node (lf 46732801155093) (lf 1098986069003108360) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781650092566125297862) (lf 15972810802) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445854496202495295672) (lf 9372026939125384740892)) (node (node (lf 1044936280432255142) (lf 7305658328797149446158) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 52232909905947) (lf 1044946171204354122) (lf 52232909905947) (lf 52232909905947)) (lf 3440913) (lf 9298077846437966217268)) (node (node (lf 12416524441) (lf 15570108436) (lf 12416524441) (lf 12416524441)) (lf 2105561) (lf 3391829) (lf 1318932)) (node (node (lf 117111747322053) (lf 134148203888666) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735787) (lf 9372026932528314974224) (lf 1126027460996972648))) (node (node (node (lf 50029859676187) (lf 8559928838321111941132) (lf 50029859676187) (lf 50029859676187)) (node (lf 1522266157846528083) (lf 134153707094086) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2072701) (lf 7600896314765679738910)) (node (node (lf 131403384938639) (lf 78070828908558) (lf 131403384938639) (lf 131403384938639)) (lf 1810525) (lf 3359007) (lf 8043708259921224646714)) (node (node (lf 4094074909) (lf 1099009158747635732) (lf 4094074909) (lf 4094074909)) (lf 66528037642281) (lf 3178857) (lf 2105370)) (node (node (lf 14362984647) (lf 16375513124) (lf 14362984647) (lf 14362984647)) (lf 16846332147) (lf 6641539521041959993372) (lf 1744994312)))) (node (node (node (node (lf 1207006483456327693) (lf 5503221768) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 129207314800843) (lf 1071967769371164708) (lf 129207314800843) (lf 129207314800843)) (lf 9298276040563618382004) (lf 6862972507520915324956)) (node (node (lf 999903581619609742) (lf 137448349712396) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 48934106587207) (lf 891820483057057842) (lf 48934106587207) (lf 48934106587207)) (lf 140204578889967) (lf 8043618178033072422952)) (node (node (lf 1482805) (lf 9224443971639603740686) (lf 1482805) (lf 1482805)) (lf 6376087583) (lf 3440961) (lf 9372081013107238862932)) (node (node (lf 12819226783) (lf 13288128538) (lf 12819226783) (lf 12819226783)) (lf 8255299691) (lf 3506553) (lf 13557309514))) (node (node (node (lf 113260302041231) (lf 15972810760) (lf 113260302041231) (lf 113260302041231)) (node (lf 990906280989720716) (lf 134151559610406) (lf 990906280989720716) (lf 990906280989720716)) (lf 1144050111280234678) (lf 9297996768450533867548)) (node (node (lf 3691323431) (lf 1044913185855062030) (lf 3691323431) (lf 3691323431)) (node (lf 8120901705) (lf 9076707919149887209540) (lf 8120901705) (lf 8120901705)) (lf 3285391) (lf 9372080991117006307372)) (node (node (lf 16577388711) (lf 134148203511828) (lf 16577388711) (lf 16577388711)) (lf 1056857) (lf 3244363) (lf 134151224066056)) (node (node (lf 1515681) (lf 107757643005978) (lf 1515681) (lf 1515681)) (lf 8389238829) (lf 3473791) (lf 1098986072023400516))) (node (node (node (lf 1302681) (lf 1044946171204288520) (lf 1302681) (lf 1302681)) (node (lf 7583965261) (lf 108864805060676) (lf 7583965261) (lf 7583965261)) (lf 68727731871803) (lf 6862963501421172195358)) (node (node (lf 1417261) (lf 9002758783581515202574) (lf 1417261) (lf 1417261)) (node (lf 50033349713947) (lf 9076897093423981297774) (lf 50033349713947) (lf 50033349713947)) (lf 3178773) (lf 9372026952319524274228)) (node (node (lf 67624193450011) (lf 16778215444) (lf 67624193450011) (lf 67624193450011)) (lf 9445732885817342951584) (lf 3408225) (lf 108862456250388)) (node (node (lf 1026937276964864197) (lf 11140382756) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 132507191861423) (lf 8043483061248158040088) (lf 1126035157578367094))) (node (node (node (lf 1270064576834289691) (lf 9395404812) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1744981) (lf 127556905664586) (lf 1744981) (lf 1744981)) (lf 8389566557) (lf 8855274911780210950174)) (node (node (lf 1071961176664227982) (lf 1125977980355887118) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6241869853) (lf 3260709) (lf 8855419042361449857082)) (node (node (lf 8389107741) (lf 294938) (lf 8389107741) (lf 8389107741)) (lf 136904835899593) (lf 3211631) (lf 141302814277658)) (node (node (lf 99135754527527676485861384) (lf 108856349179940) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727597867061) (lf 7526983236581629083676) (lf 3355607048))))))
set_option maxRecDepth 524288 in
private def p18523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c04544e98b0a141a26ac59b09d1133632b830700a6022c26a806c8853147c0d442b78d6e18b2031c36d0719018605380710096017e274859b09ad009625c84b3096a1cac25b87290952017c570806300c21a6432b8721004a10f415b8429028a06443c187d10f7601dc03a8b2308922b9c2d0813b099a145a289c5b90a252b861a881c703760242389c59f09db159c276408b82fe022a378c4f70ab91366274859b0ac1132626484d889ef16e427b46ef82c22bf2376c279161e0462375c2790d9f07ac0e946b7897212d425986b70d9e1caa373c0ed0d6e1b9a374c0510bad1afe3168425896a12cc37483b9077a109435f46e9897212d4259872b084a1ada373c4b5096612e439581c5037603b4367c3bd0d7d1ade25c84b307720efc35e46b1838206ec094469d83aa19c65ac80b889bb133426e462d884a12cc25c8713096a1c541dd86b68c3706ec0e284b309721c4c25a8715077603a435b45e98a5207522b5c56b06c1174e1b08ae1042d160e0e88b59016d135627a85af09cd131e2648582884b07140dd80e4883f10941b2841e804b00942f482bf86ae0d4414a4025896612e437684b50de212dc37784d50dce0dd41dc86e907761ac41fd82bf06ae071c0e0861b002a009401385d30c5a2d9c26345e9896612e437684b70dde13543738375096a1bc437583fd0bd207945a1836f0fa517a625986eb06a20d6c25984b50de212e437684d50dce0ee4374823f002a12dc3778375038206ec1dd86b1004a009c2e9862d0ce2052409486ce89ab12cc25c86ed096a1bc45b784b309721bb42f4869d09aa12d43788357038e07041dd86b116c6174c0078b648bd312cc25c86ed096a1bc41ad835706a20eec5bb86b116c6174c2f4823f0422005401383730c5a19c43758b53098e0fec14d4b53896612dc5bc86ee898f12d425986f102fe0c1c25c86ed04c6041c05484b70dde12a40e384c68ce312d425986f102fe0c1c25c86ed04c6041c05484b70dde12a40e383fd0576131e22685970b32131426384f509ae15840448047068602640188b530ce117a625984b90dda12d437883bb0d622ddc25b86ef09520d5c1a881c7038206ec0e581d70dd60ff415d830116d60dcc2268597098a155c14580730bd201545b44b6b838a070406e44d5896612dc37784b90dda07140e084d506e60ddc06e869c89ab12cc25b86ef09721bb425a86f106b60d441dd83b90d621ba45bb8b7516e208fc00a8025004e174c31680a9020e0c1c0bf8b6b09aa131427a808901162db45bcc2c316e617a25bbc4b3096e1bbc1ab81c703822d9a5bac4b3096e1bbc37582bb096a1bc41fe84b90dda0ee437483bb0d6212a40e281bb089a166426384d716c6174c08380ed16d7005401285d301522daa5b9c357038e07040394b71896612e437684b50de2075c5b7c3b90dd12db625984b70dde12e437684b50de212a41ad835706a2071c0dd829b01220fec316844d010616641dd83b9098e1ac437484d7047e00942e9810716d7098c0254b698c5a009c0494b67829a2d922d6c5af0b592d9603985e896c70d6c0e381c5004a01425b0c2890aca165a5afc361097615aa5aec1cf16b714cc26180ba96b31404298c55b0a6113be26684ee96af0744294c3610a522d562d1856a8c3712cc25c86ed096a1bc40e281bb077603a43584617824e02ea0bec17d02ea05c430d417d8c2e05f431f4b5383660d2404f4b51868612642db855c865b0fdc1b4425984ce0cb45a7825906be087416581e687e712e41f94b4f86120c2c0f3451d8a3a06a21eac3e907a90966133825906bd2d1e5a381a884b3080c12c4b4d87f210da5a5c4cd0ad12d2626385988acb16bc2ab44cb899615941a14b478a3616de2dc85b6944f08741764a23944e0b7c51144f18b2613c25a2c16114992d0e1b681e496830e2c22b479187f20da20c0c181025507263cb879503911e3e3c7879103911d663ab875903912cfe286854e967b127c21f449d8956127259dc4ad060e06a4045851d167316bc27a4b3789620fac0d485830b0a148259ac54f0e33164c2d345498b721522260c553080e13042c7457b8b4615ea38bc56d06c11b1e25c84b509661c641e687168d4f12d435386c68a73156c29c4b3384822bba598c3a50a7f12e425983e48a1b164c29f44bf897e1432281c2811635130e26185028aa309ec25f8550965f08a40ea4b2d846e079a25dc4bb09f602ea595c27b16530754593caeb0a99137e2d184de80fb020c03e4b25853a09f2591c3ff07fa2c8608d8b0f04f52c7e2ad8552963b100458d45718ae20d8258dc36104f615c62b88b198b02154258bc20507192c560b1846c897f12fc589c57115e92c4613e811d161f154c2ad850e95fb0d8457e811c961b020c02e4b0b8ae20d82581cb030a1702ec2858b098b4613ea583cb03160b2bf41b04b038246046a267c5a3099d2b86570853e9603049457fc36102362bf62b88afb8b02143257cc22915e52bbe577821a8d530d8412185730a86086a353c4b9096a1aa435345438ab6150a57bc56f15eb0e641b04af395de0862578c4bb0a52074a577c4bd0a7d2bb610c81d50a7a2bae2d1852895d3075c11d46a9897212d41de83bf0d991a9e35483b90d4d2b9e001873895cb020c01045358b4a14d225ec4bd15c715bc1b04ae18b2615ba06bc0c101ad) (ReplayFast.packedGroup 6 0x32405a46a58ab6086c2c5c29d0b151a8e16f81f303ea090414e821b167e156a34ccb1f0a011a5e07b80c28d0b07cc0fc81d08b7309540f945a78242142a2d2c285024a1bb22d1c1f9048207ca2bbc2830aed166e091850b8a1604622c9c0c901de030a15bc3f7056d163626585c08b1709040fb458188860a14202457f845607522becb1f04f115e659f82188aef2ca413c45458a2215122b9c22b03a1159e16f821a8ab70b7c13e42bb85a211d2053c0a7057502960528b3a87d70af41f5408b814a022a28cc4b716811136257844c889712bc2254089814a022224cc4ab0931126e255849a892f12ac24b404581520112224c4af0891012e054804a808f02a40234071814e01c2036c0a700d901be053806e890712b424144f98ace13e2288c5190a21139628c84e489e7156c27944e38ab6138a269c55b09a514ee2cd853a8ab316e42ac456f8b021632270c58109c115a62c9857c89a3164c26845638b4a15e22b0c5a30b15157e2d1857686c315cc1b043438ad20d0a2aec5630685148e2b083428a43157c1a141a98aba0d0a0c0c5230351028e29081a8809302a4024409d81460272071c0a901c5054e0a98180879f0f3c363405181620142027c0b1009d02460568090811f02b4047408d815a02321f8c4b907e10fbe25c83ee87db12e41f64073815e01ca245c4b50915115e25b8456894f12cc2534455896e1152229c4b708a5027e055809e894b12cc25244a38966128a250c4b30941122625a84888a0b166c282455388ee11ca292c1a906862d2c292451b8a3606a2293c1a90a4e1492215c003103d06be12a81f681ff0d8457e85730ade156c2c985530b4e10ac13e40fb81f606bc07f45098b7214222b6c29d0a8d0f561b0856d0b4a15fc1ea451f896e12cc21c813506c215cc57e855b09b2147a0e3c4b50966071a32cc4790fa516a62c085a88caf1ec43d282a30f39195623c80128c830e84354462d82422d7a27dc36116aa13ea30dc4b9096a0094391845d0dfd183e1cf847915ea118c38c856e8bdf0e7c24784648bdb07e406483948baf0e8c171821a88cb119425ec4bd0b4d16be17085468b330e6426d45758aea10f22c2c465166a09f22bac13515f9155e15185478ae209f228fc55304f9139e2d2857e89b715d41b0442b8856119226cc46108be004a266c1fb03a10f46359845d0d710f3e1e883cf004912a601b80390cc911b6171840987462bca1f5c0a500aa052c0384305881210541b4426d84da0c2c1af42eb89620faa16ac4b502aa104422942bf86861bc404e42bb829a0b0c1a184d900d9071e1fc846c8027071c00984b5096612dc39681c103761db415d871f080204b437041c7896a12cc0e38357038201cc2f782bb0e3e015457086588577004c15f4063897212dc102806284bf08dc015422f8ace136a071c10704c6011a009c01306e60fec25a84b3096e1cb425481c706ae070403985ef099a038c25984b50bde071c1ab83510376024432c805505261c7a071c4b5096612dc39681c703820d5c03985ef058605341fd801306e612a422680a701c616642cd85610b2e16bc2a381cb05d6075c38a82bb004a097c25a84b30952071c1a88349037600540488659060a0d0c117821305da1c9416a82d90ef90bae25a84b309520fec0098373038e07041ab80730bde12dc39684cd06a206ec38f805501221962071c4b70026147c25c838c8027071c1a881bb012212cc25a84b70e5a00940e3835b06ae07140e080e300e608442f7871106ea004c39e40e3896612d40718711004a12d425984b70e5a0dd40e38357038a0704039873d0bde004e00984e681c7072c25984b50cb202941fd84b70e5a009425481c706ae0d441a481c100e617bc071814d05860054175871504be0c145b586a506ee1f3422685970b3216bc2cd85470ac208bc1a1877f04260b5c176872485d7147c25b84b509660d441a481d7046e1c7c20d805507ee1d943b8876305d60b74392451f86d60dbc25a84b3096e1cb4012835b06ae0d44149871f0a3e0dd410887108a3f1d9c3de82830f99145e1fa84f586d60da2273c0dd0d491336053814d058601b4389844c81c7038c0dd81b302c50ade1b783688127024c32a864100f6183a049c0930d0a01dc38240e3856e0a2c07142b786a206ec25a84b306b607141fb846d07520ada071c1bb038a038c01284b509661c2c1dd86b4898b075c11f428b8eee1ed40b08796812701e403a8696804b06ec0128351038e12cc25c828b0126195a145c4e7099a131401284b909660d6c1a8823f09ea0a2c28f871d03ae1c3a27ac4b3097200940dd81c501da1af41ad81c7002e1ba2273c025057707140dd86e70c590ade074823d056d0a2e25984b906b607140e3802500a2175c2ab84f5096a1cac18380a5096e1ca41a883fd0576145c045828b0032072c2734517897212cc1ab81c70382015428b451f896612e41ad81c5038e009402885d706ae070439a80110a2f01cc2f644e7847e186a266c4b30972029401284b70e520d6c0e381c509ce165c26686df16e617b4161814d00de01442eb800f0d4612a40e281c1037604cc06e83fb06e61132266c4b3096e12e439484e7099a2dcc2f644cd82920294161805300d9009625a84b309721cac25b8729002a00942f680a70586053435886df15c21332283c0a7060e)) (q (ReplayFast.packedGroup 6 0xf2c36186f901f203f405e8031007a1a0c09f84b5096e1c2421386e5028a04ec04e84f90a29100e5bd84028cb312e425a86590dad19c614886948cc301dc31f465f8d861b1422d86c08c1f12cc26c845d0d751096203827b163e163a1e3c69904f504a609483c6879f0e6c57f43c78cbe05a41b441298f6a04a41e3847908b6009421286bf07d20eec0b484b9096e12d43d787a9083610741c6827f023e07e40eb879b16ba1e1a1e3c7b50252136425c84b5037606cc00983c7079a059438343c78792004c3d88169097212dc25a81c503660f1c07c86cd07d20f3c5b443c78792004c1e387b0879f12cc25b8437079207140e081bb036603e43c7828b001607c43ce43c78f6a04a426c839b02d212e425b84b5096606ec0d98439026a0594361870701820fa41c78afd0f6d0a2e1e783c682531ed4094828b0c1d04a60dd8169096e12d40e087af0252107232fc063074e1eb227dc67103a50d2603183a716e9018e1a480630f690d6e27d86a886a30a1458d4349896a12cc1a88349037606cc1ad4647865206645a845f3824a2d5a2f6c7170ac61c722b9c6470d1201d437a446d8be6198403c865e86b7058c176846e84231b541dc86d880c7084439c806306b61e6a1dec1f70a5a09045a0435b84221e840b484b9096e0e340fc83a30ae50d5e571850d16162c641de821484231e845be87a50f420e8c39c87a116162b8c58d8b190a1a09f414e81f703ea090410a822904fe05a41ad835703ce084210dcb1f04360ef61208b2503ed0bc614e8b3303ed0a4638180750ca505a614887a102d217b43bb846d0f6905a614884b9096a0d441a481c5037606cc11584250f360dbc07287af0bda1ed423c82f102d21ddc1718723077a0f422f6c4b3096a0d8c1b285ec8cb31abc1de86dc8cab0b7c13d45ed970e11aa2b6cb490a4515a657d811885230d8c25c84b305222dd41f2851f84a61d343ce429185221eb21e2c27b0a9a2c645758b0b076e0752148c7a506c60e641e2829107d22b8c2b483c10452147c11282d10ad9147e5c48459079219521e2cb89052211641e4865507d2009422d83990ad90a465c487a906d60a4423c87ae85232e24009848f06a21ea41b5835706da0a441e28399097212d428f87dd0f860a0438d856b077a2e1228fcb8907320d9425b84b3038a07040dd81b3086e0a7428f81c8878f004c25c84b516b21b221e2cb89078a109432c8b89078a00941f4801308f20f1c2128365096612dc2f68437053a0db41b587c10aee1db21e3c7cd06d61f3a1e2cb890ec61e2422c839906c60d441a483c70f9a0fa43c683c4878f2e243b1878908b20e641b1835106920dac3e78479078e1e3611482ef04491e262b48af68ec717b43c48b89073215b422d87628adb0d9425984b70ada10da3c4c365096612dc2f68437053a0e641b18229044a0b442a345ed97120d8c2f68229044a11641a8834905dd17b61cc84b9096e1f54247801308f219641b6836b0f821e342b58b0915d602dc2f681d08cb300941f48399096e12d432c836f0f7a1e242b58b0915d602ec0ea811f04fe107a32cc02500260fa432c47d5873215ac5a3857b0faa0f1c1b584790fb92e2625984b506ca0d8c5c3846b0f692e1e1b28363096a12cc1a88349037606cc58a82ee8b0b123c2c24b8595d6075232ac7ad0f621954012836b07d21ea232ac7b50f6219543d74b83846e088a014c0e500512e0624085248e9b00243a64b7f854615f25bec2dd0f491d8e3b183c696f715842b54b79824e02e23d8c7b10f59071e0dd81b302c6071a39cc7390f392dde14085e896eb12e4259824d07c92dce140857c96db2c7c2988b6c96e31e5c0e94b6f850209da5b6c28103a61b2e3cb827680d301a4021461b896a186c1e686cb0d812dae2d6852096d30e343d44b678a52074a365c3cd0d952d9616e827c96c70b742a34b5987961b325abcb0502311b2e22e86ca96ab0ac40fb4b53856207d23d8c7b5091e1ec21bec7170ac60df25a5c06900811ce60028738834f07ec5ab419f87c6129a054c0a90aba148c26484d50092069c0384157821a0fba07dc0fb01fa0424062409f833e027a039c15700e52d1e1f487630789042e021803f00a3042c0284b43800621425a0c50d042d095e19a8256932f07e40fa480d932e00144064b3f890616b428e4b3b826a031259ac00510952c8e115857695eb0a042034ae7826e0462088c11107dd2b86001884894872d1c24d46a585be2b8c1b0850d163e1a922c5c58b0ab51f4e29e87d195d615fa3ddc2790f2f07e414e81f48f0708a40f3415182a2114a3bfc005103d1df600288488ee30014432468584561a123b3ca430ecb001441647638af615aa342c3610a621ba412086848e7b2bac0e8473584f2153c2a6850d15d6085c2d181ce8e5b0e9427a472b800a206a394c2430ba51c9613483ee8e432cfc13d471f800a208a1e1c47707851c761f4837a8e330a1413c44f587ee13d238ac1e704fe09ea389c00310351c4610081f288e308140f9446f88e20d9c237470f848607ba385c4f903011bc610281f48577056c15d46ed845209fc0f346e98456174a2b9c5290ae50b2616484528dcf048c08c46e1826a1b7e06480c48d8f110c202457d8afa0d8235ec22b05be2bca35cc12502311ade2cb85ad09051ac6115828303a91aa606780b6816b) (ReplayFast.packedGroup 6 0x6542e4861f04c60f7431d41a5816202ac2e6826304ba19fc1ed867682bb02ac05680af0bba01dc2f141398342069416d82d301420b0c265859f027102a622c834b03620114251842706a606e424480b1015602841ae81c3015e02a41f9847d02ba19f42ea87030bd61c0437f84ad02fe0534161810708b613742778527012e057e071808300d9057605880ab014205740af838700ea1a4c34a85cf08c21a4223ec0b1014202b405786390ca619442e585df0c9e05740af8461895a053416181070a4e116e2d0813988f21122054c459069606c402284a3084e12941a981b9091202ac0568373015205840ae815f08b604e432880750d2504e61c384270162028405684af029a0b0c22585950b3a168428984c70a4e118415a847d00ea0c9c19185cb0c92193409c810107c610d430e447d879202c405585cf0802040434883dd0cc911861e480b10156117403a85cf0802097434883db0d1511761e480b1015a172c200825d0c9e0f6c324445b86a606e422c8489015602b41e8847d0ca50f4603a83070d290e1e05580ad015e179403a85de856b12bc0a682c30ada112a054c3c9016202ac05080ad015e19f42ea87030c7217ac38084ad060e0534161844b0b3a167c26384010dfe0f6c37b832704ba132a022c3530372116424480b101560284056835d038602bc04984ab08ba116c33e85d50e0618e42f58329060e118415a8103020e041408083d10dfe1a7c32f811107e60e1c1c483df0e021bcc37b82c30022098401b855d015213240418044856b02b431c8353037211642448703060e05fc055867d0652066405785eb0162175425580a106ba070c15a85270b86168424e84270d121bfc1f983730d4e1c041c286f304c20b0429246a786a606e422c84890e0602bc2f582c308f21132344c0a10a4e162405785eb016217541ac81bf04c6100429283730586115438042b5815619f41948199015e17ac05885d509560d640df80a10296050c0a681470d3e1b8c38086d10ce21bfc131868908aa055421384310df6127437e82b50b191a261b9838b05d61bcc2c382c1099519c61ae81c3070e0fca230c3530372116424480ab015a024c22e845b0c721c0c0bf867d0652066405885d509560d740e183c907de1bfc1e6810704c6197c05785eb01621754055867d0142070c0d880f901fa00c404e86e301821a7c007814b0147012426480a2813b050c385809c88bb02ac056846108ba19c222dc0ab015a116c330c6610d0504a611b8b83044a071409481e28cb30a8c38c465787b20352014c1c3037202b405880288c3707cc0fb81f9053a0e3a307c60f127e0a0c508460f85020a1449c428f89461cb4253415582aa104c22b428d851a0a3c06a4585827e0a2a2bac617024e0d842a3c3b5080d14fe1128265044d147e03c811a8a330a0c0e9852f1632142a28ac2370441142e141827a89f30e642b544d9874e089a1c8c20506da0e4205bc0e1016d12e61fa843e87cb127c1f244b787322d1a139c28104e62dba25ac39f0b0912ce140876a892702c4055824f007d124626a8428887b05fc241440b82ee05ec28540eb85c209f2073c0e7036e03aa200c10704c60baa02fc14d058601bc02f804887e300d40ca809c829f053c08480d687cf053422443d985960b140fa43cb85020e3e13c8273964e074a0e2c24f0445043608681c504e607ca134c26907d90c36186848886bf11bc23a83f709150d261f3810d07e50d060f981f700270cac00942c796d6120a139c27307e10a2e07b80c684db0c4406a4259866a129210bc1fd03a1067e19a819e84070e2c06e4013858e004a0e4c235040603520e3cb2704f5071613483df021a0fc20e0c27307d906ee24f8436836b08ac10b41b3875208920d5c33d067e0d0422e818f167d05b60ac8518829305241ff844882d70ccc0ce8435094505a61c1836882cb0f641f7414587e60fbc098c489074a04be27a848a8257102c0c18369074a1222087c02f0056043c0274013802609b2094c01304b10356009835e816b05ac0d5816c80c704c40da812e804b0a8c0f74013802612d425981bb03660094168816308dd009600980630f4a009405a86570f3a09f458c8b0b07321eb459882530e9902d600980b507ee1ebc3d281b3037607040e283490f5a0e641b08b1f04f60a143ac40b580c6004c1d484b5096606ec0d98b14804b018c00983a9038d004e031812906ce004c5ba851f0a7d004e3d687b50736136c1b084c3163e04ac06a8013004a12dc25a83e90776051413f841f023e05a425c84b70f521e1c05a838e828b03540128013077606ec0d981650f4a1ed425981c501ca09ec35a82d10c1d04ee1688241044d04ae3d780d5002611e43da40d58f6a0e6c2b887a502521ec41fa87b501aa11e43dc845b08ba0e6c25b84b304fa0a742ba40d581aa0a7409d87b509b21e941cd854681ab04a43d8813b07ea1ebc3da84d90f5a1e941cd84b9096e12d425981c5038206ec0d9843d026a03543d483e90e4e136c1b08511163e072408c840104f5035625b8169097207140e0838f01aa12dc25c8169071e1ec4259843d02520fd409d87af0f6a13643d681bb036605943d2839b00c612d40e281c101820394095828b0c3608743538659079a2c74393413b8f6a1eb42498491037606cc3d88165097212d40e28707079a))) (q (q (ReplayFast.packedGroup 6 0x1a4c03080710126028c0548527020a041c32e81a50d2102a61ac80ab0296051c32e866b082605b2051c359037e02ac2e185b50932109c22983fb081e02a2038c359069606fc0d8842d08aa0a3c2294061815602b40c4818f0cde030404940178156027403a80b10b9e05cc1c38045037e028405681b900e219740078105029603cc04980a30d2212c413180d7031219bc060869306ee005c030804b00a6135c3358b49089a0fec0994017815602b40dc81c3002a005c076846c81af052c082800f0302035c1178110814702c405585cf01420d740e183ef07b6059434580410cca0974254818b0e5e028a079c387029602c405580750b9e0414007817301420d740e184ab031e035c29381810106170c117804b0676098c24d869107920fba038c0ab013a01d405885cf070e011405080ad03720d4c07980710342050c0a681470cde1a4c33586710d22098c06080930282109c218868f064212642e084cb07a20546208848a828302ac05680750182024c05885cf04c605cc1ac81bf01420b5422a815107a21a54237837307f61f7c24185b10b66131c2658495080103061ac834b037e06c42178455051e0542038c09d00ea02ac02280ad00e2062c0c4818f0cca19bc04980c104060b4c0df81b102810b4e24f87b28407070c0d880f882cb0d740e183dd07dd01c604e807501e602c405585cf008a028405681b906ba0d4c0e180710202041c332869102ca0fbc0d283c907be0f74343868b01260d7c13083250912126c1e8858c8153120c34a4071813a01d405580710cd60e1c05885cf014203cc0b9842909aa0604117819f0d0e069434881b906a6080c245841904761a32038c0a1013a01d40798173085213541c38053015201c211dc055001a01c2101c09d00ea02ac05681b903861a540ebc3bb01ca11b20d2c35d03860e241f9419f802209840c6c0710223020c02540f3815612c425786910ce21a4a054c09d015601d41c380b1001a173a04ec387037e02c405580a1015a06e41a981c30c0e172c0c680a90ca6122c04e8411081e189c325816f028e015c15e873101ae184c338864f020e10a426a80710022080c32240d7801e04142488070813b0d4c0dc80ad0152194c244848b07ee02ac303818d070e0d740e18651029a0b0c08883f30c9e0694233809d02de189c20b8368813b02b405885cb020e0b0c0a684af07f602ac303834b014206c4293851b0b42142422683e706ea0ddc21386450c26129c0eb809d006a00dc310819f0c9102761e480ab015a181c050809d01e618ac06b862083af02b4055860706b20d7419383230c9219340f8820e81af06fc0e180d6834b02b40e1835d0152194c1c38651029a0b0c08883f30c9e0d4c0dc848909160fdc23a83a502e31eac1f487a6822302b432884af06a606e4244848b07f602ac303818d0162172c050835d03860dcc396844d07de168432781070a4e05c4072861881eb0d2c0d884670a2e0a3a054c0ab015a181c0c680b10b960e1c1ae847702ea02a4328814d0586069423781d706e603d40818101020e1864310864f07ba044207ac47708de0b0c0a684ad015a02c42e580ab0c0e0d2c05081b10a4e146c2d0854b0b1214242258427094e0f2422e8b370c9e0f6c1ee86490c420c9c01b8245001603d20ebc477029a0b0c0d2846f095a02b405885cb069602841ae81c303620fcc327810704c6149c0c085a1045e13b40eb844b166e109c1e484a683af11dc23780ad03860d741f9864f06ea19142da85a10162172c13182c3029a12b40558607008a02841dc83ad0ae6075c241834307fa0ffc04c84db01c601b42728b0c83af0b0c1ac834b015a0d741a981b108fe0c041f3864b084e075c253823b041a093426c41a5895a02b405885cb0156181c022834b01420d740e181b1034a128c049832905a60dcc1f9864f020e0fa452142d3815602b43038329095a02c42e580a105a6193c08382630a4e14942d0847f08990b4e05580ad0c0e0ca425680b10b9602841ae81c307de0f2424d85bd0b82170c5a48527089a040423f862109960f7c12e8648834b12b405680b10b96011405580a106ba109c0d28373089616542d085b70a4e040c08081070c321884327811107ba0f2424b8092834b109c02284ad015a02c42e580a106ba070c1f987d70c9e041c1bb83bb0a4e184c30c85a1089205241fd81530c4d02a60ba84ad08ee02ac0568607031a02c42e58387008a0d640df80a106ba070c054846f012606941f9845508ae1f5c327842707f60fa408384970b76170c2d685270906051c18086270826192a0d2c045015a02c42e587410022003c322838b0c2504e60078740815311dc1ac834b037e06c405484a70946114c1d283f708e502a605580af027101161a580ab036202bc22c8045094602a409cc42f085a01aa054c04506a606e422c8489015602b4054813900f601e422f860c827311641a581b10946109c25280b1015a11f409c82d3034a01dc2e4826304ba18ec1ed863285a70574161814d06a606e422c848908c212b416d82d301620284056835d03860ad426583730b3e0fcc224847b0a4a116c03b85c9020e18ea22dc0b101561734083867e82730d4c0dc8459091211840ae834b03621294251842708b604e223ec0ab015a1a0403b863c88c302ac056866088b702c405681a500ee) (ReplayFast.packedGroup 6 0x11405681b906ba0d4c0e184b1095612b4399867f01261a0c1f980f50915022e0558035015a17ec00b815d06b206fc15e82b9058219e433d867300e2024c020845b0032022c22a845702aa10c420786670cda11840bc8053028e064c052408b8082116c055867f00da02c42e681c303620dcc1c5865b001e052c02584d7045e14142c380d305d602f41e483cd01f2198a00cc0ab0162173405685fb06ba0d4c00a8019098a19d2020c35d03860102036c0ab016217341ae81c304c6098433f867300830e141f94037802e02ac05680350bf60bfc05885cd02ba02841ae81c3099614841a185b31672137427780370cfe0fcc33883850cb619cc082814b033d00de00b80ab015a00d42fd82ff016217340ae804503720d741a98107006e0fec245846107720eec33a846d008219e402f8667028e141c0cf8015098a19ca02fc1bf037204ca020c0ab015a17ec0dc81c300aa03b40454037815602c42e680ad0bf606e41a9843d0d06122c20784110cf2199c0a3823a806b005c0ae80b10156028405681b906a601dc18f85c9006a024c25580370c76098c02f848909160d7c1fd83a9008211f420784110c6a188c17c82bd00ae14843b0856505be0a22020c0ad002e01dc01b863b063e02ac01a809309560d4c0dc805f09160fec244835f075205740a682c306c601b4020817080db110405880ad0b9218ec13180a106ba0d4c1b9838d089a167c26582fb05f218c4574863480bf010405880ad002e01dc2e480370c76098c08380ab006a024c255805f063e057402280a108c211bc17e87d907d21f5c036847d029a0b0c29284cb0902167c226406d816202b42e487410022003c317838b0c21010605880ad002e01dc2e480370c76098c08380ab006a024c255805f063e05740228359037e02840dc83530792126c2df85c1098e0bac1b980610912118417e84cb058611f4020845680c306e41a983a506bd01061fd85bb0b5a170405080ad05fa120c2658179057a188c2098634806f02ac0568035012612ac02f80b1002e01dc2e4831f02ba01141ae81c307de0fcc1e48373010a126c230846f0b7a17042e182fd169200dc23e86710272184201bc0b1015a1724050814d05861134265848104ba149c319810107be187a01ac05f016202b400b80770b920c7c0228359037e02ac050835d038600dc31d83ef07e605941ed83d7010a187c319804100da1184080803504ba1d54256849f0e5a1d4c229875108fa11142238b80806f005c05580af006e025c030847c812f02c405680770b92187c13184b1063e057405082c3012e06a427b83f0812f02b40dc835305fa18fc04e8488806f017c00b8077069602b40d88037094e1294213809708fa026c17e863f013b119c036409b802e0574161814d016202b403b85c904c6041c258805f063e02840dc835303861494265859f08920fec24580e502f9025e05580af00c30304038806a806f02c405680770b92098c258831f02ba02841e483e107c618cc01b806d00c211f4038863705720afa030c2c300c101b605681b906a60bf417c863f0c6a0c142454061816202b42e48263020e12c41ac80a106ba132c0d485870a920bac122837306ea07a4107862e80bf02c4056801700ee17240ae80ab0346066404b81950322024c30f862902ca030431d847d04c6003402f4017815602b400b867d00da1bfc0308199032a024c0b286c080c302b400b8639015619f41ae81c300da1bfc1f783f3010a0a440bf8307079202bc2f580610e020b0c0a6809d0162175402280a10136024c194849b0b82170c265852704ba040437b83df0d81026e1ae81c307de02c42ea80ab0cfa02840b283db0d821bdc080832704ba149204cc6b7089902160dc8353026101b605780170bd6018438082c3029a0274056863901621754055867d014206e41a981c3020e098c04d82910912122c042806d02f603943594085815e17ac05885d5015619f40568199012e06540c8809300be1b0437180f5001e053c34f406d8132098c083852503020214276806c8133041c04c409b820e0b0c0a6817f014e026604d8099030208bc276815e814f05fc1838263020e0b0c0a685250686025c26e80e30106029a030c09d002e02bc2f580ad0c7202c42ea80ab0cfa01141ac81bf014206e41a980d700c2052c0a181470d3e1b8c368867101821bfc0498263065202a4245845302da0a4421386f3060e0b0432340a9815e17ac0568639015619f405083fb0826104437d829106060af4163409d802e02ac33e8045015a06e41ae8353038612c425584ad0e661bfc049829108ce04bc1f94061802e03cc06b8061015e17ac056863901621754055867d008a0d640df80a103720d4c0e181810a3a08bc27680a30b5a1bcc054869f001e0fac37d809d0916115c14883850dfe098c1dd804b0d6603b600a80ec8153005c07980d700c2011405440f3815619f405681990322024c06086e281af02b400b8639015619f40dc835302ee05fc3688151052102a605785eb015a18e405885d5015619f41ac80a10302147427685ad01461bcc0b6809d0df60af402a806c814713b411782c1033d02761fd840f05220c1c24140618162175408281070d3e19c437f4017808a02c405580a1015a0e1c04e807502e6173c00b8339067e0cf415e82b905820b0c346868f0d0e)) (q (ReplayFast.packedGroup 6 0x8a403dc05d0c2e020406f802e80e70e641ea4071873217b2036c39d0dd100e6188803880c308040e4403584ca00d202fc3a50f21015e1ce81b480370b0c00d405381b606f406c404b874a0f92023c3f9167901161fc81ba80830b3c039403985260d5411f403783aa08a4112857f119100d61a7835504ce078c0f0836f052900ce17a834505e500c609f80c68037053422540198246130413c40178886033c1be400f801e1dd200ac0330e9100461b5844f0719003e1ac81bf016202ac05080ad03720d4c0578045002e003c03d80790bb2171400886090962041c131801900360f2400a809300c2063c244849b0c1a16ec2df85b705fa05d42d684c70352120c17582c307f60dcc22b860a802b006c1e48019015a005c007807b016202ac03c85c50022182413184b1014206e41a98031002a10042c384cb05fa0be430686030912122c2338304802b005c007807b00f200c400d8019015a02c405585c50022182413184b1008a0d640df80a103720d4c1b98015084e127c244860d05fa05d41dd85210a4611b42d68b4909060fec22b860b06ee05242f881530bed00561b98031015a02c405585c504c6041c25880af0bb20d640df84550c1605341ba85fd002a02b405880ab0b8a02bc00685d8802b02b405880ab0b8a02bc2ec80a106ba0d4c03784eb09aa1324291804b05f60be400a85ff098a180a00dc01b015a005c007807b015601e41a981b90916183400886090386075a018c0ad015602bc2ec82b905861814038860a803700640568017001e01ec05880ab00f21714008860904c6041c25880af0bb2011405083fb0036183417e8175090616cc26582bd05720b0c30186050c16104c03885f70126051c0d5401b87f600640568017001e01ec05880ab00f21714008860904c612c405785d90142006c20884190c16180c0a682c305f2148c5a4844d06e605c200dc3530372122400c80ad002e003c03d80b1015601e42e280110c12041c25880af0bb20114050835d038606c42fb816f028e00d4049835f031e0ea40c08527045e170c24d83cd0bea03f401880e3002a08f407485ff003611b201ac0ad015617dc1a981b909120fdc05885c504c602bc2ec834b014206c42538467084e0da4182840d0c06182c17c8057056a0fa43b44019802e003c03d80ad015601e405785d9069606e41a981b106320c7416c82d70c0a024c00c84a7094a10d421987c70bf20ea41b484730916105420b86030bee015c08b875a803302b400b800f00f201ec05581b906a600640ba816f0c1a17dc245841702550066007801700f601e405580ad063a024c18d860107c617d40c583c9015e176418c860500e2182c0a680b10b8a00443048263020e01140508b3706ea17f40f8808b02d61f14063800b0f25004600b800f00f201ec05580ad06ba070c1f78011063a0c6c04983db0c01004600b800f00f601e401a8019015602b41ae81c307de0fcc042860d02ea0bf425683730162171405785d9008a0d640df80a10996148c2d9853b09060fec01b85fd002207fc0e580390c16114c3a0849f08dd00e61fd80ab015a0d641a983fd0536180a01bc3fb015602b41ae81c307de0fcc042860d037e06e4020860b07fe04cc2fb4035815602bc05685d905820b0c2fe80410c15006600780ab002e01ec03c80ad06ba070c1f783f3010a18340ba84ad079202c42e280af0bb20114050833b04ba098430085fd00da0f7c02080930bea182c0c78101029a290a007c017008a02c405580a1015a06e41ae83530386057401a85fb0b9a025c01b847d029a003c19d826304ba19fc33b83ef00da0f7c0a283c90126198c2308197020205fc521400f802e057401b847d0586053404b80ab015a00d42fd82ff0162173402280a106ba070c00c8093063a132c1a185c109ba13bc01c83ef0792126c0d1819f00be19cc00781a50cb500e600b815d006e11f416180a1015602b401a85fb05fe025c00c8093063a027200cc01702ba00dc23e82c3029a025c05580ad006a17ec17f80b10b9a02841ae81c300a60d0c00c83ef0131006604b801702ba00dc23e82c3015602b401a85fb05fe0284029834309de1374265859f029a02c42e6835d0386026c33b80a307e605941b980850cc61134230810100720ff40cf80470cf2006433940a3815600d404b801702ba00dc23e82c3015a17ec17f80a100a602761a1814d016202642e6409b812e005c0ae803708fa0b0c05580ad006a17ec17f80a100a60d0c0a680b10b9a01b404cc45b001a017e27784dd0319014e00b803708fa02ac05680350bf60bfc0ae81b906a6070c18c82d905ae0c6c33d867700da19fc02f80530132022c24481d708c1022e24f808a813302ac0f8824d0ce60dd43e4408b86b20d2c1594053858602ac05685fb069606e41a981b1094e129421384330f8e0ea423983690916105c1fd84150cce0f9c33c805316c1017e01a80ab002e0c6c33b806d08b60c6433d815d006e11f4161814d0162173405685fb069606e41ae835303620dcc02f84a7094a109c219844b0b3e028c33981f104ae0ea428b848b08e5017e1b980350156005c0ae803708fa0b0c0a680ad0bf60bfc022808508c205fc04c83fb07fe017c333406d86ba070c1ed83ee806f025c0558035002e02b4036808b006e0c6418e867b00e2024a04bc0ab006a) (ReplayFast.packedGroup 6 0x21940428804806f008c1b1822304a6090411282d1006e0dac1b7804f0e560244002885310aa01c403980c9019a03bc061882a8123001442a8b13163207ac13e404f806e008c1b1822304a60dac112804f000a0d8c111822505a2094c03d81fb02ca0a0c1b1822304a6009c404803b00e2032406680c30ff501ee433839901360a0c403404f85a20014411839916360a0c3fc403780460d8c111822505a2094c01b804f049200141b1822304820894168836500f60e64589871716362c64273827f04fa0a74151809106da07840fc820f059a002c04e807307d201c407783d3019212340618437106102761b2886902f220ba048c1991001013e002882510460e641a887f8806f0d8c11282d10446094c01b8091013a013c1cc809b05060014405404f90d607f4027409d82460a040d14091966a0e6404d82830502259203dc86b00f62022027c51912ed00661408018806f00dc2a880458396183a01bca2d10460a040fe816480472394027836f06c6008c01b8901009e0d8c0118229006e232c1b588f7122a07ec266852b0a6614c42b184c30a220d8402281210fca033c0cb404f814a0d8c0118237000a1fb2011c223004e09ac027810f036e008a022c0b9023203240668135018a235201bc233045205341b7809d11c60dac01b80910a66144400588e111560a0c090869d02321b8446a403786ca0d8c454857705060a74151803711a6127c022840d08d502761b788e306d60244298809d06c10246266809103a90536114821d05a20dbc0c2814d11c60dac0c588b3099a14bc5758b1909f209f445a82a3009622e20c2c8a90316231a0a6c36f029a23cc0c288ae829b0dac0c588b3117605342664185824222f4482802d82c20f3a013c02d005606140134175850605d20d4c161073603fa0d2c16107362c1a0d1c27b163610942a683b5097506861ce84da833f0a0c0e9419985060a1442b41978d5206561d8837a83270334067882c83230e6453a404b86d60d8c24f83490095063e0648696831b08dc1b8407b850a0894168827b0a9a137c584812700f5062e141809986c602620c4c28505be0e7458d4091850622ca013c091004e0622011c091004606261878224830314c458f817f8f76074a0bec22704460cac18582ee829b0e6c294410785be041a07cc39d11cd03d623c846281e703d407980f8814b053405240c1846603020bdc39904561ca20bcc13f087505be58484f8806f0d8c01b88cf0a620e641b041498172035e2b484fe814b029406b88c302921d3c48c8363020a23dc4878123014603d41cc8916829305243a88363020a244c051809b073224720abc4c30a2205ba0a4c8c303960dc40a4836302ae14cc29785310136130c2b785750e8e028c0bc415786c607540ab8229024e088c126809b02f30e6445a41178afe08ac29981170d39055e1b181d503a608a40fc822504460b44126824716da14042c780b9080a032422080c302ae0e5206bc0d711d105d60fd8165838e074a06bc0d711dd045e288816481af052447280a511860d8c0ba80d70136045c06281350232143c0bbc531163e022e0ea808b04f5045e06480f30d39035e45680db022e0e6406b82a311f6057447e41758246049c456417385be08620b8c5010a1e05be0b280b88033048c13c80190a9a2c2457580bb077e07520b2c0c91676046208bc57704f2045c2a6414585be051413d415f873a14a435840db86c214c406d415d86ca04fc24f8047018a10e4154838102b2115a06dc36301b60d42052c0a5029b053404b8918829b0a0414388b082970e64476413983fa074a052c0a5027205340ae814b02be05940b6c399025d05ae09981f482cb0414488415f82ca057c0828913020a03d409188f482cb002c485415f8742002c483415d80061f9a0a6c0a5029a057448b891911620e6409380f482bb23b41cc809a82ab082415381f4829b232c0a6809a81b70b4406d414d8732233a09cc14d11b604e404d415386120c44112413987322372052c0a502a604e414080030fe1054e46f828111b50296052814882a30b7c285414d820a23620a5c105121d05163e8854c814b05141b180a502960934113822306821d441438746829724341408908814b05140a580a5053a053412681f6829f048c573414d80061fba052c363014a0d8c0a7814d1219053e4728363049a089c0f982d103f209ca0a6c24d044e088c1688229165209da0a5c3630e96028c46b4145801605120a4c10511cd04ee09d8276828b00143f4412f86c214c4099812e82870d0411341418a6604ba09cc0030fe904ce14e857c82630e7435e412f932e074a095c299069a0a5a08bc1271612158430b83bf15e904461de857e820f1c8410c4105873a08ac2f4410181ea03b407cc1d50a6614bc261856f0a8e02ea076c3b7076602ec076840681eb2c2c26d85e90ade130c20383bf017503ce1db83b301762bd4076c56f09fd03a616e83a31635039606681fb09f5038e202829d026a110421d40db965e089206cc135091a10fa06bc39b11fd034e0b082e11621030611c80d481530bbc00740a782c20b8459040a58e9e2424051c24d014307cc0fb82230026089a04ec39b11e1026e1b180928133088c113822905a22caa04bc281050622da049cb1b0bd2022e16882290449021614381271616136c2f484e10986)))) (q (q (q (ReplayFast.packedGroup 6 0x23e010801f14c102361418b66810b0b7c1b08aef163e008e0f6855a80430084115839d0046069c005815f13e22a2451c812106d6045c1438a8c8047008c010822b073a2bcc16f895480df0b7c2bc82810ca90086010801f13de048c0c28952804f04940c24021803e008401340598dc205e2013c027003e29f2013c01f004e0a0c02c81fb03a614c44f7812100f6039451b4059803e29fa013c01f12a5008e4bf8023004e026449682870209009e00f80991395008e02c80270045016600f89a0804f0e7411581a68047007c011802702be2492011c9cf06d62732010c36b1505007e00f89f1003e294c037801f004601641fd812312aa018c4d18083001628e403d84d301ce03840108b5f0c2a0ecc04681870d5d016602c806f003e2a341b78a6312aa08b4070812116b6133202cc06f003e008c04283fb02462a2402c836d01ce04ac031895501c20a1c3564085803e04f4546406f8046007c44a405995120db4531402793a60dac4eb401f803e009c4f4401f804e25340118027003e29341b7888f14b2049c1428059161a138c0244059804e266a024c58f0a02021200fc027003e0dac4a6828314b204044f4401f804e0d8c047894d050629540fd81d30a5614b4299852f0a6a158c26884e5163200240058005014a0a7c4cd8083161a0164285814705a201bc11284eb045213242748021003e040c024826306f602cc06840a5827607ba047c0270046223a01dc253012100e60708616804f00e41b6836b004e008c44389f713d608b401d828103aa002429888c306c2094c1cc89f4810f0b840b0839b097a03d201cc039004e021c49b89eb06de018c005836f13ee049414289df0012230c4bf8b0d033213842878b130232065c4fa4087804e008c443403983960dc4013808f13e607ec011822d099a14bc2988b1906c20e6c49b83fb0396084c0f48363050615dc28582a105a2089429f8039047e0bdc1a68315062e0834321870d0106021c0a68482811f009c04781fb004621f4052828315e213e2052c023111621f40c58253001221c2047c023014a229401d82811102036c0048399011d02961b58888811f228c1298876804f009c01180a509a6067c1b78063031e039c0d58199050a226c04180e1005a008430a8b5f15360ecc046808f090e1aba0d5c18f001221fc455895b01c2166c5af800b026a0e644a0828b12b1067e0058023004e02940d5812100122c7c29884e3033e0fec142865900c604ac586805d04f622744468873112201dc018818b007a19a20cfc1b511360dac0cf41b582422c3414188e3146603842d38b5f026a0a2c027419f912e22440fd819e83572c7c298887f129e06ac4ad82810dd506ae1b5895702eb08b426640a580461404052836f06da063c0ba80bb017203340708896831f048c090895a814b002c01180a5024205d2052c361004621fc4a0894f02e2048c4ad836b12ae00240fd822d073222ac052818f12b1066658f836304f609e4168822503ba07640c6c1eb0da505d62808171017603b6070888c804f008c013836f00c6249409080e7110626a4070828516be1ab407681dd0d5505362d5855905c9009e011802706d6018c0958175133a0484141888301ce05320bac02706d624cc04c8928829b0384356402786c6009c11282d1029a26940ba899c829b0d8c0138223004624bc43d892901c208b425b89310012094c4534027804608a44928121134a220c4ce828303f603845ae402380460dbc1b6802680ff01fc279850e804f00240f4818d004d008e0a6802314c505360a680230ef9065e09a828a829b05340f48009004e08a4011877113e2048c0cb853102e205920cbc1d5042e0a1c4024195898605e2080c12702010616143810082f3048405c416580161d920a6c14d00461dfa0a6c1e90012009c0a682290046298c0fd84cd0a620d8441d80cf01490536011813d86d62a2201bc39b0ddd008e0f480370045044e2b7815b01e70b442a98406818301e402e4023804602760028834806f08dc0048036810b0a142ba407b824205c2027c39914cd0136089808480970e644bb402383d20024011404585c20e6c58d4023804e008c1b18045009e0dac025809d044e062c03d82d104520744297853116320d8413e82a305a208a40e8852f163209f414e836b07360e644ba80a5019a01341748a98814b07442958563032a160a04ec04b06d608a41208251013a01ee0fe81fb00f502760e8852b15d614d40f78025053a002c2b5804d86ca0e640148a97009a28f2048c39914ad012e1198253012208a40e8852f16322bac1b1822705a215ac13e82a3000a0e6c422804b108502461b581fd03f620f2027c045004e08a4011804f000a024404c886b073217a4141880a81330a0409180f281232cd4426839916ed013e00282530076062c4054045804e08a4011804506d6024402781d10a620d841cc871e8123094c0c58936809f07f40fd8820809b03042288178808b008c0228005104a208c140839901b61fe2022c253008a026201dc2810131009e0118037009e0dac00283630446002c416802700760134042c0c3018e04f406e404f806e008c027800506c6088c12980270076219440f8863010a2124091839916ae15ac09a8b09018e2184402882d019a2de2042c36d10a1013e3bf800506c6088c12988630732) (ReplayFast.packedGroup 6 0x24c41d483670222009c13f8281135202cc49780db02da113c20d818309120c340d340b384fe0d9c1cb802707d213e408184db0af6055c08f80b30786108a082c923020a07241408027036a0b740e281c305a204444d4895f039e24bc0688011089e071c0f883351699073e1158397168e066408180b302ad07260da82dd038a08ac0f981f903a214c40bf41c7850209fc1b380271352257c497844f040e106c2348485001e03520e2c93103870e944af41b584560e5c0da8241042a14f42a08aeb163207443cb827c836b07cc0fb81f9053a06d206dc3670022113c0f880db086d0046227801107260454392409785c2025a088c111073227c40468936822304440e589f500530e9c014410f8626043a0dbc3a9044d069e18a822082fb24940be824d049e045c4608001102504f600088e6822327c4088813c83370e94196411193e20a0c08889ee831713c4571418992b21d5c051417d8506186a0b8c3a90f2105b6227842082cb05f40fb413d927a0e74115835705be2482095c2e304310406001883a813f108420e8485052501b60038916807b00f40d38b54808301b41ce8a7c80630104018803d16aa0cdc04f406d8ad62bac0368a7c81470e9c051409b88ee026a036c22b03a2168c036409b823e108a04bc1610bdd009e00d8027012e2542013c01b012e267c00d8027012e293a013c09b012e006c095802701320402013c0970036009c0c440f5824a285a04dc09700360d8c04d812b024229c4141813d02ee28d428080f4829b000441b412b8036025c4f6409b81360e74115812b012e006c538412b85060b7c576409b803629bc04bc097129a026c04b812b136626d41b187790146045c4db412b812e026c09589b4807b2d54020803d0061051e15881ae8137051c14180970c36045c04d8151049a23ec000884a8137026c04b8a50828f025c529412b873a023204bc097124a025c0a3814d027604ac2618179024205c4065880e829b025c4d14111873a04420a3c14702be051c04b811706c61dcc4c380a31319051e04b898881fb0e74115814c81eb03340bc409b873a0a0c0b24097831a03d40c581b7126e02641b181cb0052256449b80971282026c4ab836b12b5026e1cc8363039600a40a8837302da0dc408180c901860314077819b00e603f412081c30141025e0a88147019a026c04b41b792aa062e07a81b7031606ee09d851109861394141812100f302ec08d805d00f20f120c5c18b049a045c4fa41b781ea06dc1b181cb005227c4545839900b228e20d3c1a7006106de07a8151000e23a207ac95314fa03d451b818513dd03d6141861b000e023407a825501f1010609f82b100822d4a0dac27d164e07420a3c007028d025e0b68007012d06ae0008822834f04fc1588b530496027c020c0c5008201aa09dc2830275068e2b1837a81e303c4039419f83ee0904036419d8b461c7202bc7d300ad06661d084da82e305c44c94197873a03d20cac0cf02f103961ce80e4831b0e743424189959e0dac5654059824201620c3c121073201620c0c2df0742060203fc07f02390616095807a830305fc58f858b15dd05fe1d0836082d70b8458d416584560b7c0b9853d0a822bac58c86cb039d05461b1806e822308ac088409b8732040c04d404d835e095407b828b0d2e01345a541118e6a0a74088414d82e61a8c29e81f90e79051e45b836b1165050e27c857d15d62dc209ec36302ee05c2037c49300dd04ee2aa853302fd04ae1418180822f0e64046c283011a07e40b54069835e03dc145825500d1040e13f84f90af6157c58483e900e20de405c81cd0882047c08183c08227058453d410388ee107a014c24d0146088c1a9835d005208fa080ca7706d629ca047c363011d036e21d819d04b1034610480bd854a07d2047c1530cad01be0e2824f0285007e1ce801e80b714bc58c815080430a1413d401f845601ba00dc0210036029400f401b8036266a010c01b14a5007e00d801f14a1006e010801b13e1008600d801f004202944f740218042006c00f805b130d0086010808e80b70e7400d80bd12420d4402d82dd132102f61b7898e80430084052c39d0109008600d80211305016e092828506ca0d8c585835102262c0200dc0a500362554091801f14fa0e740b2805989b62d5c26180588037029400f801b00b606240918285014e0fec54380490346138c58f805d0cb201e45428b0100160e6451b815d1501016e00d80a50246007c4a9839d05be021c1b08b5715de2c7c09a82430ab60a74151895d12be011c4ac401b80360db400f892513420e7402d89a513260334044c19509b5016e00f80a500360db449289a1050a0fec03d8b1f0cb209ec16e89a5135a26ac0ae8031134e03bc12180728037008405e80a50042007c00d894f050a01ec58f827b05be298200dc0a507f60dc4091802112520a1403d80630256138c58f805d0cb209e413d82ff031a01ec271805d00b60dcc1bf83830db6031400d81350b2e169c2058b3901c20222052c0a501a20dbc0058a3e81a3029401080bd801628ca052c10101a20dbc05e80a5073a036a068c021020202f4052839d01a10406080836f12b50406010894e81eb0e6454040e58732291206dc12109b62d5c261813502f21b7c51f40d18242136c5ab84c3026a05e436f8a32814b007c047836f1505)) (q (ReplayFast.packedGroup 6 0x4d408f81190a1e14c403b80190f9613340ba822900561d0a03bc0050e7501d600d8114801b1e8c006801500321e6200ac13100590036006875f0e6e00043a38493015100360dc81bf025a0d4c1ac82950f4602c4055800d0ef61e0409282850ba219a40548493002900363d1800d024a04843c5405585a2037a006c1b9037e04b41a98359052a02c405680af00ea0a0c14287bf0e7e01542ed800d0b8d01561a580b1015602b41a980af00aa020c2f0874500ee097c17685e680eb02ac05686250cd201dc03a8b2082630adc1d480a8805b0d2c016411582e202a61a581b906a606c4054402b816202b401540a982c602a2084c2d102b6003a06fc163001d02ce0628109018d026628f827a8117022c04c82df05c22b0204ccac305c62aea045c9c3137e0b744de4081810226444c482dd130d020651182e305c2286a03dcb4f05dd01e618482c50656035202dca3b019e209a02bc0c9029101160f281e3058a09b201dc23703c500be2c785748053000c42d401d875213d200cc0190052249c1418011136200744d9802f007626e41518b228077009c02f89b70486015a014c079003200a401d805b003a00bc013892b125e24d415180df008a0a04498819b1265016e02d807980320074014803b0506057c4e882a304f2155400589990132261a02dc03b0052007400c802f125624d4151804512621cb4499839d16e501161d0824306c215f429c870f039a174a01dc027005e017c3c88019003a00a401d8283072e04c201dc92b02f624c200ec011003200744d88927050600bc1d4804513720a8c1c781fd1021007601d801912fe00bc1d4801d050601ea01dc03b0032264a01dc00b00530064040401d8032004408a89508033007400c805b05060514528401d805e0ea402d80b30032007400480290076238202dc019129900760088a4f0033007400c8041800a205a00ec019002227b200cc13b00f20064141802f00820074151814300b61b3a00ec0190242022c141801c8287009c1cb81418f222a12020c12109b61444020401d8aee09e41c7854d03fa137c00e413b803201e4008813a81170a0c28084ff09c62c7c57d805d0a3e142a03cc01902420a0c01783a902ee022c280850f09ca01e200cc141005e00641d48953072e0212074c3a10109037e0fd82a3071d006649b802f004e0064196895a8033050406f82a30031037e01780270f222572022c0270f2100be022802f00222724002881480f705dc03d402f81be00bc1cb8143050604c206fc045010300444cf402f805e050c141804501d22682017c143073600a200ec229024202ec02e80df003a020401787e2828705040228115800a1fda082c393022a0fba07fc2a304f1011602280ff000a2112045c5330aaa022a020c041023503fe022801114f5011607f8045020a0e5c1d1839f0285041607f82e1020a25320a1c94d14a2295c05982530012238207fc39b0286059401380fe82cf0a8c25a40ff82c20b8407f809b12b905960a182e10a06256a0a1c28302d5011602281418022254204dc3f5163609fc5858afb0b52046c04d846282770a0c0a28a6e808b0a0c02241318ad615f457586ce825f0a8c07583a30ae1045e19984a08223040c47041058ae2142a081c001106503f61d08a8a81b70e844ac404987460122060c8c30002205a059c2830446089c11482d11652142a054c2ed001d02660908156812f2a1c1cf8a808127150c10d408d82460342024c2dd05e22d8a016c1b106a606e40b380a880530a0c0494011812e00a40168a53012e00b405980110222009c141808d008a036c1cc8ab706d205dc1fb8049156900a60e58028812f00b40598a5101fa294a020c4db09ca0a0c0608b1a805b010404c8011016604440908027039600a40818a3915160e645ab802d026e025a081c111016606ec008404182060264020811101660044090813102762a1451b851115cd040e08880b300220ac40cf8121004e29f41418117014e2a0402f8a868133040c00881110242055c04c81cb0052166454541038132040c53e40b3934605f405940d781ae05e2081c39d0222016400840b38166268a068c15709b502ce008815f134102660888185002300444a64097952205c4547403d849e07da008c955124a0044088802701fa00f409b8099006e025c1b4810512b60fdc0b2824f000e22ea04bc10312a500f64928011004e00f404b80b306d203441fb895e81a30344088410592e20fdc4b940b38022249401e80970166040e1d4895e8167249407e8952807b249407e8011004e00f41b4895302060fdc082897701662522082c0a3049a12cc30d410382ca09344bc82e103510046008895d0222009c1b483f501a302644ad40b3850202ca008c95d0022034406dc397025d03460888397124a05b4013828112a60624068895712b60ea41d380db16a903464ad80cd020500460828941002205b40a1803c81670444091801902ae0a740a0403d83062562008c1a707920a040b68011007a0eaa008c3c904fe0d9c088802707521e7c54180b314fe0344227841b08ce12145a682ab01aa081c00881f2834f0a0413f816d06ce0e5c013818315020ea454c82e102c2069c54a846308ee108c08f802c834f0e5c25e4183874e254a0b6c2df03690416082892312560e9c498816d02870e5c0a1416d874e) (ReplayFast.packedGroup 6 0x9a40f94035830e048400b802706de00d402b80cf15b5015e013836f00c604840ab85550b22005c01a80af06da015c08680c3050a1c64203829d03ea07640ed82108187068456c40af8242055c2aa801b159227140c18acc806b005c068812102ae164400b802706da006c01a89c513b2275401882850d8e277201ac017015e00d407240af8036054453a4035804e00d41b6801704d204840ab85910aaa0dbc031801b015e000448b890b02ea092c03b40578242031c061813500ad039600d801314e902be09081570b22155400b802706de018c1b6801b04d200d40578345068e092c14a8175159902be013836d04d204840ab85910aaa006c12d807702ea02ba068c02706de2a5205ec02706de24ca00bc0bd00ea009c1b6801702420dbc0ab85910062068453f8a8314fa160454240bd802e04840ab8591017a006c013836f14ee0db4539815914e2160453c40bd8036009c1b78a77024229ec23c8407050a29c200bc01b12a2009c1b7836d06ca0d8c00b8241017a0e744ab895b006225742218b0715de05140ad82d108ee11e4239895e819f0e7406840bd80ea254a00bc07512a6009c1b681f303f20dbc1ce803112ae256c3fe801712b9016e013836f00b6252c09180cf004e006c4a18075128a0e741b6894709b6130c05e40cf804e0dbc02d894b02460db44a3894909f22c2405ec0cf0ff5016e013836f00c604540b2802706da016c52483990265016e0b480bd03ee0a7451c871900b6155205ec12102d2009c1b68269017a039409d824b00ee1b641428a38817b0fa405e80e581ca04ca05ec121004e04ec1258077148e0a1402d85550b22008436382d1149602f40af4115822a05a600d8a3482cb009c1b78a3e822b04541ce813389b6016e013836d0986016c0bc411580ea28da085c1370039013e1ce8566804f0594085804f022a05f4013899d14c604cc0008854826709340ae8188821705a40b2801303120594013815d1339013e013804f022a05f40008850809f009c4ce8133009e042c0b2817b03020e6426d84c302660594013817701de01cc120801314c105de06180c9030904ce0138a33022a001c0be4131850a04c208ac0270036297c0b48115033e009c4ce80690302299a08ac115004e28ca08ac16902ca067c1ce86a50266067c08a8177073a009c0668089135d0456099819f022a069c0d48177073a136c2618027050a2de42be80cb053a04240fa41a9822a0dac01389c0834f05740cf41338266067c1ce802700361a94505419f82ca05440c4c02714c106160bc817682fb009c4714131873213e42be855f053a07d40fb81f9048204c438e417b804e2932027c0270036013c0bd8a0b141e01a440d8001118d05ee0bd804f022a0dac0bb802702d205f4526816500ea04840ab8555004e29a4530818385be00820bec02714cd05ee013899c82df055c2cc4133804e260a027c11506d605dc0138133026a013c50883990be627f2027c133022a0dac0bb8027009e0e6402c8aa2809f04d40138a4d0792009c3738afb009e2c2a0b4c02714c504ce1b28363022a03140b4813301920dac0bb802714d205bc5bc4133822a0dac013801b141628341cc81f50c1e04ca0bbc027129d05d61428099080e1b641dd80ba813313fc57d850109c60a1402ec09900b90596013801b14bd05761ce86a4822b009c532410b804e27aa009c1f306c607dc113801304450416082838c819f033c05c406b850a0572028c36d00d500fe021803f02160594028410b822a042a0b8c0f7008505b6070889882cb09c40f140f581ea0484091896c81eb03d449d416382460384581400d801a07d20afc22506c6079a0aec3c70c2d015602a81e6811f0814047415982ba017a0a2c1230805050e00387ea8277091c38841318b2601ca096c285024e1092094c0090fd502f611a82310496015405e802c823f002c41b411584ce09d401f40df8492088a047c36d03ea07cc04780de8213081441a40df86da003206bc237044903561ce8838803f29bc538899f14ee007c52f407983ee1c4403c400d86620032058c0350e2100be2a68b1f161200ba057c85d00ea218a054c3a9015101ae10284710de20554198824700d600b411a81de815b0db458b839102b20b2437840ab93da03844494079965a01e428a40a985ce0892051c97102422ab204fc003013d028600d8368813f027c40c8825024a1fe204fc09f109a049c3ff409f82460484405408f84ca082c0f14045875201ba006c00d008901e60068078810700340504077801a023a03ac00d014501ae006828c80c300340944013801a004a02ac00d00c100b600680d48057090c2eb401d8246052200ac283071d00360068794801f048406b400d801e003400d81150059003e00a800d03d20d641a580ab06a602bc159806b026a006c14a802b04821e8c00c800f0fb61efc15181e503f207bc29b8afb16320474084801c801f1e8c1a98359052a0d2c02a811d0d72056c3ae800f144e079a02ac1b90362143c58f8055003900ae00680ab016200fc03a800d03d202bc055835906960acc035802d026a005405483a9044e0b4400e85550a2200ac08c407580121d3a015c18f0f09007613e827b05461f6c142876e802b0054016802b003a02a2015c359001a006c1fb81e9069606fc05580af00ea0acc22a806b013e))) (q (q (ReplayFast.packedGroup 6 0x24dc0b082e1073e02f40c5807d01321f8205ec16105c207dc0f9829d03f203ac069854f026a13c4062807d019201c4444409980062212028c4710276014405e81550131005649b89f1002a27aa093c04113d9033e00980ce822f207400189e282270b7420486ed163503ee170816102cd035e1d1884481670e7402580638426037a025c06313e220ec06b808f15120004474804b151602cc4aa40d7831a298a059c0d7032902c608b80b103ed02a609080a8815f02cc06280af01f501fe0b082e300fd043e1d18a5c821709042eb403f802600fa056c3a30255026605680990e4a06f42294101803e10aa067c39d019d036e001881c803f007c08040c38026033a00fc01f019a043c06180ef0196036c1ce808881b70b7c00c8013129e033c1d080db02260414085895a821f000c419410785be033e0678b1a820b004c0cd40c3820a03bc08380cd12a6030c044839700260502082c0ef0229007e00f8104821305740654107803e03bc001885e820b000c41e40df8d4a032a014c96b002225a200fc00b01de032c07780df0052007c082808f14e1041600f8a7100222d0a07aca710022298a00fc01f011e004c082872d00be254453b828501e9007e00c8003003e299c52f83a102121a8a043c1f9010d00a60778029020e023c0058ac4820f00a400581068053002c00c8125011e00a2083c10f15750416001883f0742041441b401f8e5a041c00f81af0b720a740fc83cb00062102092c003109d04660018802822b000c42340bf8242022405f8b568227004c4ac805f12b9021e13f8086821f00640088ac481eb0b7c13d8b0f01e904361148714820f000c41a4105840a1a8a07aca4f14ee053c53c405d82420172079c14d11c90036009800c81e3033405b40ef8016039402280df8006050a00bc23701be005a072c003106d033e13f80ce819726844bf899b01960e74071c059124903765778b1f03da2d9206bc4c3033103460908118819f2be40f340cb901e000c4c940bd840a2d4a05cc39b14f502c619a84a08153058408d40a3891e2afa04fca4f0226267a04cc20506da0412043c01303c901e6553848f154101de070889480e729b45a2899c80c7040451c4061832602e202dc87301c2230a02bc8e3009b000441a404b809a08142dc4047800220e201dc02f137626d416e89b2805b0e7404b402782a60b2c0164021854616ba00dc013046e2cb401d801b04420f64100824f0496043c016401b8026018410f8078802f004c596803b1706054c16582510059004e013836d002e006c0098021143a054446680011041008604c802706da0dbc00b8013145628140928a25050a018c04f8a290732262c00d805705be041c35184250772076c36c40138036005c01089811406011c1cc80130d4a2802023c09f002e281a009c01b002609040a88017004e0084501809906de282403b88c48043005c4f8801b013e005c0108399073a06ac02340218132005c013836f004204944fb40218132005c02d801b013e005c013836f145a263c0c080211442279c0a880130096234202dcb0b15f6046c0ad856f16320a143638073080e016c23c8a2e8037027c04c8017004e0dbc00d8985142e28541cc8a1313fe021c1428b1301ea28645808b190ade056c02d409f8036027c00b89ec813f01d400b89ef002e25fc0ae801713e1026600b893680ef04c407889e080e70d9409282850be6038c38c406b93be000c40b4047802e233c0a88a1e802f011c00b801b149d011e02380171335011e00b802706de01cc0238a59073a294c16f828500d604b41df8106808f01cc1098017008d01ce00b894d00e6005c5288127004e0dbc031801706da01d409d8013049601dc02b8a5514ae0fa436c828514a501ce00b802706de2962023c963124e05744b0403996f21a6438c4035800220a2017c02f15660b8c555402f85be0b845574021873213e45ab855f026a031c06280ef019206740394017802e006c0178951005e008401a80cd008e048c00d81790a022c7c4cf809914e100be01a80470042048c0668149026e001c00180b9161213e42b5839d005e239c5408147150900be03a81510fe5008601a8021004e0db400188068043009c1b6802100062182010c047005e1c6414e8020805f0a140174021813e011c091802706da006c1b180990042060c0bc803905a2032c0518ac701ae2282051c02706da0d8c0fa81d9044a217a04fc02706da2692023c047004e0dbc1b68a92808f00d4013836f0036033402380bd0112271c1cc839d13b601d44e74047808e009c1b7800310c9012e12080f0808f0334013836f0036028c04f8135026e012c4b68ad301120e641cd8ad1008e2b52025c0cd0146009c1b7806306da07d402981f903b201c40258121011205e434d84fd075e068a025c02706de012c4bb86a501a1027e013836f001e012c04f8b568147009c1b7801b019e04dc01b800f12fa25b405882ad054e00b40258b570d4a028c11a80a88097009c1b7801b12da0e7402580d180ea25c2067c29d004e0dbc00d836506c6033c07a896d15a602240bc83990736140427f8ad115aa2c7c57d849f04fa0aec08d40cf804e0dbc158897b01120e641ce8adf00ea2b72061c137001d016e1b2836301e609ea01ac05b002f009c1b7818f02de005c01a8958815f06b406e40578382) (ReplayFast.packedGroup 6 0x1d405c4005801a065c01c803d01f201a4002802880730e7401c8a36807b0004006403980060032015c0050019008600a89e4801b00ac00680ef003e0e7440e400d801a00ac0108075023d00ae06a8039005601d40948836807303544138043005500de00489de805f282c00f8ab8805b27b400f8a7a80530e74537402780962b8200ec00b01c9003e00188448013003c004400d81ae20e2004c009001a00143f5400980120036060800d003a2392012c0290032259a00ec14d001b00344708103001b003400e80250166239a012c01100ea009448f890300a201d400d887901c20e6c3f9835b123500963f588e300ea014400d839911d6016c1ad401d803a0044026401d803a02cc023401d80ea0144006800100ea211400e8135006e203a010c39b073221b200ec0af018d003608880f30022015c00e8013075204ec041824b001a009c02a401d816604f40598838802f0e64040400f802e003c01080450259005e00780690042005c022819700c629440cb802c802f0084007804500d2032c0cb806a801f003c0958021002e041434b80c9051604d4007801d13e1005e007811714e20084545801714fa03f402c8954802f0ea40128a8d0246005c531895502460a1c0174017802e01dc25d84f8804b0ea41fb80a0801f0084012800f149e1a5c064801300be04144f48a5914b60a8c01c894c801f009434b80c9051604d4007806513d9003e009802100be041434b80c9051604d4021803d0196003c4a9895d0546156c2aa85110dce256a01ec9f713f20a8c2d28936804b0084012803d14ae293c048803f14a203a44cd403f8032293400983a9002e1e444478a5b01c213e45bf84cf129a03644cd4025824e009401f8a7514de0e8400c8a5f0026041c0938025133e00fe00c803f14ce006453083a104862b8c286804f019500fe0cb8ae306c2143458f80e3007e00b602c8952804b049c00c80210752009453a8a5f002e02ac27c8b09010a02ea012c02500320272012c01300420ea43c88127004a00b41cc8958805b0ea400b804102420e6454b889902da0a8c05d850109a62c7c0168ae4804b004c1d4879106c214e402c895d004a021c5bf404180820e644d3404186c214e458f89ab01fe021c012403f802605cc16f810c804b155c01282d1048206da00ec01d151900f602089fe805f055c2998139107500b613e822905a206ca015c399107d008601581e9005a008407a402d804200ac011812c805700840958021005a032c01e802b051604d45488a7d02c200bc08e402b94a625545488a71151629f40548545005500f60108116805f01fc28780950a86042c0b8402d8042010c08b8a5315162a444aa809713450086016802100d200f40174031802a283a017c019011600cc03980b5006200640588705005e00fc05980a3157900fe03c8aa4807b008401e829d00de0e5c0168019007e16bc4ce403f803229b2017cac101662a9a016c021004601a401680df005e00840118069006202c401980cb016a294454082e102c21c142478a84805f00840118069005a2a1c05986a51375008e01e8067007d008601080190046049c52f801914c2293453683a300e601ec4a74023824e008c1458697026a03240178a4f00cb003c4a8402f8046049c01080cb00ca043c01780c314a10196065828b026a004c03282e101a60584151811d0a1e150c58f827b04fe079c11480ad0b0a2a12032c28b150e04fc0688a9c8047049c010802d00460192042c12112a10196527805912a1008e09380210046019401089a1005a004c089407b85ba048408d80dd0a1d019653d8021005a049c04280ca8043049c0218019002600845338a4d14da297c1cf8073133a2c1c17080fb14d2026c53540218042049c0098017165a0e5c13f80bd072e01940b5899a80cb0e5c58d805905c22492010c12700860064032802114ce29341cf8059129d0086021812700ca004c07b80211336223c07082e115c62c6c4a684d101b10086021812700ca03dc01088831132224c07d889d034a03aa010c043024e019407b80e7016a004c010899f015629d404f82e10d66058c2f7807b14ee29e419583f501890086093804300ca03dc07380b50026008404689a701c20b840b086b302c601ec54a82af065e04fc25c408d8086049c03280f7011a03ae5898059163224944ad80eb05c20fd414e80c481ef0e7c040402181ee269c0108a9681ef038426d84c30176048449280fb12b9019654c889f14ba0e644af80e10c59010e07b828b04a60194021412d94a6012c53e40498092280a04cc09914e104ae3be8aa8822f0104509410f821e294204bc4bf0151008e08b82e1012e008c32089588047008c28780a902fe295a011c543163e008c2eb4117950e03a454c4085810a2abc02c897281a30a8c2ad85550a2204d4097895f01a2297206cc27f0f062b9204bc09712a6016452840c596162bec0b0811d01b2119205ec95f00b2297204cc005107502061cd8a9880d71a944f740158792005201fc24f003600fa00ac0c113d200540938045019601240c089ee802b030400a89e88093012c50d401593f60054093806b010200cc05a80bc802b049c024824f03e600f40fc829d002901264f880b513f6049c04c8033010202f40248116817b032c0b0803101621c1424789f88133093c00d847112fe)) (q (ReplayFast.packedGroup 4 0x2c03a8020800b001400080090059001600080030016002400d80b3146d0006006800b000a000c07780230182003c00d808f005600e45848511000e000405488b301e221ba000c0c1114e000445f400d8016001400180230036023c0158b09000e030447c80f110e900160058109022a003400280da801b032c0ae800a800b00a408c4003801600640028a4d001a006438980190196007c0458002801b0064002800b00ea03bc03980310072144408d8121129d000e00f8019024a01042878003100202a442c400580120012005c02f0016009400680190012004c5198a311282029451b8121002e00fc07684e115f62c64596827f00b900de0228a36805f00dc005c00b00190096006800b00122032006c99f003200240068a9f004a2904017803d141500364f68a4f00120034170804712a2058400981210152029c287827f09e62cb403e8892808f011453740118022006404c4001819a000201ec03d0151011616f80ce808709bc1f6402d81da00b405d812112810006000808880830004049403f80022c2a01ec001160900e600084da805b2c24015c0010ad500a600080be802f00045af400d805a28d2002c01914650006002800d072e00ac00b819100de00040a54017800a00ac00b80ef001a01d451a80430002239200bc005002e) (ReplayFast.packedGroup 3 0x20014001801116850016002800100121d9c00e80058002023c00180051562012c0038ad700462452002c00100060014006800b00910036000800300ea008c036400580562c24002400b80562c24000800900c2009c0058aaa800b000c00a80cd0792000404780090202004c1f480b700e207e40f1805300c2001401980430d4200ec025800b824225ba002c00100362252001c001001228e2000c0010016000c0048005001a28dc011803511a9003600280010012000c0228994800b00040048993000600240028001006d00160008009000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18523 : (runProg 6 (evenMask 217) (s18523,get4 s18523 0) p18523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18523 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R Z6754 u68 68) u74 74),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1845,(R (R Z7514 u82 82) u89 89),Z1845,Z1845⟩,Z2962,Z5065⟩,⟨⟨Z671,(R Z6911 u74 74),Z671,Z671⟩,⟨Z2144,(R (R Z7663 u21 21) u85 85),Z2144,Z2144⟩,(R u54 Z3176 54),Z5265⟩,⟨⟨(R u32 Z1209 32),(R Z7130 u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2360 48),Z3495,Z5744⟩,⟨⟨(R u96 Z1556 96),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2669,Z3823,(R Z6338 u77 77)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6800 u68 68) u82 82),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7543 u82 82),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2996,Z5110⟩,⟨⟨Z777,Z7003,Z777,Z777⟩,⟨Z2200,(R Z7693 u89 89),Z2200,Z2200⟩,Z3258,Z5408⟩,⟨⟨Z1315,(R (R (R Z7188 u74 74) u77 77) u82 82),Z1315,Z1315⟩,(R u48 Z2407 48),Z3617,Z5859⟩,⟨⟨(R u32 Z1628 32),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u49 Z2693 49),Z3864,(R (R Z6464 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R (R Z6826 u21 21) u68 68) u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1977,Z7588,Z1977,Z1977⟩,Z3052,Z5147⟩,⟨⟨Z967,(R Z7078 u77 77),Z967,Z967⟩,⟨(R u48 Z2260 48),Z7747,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3326,Z5537⟩,⟨⟨(R Z1408 u89 89),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2467 48),Z3666,(R Z6026 u68 68)⟩,⟨⟨(R u96 Z1654 96),(R Z7450 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u54 (R Z2755 u50 50) 54),Z3885,Z6560⟩⟩,⟨⟨⟨(R u75 (R u73 Z541 73) 75),(R (R Z6863 u68 68) u105 105),(R u75 (R u73 Z541 73) 75),(R u75 (R u73 Z541 73) 75)⟩,⟨(R u48 Z2048 48),(R (R Z7644 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3121,Z5217⟩,⟨⟨(R u54 Z1114 54),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2314,Z3417,Z5652⟩,⟨⟨Z1485,(R (R Z7240 u74 74) u89 89),Z1485,Z1485⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3760,(R Z6202 u74 74)⟩,⟨⟨(R (R Z1760 u66 66) u97 97),(R (R Z7490 u82 82) u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2828,Z4924,(R (R Z6717 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R Z6760 u68 68) u74 74),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1852,(R (R Z7519 u82 82) u89 89),Z1852,Z1852⟩,Z2978,Z5069⟩,⟨⟨Z695,(R Z6953 u82 82),Z695,Z695⟩,⟨Z2159,(R (R (R Z7667 u21 21) u85 85) u105 105),Z2159,Z2159⟩,(R Z3208 u118 118),Z5280⟩,⟨⟨(R u96 Z1232 96),(R Z7138 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2375 112),Z3536,Z5750⟩,⟨⟨(R u32 Z1573 32),(R (R (R Z7404 u77 77) u82 82) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2673,Z3832,(R Z6380 u82 82)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z6807 u68 68) u89 89),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1924,(R Z7553 u82 82),Z1924,Z1924⟩,Z3009,Z5127⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7039 u74 74) u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u75 Z2225 75),(R (R Z7698 u89 89) u105 105),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3264,Z5429⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z7192 u74 74) u77 77),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u48 Z2411 48),Z3632,Z5870⟩,⟨⟨(R u32 Z1642 32),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2724 113),Z3870,(R (R Z6472 u21 21) u85 85)⟩⟩,⟨⟨⟨Z378,(R (R (R Z6832 u68 68) u89 89) u105 105),Z378,Z378⟩,⟨Z2007,Z7619,Z2007,Z2007⟩,Z3075,Z5167⟩,⟨⟨Z989,(R Z7087 u82 82),Z989,Z989⟩,⟨(R u112 Z2274 112),Z7772,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3335,Z5564⟩,⟨⟨(R u32 Z1426 32),(R Z7223 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2475 112),Z3680,(R Z6110 u77 77)⟩,⟨⟨(R u96 Z1658 96),(R Z7460 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2787,Z4757,Z6606⟩⟩,⟨⟨⟨(R u75 Z557 75),(R Z6872 u68 68),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u112 Z2064 112),(R (R Z7649 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3140,Z5240⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z7111 u21 21) u85 85) u105 105),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2335,Z3434,Z5679⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R Z7250 u74 74) u105 105),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3764,(R Z6218 u74 74)⟩,⟨⟨Z1765,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z1765,Z1765⟩,(R u54 Z2841 54),Z5001,(R Z6735 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R (R Z6782 u68 68) u77 77) u89 89),Z159,Z159⟩,⟨(R Z1870 u68 68),(R Z7528 u82 82),(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2985,Z5077⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R Z6972 u21 21) u85 85),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R Z2183 u105 105),(R (R (R Z7672 u21 21) u85 85) u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3225,Z5303⟩,⟨⟨(R u96 Z1242 96),Z7148,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2385 112),Z3561,Z5788⟩,⟨⟨(R u32 Z1578 32),(R (R Z7410 u77 77) u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2677 u115 115),Z3849,(R (R Z6404 u21 21) u85 85)⟩⟩,⟨⟨⟨Z300,(R Z6816 u68 68),Z300,Z300⟩,⟨Z1951,(R (R (R Z7567 u21 21) u85 85) u89 89),Z1951,Z1951⟩,Z3035,Z5139⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7046 u74 74) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u75 Z2235 75),(R (R Z7712 u89 89) u105 105),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u48 (R u32 Z3284 32) 48),Z5453⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z7198 u74 74) u77 77),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R u112 Z2432 112),Z3639,(R Z5887 u74 74)⟩,⟨⟨(R u96 Z1646 96),(R (R Z7435 u77 77) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u54 Z2738 54),Z3877,(R (R Z6488 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z405 u68 68),(R (R Z6841 u68 68) u105 105),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z2018,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2018,Z2018⟩,Z3081,Z5184⟩,⟨⟨Z1010,(R Z7092 u82 82),Z1010,Z1010⟩,⟨Z2295,Z7791,Z2295,Z2295⟩,Z3375,Z5603⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2479 112),Z3703,Z6158⟩,⟨⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7466 u77 77),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2807,Z4831,(R Z6648 u105 105)⟩⟩,⟨⟨⟨Z591,(R Z6887 u82 82),Z591,Z591⟩,⟨(R u112 Z2071 112),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3155,Z5257⟩,⟨⟨Z1167,(R (R Z7117 u21 21) u85 85),Z1167,Z1167⟩,(R Z2345 u77 77),Z3445,Z5707⟩,⟨⟨(R u32 Z1521 32),(R Z7269 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2574 u82 82) u118 118),Z3771,(R Z6232 u74 74)⟩,⟨⟨Z1796,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z1796,Z1796⟩,Z2891,Z5057,(R (R Z6741 u68 68) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z262,(R (R (R Z6795 u68 68) u82 82) u89 89),Z262,Z262⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7538 u82 82),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2991,Z5097⟩,⟨⟨Z739,(R (R Z6978 u21 21) u85 85),Z739,Z739⟩,⟨(R (R Z2187 u74 74) u105 105),(R (R Z7684 u21 21) u85 85),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3234,Z5309⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7155 u105 105),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2402 48),Z3613,Z5837⟩,⟨⟨(R u32 Z1582 32),(R Z7415 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u54 (R u49 Z2682 49) 54),Z3860,(R (R Z6454 u21 21) u85 85)⟩⟩,⟨⟨⟨Z310,(R (R (R Z6821 u21 21) u68 68) u85 85),Z310,Z310⟩,⟨Z1959,(R (R (R Z7571 u21 21) u85 85) u105 105),Z1959,Z1959⟩,(R Z3047 u115 115),Z5143⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7051 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2249 48),Z7740,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5501⟩,⟨⟨(R Z1383 u11 11),(R (R Z7205 u74 74) u82 82),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u48 Z2457 48),Z3649,(R (R (R Z5984 u21 21) u68 68) u85 85)⟩,⟨⟨(R u96 Z1650 96),(R (R Z7442 u77 77) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u54 Z2748 54),Z3881,(R Z6524 u89 89)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R Z6847 u68 68),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z2025,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2025,Z2025⟩,Z3105,Z5192⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z7099,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨Z2310,(R Z7799 u105 105),Z2310,Z2310⟩,Z3395,Z5634⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2483 112),Z3733,(R (R (R Z6188 u21 21) u74 74) u85 85)⟩,⟨⟨Z1750,(R Z7475 u77 77),Z1750,Z1750⟩,Z2817,Z4904,Z6698⟩⟩,⟨⟨⟨Z628,Z6897,Z628,Z628⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7658 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u54 Z3163 54),Z5261⟩,⟨⟨(R Z1196 u85 85),(R Z7122 u89 89),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u48 Z2349 48),Z3465,Z5730⟩,⟨⟨(R u32 Z1532 32),(R Z7289 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2650 u50 50) u51 51),Z3794,(R (R Z6306 u77 77) u89 89)⟩,⟨⟨Z1818,(R (R (R Z7510 u21 21) u82 82) u85 85),Z1818,Z1818⟩,(R u113 Z2930 113),Z5061,(R (R (R Z6750 u68 68) u74 74) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R Z6756 u68 68) u74 74),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1846,(R (R (R Z7515 u82 82) u89 89) u105 105),Z1846,Z1846⟩,(R (R Z2968 u50 50) u57 57),Z5066⟩,⟨⟨Z676,(R (R (R Z6934 u21 21) u77 77) u85 85),Z676,Z676⟩,⟨Z2145,(R (R Z7664 u21 21) u85 85),Z2145,Z2145⟩,Z3181,Z5266⟩,⟨⟨(R u32 Z1215 32),Z7133,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2361 48),Z3496,Z5745⟩,⟨⟨(R u96 Z1558 96),(R (R Z7401 u77 77) u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2670,Z3829,(R Z6344 u77 77)⟩⟩,⟨⟨⟨Z288,(R (R Z6802 u68 68) u82 82),Z288,Z288⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7545 u82 82),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2997,Z5116⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7023,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2203,(R Z7694 u89 89),Z2203,Z2203⟩,Z3260,Z5414⟩,⟨⟨Z1316,(R (R Z7189 u74 74) u77 77),Z1316,Z1316⟩,(R u48 Z2408 48),Z3618,Z5864⟩,⟨⟨(R u32 Z1629 32),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u49 Z2698 49),Z3866,(R (R (R Z6466 u21 21) u85 85) u105 105)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z6827 u21 21) u68 68) u85 85),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1989,(R Z7598 u105 105),Z1989,Z1989⟩,Z3054,Z5150⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z7083 u21 21) u82 82) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2261 48),(R Z7753 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3328,Z5540⟩,⟨⟨(R u32 Z1419 32),(R Z7218 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2471 48),Z3668,(R Z6074 u105 105)⟩,⟨⟨(R u96 Z1655 96),(R Z7452 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u54 (R Z2756 u50 50) 54),Z3886,Z6564⟩⟩,⟨⟨⟨(R u75 (R u73 Z542 73) 75),(R (R Z6865 u68 68) u105 105),(R u75 (R u73 Z542 73) 75),(R u75 (R u73 Z542 73) 75)⟩,⟨(R u48 Z2050 48),(R (R (R Z7645 u21 21) u85 85) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3130 u57 57),Z5224⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7108 u21 21) u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2315,Z3418,Z5658⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z7241 u74 74) u89 89) u105 105),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u113 Z2507 113),Z3761,(R Z6204 u74 74)⟩,⟨⟨(R (R Z1761 u66 66) u97 97),(R Z7493 u82 82),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2833,Z4926,(R (R (R Z6719 u21 21) u68 68) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R (R Z6761 u68 68) u74 74),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1856,(R Z7522 u82 82),Z1856,Z1856⟩,Z2979,Z5070⟩,⟨⟨Z697,(R Z6955 u82 82),Z697,Z697⟩,⟨Z2162,(R (R (R Z7669 u21 21) u85 85) u105 105),Z2162,Z2162⟩,(R Z3210 u118 118),Z5287⟩,⟨⟨(R u96 Z1235 96),Z7141,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2376 112),Z3553,Z5752⟩,⟨⟨(R u32 Z1574 32),(R (R Z7405 u77 77) u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2674,Z3842,(R Z6390 u82 82)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6808 u68 68),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u54 Z1930 54),(R Z7554 u82 82),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z3018,Z5133⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2232,(R (R Z7705 u89 89) u105 105),Z2232,Z2232⟩,(R u48 (R u32 Z3274 32) 48),Z5434⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7194 u74 74) u77 77),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u112 Z2428 112),Z3633,Z5871⟩,⟨⟨(R u96 Z1643 96),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2731 u85 85) u118 118),Z3873,(R (R Z6478 u21 21) u85 85)⟩⟩,⟨⟨⟨Z379,(R (R Z6835 u68 68) u89 89),Z379,Z379⟩,⟨Z2014,Z7628,Z2014,Z2014⟩,Z3077,Z5173⟩,⟨⟨Z992,(R (R Z7088 u82 82) u105 105),Z992,Z992⟩,⟨(R u112 Z2279 112),(R Z7776 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3337,Z5579⟩,⟨⟨(R u32 Z1430 32),(R Z7224 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2476 112),Z3688,Z6118⟩,⟨⟨Z1712,(R (R Z7461 u77 77) u105 105),Z1712,Z1712⟩,Z2795,Z4763,(R Z6630 u105 105)⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),(R Z6878 u68 68),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u112 Z2065 112),(R (R Z7650 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3152,Z5242⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R Z7112 u21 21) u85 85),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,(R Z2342 u105 105),Z3436,Z5692⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z7258 u74 74) u105 105),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u113 Z2550 113),Z3765,(R Z6222 u74 74)⟩,⟨⟨(R u3 Z1774 3),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u3 Z1774 3),(R u3 Z1774 3)⟩,Z2865,Z5007,(R (R (R Z6736 u21 21) u68 68) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6789 u68 68) u77 77),Z161,Z161⟩,⟨Z1871,(R (R Z7532 u82 82) u105 105),Z1871,Z1871⟩,Z2988,Z5083⟩,⟨⟨(R Z723 u74 74),(R (R Z6973 u21 21) u85 85),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7675 u21 21) u85 85),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3226,Z5304⟩,⟨⟨(R u96 Z1244 96),Z7149,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2387 112),Z3572,Z5813⟩,⟨⟨(R u32 Z1579 32),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2678 u115 115),Z3854,Z6446⟩⟩,⟨⟨⟨(R u3 Z305 3),(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1954,(R (R Z7568 u21 21) u85 85),Z1954,Z1954⟩,Z3037,Z5140⟩,⟨⟨Z894,(R Z7047 u74 74),Z894,Z894⟩,⟨(R Z2236 u105 105),(R (R Z7717 u89 89) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R u112 (R u96 Z3300 96) 112),Z5459⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R Z7199 u74 74) u77 77),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,(R u112 Z2433 112),Z3641,Z5951⟩,⟨⟨(R u96 Z1647 96),(R (R Z7436 u77 77) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u54 Z2742 54),Z3878,(R (R Z6490 u21 21) u85 85)⟩⟩,⟨⟨⟨Z471,(R Z6842 u68 68),Z471,Z471⟩,⟨Z2019,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z2019,Z2019⟩,Z3101,Z5185⟩,⟨⟨Z1014,(R Z7093 u82 82),Z1014,Z1014⟩,⟨Z2305,Z7794,Z2305,Z2305⟩,Z3378,Z5610⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2480 112),Z3704,Z6162⟩,⟨⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7468 u77 77) u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z2808 u51 51),Z4848,Z6664⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),(R (R Z6889 u21 21) u85 85),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u112 Z2073 112),(R (R Z7654 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3156,Z5258⟩,⟨⟨(R Z1172 u21 21),(R Z7118 u89 89),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R (R Z2346 u77 77) u105 105),Z3447,Z5712⟩,⟨⟨(R u32 Z1522 32),(R Z7271 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2628,Z3773,(R (R Z6294 u77 77) u82 82)⟩,⟨⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7506 u21 21) u82 82) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z2892 u118 118),Z5058,(R Z6744 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z263,(R (R Z6796 u68 68) u82 82),Z263,Z263⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7539 u82 82) u105 105),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2993,Z5100⟩,⟨⟨Z740,(R (R Z6979 u21 21) u85 85),Z740,Z740⟩,⟨(R Z2188 u74 74),(R (R Z7686 u21 21) u85 85),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3235,Z5343⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7159,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2403 48),Z3614,Z5848⟩,⟨⟨(R u96 Z1603 96),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u54 (R u49 Z2686 49) 54),Z3861,(R (R Z6456 u21 21) u85 85)⟩⟩,⟨⟨⟨Z336,(R (R (R (R Z6822 u21 21) u68 68) u85 85) u105 105),Z336,Z336⟩,⟨(R Z1971 u118 118),(R (R Z7572 u21 21) u85 85),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z3049 u115 115),Z5144⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7052 u74 74),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2254 48),(R Z7741 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3318,Z5502⟩,⟨⟨(R Z1385 u11 11),(R (R Z7206 u74 74) u82 82),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u48 Z2458 48),Z3654,(R Z5990 u68 68)⟩,⟨⟨(R u96 Z1651 96),(R (R Z7443 u77 77) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u54 Z2749 54),Z3882,(R Z6528 u89 89)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z6848 u68 68),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z2028,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2028,Z2028⟩,Z3108,Z5197⟩,⟨⟨(R (R Z1039 u68 68) u82 82),(R Z7100 u105 105),(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨Z2311,Z7812,Z2311,Z2311⟩,Z3397,Z5635⟩,⟨⟨Z1466,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1466,Z1466⟩,(R u112 Z2484 112),Z3756,(R (R Z6190 u74 74) u89 89)⟩,⟨⟨Z1752,(R Z7483 u77 77),Z1752,Z1752⟩,Z2821,Z4908,Z6702⟩⟩,⟨⟨⟨Z634,(R (R Z6902 u74 74) u77 77),Z634,Z634⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7659 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3165,Z5262⟩,⟨⟨(R Z1197 u85 85),(R Z7124 u89 89),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u48 Z2350 48),Z3488,Z5733⟩,⟨⟨(R u32 Z1533 32),(R Z7290 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2651 u50 50) u51 51),Z3810,(R Z6314 u77 77)⟩,⟨⟨Z1821,(R (R (R Z7511 u21 21) u82 82) u85 85),Z1821,Z1821⟩,Z2946,Z5062,(R (R Z6751 u68 68) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R (R Z6757 u68 68) u74 74) u105 105),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1847,(R (R Z7516 u82 82) u89 89),Z1847,Z1847⟩,(R (R Z2970 u50 50) u57 57),Z5067⟩,⟨⟨Z678,(R Z6946 u82 82),Z678,Z678⟩,⟨Z2146,(R (R Z7665 u21 21) u85 85),Z2146,Z2146⟩,Z3190,Z5267⟩,⟨⟨(R u32 Z1218 32),Z7136,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2363 48),Z3510,Z5746⟩,⟨⟨(R u96 Z1559 96),(R (R Z7402 u77 77) u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2671,Z3830,(R (R (R Z6354 u21 21) u82 82) u85 85)⟩⟩,⟨⟨⟨Z289,(R (R Z6803 u68 68) u82 82),Z289,Z289⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7546 u82 82) u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2998,Z5120⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7024,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2223,(R Z7695 u89 89),Z2223,Z2223⟩,Z3261,Z5417⟩,⟨⟨Z1317,(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),Z1317,Z1317⟩,(R u48 Z2409 48),Z3619,Z5868⟩,⟨⟨(R u32 Z1631 32),(R (R (R Z7428 u21 21) u77 77) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u113 Z2718 113),Z3868,(R (R (R Z6468 u21 21) u85 85) u105 105)⟩⟩,⟨⟨⟨Z375,(R (R (R Z6828 u21 21) u68 68) u85 85),Z375,Z375⟩,⟨Z2002,Z7608,Z2002,Z2002⟩,Z3055,Z5152⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7084 u82 82) u89 89),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2269 112),(R Z7769 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3331,Z5541⟩,⟨⟨(R u32 Z1420 32),(R Z7219 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2472 112),Z3670,Z6090⟩,⟨⟨(R u96 Z1656 96),(R Z7457 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u54 (R Z2757 u50 50) 54),Z4751,Z6598⟩⟩,⟨⟨⟨(R u75 (R u73 Z550 73) 75),(R (R Z6866 u68 68) u105 105),(R u75 (R u73 Z550 73) 75),(R u75 (R u73 Z550 73) 75)⟩,⟨(R u112 Z2058 112),(R (R Z7646 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3131 u57 57),Z5230⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z7109 u21 21) u85 85),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2319,Z3420,Z5661⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7245 u74 74) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2508 113),Z3762,(R (R Z6208 u74 74) u105 105)⟩,⟨⟨(R (R Z1762 u66 66) u97 97),(R Z7497 u82 82),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R Z2834 u115 115),Z4932,(R (R Z6731 u68 68) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),(R (R Z6780 u68 68) u77 77),(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1865,(R (R Z7524 u82 82) u105 105),Z1865,Z1865⟩,Z2983,Z5071⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R (R Z6959 u21 21) u85 85),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z2176,(R (R (R Z7670 u21 21) u85 85) u105 105),Z2176,Z2176⟩,Z3211,Z5293⟩,⟨⟨(R u96 Z1236 96),Z7142,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2377 112),Z3559,Z5772⟩,⟨⟨(R u32 Z1575 32),(R (R Z7407 u77 77) u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2675 u115 115),Z3847,(R Z6392 u82 82)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z6811 u68 68) u105 105),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u54 Z1943 54),(R Z7561 u82 82),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3031,Z5137⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7042 u74 74) u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u75 Z2233 75),(R Z7709 u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u48 (R u32 Z3280 32) 48),Z5436⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z7195 u74 74) u77 77) u105 105),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2429 112),Z3635,Z5872⟩,⟨⟨(R u96 Z1644 96),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u54 Z2736 54),Z3874,(R (R Z6480 u21 21) u85 85)⟩⟩,⟨⟨⟨Z382,(R (R Z6836 u68 68) u89 89),Z382,Z382⟩,⟨Z2015,(R (R (R Z7633 u21 21) u85 85) u89 89),Z2015,Z2015⟩,Z3078,Z5178⟩,⟨⟨Z993,(R Z7089 u82 82),Z993,Z993⟩,⟨(R u112 Z2285 112),(R Z7778 u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3339,Z5582⟩,⟨⟨(R u32 Z1432 32),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2477 112),Z3697,(R (R Z6124 u21 21) u85 85)⟩,⟨⟨Z1723,(R Z7462 u77 77),Z1723,Z1723⟩,Z2796,Z4773,(R Z6632 u105 105)⟩⟩,⟨⟨⟨(R Z588 u11 11),(R Z6880 u68 68),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u112 Z2067 112),(R (R Z7651 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3153,Z5247⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z7114 u21 21) u85 85),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R (R Z2343 u77 77) u105 105),Z3437,Z5704⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z7262 u74 74),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u113 Z2551 113),Z3767,(R Z6224 u74 74)⟩,⟨⟨(R u3 Z1783 3),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R Z2887 u118 118),Z5053,(R Z6738 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z247,(R (R Z6792 u68 68) u77 77),Z247,Z247⟩,⟨(R Z1892 u33 33),(R Z7535 u82 82),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z2989,Z5089⟩,⟨⟨Z724,(R (R (R Z6975 u21 21) u85 85) u105 105),Z724,Z724⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7682 u21 21) u85 85),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3228,Z5305⟩,⟨⟨(R u96 Z1245 96),(R Z7152 u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2388 112),Z3578,Z5816⟩,⟨⟨(R u32 Z1580 32),(R (R Z7412 u77 77) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2679 u115 115),Z3858,(R (R (R Z6450 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z308,(R (R (R Z6819 u21 21) u68 68) u85 85),Z308,Z308⟩,⟨Z1955,(R (R Z7569 u21 21) u85 85),Z1955,Z1955⟩,Z3044,Z5141⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7049 u74 74),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u48 Z2243 48),(R Z7727 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5463⟩,⟨⟨Z1360,(R (R Z7200 u74 74) u77 77),Z1360,Z1360⟩,(R u112 Z2435 112),Z3644,(R Z5956 u68 68)⟩,⟨⟨(R u96 Z1648 96),(R (R (R Z7437 u77 77) u89 89) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u54 Z2743 54),Z3879,(R (R Z6492 u21 21) u85 85)⟩⟩,⟨⟨⟨Z472,(R Z6844 u68 68),Z472,Z472⟩,⟨Z2022,(R (R (R Z7637 u21 21) u85 85) u89 89),Z2022,Z2022⟩,Z3103,Z5186⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R (R Z7095 u21 21) u85 85),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2306,Z7795,Z2306,Z2306⟩,Z3393,Z5618⟩,⟨⟨(R u96 Z1452 96),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2481 112),Z3706,Z6166⟩,⟨⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7470 u77 77) u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z2810 u51 51),Z4854,Z6668⟩⟩,⟨⟨⟨Z621,(R Z6890 u89 89),Z621,Z621⟩,⟨(R u112 Z2074 112),(R (R Z7656 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3157,Z5259⟩,⟨⟨Z1173,(R Z7120 u89 89),Z1173,Z1173⟩,(R (R Z2347 u77 77) u105 105),Z3452,Z5720⟩,⟨⟨(R u32 Z1523 32),(R Z7279 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2645,Z3774,(R (R (R Z6302 u21 21) u77 77) u85 85)⟩,⟨⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z7508 u21 21) u82 82) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u113 Z2921 113),Z5059,(R Z6745 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R Z6798 u68 68) u82 82),Z267,Z267⟩,⟨Z1899,(R Z7540 u82 82),Z1899,Z1899⟩,Z2994,Z5103⟩,⟨⟨(R Z749 u11 11),(R (R Z6980 u21 21) u85 85),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z2189,(R (R Z7687 u21 21) u85 85),Z2189,Z2189⟩,Z3236,Z5362⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7167,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2404 48),Z3615,Z5849⟩,⟨⟨(R u96 Z1605 96),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u54 (R u49 Z2687 49) 54),Z3862,(R (R Z6460 u21 21) u85 85)⟩⟩,⟨⟨⟨Z346,(R (R (R Z6823 u21 21) u68 68) u85 85),Z346,Z346⟩,⟨(R Z1974 u118 118),(R (R Z7574 u21 21) u85 85),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z3050 u115 115),Z5145⟩,⟨⟨Z936,(R Z7072 u77 77),Z936,Z936⟩,⟨(R u48 Z2255 48),Z7744,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3322,Z5505⟩,⟨⟨(R u75 Z1394 75),(R (R Z7207 u74 74) u82 82),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u48 Z2461 48),Z3661,(R Z6008 u68 68)⟩,⟨⟨(R u96 Z1652 96),(R Z7445 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u54 Z2750 54),Z3883,Z6548⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6849 u68 68) u105 105),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u48 Z2039 48),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3109,Z5203⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z7103,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z2312,Z7815,Z2312,Z2312⟩,Z3399,Z5648⟩,⟨⟨Z1476,(R (R (R Z7236 u21 21) u74 74) u85 85),Z1476,Z1476⟩,(R u112 Z2485 112),Z3758,(R Z6194 u74 74)⟩,⟨⟨Z1755,(R Z7484 u77 77),Z1755,Z1755⟩,Z2822,Z4910,Z6704⟩⟩,⟨⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6903 u74 74) u82 82),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7660 u21 21) u85 85) u105 105),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u54 Z3166 54),Z5263⟩,⟨⟨(R Z1198 u85 85),(R Z7126 u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2351 48),Z3489,Z5738⟩,⟨⟨(R u32 Z1534 32),(R Z7291 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2652 u50 50) u51 51),Z3813,(R (R Z6324 u77 77) u105 105)⟩,⟨⟨Z1822,(R (R Z7512 u82 82) u89 89),Z1822,Z1822⟩,Z2958,Z5063,(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z6758 u68 68) u74 74),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1850,(R (R Z7518 u82 82) u89 89),Z1850,Z1850⟩,(R (R Z2971 u50 50) u57 57),Z5068⟩,⟨⟨Z688,(R (R (R Z6947 u21 21) u82 82) u85 85),Z688,Z688⟩,⟨Z2156,(R (R Z7666 u21 21) u85 85),Z2156,Z2156⟩,Z3194,Z5272⟩,⟨⟨(R u32 Z1221 32),Z7137,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2364 48),Z3512,Z5748⟩,⟨⟨(R u96 Z1561 96),(R (R Z7403 u77 77) u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2672,Z3831,(R (R (R Z6356 u21 21) u82 82) u85 85)⟩⟩,⟨⟨⟨Z293,(R (R (R Z6806 u21 21) u68 68) u85 85),Z293,Z293⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7551 u82 82) u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2999,Z5122⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7038 u74 74) u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u75 Z2224 75),(R Z7696 u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3262,Z5427⟩,⟨⟨Z1327,(R (R (R Z7191 u74 74) u77 77) u89 89),Z1327,Z1327⟩,(R u48 Z2410 48),Z3620,Z5869⟩,⟨⟨(R u32 Z1636 32),(R (R (R Z7430 u21 21) u77 77) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2719 113),Z3869,(R (R Z6470 u21 21) u85 85)⟩⟩,⟨⟨⟨Z377,(R (R Z6831 u68 68) u89 89),Z377,Z377⟩,⟨Z2004,(R Z7614 u105 105),Z2004,Z2004⟩,Z3056,Z5160⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7085 u82 82),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u112 Z2273 112),Z7770,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3333,Z5557⟩,⟨⟨(R u32 Z1425 32),(R Z7221 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2473 112),Z3672,(R Z6102 u74 74)⟩,⟨⟨(R u96 Z1657 96),(R Z7458 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u54 (R Z2759 u50 50) 54),Z4755,(R Z6602 u105 105)⟩⟩,⟨⟨⟨(R u75 (R u73 Z551 73) 75),(R Z6870 u68 68),(R u75 (R u73 Z551 73) 75),(R u75 (R u73 Z551 73) 75)⟩,⟨(R u112 Z2061 112),(R (R Z7648 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3133,Z5236⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R Z7110 u21 21) u85 85),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2329,Z3433,Z5671⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R Z7248 u74 74),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u113 Z2515 113),Z3763,(R Z6212 u74 74)⟩,⟨⟨(R (R Z1763 u66 66) u97 97),(R Z7498 u82 82),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R Z2839 u115 115),Z4986,(R (R Z6734 u68 68) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R (R (R Z6781 u21 21) u68 68) u77 77) u85 85),Z158,Z158⟩,⟨(R Z1869 u68 68),(R Z7527 u82 82),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z2984,Z5072⟩,⟨⟨(R (R Z719 u74 74) u77 77),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z2179,(R (R (R Z7671 u21 21) u85 85) u105 105),Z2179,Z2179⟩,Z3222,Z5298⟩,⟨⟨(R u96 Z1241 96),(R Z7145 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2378 112),Z3560,Z5785⟩,⟨⟨(R u32 Z1576 32),(R (R Z7408 u77 77) u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2676 u115 115),Z3848,(R (R Z6402 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6812 u68 68),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1946,(R Z7566 u82 82),Z1946,Z1946⟩,Z3032,Z5138⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7043 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u75 Z2234 75),(R Z7711 u89 89),(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u48 (R u32 Z3283 32) 48),Z5441⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7196 u74 74) u77 77),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R u112 Z2430 112),Z3637,Z5883⟩,⟨⟨(R u96 Z1645 96),(R (R Z7434 u77 77) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u54 Z2737 54),Z3875,(R (R Z6484 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z404 u68 68),(R Z6840 u68 68),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z2016,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2016,Z2016⟩,Z3080,Z5183⟩,⟨⟨Z1005,(R Z7091 u82 82),Z1005,Z1005⟩,⟨(R u112 Z2286 112),(R Z7779 u105 105),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3372,Z5597⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7228 u21 21) u74 74) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2478 112),Z3701,(R Z6142 u105 105)⟩,⟨⟨(R (R Z1733 u33 33) u50 50),(R Z7465 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2797,Z4779,(R Z6644 u105 105)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R Z6884 u74 74),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u112 Z2070 112),(R (R Z7652 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3154,Z5253⟩,⟨⟨Z1148,(R (R Z7115 u21 21) u85 85),Z1148,Z1148⟩,(R (R Z2344 u77 77) u105 105),Z3439,Z5706⟩,⟨⟨(R u32 Z1520 32),(R (R Z7265 u74 74) u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2556 113),Z3769,(R Z6226 u74 74)⟩,⟨⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z7504 u21 21) u82 82) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z2890 u118 118),Z5056,(R Z6739 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),Z261,Z261⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7536 u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2990,Z5091⟩,⟨⟨Z738,(R (R Z6976 u21 21) u85 85),Z738,Z738⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z7683 u21 21) u85 85),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3233,Z5306⟩,⟨⟨Z1255,(R Z7154 u105 105),Z1255,Z1255⟩,(R u112 Z2389 112),Z3579,Z5833⟩,⟨⟨(R u32 Z1581 32),(R Z7414 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2681,Z3859,(R (R (R Z6452 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z309,(R (R (R Z6820 u21 21) u68 68) u85 85),Z309,Z309⟩,⟨Z1957,(R (R Z7570 u21 21) u85 85),Z1957,Z1957⟩,(R Z3046 u115 115),Z5142⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7050 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2248 48),(R Z7729 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5480⟩,⟨⟨Z1375,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z1375,Z1375⟩,(R u112 Z2436 112),Z3647,(R (R Z5962 u68 68) u74 74)⟩,⟨⟨(R u96 Z1649 96),(R (R Z7440 u77 77) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u54 Z2744 54),Z3880,(R Z6512 u89 89)⟩⟩,⟨⟨⟨Z475,(R Z6845 u68 68),Z475,Z475⟩,⟨Z2024,(R (R (R Z7639 u21 21) u85 85) u89 89),Z2024,Z2024⟩,Z3104,Z5189⟩,⟨⟨(R Z1037 u82 82),Z7098,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2308,(R Z7797 u105 105),Z2308,Z2308⟩,Z3394,Z5623⟩,⟨⟨(R u96 Z1456 96),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2482 112),Z3708,(R (R (R Z6186 u21 21) u74 74) u85 85)⟩,⟨⟨Z1749,(R (R Z7471 u77 77) u105 105),Z1749,Z1749⟩,Z2815,Z4900,Z6670⟩⟩,⟨⟨⟨Z622,Z6895,Z622,Z622⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7657 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3158,Z5260⟩,⟨⟨Z1193,(R (R Z7121 u89 89) u105 105),Z1193,Z1193⟩,Z2348,Z3460,Z5727⟩,⟨⟨(R u32 Z1531 32),(R Z7287 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2646,Z3793,(R (R (R Z6304 u21 21) u77 77) u85 85)⟩,⟨⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7509 u21 21) u82 82) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u113 Z2924 113),Z5060,(R (R (R Z6749 u68 68) u74 74) u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R (R Z6799 u68 68) u82 82) u105 105),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1911,(R Z7542 u82 82),Z1911,Z1911⟩,Z2995,Z5104⟩,⟨⟨(R Z774 u77 77),(R (R Z6981 u21 21) u85 85),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2191,(R Z7688 u89 89),Z2191,Z2191⟩,Z3248,Z5368⟩,⟨⟨Z1307,Z7169,Z1307,Z1307⟩,(R u48 Z2405 48),Z3616,Z5852⟩,⟨⟨(R u96 Z1606 96),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u49 Z2692 49),Z3863,(R (R Z6462 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R Z6825 u21 21) u68 68) u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1976 u118 118),(R (R Z7575 u21 21) u85 85),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z3051 u115 115),Z5146⟩,⟨⟨(R u3 Z944 3),(R Z7076 u77 77),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u48 Z2259 48),Z7746,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3324,Z5508⟩,⟨⟨(R u75 Z1406 75),(R (R Z7212 u74 74) u82 82),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2466 48),Z3665,(R Z6018 u68 68)⟩,⟨⟨(R u96 Z1653 96),(R (R Z7446 u77 77) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u54 Z2754 54),Z3884,Z6558⟩⟩,⟨⟨⟨(R u75 (R u73 Z539 73) 75),(R Z6857 u68 68),(R u75 (R u73 Z539 73) 75),(R u75 (R u73 Z539 73) 75)⟩,⟨(R u48 Z2044 48),(R (R Z7643 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3115,Z5211⟩,⟨⟨Z1095,Z7104,Z1095,Z1095⟩,⟨Z2313,Z7849,Z2313,Z2313⟩,Z3412,Z5649⟩,⟨⟨Z1482,(R (R (R Z7237 u21 21) u74 74) u85 85),Z1482,Z1482⟩,(R u112 Z2487 112),Z3759,(R Z6198 u74 74)⟩,⟨⟨(R Z1759 u97 97),(R (R (R Z7489 u21 21) u82 82) u85 85),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2823,Z4916,Z6710⟩⟩,⟨⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z2136,(R (R Z7661 u21 21) u85 85),Z2136,Z2136⟩,(R u54 Z3175 54),Z5264⟩,⟨⟨(R Z1200 u85 85),(R Z7127 u89 89),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2352 48),Z3493,Z5743⟩,⟨⟨(R u32 Z1535 32),(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2668,Z3820,(R Z6328 u77 77)⟩,⟨⟨Z1844,(R (R Z7513 u82 82) u89 89),Z1844,Z1844⟩,Z2959,Z5064,(R (R (R Z6753 u68 68) u74 74) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18523 ok18523)
