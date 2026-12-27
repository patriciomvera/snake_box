import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s37783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 8560181040999756775438) (lf 57349)) (node (lf 1318945) (lf 7822347312344609701912) (lf 8560181070686570725444) (lf 1318945)) (node (lf 43435608825863) (lf 9150485882748046737466) (lf 43435608825863) (lf 43435608825863)) (node (lf 17114587343) (lf 13154656324) (lf 17114587343) (lf 17114587343))) (node (node (lf 95118293049483) (lf 3424599) (lf 9076680871163843870740) (lf 95118293049483)) (node (lf 1062952877965025420) (lf 8855355975473992138780) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928820162629) (lf 725160912994074632) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 9076437670186895654920) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 6420169578360718196752) (lf 135249997512726) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 9371873817837565493278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7583965201) (lf 1157532865903755278) (lf 7583965201) (lf 7583965201)) (node (lf 8523800631) (lf 9076707886164538376200) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064574955225115) (lf 7527028270378879615000) (lf 9076870032243798425638) (lf 1270064574955225115)) (node (lf 12684992669) (lf 7822320301741961707564) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 909815645750247450) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 1107962482066341900) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3506479) (lf 135249460641806) (lf 2617368583)) (node (lf 15302295720) (lf 9372080980121890029592) (lf 130855037943876) (lf 15302295720)) (node (lf 57729259987013) (lf 8855365006862502707272) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 1044946175029739594) (lf 2105567) (lf 2105567))) (node (node (lf 43433863553039) (lf 3228009) (lf 9076870022348193775636) (lf 43433863553039)) (node (lf 855780697969049742) (lf 7379454321087469649950) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724033677) (lf 1157552656710696968) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 7305586267904576503816) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136316053) (lf 7379481334988652527632) (lf 8560172040397571784730) (lf 117110136316053)) (node (lf 3825655861) (lf 7600869298665473605672) (lf 3825655861) (lf 3825655861)) (node (lf 14363033746) (lf 725164212334313492) (lf 14363033746) (lf 14363033746)) (node (lf 13872528070709319761976) (lf 9076437672385918910476) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 6862900449933387776138) (lf 7379481339386699038744) (lf 909835981346619434) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 8043618181331607306286) (lf 12819325103) (lf 12819325103)) (node (lf 14832853147) (lf 1157536166049300518) (lf 14832853147) (lf 14832853147)) (node (lf 3211529) (lf 8707908114877520871436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760533807327459983364) (lf 3506497) (lf 8781343814799604269076) (lf 79791760533807327459983364)) (node (lf 10920724719606218145800) (lf 9371657643955939688476) (lf 8707908148962381332554) (lf 10920724719606218145800)) (node (lf 128106595147913) (lf 9150666036628746534988) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908965) (lf 1071986464491683948) (lf 1908965) (lf 1908965))) (node (node (lf 927828394321764490) (lf 3457393) (lf 1044917583901704214) (lf 927828394321764490)) (node (lf 11879702697) (lf 7379508364282998194206) (lf 11879702697) (lf 11879702697)) (node (lf 61028197523471) (lf 693631317086257164) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 8560036922513145774088) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10256777044239291965446) (lf 5829873772398985314328) (lf 130852219371546) (lf 10256777044239291965446)) (node (lf 12416524441) (lf 8043618178033072422952) (lf 12416524441) (lf 12416524441)) (node (lf 990910679573102740) (lf 1157536164841340948) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2072701) (lf 7231799293808627335180) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 9150395792063801491480) (lf 1108015258624950314) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 9298276001523035996206) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 141302814277674) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 6124994650483552600078) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624270987) (lf 3539273) (lf 9932455956) (lf 13624270987)) (node (lf 15637749897) (lf 6863008536317934354460) (lf 130857722298476) (lf 15637749897)) (node (lf 120410416455883) (lf 9372081014206750490710) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 7305541231908302716936) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697059465) (lf 3375485) (lf 7453376400973216923670) (lf 114908697059465)) (node (lf 1387141674337476628) (lf 9371783745845017919518) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 131405532684431) (lf 1157555955514064908) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 9127215112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252200188107210772) (lf 7379409281792660979736) (lf 8707745999584586399782) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 9150548923247225389096) (lf 4094124077) (lf 4094124077)) (node (lf 16577650887) (lf 1044923634303172630) (lf 16577650887) (lf 16577650887)) (node (lf 17114718431) (lf 9076545758776975998988) (lf 17114718431) (lf 17114718431))) (node (node (lf 52231030431771) (lf 8855274908481676066840) (lf 1044946171204288562) (lf 52231030431771)) (node (lf 46734412161093) (lf 8855337975369133785142) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 129753177489458) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 891790796242894862) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 872488965) (lf 3195179) (lf 9076689875064563744782) (lf 872488965)) (node (lf 270353) (lf 9150512885654113337368) (lf 8560199085085080240196) (lf 270353)) (node (lf 1468216364308684806) (lf 9371864826031473524794) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 778333) (lf 1157560357318737988) (lf 778333) (lf 778333))) (node (node (lf 112710479126669) (lf 3162463) (lf 9076689878363098628116) (lf 112710479126669)) (node (lf 34637770743847) (lf 8043735265026314502172) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947084) (lf 747686057956655112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441600868396) (lf 666607514460258312) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 46732801187861) (lf 9371648630159615164432) (lf 91269800181786) (lf 46732801187861)) (node (lf 135802102669463) (lf 9298140884738121613342) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027448465) (lf 1157536164438687758) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 9076842994153359736840) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 87421711769739) (lf 8043537104443686584344) (lf 111055640870954) (lf 87421711769739)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1157555956453589018) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 107761535320076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 7453160227091591118868) (lf 4765048839)) (node (lf 1324083581899038726) (lf 6641539521041959993372) (lf 8707773038774536716358) (lf 1324083581899038726)) (node (lf 57730333745221) (lf 8855401035659521736776) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105565) (lf 1071967772794011722) (lf 2105565) (lf 2105565))) (node (node (lf 9961593105863934074886) (lf 3195245) (lf 9076491721079005593622) (lf 9961593105863934074886)) (node (lf 8781505959783715618958) (lf 9150341752166807830558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 1157555955245629448) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 8781325793804024987656) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813074) (lf 6863008529720864587792) (lf 7453376403172240179226) (lf 954862087250813074)) (node (lf 8120639541) (lf 7379517376979811090472) (lf 8120639541) (lf 8120639541)) (node (lf 48933972254741) (lf 1157516373631746068) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058409375531192) (lf 666609713483513868) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 8043618171440365453450) (lf 7895990173451506008088) (lf 13288128554) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 9371846805035894243374) (lf 12819292319) (lf 12819292319)) (node (lf 14967070875) (lf 1071947981584711718) (lf 14967070875) (lf 14967070875)) (node (lf 3293453) (lf 129751768203276) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110511187435657) (lf 3195205) (lf 747678905359712276) (lf 110511187435657)) (node (lf 11879653543) (lf 7600815248872875294748) (lf 8781713139655863271498) (lf 11879653543)) (node (lf 128106595131529) (lf 9372081008709192351820) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 15972810785) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3359091) (lf 909809593067388950) (lf 1187857)) (node (lf 11879686289) (lf 7527091324072197799966) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 88520081621004) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773255855) (lf 882780298319052808) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 100615985504407) (lf 6715317487938654404632) (lf 891803990382428198) (lf 100615985504407)) (node (lf 33539064487979) (lf 8043681228427855724584) (lf 33539064487979) (lf 33539064487979)) (node (lf 65427317907479) (lf 10805739540) (lf 65427317907479) (lf 65427317907479)) (node (lf 14020102025498287898684) (lf 6125012663782550487052) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 103914386137229) (lf 7600878297068635340824) (lf 891820483057057842) (lf 103914386137229)) (node (lf 1548473) (lf 7822320306140008218676) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 141303216980010) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 7305586271203111387150) (lf 3227927) (lf 3227927)))) (node (node (node (lf 15944059559941) (lf 3260747) (lf 909808493555761172) (lf 15944059559941)) (node (lf 163830319906859) (lf 7379535384781250838556) (lf 163830319906859) (lf 163830319906859)) (node (lf 981897982156300426) (lf 9372081016405773746266) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1117024664621449384) (lf 76974940848136) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 108861718052886) (lf 7674638256168252850316)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 8781587041621250719886) (lf 725160913396727822) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107210014896) (lf 8781532959386884407304) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119307280507017) (lf 7895918115857467949080) (lf 108862791794726) (lf 119307280507017)) (node (lf 4094074909) (lf 9372026945722454507560) (lf 4094074909) (lf 4094074909)) (node (lf 135804116066455) (lf 1157555956185153558) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056895) (lf 909804095509184524) (lf 1056895) (lf 1056895))) (node (node (lf 52231030431759) (lf 7527172385566955733016) (lf 1107996566926999602) (lf 52231030431759)) (node (lf 1459208065542299652) (lf 7896134305132256542774) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376054815) (lf 2105394) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 882783596854001678) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 4630618117) (lf 3326251) (lf 9076707889463073259534) (lf 4630618117)) (node (lf 1319057) (lf 8043744270026546003992) (lf 9076707919149887209540) (lf 1319057)) (node (lf 117661570236615) (lf 9298140900131284402234) (lf 117661570236615) (lf 117661570236615)) (node (lf 761937) (lf 1157552660871446598) (lf 761937) (lf 761937))) (node (node (lf 918820095555379338) (lf 3408225) (lf 9076707892761608142868) (lf 918820095555379338)) (node (lf 61027123585067) (lf 9371927859933582409756) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724082829) (lf 88519813251080) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 8559955857719852957704) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86321931657363) (lf 7379409277394614468624) (lf 10335109146) (lf 86321931657363)) (node (lf 135801968320663) (lf 9298275992726942973982) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027399313) (lf 1157554856136638478) (lf 14027399313) (lf 14027399313)) (node (lf 139654621749430) (lf 9076870015751124008968) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 120407060603027) (lf 9371702677753190219800) (lf 409642) (lf 120407060603027)) (node (lf 8523341883) (lf 8855419034664868462636) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 91270269976614) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 8707754992490189996044) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541129293829) (lf 3227961) (lf 6125012668180596998164) (lf 22541129293829)) (node (lf 100067236446375) (lf 7526983236581629083676) (lf 8781695123058330501190) (lf 100067236446375)) (node (lf 114912455614661) (lf 9372026963314640552008) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777825) (lf 1107996569813041226) (lf 1777825) (lf 1777825))) (node (node (lf 113809185431691) (lf 3211631) (lf 7305658333195195957270) (lf 113809185431691)) (node (lf 7583703087) (lf 7600833264370896437278) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 1157560353292206088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 7231817306008113594376) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 17044108140551) (lf 7600959357463881646096) (lf 9076689881661633511450) (lf 17044108140551)) (node (lf 94300641405253634983526424) (lf 8043600163634562908200) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1531274456545656852) (lf 88520618557460) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 17114554555) (lf 7453151215494289850380) (lf 17114554555) (lf 17114554555))) (node (node (lf 33537051025421) (lf 9297942723055982067736) (lf 13556596778) (lf 33537051025421)) (node (lf 17114325151) (lf 8855364992568851546158) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 8657453098) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 135249326424076) (lf 3293455) (lf 3293455)))) (node (node (node (lf 109961364504713) (lf 3162439) (lf 8707610881700160389140) (lf 109961364504713)) (node (lf 97318121824393) (lf 8043555121041219354652) (lf 9076870052035007725642) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 9372026966613175435342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 1157560360137310318) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854089) (lf 3408249) (lf 10066739222) (lf 26939175854089)) (node (lf 16174686353) (lf 7527109338470707314718) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 141296639819788) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144046262788145326) (lf 1071931485487185928) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 819742003801809042) (lf 7600761203478323494936) (lf 11140415526) (lf 819742003801809042)) (node (lf 32439015923739) (lf 8855355982071061905448) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384967) (lf 1157509776696098838) (lf 14564384967) (lf 14564384967)) (node (lf 69826975227999) (lf 8559982881516640485388) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8117414157133615939724) (lf 9150404799263056248856) (lf 1071964470836232242) (lf 8117414157133615939724)) (node (lf 1515697) (lf 8855364995867386429492) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 141303753916458) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 84671925010446) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42333143932933) (lf 3457357) (lf 9932521492) (lf 42333143932933)) (node (lf 59926403964941) (lf 8855274910680699322396) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 9372081032898448162936) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 5682236760618164142088) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 3383707) (lf 9076707893861119770646) (lf 10403094675)) (node (lf 65424767508503) (lf 7600977379558972555294) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436465229) (lf 725164211931660302) (lf 5436465229) (lf 5436465229)) (node (lf 974899) (lf 8560181037701221892104) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576584) (lf 9297870665461944008728) (lf 8707908129171172032550) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 7600842279266732589100) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 1157560354231730198) (lf 5973401673) (lf 5973401673)) (node (lf 2105599) (lf 1107962482066276364) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550798350) (lf 8043681219631762702360) (lf 1108013059601662002) (lf 86441664369572614550798350)) (node (lf 125907840344261) (lf 9150666024534118629430) (lf 125907840344261) (lf 125907840344261)) (node (lf 105785658223678075989245982) (lf 1157536168062566468) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522847) (lf 1062927584633176078) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1543577607) (lf 3457325) (lf 9076842997451894620174) (lf 1543577607)) (node (lf 15369412781) (lf 9150666008041444212760) (lf 9076843027138708570180) (lf 15369412781)) (node (lf 14362984647) (lf 7600977402648716738632) (lf 14362984647) (lf 14362984647)) (node (lf 106390194915959185433296928) (lf 1157555959406379078) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1171471) (lf 3514795) (lf 8781713109969049321492) (lf 1171471)) (node (lf 131403519221927) (lf 6420223629252828135454) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629963) (lf 1157533965012746248) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091565) (lf 5682272789415183171592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670547) (lf 6715371526736136437776) (lf 1062934181702942746) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 6641611585233067819048) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14698586259) (lf 17248141326) (lf 14698586259) (lf 14698586259)) (node (lf 2039929) (lf 7231763265011608305676) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 7600833261072361553944) (lf 1062957271447273514) (lf 102815008776339)) (node (lf 4228243487) (lf 9298276000423524368428) (lf 4228243487) (lf 4228243487)) (node (lf 1558297154291458074) (lf 1157532867514368038) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3522821) (lf 8560199054298754662412) (lf 3522821) (lf 3522821)))) (node (node (node (lf 40133852274697) (lf 3375425) (lf 7305604288900155785236) (lf 40133852274697)) (node (lf 12215238823) (lf 8043492070646436053020) (lf 9076861042636729712710) (lf 12215238823)) (node (lf 128107132035271) (lf 9298086866831360507980) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 1157555961688080488) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955787) (lf 3342703) (lf 9076545764274534137878) (lf 113810124955787)) (node (lf 3288670225) (lf 7379481342685233922078) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556295) (lf 666609719321985036) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192090831) (lf 9076491713382424199176) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47832447049751) (lf 9150666003643397701648) (lf 127553684439066) (lf 47832447049751)) (node (lf 16711622839) (lf 7379535391378320605224) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 1157532866306408468) (lf 14832804037) (lf 14832804037)) (node (lf 139654889947322) (lf 81373255860236) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 85835946946058649289785356) (lf 7527082313574408159256) (lf 15570108458) (lf 85835946946058649289785356)) (node (lf 516145) (lf 8855419035764380090414) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 141300532297770) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 7453151216593801478158) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597722763) (lf 3342663) (lf 882786895388819476) (lf 9597722763)) (node (lf 128104447402121) (lf 7379481341585722294300) (lf 9076861061328427384936) (lf 128104447402121)) (node (lf 50033081294923) (lf 9372081013107238862932) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361843598065704) (lf 5534653800828964536328) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 8560172038198548529174) (lf 82209907429036952849055752)) (node (lf 1378133375436881971) (lf 8043618172535514284062) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439694991) (lf 1044923633632083980) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991999184944) (lf 891787497708077064) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 963870386419851410) (lf 6420178589958019465240) (lf 1062940778772709414) (lf 963870386419851410)) (node (lf 12819325083) (lf 9150512894450206359592) (lf 12819325083) (lf 12819325083)) (node (lf 119311441649815) (lf 141297310908438) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457138711701987074490430) (lf 7231871351402665394188) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 34636696870935) (lf 7527109335172172431384) (lf 1044943972181000242) (lf 34636696870935)) (node (lf 2105521) (lf 8855274924974350483510) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 111061479538738) (lf 16980353181) (lf 16980353181)) (node (lf 3195163) (lf 91268994875406) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9887797121271134789636) (lf 3391829) (lf 8560172037099036901396) (lf 9887797121271134789636)) (node (lf 15906250925) (lf 8043681221830785957916) (lf 15906250925) (lf 15906250925)) (node (lf 59928551710789) (lf 141303753916449) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 7231763262812585050120) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269907) (lf 6715299469142098378768) (lf 8781713111068560949270) (lf 1269907)) (node (lf 65424633258007) (lf 9371864810638310735902) (lf 65424633258007) (lf 65424633258007)) (node (lf 7583965261) (lf 88520215838734) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 9076689871766028861448) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50029859676187) (lf 6641584554839210524696) (lf 8781713119864653971494) (lf 50029859676187)) (node (lf 16980091067) (lf 9371765739143089799212) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 882794047985975322) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 1044912086343630860) (lf 3162371) (lf 3162371))) (node (node (lf 8191075032088930599054) (lf 9371846792941266337816) (lf 15972810802) (lf 8191075032088930599054)) (node (lf 125358554284229) (lf 7527172404258653405242) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967070879) (lf 1157552660737228868) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 8781532962685419290638) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 17314136068) (lf 3506473) (lf 8707754993589701623822) (lf 17314136068)) (node (lf 270367) (lf 7896134288639582126104) (lf 8707755023276515573828) (lf 270367)) (node (lf 47833655336967) (lf 8043699252721969889338) (lf 47833655336967) (lf 47833655336967)) (node (lf 14966972575) (lf 13154394180) (lf 14966972575) (lf 14966972575))) (node (node (lf 112710479093899) (lf 3359067) (lf 7453376399873705295892) (lf 112710479093899)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 1157506477221642248) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 5534689829625983565832) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29138736029701) (lf 6862891436130552741904) (lf 7231871359099246788634) (lf 29138736029701)) (node (lf 93696104730989123407757334) (lf 8043744273325080887326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027448525) (lf 891801246435426318) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 8707908112678497615880) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270064576834273307) (lf 7600815246673852039192) (lf 135251071254566) (lf 1270064576834273307)) (node (lf 16980091053) (lf 7600977387255553949740) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 1044923634571608090) (lf 14564384969) (lf 14564384969)) (node (lf 3252619) (lf 7305793435686459179020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 6124994653782087483412) (lf 4764852231)) (node (lf 15302295724) (lf 6198817663272125448220) (lf 9076870048736472842308) (lf 15302295724)) (node (lf 40136939708425) (lf 9150512912042392404040) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 1157552661139882058) (lf 1826977) (lf 1826977))) (node (node (lf 25840603750407) (lf 3309929) (lf 135249863294996) (lf 25840603750407)) (node (lf 1071961176731410598) (lf 7527028273677414498334) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130306960629957) (lf 1062938031873163272) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 7453160220494521352200) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136348821) (lf 7527055287578597376016) (lf 8781532969282489057306) (lf 117110136348821)) (node (lf 3825655833) (lf 7822230227550390878248) (lf 3825655833) (lf 3825655833)) (node (lf 14631469202) (lf 693635715132768276) (lf 14631469202) (lf 14631469202)) (node (lf 1153058410315186392) (lf 5534689831825006821388) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8043492070650799079562) (lf 7527055291976643887128) (lf 1044943972181000234) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 7600959373956556062766) (lf 12819325087) (lf 12819325087)) (node (lf 14832853195) (lf 1157552658723962918) (lf 14832853195) (lf 14832853195)) (node (lf 3178765) (lf 8781695091172493295628) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 84672327663636) (lf 79791760605864921497911300)) (node (lf 10920940892388331929608) (lf 6420223628153316507676) (lf 8781695125257353756746) (lf 10920940892388331929608)) (node (lf 128107132035269) (lf 9372026965513663807564) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 1157555961956515948) (lf 15906676933) (lf 15906676933))) (node (node (lf 927837190414786698) (lf 3482023) (lf 10066673686) (lf 927837190414786698)) (node (lf 11879702673) (lf 7600869293167915466782) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929432590) (lf 1157509776025010188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 8707610875103090622472) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 87421443301523) (lf 6198808653873847435288) (lf 9076870025646728658970) (lf 87421443301523)) (node (lf 16711622825) (lf 7600959370658021179432) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 1044923634168954900) (lf 1761367) (lf 1761367)) (node (lf 1711438235534458940) (lf 7305586270103599759372) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 86322065875085) (lf 6863008534118911098904) (lf 15972810794) (lf 86322065875085)) (node (lf 1564849) (lf 9372062977818008420398) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 129753177489450) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 675618012249899022) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13624369291) (lf 3162443) (lf 1107966880112787476) (lf 13624369291)) (node (lf 8560118009301034123400) (lf 7379517370382741323804) (lf 9076870070726705397868) (lf 8560118009301034123400)) (node (lf 113813212455051) (lf 9150666044325327929434) (lf 113813212455051) (lf 113813212455051)) (node (lf 132506789159081) (lf 7453115184498247565320) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316510998665) (lf 3391869) (lf 8560181045397803286550) (lf 97316510998665)) (node (lf 12416622741) (lf 7527172388865490616350) (lf 12416622741) (lf 12416622741)) (node (lf 131406606491791) (lf 10805673996) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107217) (lf 1107960283043086344) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84628054252200188107210760) (lf 7526983234382605828120) (lf 8781532975879558823974) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 8855419032465845207080) (lf 4094124061) (lf 4094124061)) (node (lf 14430036119) (lf 1044917585579933718) (lf 14430036119) (lf 14430036119)) (node (lf 140204310388927) (lf 76969169731596) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 34636696838159) (lf 9150422813661565763608) (lf 1062960569982206002) (lf 34636696838159)) (node (lf 42336097181701) (lf 9150485880549023481910) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087583) (lf 130852689133618) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 1044913185855193102) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1409359877) (lf 3244331) (lf 8560199055398266290190) (lf 1409359877)) (node (lf 1319071) (lf 9298086838244058185752) (lf 8707773037675025088580) (lf 1319071)) (node (lf 1468220762355195910) (lf 8043708259921224646714) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 778329) (lf 909835987185123398) (lf 778329) (lf 778329))) (node (node (lf 112711552868493) (lf 3293535) (lf 8560199058696801173524) (lf 112711552868493)) (node (lf 25841409253391) (lf 8855419025868775440412) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 1157516372826439688) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639371844329504812) (lf 666607514997129224) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10182836931263069331460) (lf 6346391609265000529936) (lf 9076545766473557393434) (lf 10182836931263069331460)) (node (lf 105015642742935) (lf 9371927861033094037534) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027432137) (lf 1044923633766301710) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 129751499767816) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008792731) (lf 8855193843688383250456) (lf 127550328553514) (lf 102815008792731)) (node (lf 4228341815) (lf 9371864818334892130348) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 10805788698) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 9076680866765797359628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3424565) (lf 8559964871516177481748) (lf 1122313)) (node (lf 1324087979945549830) (lf 6715326497336932417564) (lf 8781560015069509140550) (lf 1324087979945549830)) (node (lf 57729259970569) (lf 9150548940839411433544) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 1157555959674814538) (lf 1810593) (lf 1810593))) (node (node (lf 9961593105864873598982) (lf 3244397) (lf 747680004334469142) (lf 9961593105864873598982)) (node (lf 1071961176664227982) (lf 6862963501421172195358) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898132676) (lf 10805641224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574799) (lf 82472499068936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087519248530) (lf 9371765723749927010320) (lf 8560181047596826542106) (lf 954862087519248530)) (node (lf 3825541145) (lf 7600878305864728363048) (lf 3825541145) (lf 3825541145)) (node (lf 51132995510293) (lf 88520618491924) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114833115) (lf 666609714020384780) (lf 17114833115) (lf 17114833115))) (node (node (lf 8043618172539877081226) (lf 8043564126041450856472) (lf 1044946171204288554) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 7600977388355065577518) (lf 17114325175) (lf 17114325175)) (node (lf 1794251) (lf 1157555957258895398) (lf 1794251) (lf 1794251)) (node (lf 3326221) (lf 9076861010750892507148) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261177481) (lf 3227973) (lf 7231871355800711905300) (lf 110512261177481)) (node (lf 12416524455) (lf 6862963500321660567580) (lf 129755928952906) (lf 12416524455)) (node (lf 128107132035209) (lf 8855419053356566134862) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 15973228654) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9346855575561) (lf 3252619) (lf 1044917583901769750) (lf 9346855575561)) (node (lf 16174686381) (lf 8043600158137004769310) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 141296639754252) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788374734) (lf 891787497708011528) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 118208171548823) (lf 6862891440528599253016) (lf 909818389160345638) (lf 118208171548823)) (node (lf 33539064422427) (lf 9150485872852442087464) (lf 33539064422427) (lf 33539064422427)) (node (lf 65426780905495) (lf 17248190484) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980484317) (lf 693631311784656908) (lf 16980484317) (lf 16980484317))) (node (node (lf 121506572181645) (lf 7822239225953552613400) (lf 909834881834975282) (lf 121506572181645)) (node (lf 1548465) (lf 7896107282434980642868) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 1318954) (lf 16980353243) (lf 16980353243)) (node (lf 3277079) (lf 8707538820807587446798) (lf 3277079) (lf 3277079)))) (node (node (node (lf 24740957921293) (lf 3293515) (lf 1044916484390141972) (lf 24740957921293)) (node (lf 163831125213227) (lf 7600896313666168111132) (lf 163831125213227) (lf 163831125213227)) (node (lf 1053955576194228362) (lf 9298276037806919712880) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1080992018976014504) (lf 9076428662987640897544) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7674638256168252850312) (lf 3506557) (lf 8707773012386257649686) (lf 7674638256168252850312)) (node (lf 31339772796967) (lf 8043681222930297585694) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092566125297806) (lf 1157506477624295438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107209818288) (lf 107761266884616) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6789122479188201341064) (lf 8043492068447412797464) (lf 8781559997477323096102) (lf 6789122479188201341064)) (node (lf 8389107765) (lf 9372062974519473537064) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 10805755926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056893) (lf 1062926485121482764) (lf 1056893) (lf 1056893))) (node (node (lf 86440483642843358226989070) (lf 7600959361861928157208) (lf 1062977062656868402) (lf 86440483642843358226989070)) (node (lf 1459212463588810756) (lf 9371873831031705026614) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604047) (lf 891820489163980868) (lf 8523604047) (lf 8523604047)) (node (lf 3522845) (lf 891790796242960398) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 4630683653) (lf 3375405) (lf 8707908115977032499214) (lf 4630683653)) (node (lf 12148121769) (lf 9150548914451132366872) (lf 8707908145663846449220) (lf 12148121769)) (node (lf 117661570236615) (lf 9371927876426256826426) (lf 117661570236615) (lf 117661570236615)) (node (lf 1056861) (lf 1062958374515998790) (lf 1056861) (lf 1056861))) (node (node (lf 918828891648401546) (lf 3440993) (lf 8781695095570539806740) (lf 918828891648401546)) (node (lf 61026049810447) (lf 9372026939125384740892) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793849541) (lf 882794046778015752) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091621) (lf 8781316786604770230280) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 99516071190675) (lf 7526983229984559317008) (lf 1107970178647670810) (lf 99516071190675)) (node (lf 855785096552431766) (lf 9372080983420424912926) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16174948497) (lf 1071945231530573838) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371592886) (lf 135249057988616) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 102814874558603) (lf 6420241640352802766872) (lf 135247849472042) (lf 102814874558603)) (node (lf 4228309039) (lf 9298140892434703007788) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 141298384584742) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 8781541968785162420236) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133315338245) (lf 3359035) (lf 693635709294297108) (lf 40133315338245)) (node (lf 100067236446375) (lf 7600770212876601507868) (lf 127556637229126) (lf 100067236446375)) (node (lf 119310502125765) (lf 9372062992111659581512) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105553) (lf 1157560357721391178) (lf 2105553) (lf 2105553))) (node (node (lf 113810124972175) (lf 3244399) (lf 8707610882799672016918) (lf 113810124972175)) (node (lf 3288703017) (lf 8043555122140730982430) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 725157614727577612) (lf 1695823) (lf 1695823)) (node (lf 1648386740367253582) (lf 7305604282303086018568) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 30238650343447) (lf 7600977371862391160848) (lf 111061009776666) (lf 30238650343447)) (node (lf 12416639157) (lf 8855256902879259574312) (lf 12416639157) (lf 12416639157)) (node (lf 12544200349672429617172) (lf 81372517908500) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 15772377275) (lf 8559955859918876213260) (lf 15772377275) (lf 15772377275))) (node (node (lf 51129237069837) (lf 9371729699350954491928) (lf 1107996566926999594) (lf 51129237069837)) (node (lf 9371806279240076607646) (lf 9150512897748741242926) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869909) (lf 107762944606250) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 666610813532012558) (lf 3326223) (lf 3326223)))) (node (node (node (lf 109962438246537) (lf 3211591) (lf 91269397528596) (lf 109962438246537)) (node (lf 128104984289447) (lf 9297933718055750565916) (lf 135253487173706) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 9372062995410194464846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098120) (lf 16510099574) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 44531361898505) (lf 3424633) (lf 1107967979624480790) (lf 44531361898505)) (node (lf 32439284441139) (lf 7600896314765679738910) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 882794047046451212) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144045712696787118) (lf 9127149576) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 963857191877664914) (lf 8043483061248158040088) (lf 1107976775717437478) (lf 963857191877664914)) (node (lf 11584834534455804051498) (lf 9371864816135868874792) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16577667287) (lf 747686058896179222) (lf 16577667287) (lf 16577667287)) (node (lf 14093889002893308969054) (lf 84671790792716) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 8117414157133615890572) (lf 9297978751853001097240) (lf 13153894450) (lf 8117414157133615890572)) (node (lf 1515681) (lf 9372026952319524274228) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 107762944606258) (lf 14832803997) (lf 14832803997)) (node (lf 3473689) (lf 747675606824828942) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 1107966880112853012) (lf 42334217805837)) (node (lf 11068316686594672508940) (lf 9150422815860589019164) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 44535388921925) (lf 88520216551438) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941739) (lf 6124958618387998687240) (lf 1941739) (lf 1941739))) (node (node (lf 1220755) (lf 3506559) (lf 8781695096670051434518) (lf 1220755)) (node (lf 34638307680279) (lf 8043699237328807100446) (lf 34638307680279) (lf 34638307680279)) (node (lf 7583965263) (lf 1157509776159227918) (lf 7583965263) (lf 7583965263)) (node (lf 24831246386) (lf 8707754990291166740488) (lf 24831246386) (lf 24831246386))) (node (node (lf 7969822190145161560200) (lf 9371657641756916432920) (lf 8781695105466144456742) (lf 7969822190145161560200)) (node (lf 12685107381) (lf 8855220876281263800364) (lf 12685107381) (lf 12685107381)) (node (lf 8120901719) (lf 747686059164614682) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 882782497342373900) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550765582) (lf 8855337958876459368472) (lf 1071986461069115442) (lf 86441664369572614550765582)) (node (lf 125908377215173) (lf 9372026953419035902006) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070935) (lf 1044942872669356065) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 1071934784022134798) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 2617319431) (lf 3506477) (lf 8781713106670514438158) (lf 2617319431)) (node (lf 12081004712) (lf 9372026936926361485336) (lf 8781713136357328388164) (lf 12081004712)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 13288874054) (lf 1827037) (lf 1827037))) (node (node (lf 25839664226311) (lf 3539297) (lf 129752305074196) (lf 25839664226311)) (node (lf 105015105872015) (lf 6641584558137745408030) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849485) (lf 909815644542287880) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 6124994647185017716744) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283283) (lf 7527046280379342618640) (lf 1071941381091901466) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 6715398561528040243240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698602643) (lf 1107974028549603342) (lf 14698602643) (lf 14698602643)) (node (lf 13872528070710259417176) (lf 7305550241306580729868) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 120407194820755) (lf 6641611576436974796824) (lf 1071964470836232234) (lf 120407194820755)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 1558296054712582170) (lf 891803996489564198) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3408193) (lf 7453178241490100633620) (lf 40134926016521)) (node (lf 1384489) (lf 8855148809891132719132) (lf 130855172161606) (lf 1384489)) (node (lf 114912455614601) (lf 8855419052257054507084) (lf 114912455614601) (lf 114912455614601)) (node (lf 1917156) (lf 15570575464) (lf 1917156) (lf 1917156))) (node (node (lf 113811198697611) (lf 3375473) (lf 882787994900447254) (lf 113811198697611)) (node (lf 7583703081) (lf 7600842271570151194654) (lf 7583703081) (lf 7583703081)) (node (lf 43435743043599) (lf 1157506477490077708) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090799) (lf 747672308289945608) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256632915856673923078) (lf 9372026932528314974224) (lf 9076843004048964386842) (lf 10256632915856673923078)) (node (lf 12416622761) (lf 7600896320263237877800) (lf 12416622761) (lf 12416622761)) (node (lf 14832803989) (lf 891801246838079508) (lf 14832803989) (lf 14832803989)) (node (lf 1144052859522465978) (lf 9076464693983683182604) (lf 1144052859522465978) (lf 1144052859522465978))) (node (node (lf 85837127537679366701088780) (lf 7600869289869380583448) (lf 1108013059601661994) (lf 85837127537679366701088780)) (node (lf 1056829) (lf 9150666020136072118318) (lf 1056829) (lf 1056829)) (node (lf 6241820749) (lf 111061479538730) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 8559955861018387841038) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10403029131) (lf 3424585) (lf 909808493555695636) (lf 10403029131)) (node (lf 15637815465) (lf 7600842270470639566876) (lf 130857453863016) (lf 15637815465)) (node (lf 181424653697099) (lf 9150666042126304673878) (lf 181424653697099) (lf 181424653697099)) (node (lf 136904835899561) (lf 630578717441228808) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 79724190736521) (lf 3539321) (lf 8781532967083465801750) (lf 79724190736521)) (node (lf 1482805) (lf 8855274911780210950174) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 1157552656979132428) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 909801896485994504) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1253401) (lf 6641539518842936737816) (lf 11140481062) (lf 1253401)) (node (lf 104466222637210) (lf 7896161319033439420456) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038151) (lf 1157532866440626198) (lf 14967038151) (lf 14967038151)) (node (lf 17114783983) (lf 8560036924712169029644) (lf 17114783983) (lf 17114783983))) (node (node (lf 52228882915351) (lf 7600896311467144855576) (lf 1062958370958917682) (lf 52228882915351)) (node (lf 2105505) (lf 7822320307239519846454) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 141300800766002) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 9076545759876487626766) (lf 3244315) (lf 3244315)))) (node (node (node (lf 86321394720907) (lf 3424597) (lf 8707745989688981749780) (lf 86321394720907)) (node (lf 12684992653) (lf 9150485866255372320796) (lf 12684992653) (lf 12684992653)) (node (lf 42336231399437) (lf 725156514947497992) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925323) (lf 7305550239107557474312) (lf 1925323) (lf 1925323))) (node (node (lf 1220629) (lf 7526956208386795044880) (lf 129752439291926) (lf 1220629)) (node (lf 34638307581975) (lf 8043708244528061857822) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448785) (lf 141296773971982) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 8707773004689676255240) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738724379) (lf 6715371531134182948888) (lf 129753513033766) (lf 50031738724379)) (node (lf 12685058221) (lf 7379535393577343860780) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 882790198017556506) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 1062926485121548300) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104918) (lf 7600977376260437671960) (lf 1108016358136594482) (lf 8191210140627843104918)) (node (lf 125358554316997) (lf 7822320309438543102010) (lf 125358554316997) (lf 125358554316997)) (node (lf 14967038159) (lf 1157554859760517188) (lf 14967038159) (lf 14967038159)) (node (lf 3309863) (lf 107761669537806) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1204363) (lf 3522857) (lf 8781541969884674048014) (lf 1204363)) (node (lf 270365) (lf 8043708241229526974488) (lf 8781541999571487998020) (lf 270365)) (node (lf 1468220762757857351) (lf 8855355991966666555450) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587295) (lf 17248583748) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835723) (lf 3391835) (lf 8781541973183208931348) (lf 112711552835723)) (node (lf 26941189349415) (lf 9371864809538799108124) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 725162012505718792) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 5682263782215928414216) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801155093) (lf 7600761199080276983824) (lf 8560036932408750424090) (lf 46732801155093)) (node (lf 101717107859607) (lf 8855419026968287068190) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448521) (lf 1157533965415399438) (lf 14027448521) (lf 14027448521)) (node (lf 13798732086666477617206) (lf 8781695088973470040072) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 1270064576834289691) (lf 7822176175558769311768) (lf 107756703334442) (lf 1270064576834289691)) (node (lf 16980091037) (lf 8043699245025388494892) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 1157552657918656538) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 7453367388276404027404) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3277107) (lf 675621311321653268) (lf 2617434119)) (node (lf 1368103) (lf 6346391615862070296604) (lf 135253084520516) (lf 1368103)) (node (lf 57729796874311) (lf 9371873840927309676616) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810649) (lf 1062960573539254346) (lf 1810649) (lf 1810649))) (node (node (lf 43433863667727) (lf 3342697) (lf 693636809342795798) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 7822176178857304195102) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121509793800333) (lf 1157554855733985288) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 8559964864919107715080) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 810733705035423890) (lf 7600842263873569800208) (lf 107762474844186) (lf 810733705035423890)) (node (lf 8120639543) (lf 7896017203845363302440) (lf 8120639543) (lf 8120639543)) (node (lf 14631485586) (lf 1157509776561881108) (lf 14631485586) (lf 14631485586)) (node (lf 1153058410315055288) (lf 5682263784414951669772) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8043618172539944263826) (lf 7600842268271616311320) (lf 1062958370958917674) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 7822320302841473335342) (lf 17114325179) (lf 17114325179)) (node (lf 14967070923) (lf 1062940782329954342) (lf 14967070923) (lf 14967070923)) (node (lf 3244301) (lf 127552744914956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869319544422404) (lf 3547567) (lf 9076491719979493965844) (lf 79791760605869319544422404)) (node (lf 89464347826477860678582280) (lf 6862945485923151052828) (lf 127556905664586) (lf 89464347826477860678582280)) (node (lf 114912455598217) (lf 9298276018015710412876) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 17248911468) (lf 1941733) (lf 1941733))) (node (node (lf 927837191354318991) (lf 3506545) (lf 882787994900512790) (lf 927837191354318991)) (node (lf 16174686383) (lf 6863008537417445982238) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 747686058225090572) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485231) (lf 91268592222216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834835) (lf 6420169582758764707864) (lf 135250265948186) (lf 100615582834835)) (node (lf 16711622809) (lf 7822320299542938452008) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 1157552657516003348) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711438235534327868) (lf 8781325796003048243212) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 121506572230805) (lf 7379517368183718068248) (lf 1108016358136594474) (lf 121506572230805)) (node (lf 1564833) (lf 9372080992216517935150) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 141303082745898) (lf 8389369885) (lf 8389369885)) (node (lf 3162391) (lf 675618012786769934) (lf 3162391) (lf 3162391)))) (node (node (node (lf 909811796654784651) (lf 3195211) (lf 882786895388885012) (lf 909811796654784651)) (node (lf 32438747504683) (lf 8043600157037493141532) (lf 135255768875116) (lf 32438747504683)) (node (lf 120410282221707) (lf 9298239996915272777818) (lf 120410282221707) (lf 120410282221707)) (node (lf 136904835670185) (lf 8559919828922833928200) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697043081) (lf 3416479) (lf 8707754997987748134934) (lf 114908697043081)) (node (lf 12685058197) (lf 7600959365160463040542) (lf 12685058197) (lf 12685058197)) (node (lf 8781650092566125297862) (lf 17248124940) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 7305793433487435923464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84628054252200188107194376) (lf 7600770210677578252312) (lf 107763280150566) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 9150566937645734903848) (lf 8389107771) (lf 8389107771)) (node (lf 16577650839) (lf 1157552657650221078) (lf 16577650839) (lf 16577650839)) (node (lf 9445881518900173848766) (lf 882782497342308364) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52228882882575) (lf 9297996766251510611992) (lf 1071967769371164722) (lf 52228882882575)) (node (lf 1459212463857270853) (lf 9371846809433940754486) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054863) (lf 141303216980018) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 1062927584633110542) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 4630585349) (lf 3260715) (lf 8707773007988211138574) (lf 4630585349)) (node (lf 1319069) (lf 9371873814539030609944) (lf 8781560013969997512772) (lf 1319069)) (node (lf 1468220762757849094) (lf 8855419042361449857082) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 778321) (lf 1157536168196784198) (lf 778321) (lf 778321))) (node (node (lf 112711552966797) (lf 3318163) (lf 8781559987581718446100) (lf 112711552966797)) (node (lf 61026049810471) (lf 9150566931048665137180) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 88519813185544) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639378441399271468) (lf 7231790284410349322248) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 10182981059645284720644) (lf 6420178585559972954128) (lf 891797393312661530) (lf 10182981059645284720644)) (node (lf 135802505322663) (lf 9150666011339979096094) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432081) (lf 1157552657113350158) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 9076861008551869251592) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407194837147) (lf 9150341748868272947224) (lf 129749620244522) (lf 120407194837147)) (node (lf 4228341807) (lf 8855364991469339918380) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 17248239642) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 7453376395475658784780) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133315338247) (lf 3359031) (lf 82473304375316) (lf 40133315338247)) (node (lf 1324087980348203014) (lf 6862900449926877265948) (lf 111063962566726) (lf 1324087980348203014)) (node (lf 99135754527527676485877768) (lf 8855419050058031251528) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777873) (lf 13557309514) (lf 1777873) (lf 1777873))) (node (node (lf 87420906365067) (lf 3309933) (lf 747680004871340054) (lf 87420906365067)) (node (lf 3288719405) (lf 7379472335485979164702) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 17248092168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 9076473698983914684424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519273109) (lf 8043618164838932889616) (lf 8781541976481743814682) (lf 954862087519273109)) (node (lf 8120639529) (lf 7822239234749645635624) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429617172) (lf 81372517842964) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114685659) (lf 7231790286609372577804) (lf 17114685659) (lf 17114685659))) (node (node (lf 1286173) (lf 8855220865286147522584) (lf 1062960569982205994) (lf 1286173)) (node (lf 12819226783) (lf 8855355985369596788782) (lf 12819226783) (lf 12819226783)) (node (lf 14698504347) (lf 17248337958) (lf 14698504347) (lf 14698504347)) (node (lf 3211535) (lf 130851279847436) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261243017) (lf 3293509) (lf 7453232284685629177876) (lf 110512261243017)) (node (lf 11342766217) (lf 7379472334386467536924) (lf 9076861044835752968266) (lf 11342766217)) (node (lf 8560262142083443769540) (lf 9150666037728258162766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 17248927854) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175854093) (lf 3342711) (lf 1062931982679687190) (lf 26939175854093)) (node (lf 11879653521) (lf 9371765731446508404766) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 88520081686540) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788374702) (lf 909801896485928968) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118209782161559) (lf 7379400274593406222360) (lf 1044926379994726438) (lf 118209782161559)) (node (lf 34638576115755) (lf 9298059825442386935848) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856315822150) (lf 1107974028952256532) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1153060608667254972) (lf 7231817308207136849932) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8117288054694580748428) (lf 7896026202248525037592) (lf 1044942872669356082) (lf 8117288054694580748428)) (node (lf 1548449) (lf 8043681235024925491252) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 2105386) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 8781325797102559870990) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42333143965709) (lf 3342667) (lf 1062930883168059412) (lf 42333143965709)) (node (lf 163831125229611) (lf 7896044218846057807900) (lf 163831125229611) (lf 163831125229611)) (node (lf 1053962173263995018) (lf 9372063014101892137072) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1117020815994978472) (lf 5460875831733246869512) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 8781559988681230073878) (lf 7674638256168252833928)) (node (lf 31339772796951) (lf 9150485867354883948574) (lf 31339772796951) (lf 31339772796951)) (node (lf 8781650092566125265038) (lf 725162012908371982) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464106941382832) (lf 9076680864566774104072) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7969714099905612644488) (lf 8855148807692109463576) (lf 111061815083046) (lf 7969714099905612644488)) (node (lf 4094009373) (lf 9372080988917983051816) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 17248206870) (lf 1777753) (lf 1777753)) (node (lf 1056889) (lf 1071933684510441484) (lf 1056889) (lf 1056889))) (node (node (lf 86441664234464075638292494) (lf 7822320290746845429784) (lf 1071984262045827122) (lf 86441664234464075638292494)) (node (lf 1459212463857246212) (lf 9371900852629469298742) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6375989279) (lf 1157533969039278148) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 909805195020877838) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 9592613174099549683717) (lf 3391789) (lf 8781695092272004923406) (lf 9592613174099549683717)) (node (lf 15369347241) (lf 9371909843336049639448) (lf 8781695121958818873412) (lf 15369347241)) (node (lf 13826064583) (lf 9372026955618059157562) (lf 13826064583) (lf 13826064583)) (node (lf 729169) (lf 1157554859894734918) (lf 729169) (lf 729169))) (node (node (lf 918828892453707914) (lf 3473761) (lf 127553281785876) (lf 918828892453707914)) (node (lf 61026049777679) (lf 9372080982320913285148) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 1157532865501102088) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 81372987424776) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235091) (lf 7600770206279531741200) (lf 882790193923768346) (lf 117108257235091)) (node (lf 1107989974287311014) (lf 7379472340983537303592) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14698602709) (lf 1157555955648282638) (lf 14698602709) (lf 14698602709)) (node (lf 136356019486902) (lf 5460875833932270125068) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 120407060603019) (lf 7379472332187444281368) (lf 909834881834975274) (lf 120407060603019)) (node (lf 4228309023) (lf 9150666019036560490540) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 91270270042150) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 108861046964236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666164741) (lf 3391803) (lf 693635709831168020) (lf 22541666164741)) (node (lf 11678318759) (lf 7822131141761518780444) (lf 8781713137456840015942) (lf 11678318759)) (node (lf 128106595147973) (lf 9372081006510169096264) (lf 128106595147973) (lf 128106595147973)) (node (lf 1712289) (lf 1157554862176436328) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 3285391) (lf 8781397859094644441110) (lf 113811198713999)) (node (lf 3288702993) (lf 6715398556030482104350) (lf 3288702993) (lf 3288702993)) (node (lf 44535523139655) (lf 1157503178955145228) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648379043718479918) (lf 8559982879317617229832) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 47830836387863) (lf 9371864802941729341456) (lf 8707908122574102265882) (lf 47830836387863)) (node (lf 12416639145) (lf 9150404808059149271080) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 141297176690708) (lf 14564368581) (lf 14564368581)) (node (lf 139654890078426) (lf 8707529812508821061644) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 51131384569883) (lf 6715425574329711493144) (lf 1062977062656868394) (lf 51131384569883)) (node (lf 516157) (lf 9298086850338686091310) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 141300398063658) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 7231790287708884205582) (lf 3375377) (lf 3375377)))) (node (node (node (lf 109962438312073) (lf 3227975) (lf 9076545763175022510100) (lf 109962438312073)) (node (lf 101716168335497) (lf 9371720694350722990108) (lf 8781713156148537688168) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 9372081009808703979598) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098088) (lf 17248993398) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82209907429036952849072140) (lf 3449251) (lf 7305793441184017317910) (lf 82209907429036952849072140)) (node (lf 3691421747) (lf 7822257243650597011486) (lf 3691421747) (lf 3691421747)) (node (lf 113813078204559) (lf 1157532865769537548) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1107960283043020808) (lf 1974385) (lf 1974385))) (node (node (lf 963870386017198226) (lf 6198817661073102192664) (lf 882796790993535014) (lf 963870386017198226)) (node (lf 11584834534455804051482) (lf 7822347321140702724136) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384919) (lf 88520752709654) (lf 14564384919) (lf 14564384919)) (node (lf 14093889002893308837950) (lf 747674506776330252) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1302559) (lf 9371765728147973521432) (lf 1107993268392067122) (lf 1302559)) (node (lf 2105529) (lf 9372080995515052818484) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 108862456250418) (lf 16980353229) (lf 16980353229)) (node (lf 3490073) (lf 7231871352502177021966) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9887797112474236461060) (lf 3359055) (lf 7305793440084505690132) (lf 9887797112474236461060)) (node (lf 11068532865974057410572) (lf 9297996768450533867548) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928820162635) (lf 91270270689318) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726091) (lf 639585916695986184) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403111059) (lf 3539327) (lf 127553416003606) (lf 10403111059)) (node (lf 30239992635415) (lf 8855355976573503766558) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465169) (lf 747686058359308302) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 8781541966586139164680) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 6346436649659320827928) (lf 127554489745446) (lf 1269787)) (node (lf 12685107373) (lf 9297942734051098345516) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 141297579278362) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 891789696731332620) (lf 2105593) (lf 2105593))) (node (node (lf 122608365592731) (lf 9150485864056349065240) (lf 15838576690) (lf 122608365592731)) (node (lf 116561924391109) (lf 9372062982216054931510) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070927) (lf 1044942876494856260) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 9529868302) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 4764803079) (lf 3359023) (lf 129751902421006) (lf 4764803079)) (node (lf 125356406571176) (lf 9298275989428408090648) (lf 129755526299716) (lf 125356406571176)) (node (lf 44535120453701) (lf 9298077857433082495048) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 17248600134) (lf 1827033) (lf 1827033))) (node (node (lf 25840603766799) (lf 3178857) (lf 9076861015148939018260) (lf 25840603766799)) (node (lf 131404458746023) (lf 6715371534432717832222) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 1157536164036034568) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 675614714251886600) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339658901) (lf 9371720687753653223440) (lf 10335174682) (lf 99516339658901)) (node (lf 1107989974220062870) (lf 9150368779262130241576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14631485652) (lf 1157560353694859278) (lf 14631485652) (lf 14631485652)) (node (lf 13872528070710259286072) (lf 7453124193896525578252) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 102815008776331) (lf 6715398552731947221016) (lf 13153894442) (lf 102815008776331)) (node (lf 8523341855) (lf 7600878309163263246382) (lf 8523341855) (lf 8523341855)) (node (lf 14832853195) (lf 1157533967026012198) (lf 14832853195) (lf 14832853195)) (node (lf 3383707) (lf 111060070252556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 8559982885914686996500) (lf 40134926082057)) (node (lf 31338833174537) (lf 9150296715071022415900) (lf 9076870049835984470086) (lf 31338833174537)) (node (lf 128107668906183) (lf 9298140910026889052236) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 17248878696) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198828687) (lf 3408241) (lf 891795194289405974) (lf 113811198828687)) (node (lf 7583703057) (lf 8043564129339985739806) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330891) (lf 1157507577001721868) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203907735759) (lf 7231871349203642138632) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10256777031044749778950) (lf 9298275985030361579536) (lf 129752707727386) (lf 10256777031044749778950)) (node (lf 12416622745) (lf 7822257249148155150376) (lf 12416622745) (lf 12416622745)) (node (lf 14295802005) (lf 1157533965818052628) (lf 14295802005) (lf 14295802005)) (node (lf 138554170359994) (lf 675616912738271244) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 85837127663781805736280084) (lf 7896017195049270280216) (lf 1071986461069115434) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 9298239972726016966702) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 141300800765994) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 81373390077966) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624254603) (lf 3457353) (lf 1044916484390076436) (lf 13624254603)) (node (lf 12416524425) (lf 8043564128240474112028) (lf 9076870068527682142312) (lf 12416524425)) (node (lf 181425459003467) (lf 9372026971011221946454) (lf 181425459003467) (lf 181425459003467)) (node (lf 128108474212521) (lf 630578717978099720) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316511015053) (lf 3187075) (lf 107762206408726) (lf 97316511015053)) (node (lf 11363464596172608782356) (lf 9150422816960100646942) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 131406606491847) (lf 1157554856002420748) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991730552880) (lf 1062924286098292744) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13745439023113) (lf 6715326495137909162008) (lf 1107976775717503014) (lf 13745439023113)) (node (lf 1548349) (lf 8043744278822639026216) (lf 1548349) (lf 1548349)) (node (lf 16577716439) (lf 891801246972297238) (lf 16577716439) (lf 16577716439)) (node (lf 17114783967) (lf 8707610877302113878028) (lf 17114783967) (lf 17114783967))) (node (node (lf 34636696870927) (lf 7896044216647034552344) (lf 1071965570347876402) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 7896107283534492270646) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 127554154201138) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 78068681359374) (lf 3277083) (lf 3277083)))) (node (node (node (lf 95117487743115) (lf 3539285) (lf 8781532965983954173972) (lf 95117487743115)) (node (lf 15906349229) (lf 9371846795140289593372) (lf 15906349229) (lf 15906349229)) (node (lf 59929625469003) (lf 1157502079175065608) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 8781289765007005958152) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496389) (lf 7600743184681767469072) (lf 130851950936086) (lf 15944596496389)) (node (lf 65425170161687) (lf 8855364983772758523934) (lf 65425170161687) (lf 65425170161687)) (node (lf 7583965257) (lf 88520215904270) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 8781559980984648679432) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738740763) (lf 6862945483724127797272) (lf 9076861025044543668262) (lf 50031738740763)) (node (lf 12685058205) (lf 7527109346167288709164) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 1157532866709061658) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 1071933684510507020) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104910) (lf 8043699234030272217112) (lf 16509747250) (lf 8191210140627843104910)) (node (lf 1630279) (lf 7896107285733515526202) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1157555959272161348) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 9076680867865308987406) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1196170) (lf 3162411) (lf 108861181181966) (lf 1196170)) (node (lf 270361) (lf 8855364980474223640600) (lf 108864805060676) (lf 270361)) (node (lf 12027664488512367419398) (lf 9298077849736501100602) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 9371950412022486253726) (lf 1107993271278157892) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 95118293082253) (lf 3539291) (lf 108861583835156) (lf 95118293082253)) (node (lf 26941189349391) (lf 8855364982673246896156) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 725164211529007112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639378441600868428) (lf 6124985639985762959368) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 29139004465157) (lf 8043483056850111528976) (lf 8707610884998695272474) (lf 29139004465157)) (node (lf 135802102669479) (lf 9150566932148176764958) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948559) (lf 909815644944941070) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 127552476479496) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421711769747) (lf 7895963151853741735960) (lf 108856349179946) (lf 87421711769747)) (node (lf 9298010295745849426076) (lf 8855355984270085161004) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384921) (lf 1071945232335880218) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 8781532961585907662860) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 3309875) (lf 7231799298206673846292) (lf 4764917767)) (node (lf 10846928735012546469894) (lf 6420178592157042720796) (lf 8560199086184591867974) (lf 10846928735012546469894)) (node (lf 57729259986953) (lf 9150539933640156676168) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810641) (lf 1157554860163170378) (lf 1810641) (lf 1810641))) (node (node (lf 9961593097067841052678) (lf 3178861) (lf 84672461881366) (lf 9961593097067841052678)) (node (lf 1071961176731410574) (lf 8043537107742221467678) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130305886822541) (lf 1071945231127920648) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 8707538817509052563464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954848893111279762) (lf 8855220860888101011472) (lf 9076680874462378754074) (lf 954848893111279762)) (node (lf 3825639449) (lf 8043591156435308150824) (lf 3825639449) (lf 3825639449)) (node (lf 1744981) (lf 747686058761961492) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 6124985642184786214924) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8043618172539944263818) (lf 7822203197156533583896) (lf 1071965570347876394) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 8855337970971087274030) (lf 12819292335) (lf 12819292335)) (node (lf 1827035) (lf 1157554857747251238) (lf 1827035) (lf 1827035)) (node (lf 3260685) (lf 8781713105571002810380) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 747678904822841364) (lf 92919001391241)) (node (lf 10920940896786848227336) (lf 7379454319987958022172) (lf 9076843030437243453514) (lf 10920940896786848227336)) (node (lf 119310502109321) (lf 9372062994310682837068) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876165) (lf 1157560360003092588) (lf 1876165) (lf 1876165))) (node (node (lf 927837191354310794) (lf 3539313) (lf 891795194289471510) (lf 927837191354310794)) (node (lf 11879686313) (lf 7379517371482252951582) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967755) (lf 1157516373094875148) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407411798191) (lf 9076545756577952743432) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 118207768879251) (lf 6641530511643681980440) (lf 882796790993469478) (lf 118207768879251)) (node (lf 1531963) (lf 7896107275837910876200) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 1157554856539291668) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020102025498287898684) (lf 82472767504396) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 121506572230797) (lf 7527091320773662916632) (lf 16509747242) (lf 121506572230797)) (node (lf 2105535) (lf 9371765743541136310324) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 130852689133610) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 7231799294908138962958) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155085) (lf 3244363) (lf 891794094777843732) (lf 1155085)) (node (lf 1342104577880981547) (lf 9371765730346996776988) (lf 135255903092846) (lf 1342104577880981547)) (node (lf 1053962173398221003) (lf 9372026973210245202010) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1117024664621449416) (lf 8781280757807751200776) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 8781541974282720559126) (lf 6493974569610265067656)) (node (lf 103366442524820) (lf 7822320294045380313118) (lf 103366442524820) (lf 103366442524820)) (node (lf 8191291231262545068174) (lf 1157560353560641548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014928) (lf 8560172030501967134728) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84122774184073) (lf 7822131139562495524888) (lf 9076680881059448520742) (lf 84122774184073)) (node (lf 4094074925) (lf 9298140890235679752232) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 1071945232067444758) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105473) (lf 891789696731267084) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431767) (lf 9371783742546483036184) (lf 13556596786) (lf 52231030431767)) (node (lf 11953868503918762827780) (lf 9371864823832450269238) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523604055) (lf 1318962) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 9529802766) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1409392645) (lf 3309867) (lf 111060204470286) (lf 1409392645)) (node (lf 1319065) (lf 7896161310237346398232) (lf 111063828348996) (lf 1319065)) (node (lf 118211393167559) (lf 9150566947541339553850) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 1044943976006484038) (lf 761945) (lf 761945))) (node (node (lf 774704907479523466) (lf 3375457) (lf 111060607123476) (lf 774704907479523466)) (node (lf 34637770743823) (lf 9298140883638609985564) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323595) (lf 141296371318792) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873069) (lf 7305577260705321746440) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981059645553156100) (lf 6862900443329807499280) (lf 1044919782924959770) (lf 10182981059645553156100)) (node (lf 135802505322647) (lf 9372026940224896368670) (lf 135802505322647) (lf 135802505322647)) (node (lf 16174948553) (lf 1062938032275816462) (lf 16174948553) (lf 16174948553)) (node (lf 139654621749462) (lf 130851011411976) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 102814874558611) (lf 9297915701458217795608) (lf 130849266090026) (lf 102814874558611)) (node (lf 4228341791) (lf 9371873825534146887724) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 1157560354500165658) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 8560181039900245147660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3522871) (lf 9076473705580984451092) (lf 13745036271621)) (node (lf 100617059377319) (lf 7379409283991684235292) (lf 9076707920249398837318) (lf 100617059377319)) (node (lf 99135754527527676485861384) (lf 9150666034429723279432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105561) (lf 17248632906) (lf 2105561) (lf 2105561))) (node (node (lf 96216999387275) (lf 3342701) (lf 7231871356900223533078) (lf 96216999387275)) (node (lf 3288719377) (lf 7527046288075924013086) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 1107974028146950152) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 693629112761401352) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 7527172381168909221904) (lf 108861986488346) (lf 1237015)) (node (lf 8120639513) (lf 7896026211044618059816) (lf 8120639513) (lf 8120639513)) (node (lf 1531274456747122708) (lf 141297176625172) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 17114685627) (lf 7305577262904345001996) (lf 17114685627) (lf 17114685627))) (node (node (lf 15944730714125) (lf 9150368770466037219352) (lf 1071967769371164714) (lf 15944730714125)) (node (lf 17114325167) (lf 9150503890549486485550) (lf 17114325167) (lf 17114325167)) (node (lf 1794203) (lf 10804936746) (lf 1794203) (lf 1794203)) (node (lf 3244303) (lf 9076870017950147264524) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92369178460297) (lf 3342661) (lf 8560036929110215540756) (lf 92369178460297)) (node (lf 15637749927) (lf 7527046286976412385308) (lf 130855440597066) (lf 15637749927)) (node (lf 7969930299079227113608) (lf 9298239990318203011150) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 1108016361022341230) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898509) (lf 3375481) (lf 1071939182068645910) (lf 44531361898509)) (node (lf 16174686377) (lf 7379535385880762466334) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 76974471397388) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317913600174) (lf 1044909887320309768) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118209782210711) (lf 7526974227183351070744) (lf 1062940778772643878) (lf 118209782210711)) (node (lf 34638576050203) (lf 9371846801737359360040) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856315822102) (lf 1157560354097512468) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2089087) (lf 7305604284502109274124) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615939732) (lf 8043600154838469885976) (lf 1062957271447273522) (lf 8117414157133615939732)) (node (lf 2105533) (lf 9371864822732938641460) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 135250735710250) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 82472901722126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42334217707533) (lf 3391821) (lf 1071938082557018132) (lf 42334217707533)) (node (lf 1417261) (lf 8043618171436002656284) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212746) (lf 9372081028500401651824) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1117024664621220008) (lf 5534662808028219293704) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10134659219) (lf 3359103) (lf 111060741341206) (lf 10134659219)) (node (lf 31339772698647) (lf 9298059819944828796958) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092016033906830) (lf 1157507577135939598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818463007429755056) (lf 7453376393276635529224) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7969822190145161576596) (lf 9150296712871999160344) (lf 9076707902657212792870) (lf 7969822190145161576596)) (node (lf 8389107757) (lf 7527055302971760164908) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 1107974029086474262) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 9395585036) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798358) (lf 7896107267041817853976) (lf 15570108466) (lf 86441664369572614550798358)) (node (lf 117111747322053) (lf 9371909859828724056118) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 909834887673495620) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 1044913185855258638) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1006706695) (lf 3440941) (lf 127552879132686) (lf 1006706695)) (node (lf 15369412777) (lf 8855419023669752184856) (lf 127556503011396) (lf 15369412777)) (node (lf 14362935495) (lf 9372080998813587701818) (lf 14362935495) (lf 14362935495)) (node (lf 1056857) (lf 1071965573770756166) (lf 1056857) (lf 1056857))) (node (node (lf 918828892453732493) (lf 3490145) (lf 9076843000750429503508) (lf 918828892453732493)) (node (lf 91277957943850287122137102) (lf 6346436652957855711262) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 891801246032773128) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 9076464691784659927048) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626131) (lf 8043492064049366286352) (lf 1044919782925025306) (lf 99516339626131)) (node (lf 1107989974287310998) (lf 7600833269868454576168) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14430150803) (lf 10805690382) (lf 14430150803) (lf 14430150803)) (node (lf 139654554370230) (lf 639588116256112652) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 120409073885339) (lf 7527046284777389129752) (lf 1044942872669356074) (lf 120409073885339)) (node (lf 8523341879) (lf 9372026947921477763116) (lf 8523341879) (lf 8523341879)) (node (lf 51133398212635) (lf 882796797234806822) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 9076689873965052117004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 7231817312605183361044) (lf 22541666230281)) (node (lf 12215189671) (lf 7895918118056491204636) (lf 129755660517446) (lf 12215189671)) (node (lf 110514274869385) (lf 8855365009061525962828) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445732885817342951584) (lf 1071984265468428392) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96217938911371) (lf 3309935) (lf 91269531746326) (lf 96217938911371)) (node (lf 7583703085) (lf 6862972508620426952734) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534087) (lf 725160913262510092) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648386740299874350) (lf 84671522357256) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 47832447000599) (lf 8855364976076177129488) (lf 8781695098869074690074) (lf 47832447000599)) (node (lf 12416639129) (lf 9371765736944066543656) (lf 12416639129) (lf 12416639129)) (node (lf 14564368533) (lf 882794047583322132) (lf 14564368533) (lf 14564368533)) (node (lf 139654890078394) (lf 8781316788803793485836) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 51131384569877) (lf 7379508360984463310872) (lf 1071984262045827114) (lf 51131384569877)) (node (lf 516153) (lf 9371873826633658515502) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 108862456250410) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 7305577264003856629774) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900812294652559497) (lf 3293511) (lf 81367216242708) (lf 900812294652559497)) (node (lf 128105521160359) (lf 6862972507520915324956) (lf 129757942218856) (lf 128105521160359)) (node (lf 1663051) (lf 9372026969911710318676) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 5460866824533992112136) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 7453367393773962166294) (lf 82209907429036952849072136)) (node (lf 3959873587) (lf 7896044219945569435678) (lf 3959873587) (lf 3959873587)) (node (lf 131406606491851) (lf 891801246301208588) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 882780298319118344) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419859607) (lf 6346391613663047041048) (lf 909818389160411174) (lf 963870386419859607)) (node (lf 12685107355) (lf 8855364989270316662824) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415303) (lf 141297310842902) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093889002892771967038) (lf 747674507313201164) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 17044242358287) (lf 7379535382582227583000) (lf 909835981346619442) (lf 17044242358287)) (node (lf 1450145) (lf 8043618185729653817398) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 141300532297778) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 8707610878401625505806) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9887797121270329483268) (lf 3539279) (lf 7453367392674450538516) (lf 9887797121270329483268)) (node (lf 11879686285) (lf 9371783744745506291740) (lf 11879686285) (lf 11879686285)) (node (lf 51132458688581) (lf 141302814277665) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958123) (lf 639585917232857096) (lf 1958123) (lf 1958123))) (node (node (lf 1237139) (lf 6420151563962208682000) (lf 9076843001849941131286) (lf 1237139)) (node (lf 65424633258023) (lf 9298077834343338311710) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436448841) (lf 1157516373229092878) (lf 5436448841) (lf 5436448841)) (node (lf 8523817079) (lf 108860778528776) (lf 8523817079) (lf 8523817079))) (node (node (lf 32437673631771) (lf 6420223625954293252120) (lf 9076843010646034153510) (lf 32437673631771)) (node (lf 12685107357) (lf 9371729710346070769708) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 88521021210650) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 909804095509250060) (lf 2105585) (lf 2105585))) (node (node (lf 7010483411371519295630) (lf 9298059816646293913624) (lf 1108015258624950322) (lf 7010483411371519295630)) (node (lf 125358017413317) (lf 9372080996614564446262) (lf 125358017413317) (lf 125358017413317)) (node (lf 17114587355) (lf 1044942874347372612) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 7305793436785970806798) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1543626759) (lf 3408175) (lf 130851414065166) (lf 1543626759)) (node (lf 15302230184) (lf 9372062965723380514840) (lf 9076861041537218084932) (lf 15302230184)) (node (lf 48933166964805) (lf 9371864833728054919240) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 1157560357452955718) (lf 1827025) (lf 1827025))) (node (node (lf 43432789811215) (lf 3211625) (lf 130851816718356) (lf 43432789811215)) (node (lf 131403384938639) (lf 6862945487022662680606) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1044923633363648520) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 7231799291609604079624) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525703317) (lf 6715398548333900709904) (lf 1107970178647736346) (lf 117108525703317)) (node (lf 1515577) (lf 7379508369780556333096) (lf 1515577) (lf 1515577)) (node (lf 119861130461330) (lf 725162013311025172) (lf 119861130461330) (lf 119861130461330)) (node (lf 113643749955258445145505848) (lf 78074720927756) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407194820747) (lf 6862972505321892069400) (lf 1107993268392067114) (lf 120407194820747)) (node (lf 12819325111) (lf 9371765740242601426990) (lf 12819325111) (lf 12819325111)) (node (lf 1810651) (lf 909818394999078950) (lf 1810651) (lf 1810651)) (node (lf 3178761) (lf 9076707888363561631756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79790579942186610048679940) (lf 3473729) (lf 8707556838504631844884) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 9297870667660967264284) (lf 135253218738246) (lf 57727112241161)) (node (lf 119310502125705) (lf 9371927886321861476428) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241477) (lf 1157560359734657128) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206245908618) (lf 3441009) (lf 909809593067323414) (lf 783713206245908618)) (node (lf 11879702701) (lf 8855220868584682405918) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556239) (lf 725164211797442572) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 7453232278088559411208) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777044238889312262) (lf 9372080975723843518480) (lf 9076861018447473901594) (lf 10256777044238889312262)) (node (lf 16711622837) (lf 7896044225443127574568) (lf 16711622837) (lf 16711622837)) (node (lf 121510330671253) (lf 909815645347594260) (lf 121510330671253) (lf 121510330671253)) (node (lf 139653681987770) (lf 675616913275142156) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 85837127663781805736280076) (lf 8043591147639215128600) (lf 15838576682) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 9372026949020989390894) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 127554154201130) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 9076464695083194810382) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10403045515) (lf 3490121) (lf 1071938082556952596) (lf 10403045515)) (node (lf 15637881001) (lf 6862999529118679597084) (lf 135255500439656) (lf 15637881001)) (node (lf 181425459019851) (lf 9298276023513268551766) (lf 181425459019851) (lf 181425459019851)) (node (lf 136905372803273) (lf 7231754255613330292744) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697059469) (lf 3219847) (lf 9076680872263355498518) (lf 114908697059469)) (node (lf 1387141674337476658) (lf 9297996769550045495326) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 122609439662223) (lf 1071945231396356108) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 1071931485487251464) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 48929945346057) (lf 6862900447727854010392) (lf 7453367402570055188518) (lf 48929945346057)) (node (lf 4094124085) (lf 8855401018067335692328) (lf 4094124085) (lf 4094124085)) (node (lf 14967038103) (lf 909815645481811990) (lf 14967038103) (lf 14967038103)) (node (lf 17114783935) (lf 91268860657676) (lf 17114783935) (lf 17114783935))) (node (node (lf 52228882915343) (lf 8043618169236979400728) (lf 13288128562) (lf 52228882915343)) (node (lf 1613893) (lf 8043681236124437119030) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 141302814277682) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 882783596853936142) (lf 3293467) (lf 3293467)))) (node (node (node (lf 112709673787531) (lf 3359063) (lf 107762072190996) (lf 112709673787531)) (node (lf 15906218125) (lf 8043699236229295472668) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710733) (lf 725157614459142152) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 78074452492296) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004497941) (lf 5829873768000938803216) (lf 9076870023447705403414) (lf 29139004497941)) (node (lf 65424633159703) (lf 9298086841542593069086) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436416017) (lf 882794047180668942) (lf 5436416017) (lf 5436416017)) (node (lf 8523800663) (lf 111059801817096) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270046982769180699) (lf 7379454317788934766616) (lf 130853024677926) (lf 1270046982769180699)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 891801247240732698) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 9395650572) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627843072142) (lf 9371864807339775852568) (lf 7453376426261984362564) (lf 8191210140627843072142)) (node (lf 47834058006599) (lf 8043681238323460374586) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 13153894433) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 7453376396575170412558) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p37783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac04c8031005e00cc097817503ae09ec3d6817b06c608c413b827f04de0344069820900160024000930904264c441c483c70baa2d345b3876b0b8a183c1a981c10fc61fa422e87910f2e218c432886b117a23ac3bd877f0f161d1c44e88a70f8e203c09d82690d160c9414986590db92d9e986812f16ce2d3430782ed26162a725a6c98f260a2d321a9c363001600248c68353106611743ce88630fc21dec0e088a70b8a1a32988d30d03ee0f744aa862f26054c36105820f12a94c2e2fc81f89bb736446c983dc846309bc0d681d70192002c006931104624c2c02e8091261a125c6ed9064a617416c8348ddb86a20614985826a846309dc13d81b5035a075c0ba812f006600bc018809900561eb4003805d26324c54118824b046d08c698a93091bb6084c11883ad262d4c5698a93091bb6084c98ec3a9262d4c6e8aa8351228d2d9e5b38b3105da183a6edd31b06a2376c6ec83dca63736ec6de83dca633452c1a89156a62309dc13d826f036a06b40eb8175025e00cc01780310132002c015800102f6001c02e87ad20b641a4826826b10121dfc3e3813d0276150c17c909105d21c5c11c83af0eb60a9a3d6c7ad26220f041e982e303ee04941a08a9e8f5b0d6c3d683c12612084c98bcaa1260a255298ac2e3066e0492989c39f06b54c46984821312fa4c1459c5309824a4c24095530f95724c144ac45d58baa1d32986d05b092e4162985c7dd116a2032984c58d260534be6958d2f07b94a7e22d929f04d54c1e321863aa60b083c2c88170a607083c0b847ad84160e8c0fb45e58f5a237c43241b583ae00bc0188009036a3dfc00085e49edb1e1c7b6530186e2183a97cc0ab1b631fdc464c8cb0f5d21fe323863a8ff31d6c38b47cb800210223e2c8f110650bee00082ff05f51e1e33b863a8eb303cc30446f391861f9a344c7690bd61d62309c7690eb1183e3b585c5077a070441d88e50fc50bbe3b786dd077a2304461883e836b1bcc0eb802f006203440008613036a028417785e585ea0bea243c76b0ede1a22177c1ad006600bc018820901920034177836306e2121c2a68595001a03242f284870016183c048847108b62324431460f800a415c8c286098a7a148a2a6c1850fba1e1c434845e890f121c0489185092e4622243c05d23110bbe00681ad0bca36c400082fb0016002417f82ef107220ec3ce879110fe1f8c0e086090c1e170c2e28001090e1024000854d0f89121e4648850836b075c3798613035a00bc01880c9001a4bbc17a8db125f20dc40da84870bcb179404b9185094e46322f2c27f2319121e018802f25de0bd40008229005e034c104800d001200043f987f70ff21dec3c18787114e1ebc3e580ab027a150c2598db12602179425d85450c3222443c8886f090e1a32980c419230d4be6018802f03ae4bbc17a86f30c2606b406882090016002400082ef10761e443f181c10b72170c2e292f904511f16346813d114e23743e252f9819200343f987f50ef61dfc45388650d1a4be422e91888c2700bc01880d10412002c004800106da09cc40a88190f221e5441d87e70382184c17782fb82761f2c3c387f904550bbe17782fb077922ee45d887591e221d297fc80725fb237445352fba53e117297cc05d0122125c24e91cea5ef2ef440446f38de600c4145800125eb2ef4667c80904d123263bd88a70d191bce018802f03ae0a2c97782fb05de0bd40d680d1041203240058009000209bc1b686f303821f8c3f387910f2a20ec40c83bd04ea1dac3b78ccf012e11c434388a70ef61fcc11446f383ae00bc018828b25de0bd417f82ef05f60db410480d10c260ef441c879d11921bca979c7151f014bc6414882b0f221e4c41d87e5077a184c0e052ef8002089c09d92ed8ff24bae45a87caa5d303dc0fd52e7a592102242bc88d10ad4b96952845e8f031e0400152e3851609b295ed2bd00064b8695187daa5871ddc3ba92c28f1f1e3c40852df901e4b7600187898f161e2296dc45f25af4a7c13652a7a54e37a294ad29508114a9e96b92a6a5b31e3c3fe52d7844a4ab296ac7fd081a4b4e3c78858a5a3075c0c280ab0fb24b3e46f87aca59b158c0ac52cb80521ddc3ba86670cd2106c11d840904524b2642b888d0ff54b1e20d842107ee3822962c7770eea193c3288bf0a587193c3288c5a90cf232c43352c1892e0fea95fc1af001e01e23e0c8dd0f814af60d78182a57700a411552b9851a09a295bc0ef000d4ad6010829504594ace3788d70a563394425c8e1ea55f108420452ad8eea1dc41ea83c70e1e1c442b28312821f06bc007810ea5570bd416c882311be00943fa822aa55303cc00352a78de239523d1c8dd0f45209645a8824a54b000c43392a391961e025ded27704512dd63bb8773177a2dd2950d29107d14a7e407929d911a21aa94dc4b92533117c94bc40d252b4a0c432529388ba0fb4948c863108f2374423528f8eea1dc42b0870ea51b016406d80c2977b1ddc3b986830d0a2ef25bacb750cfe2dca945c059000d4a2623c83eca50f0f3c1e3835aa50b08b493c826ca507237c429480b9196202a940c22d0f061fda93fc5630a493196341868518c949f6146927324f708b493cc80924ef237c3fa527589721032939c28d04d949c66e0828d1c7149be25c845ea4db00a4116526b8c6618bc934c40f0899) (ReplayFast.packedGroup 6 0xd4e11881b503ae04bc019802f00620344104800b001a0024015931d06a633443798955264a4cac079932d877e0b9a992cf55042a18ea7aac3c3077e19cc1404d278a7e0fbc4b185c303821f9c3ca8871091619f43a689710cfe25b428786630ddd33460158009001a002c10480d1006200bc01981b5046204bc98e8353078e0efc0d681d719a22584693932105ce06b409389571f120db429f83ef12c6170c0e087e70f2a206413a867d0d0a1d344b84d27805e00ac097931d03ae00c4004800d00160824019823101a206d41a98cd112aa084c015802f025e4c740eb8009001a002c1048031006608c406881b506a633440d681251e5a191c1e183bf26160a02668c3c5035a04bc0b593030ada16342c8812b15422b9c2df8213155a0db4693435383ae04bc04c83530de62554992895706da3344995837306fe257c4b885c503821f9c3ca881904e60d447aa8f2aa657088c32380f31e594c9637980990426256c1b48cd1070625c43b585c503821fa43cb88eb0e8934d633287288de7083c9924353835a04bc69a895506a6255c1b693211eaa32ec7958cb71e4e09241ee837306fe257c4b883510b8a09cc0e086f310313d561728cd182ea1eb46688f55265609241ee532b999a0d446644f559eaa0d447ab4cd199a20d4466553298ce61a82990c1251e5a4c66323822286a705d410981251e523cac1a883529a6b06b409793031a6a15b42c68591155a2b9c1b685bf1a4f07043f2879310f614b2118c1b503ae05d40978033005e00c406882090132002c0068009005608c4693831f07820f24988931912aa0cec19a895b12ba4c7c1ad89d8a63f0da498f531987920f041a0932106b62a7a693c0c9035a0014048808f0412026498e8d27078a4c944aa896101e6084c4ad83692632259c2df81c10fca14c63c9887b0a614c66285858907de4c64825532582d64c0c99281130b220da45605327841e4c0c31783dc9a4f05d41a98363264a25540798d26a64b083c0b59303022604542c8859315822b9c57683290b7e4c8e0e082e10fca23544154d35841e34d40b5531d82ea026410581f702ea34b40bd931c9a4f05d41a982c704f6349a990c363063e0cf41a0833715362a7498fc2d307164bc697882dca60f19cc983531b8ce6417e31e863a9a6b083c981862f0b1a16440958aa1113b0dec2eac2c707b90d4e98887ad06ea0d4a118c1b5035a075c0ba812f006600bc01880d101a6032404c800b001a00240158231012e023c02e889d07820f24988835b13b2175469a824b04360cf44aa45d58baa0b8c823c645044522760d680c9011e017404b81d702ea04bc104809920be41ec44e83bf208e05ec98e896112d6142c2e4930d262f0b9c111504787860e24097907b03ae05d41048d2d12ae25544b0895f06da0e7c1d0895d261e08e4097907b2092411c13182ed0526192433182ef12d9227683d8175262222741b1817b1a6a255c4aa896112d6093c124850b0b92349c1e7930d04460dfc4b885c503821f9c3ca881904ea19f434086ef12d94c363228647095541ee107816a913b4c4444e83cb079a0f3c0b5895712be25841b983790a16088c4b886450c8e1904377907b0d0225b282fc1ad03ae05d4097809926124c340bd9317263a417c09389610b12142c1f7931b08aa093c4aa531d878a02640fc83ad0c3a17e4301930313560284502531782ea4c4498b930920be049c4b085890a160fbc98d9319849e1152988c20b03ed4c36097930905ca075c0ba80990f5a34b498b812f2612085c82f812712c2173c28583ef09564c2e339863aa0bf04849818d338b0e1482696c3c5013207e41d183ad0c3a180c98189fd93b602844cf47ad86b61eb40fb835392be4c145674231836a075c0ba812f006600bc0188099001600ac13d835304620f041e9835b03ee276469a824b12aa2a842c8816c93b32a7c1a0895e84630d4c13b827b03ae05d4097802f00620264015823104264c34988816b12aa07e41d185f912fa05ec4c4423186a609dc13d81d702ea04bc01780310132002c006802b0462088498693110c8e05ac832905912aa0d441d1897c8463002c118835304ee09ec0da81d702ea04bc01780d1041202640068009005608544ec836302f6349c1c483c5078e05ac69a88a713fa170c0e087e30f2220ec696835120ca34cc1fd83f7077a162482f895b06420ca44ae896f061a1c9282fc3a9075a08e2696c00120ae34b41de82ed02761f1c3bf886508be12fc3c3905e93fb258c98589fca62b12ec2044d35a0920d448234d279a5e0d446988d3507b9276613d8175005e0344104809900160024015889d07120f140b588a713b2257c4b1895b073e0e942e1836912ba25cc0e083210ed22d9e3f483bd0f2e21024ecc3c503f20e8c2fc860313b2277c22c89da914f0214003489d86b61eb40fb816b12bd1eb6105820f12bd1dee6938d2907b90d4e13b827b036a06b40eb8175025e00cc01780310132003401587ad06a602143bd82e3024a0d0419b82210c8e08dc98d477b825e05d40d687ad2612084c10c93110ef64c6c98e82368ef714f41fd43538462115c13b827f04f606b40eb8175025e00cc01780310192026401580910baa4c241a98213263a4c422eac3c107a60b8c0fb812502560d042e782211542191c28584aa86a703240d6809108e2)) (q (ReplayFast.packedGroup 6 0x7dc1b3835f152e05fc29887d915461dfc2dd87c7264a04f20fbc76d05c220a43c8883b11a20ef417e871c839706d40eb8175006600bc01880d101a60824005800d001200ac14781f7128225544b0820d0f5a0efc1e183c703960eec0e785d30bae17644b3896312e2084c4ab836f10e50eee0e587ad078e0f0c0eb802f00560024006800b0412034c0688031006605d40da828f03ee25044b089550246259c1098957208e258c1dd88738b764d344b6850f0cc61bbc33e88728777411c0158009001a00bc019800b0412034c068803102ea075c0da828f03ee25044aa87ad0396084c091896712c616ec4ab800107760d844af817f074a1f644b9877f0f8e04f42f3935ea08f075c017802b00120034005820901a60344018803302ea06d414781f712821eb41df81cb022e08349a548138cf218ea298c20d0bae02340e841cb8f5a0efc0eb802f00560024006800b0412034c0688031006605d40da828f03ee2504106895b0396073c2d885d30bae17642988966839700ac004800d0016082406980d1006200bc019817503ae06d414781f712c204bc3d6895b269e4c3c05089650a0a0f1c1e183bf128208344aa81cb12ae0d9c823896d10264cdc0e885d30bae259c9a68962a08f198c82386ee83971eb41df81d7005e00ac004800d0016082406980d1006200cc0ba81b5051e07dc4a0820d26a2259c0e581d10b62175c2ec853192c625c49ab876b0e8a14c447341cb83ae00bc0fb802b00120034005820901a60344018803302ea06d4147935112ce258409787ad269e4c3c05089650a0a0f1c4a0820d0002072c04689630b764d5c9ac834726b625cc1d9876905d204ec3e3877f0fb206042f0935f12d2160c2fd8636a6bf15bc9aec6190a5a22444728878a6b714141e38389075618044ae863715ce163c3b6896ea6b30e24000895f02fe0e7c1d287d912ba25cc3bf83210ed21f1c1de813d108215bc2f388978f2e225c30c534f87424d3c4af53578b761eb41c481f700560024006800b0412034c0688031005e00cc0ba81d7036a0a3c00083bb06be257c0bf839f074a1f644ae89730efe1f1c09e856f0bce1c0c9aac619111e4d4e3ce88ef0ea94d463d683bf03ae00bc0158009001a002c10480d301a200c40198175036a0a3c0fb8941041a174c08c81d10102001a9a7c389074e0ebc4ae8973266b1da457347ad83ae00bc0158009001a002c10480d301a200c40198175036a0a3c0fb8941041a255499a837d0f5a073c2eb85d90426258c4b8895706de4d023d6c1d7005e00ac004800d0016082406980d1006200cc0ba81b5051e07dc4a0933506fa08344aa8099022e048c4b3821312ae205c1ee82cf12da1eb49a689632697175c9a581d0a69b16ec3418872a697020c00353458c3a139a3d6c02b005e00cc097803112aa25041be821312ae05d41b087ac902f1dcc3ba877712e225bc4b685bd06de15dc340853304ea21ec46a8816a67f19741fd533580560024006800b0412034c0688031005e00cc0ba81d7036a0a3c0fb89551282256c99a933f268a0e0411193498c8e41fa9a3c3ef0a814d1610681cf07ba175c2ec82c712c625c44ab836b26814cfe0eb802f00560024006800b0412034c0688031006605d40da828f03ee256c4b0895512824cfc1ae8381070a255c4b8934112c6142c9a1934507e2088a9a2c4550cba088a9a1c56d0b06163c2c4896912de259c19485bd26494d062e0868510e709d4245881b113221ca99fc20901a200bc0eb81b500560024006800b01a600c40198175051e07dc4ad9335128208344b08955025e0f7416382cf0582255c4b6930f06ce1dbc050896510264cdc0e885b10bae17644b189710d0a09d43a48819118623a299bc20d03964cda409c76f06ce002400085db0c0217ec4b9896907361ab499f813b0f8e1dfc3ec817f04ca09cc3ab933910254cfe1908703267b0ef4309933b90724ce647888eea66f141431b858901e604a299ac00b00021d9c3b887730eea25cc4b8896f06d60ca417088290f2220ec1de8391072e05fc09d87d92667237c3e34d2d8ece1dc43b9877512e625c44b7839b15db0dac194933083ef00ac004800d0016082406980d1006200bc019817503ae06d4147812f0132082c0fb81f907520eb41d88d2d07120efc30d861d0c3e17fc3018951039e07445608ae30ed22b9c556932f15da25dc0508982a65f268405089ea95df1bec3818a1295db048c08b802b042e2ba420c844e95d3001c04183fa95cf0d7c19082d3077a4cbc16e4ae3936602845064ac1933a02844e44aad933602844dd4951928a02844a8428f825e0264107816b260615b430e86250c5e16342c885930b0e07e45508ae915ce2bb4517876d023a2b04194828f264a16ec2de8ae315de0e141ee81d107120234556836726630b841de932f9052239441d53258eda14cc43c87911122234430c85490e390a3e16382c1155a4c3c1b382e1105220ac3c887931076205c1de828f04e54c761cf83a104711f6e46587da9a4f0ca43074353812e023c111850b00ba191c320930d0c4a1152118c63f07f106d60da81d702ea04bc019802f0062034c104809900160034004823106a60f041e483d107aa4c4498e895512c20cec125895b06d206b47938f591a4e04b298ec3d107920cf41a08cd184361bce11086450501) (q (ReplayFast.packedGroup 6 0x27e44eb89c510671da41b181b90fc21f8c3ce8791106620ec1de82ed06a90bee01582fb1636199438842fb805e00c4064800b001200ac5d2800701e22c6c109824f13c63c9c17d8f3a974b14140178031001a0024015805b00c62c6c273843504723e2c17d8f5897030824560932f15c627f44a8876906c606e43f1879110760ef41928b6716f7163c69a4b67941202844d74b2583960ec41d683a907460f0c0c5820b025e00cc01780d104120264005800d001200ac50f8ae70c0607e407c8b2495cf2b9c4fc4b3f8866139a59ec4e709da2cbe33c86cc964b1414092800700b6018c7968b2389ce10d458dc23904c5287e1048ac113fa254455689d386424c7a0e5c12f01324c440e589bf830e062400349999f020bd41248f60928f0bd482a41cb825e026410581ff0bf2176c0c581b5005e00c4104800b0012072c307c943131216e459181ba839704bc04c820b03fe1814310861d031600cc01781cb0ed2252469a89f883970264097820b03fe072c30286030bfe17e42ed818b036a00cc01780d10412002c004860f128e4cbc55189be928f274c015800900160344017812f036a062c0e580992622082c0ff86210c0a180c2ff861f0c3a176c4a3899893cf085c1fd4999913a08244f382c115c625442ea8ac106da06e43f087e30fce1e743c8879511de20ec40c899904e5279e064889d13c602641ee835d05ca298c79589e584122b8c4a88ac103720e5c1768b6693a7002400580d1005e00cc09781b50316072c3078099041607fc31086050c0617fc2fc861d0bb608244e98d3515464cba4f1c05b011d274e4df89c18cca1c5c39349bf93de25344f889f913ae271438185b9072206ec3aa93390fc1183e04c820b03fe181430185ff0c4218742ed820906e60f7416382c1265e2b8c4a88d350baa0db40dc87e10fc61f9c3ce87910f2a23bc41d881904e626643078ac093330e5c5778613077a0a4c19289ae8bab264c0508998839704bc04c820b03fe18142ff85f90bb6062c0da8033005e00c406880d30412002c006800900562c6c4a481cb12f2250c4c68989130e0da459741cb805e062c0978099041607fc302802b0012003400580d301a200c401981b5163625242ff85f90c42176c98882090192072c59289470ba925263b4876d143d251e0978099041607fc30285ff0c1f1c3c18b45d5937e17541ae89470706183c3d689d513a225244e983911a4d183e4a589e31386279c4f28329072e183a4dfc005011e4caa4a3c9bf128e26f44e08b2f8b7206e42b982f2964f1e6c44d4b258012003400580c9031602640979311041607fc31081cb00560344018802f006606d458d86050c0617fc2fc861f0c3a186c0ea8209000204940d4805b00c64c847968cb91e523cc413782c7042a0f741ae838304fa12bc1fb89b914c6254459281b905d21f8c09d87910f8e20ec3bf880904d209ac050838d14120ca41de4a638542093c5314b2584122b04571895106421eb41cb860f13c926e64df89bb08b226e258dc12f0132082c0ff85f90bb6082458d8979128626241b481b90b722c8e3f0879d1106166258dc099041607fc30286030bfe188430f861d2622082406481cb14fa4cbc4fc8aa315cf1da416e4aa3845e0c4a53ec66514c7106422942dd938a26dc3d689d68397082c0cc819d03960b1c1ba83dc8397023c990418b841606d409780330062034406982090132002c00680090056072c18f83c107a20cf41a08337068a4c440ff861d0bf217fc301860502da298c16e818b023e29f455187ad16622cbc1dd8b2c95472cfc5a083bb167929f65938b2307762c9216ec03114c606d406880990016002416e8a7b846e0a82531c7690eda2daa52cc79311a529260dd82f38c321f8c472889085bb082452c8a4906d206e43f187e50f221e4c41d882b077a0b741798b3707362c6a524ca490142290a52ccb1901422c820e5c20b025e05ac981856d0c3a16342c885930b0e07e40ff80f107120e8c1d483ad0762072c0c6811d0a5a1f6452687690eda30ca526ca4d0b662a8c5e58ae717b929365e68ae717bd1f666138bc917b61db4573452d98021db45fd8bfd17fe0eee2d98aa283970e240e58b3916962ca452383630eda0c94147cb670371072e0958389039629645318a7d14f629a43b48325042629341b08265077a09cc41d88e51029072e0e581b90fca1f9c3c9879510f62064109828f0b7e14b2147cb8117f62e94132827283970d8c1b6821316f506d60978033005e00c406880d304120264005800d000205d40eb81b503960f041e483d326220a3c4a0895506760cd41a1895b12ba25bc3b687ad02fe1f643bf87c7027a0eec0e790478b6217342e9896b12ce2a8e2ee935e8777082406980d1006200bc01981d7036a072c04c812f02ea0f04988828f12aa0d0c4b7800100160cec4ad833512ba1db43d6817f0fb21dfc3e3813d0ae60c7c1dd81f690e70fbc04947ad87162b9a1ddc20901a60344018802f0066075c0da81cb013204bc0ba83c126220a3c4aa834312de0cec4ad894107a60f2418f800b001a00041b3836b06be255c4b8817f0a6217643ec896303a21dfc04087c7027a15cc17e89670b764c9217ec119000d0a3e1e983c9063e05d4097800b001a00ac000833d06820cdc1a28a2315422a7454d8aa90b2205b408f8aa50aee) (ReplayFast.packedGroup 6 0xe7c0dc8ac10fc61e4441d8d35077a0c945b3460786a61f640e581b50192002401586071ea614140938589078e0f14526844f0426103c04b85cf0c6e17d4292460783960d4c3ec81b5001200ac7a981270b120f1c1e280c9149a084c04b850b0b9e18dc227855b08310d4e01587d9039606d4064800b001a002409290371e4a191c1a9903304de09fc30387c70a0a06d4005903f00123c940069037078600cc04c802b000e017444e828304d220243bf885311621f2c21a8a7d04c60a7427547cb89661f2c81c4a7d896610d426e903d208226e636b86b4913b00ac04c800b036a003481b812f000e0024792805d113a062c019802f076614e42c48505078e0f1404c8ae50bf620442298665049e1c3c18c48118a0a40fc1e383c3086a137481e86ef20820a4c36b89ac876712cc005800d206e00ac1e183b316360d1c21a826b2072204496987ca913b14141e18601075e0eac5914607805603240da800b039604940048f2506a6003481b86470c0e1f1e45383fa8c0f002400580d1005e072c3ec889d036a04940648f25206600ac1a9826f1a46003481b8033000216241f7809100ba40ec592828307420e9c1348809101e40d43bf878b0f8e214c4358bc90c0e10c498a90388c0f06d40058d23078e0f1401780d10412000431b86070a8617cc09e813f1372027c3d689da8c0f002c0da818b005e00ac53e86070e261654822845f05f2027c4ae4bc9801606d40068539206d2cfe09c89c8964b0f1c1e1838904122544556836903721f8c3c8883b077a0c841948ac116ce1994393830d04c522761d783ab074a287a3ecc1cb031606d4019802f01a2082404c800b001a00243ec8961129a02740f181e5013e26844f582c1113a279617889bf84262652178c2c106da06e43f087e30f3a1e44477883b05420a9c11786a90d9227144fc87690c260bc41de489d824a348469290371e4a191c1ee827b04451f660e5818b036a00cc01780c90132002c006800900561f644f289bf1a42349481b8f25113a023c04b805d094a0fbc28fcae50bea17ec28f4ae58a0a2cfc31b49bf825e032409389bf197e330c531c2e507ba3d2c16082491e920c4c17a899d92ba02744ce49bf95ca084c4df809693cb03243ec812f013227946908d25206e3c9444e80972066142c25283ef170218dc59283dd06e627f41508a63049e156c2294b2585820924818828b16492e062c1852093fb17544fe8265164b4c3c04f89a493cb032409389e519862b966be8a4d84260fbc04b49e5825e032410989bf012e32fc17283dd1e960b0412483131e920bd456049bf8b12142c1f784551af20b9412d83dc8fb304946908d251e4a0d4c163852d84f60f720e5c18b036a04bc01980d101a60264005800d001200ac107816b26061874316858d0b22164c2c381cb0a5a1f6407889bf164a001a4dfc0f102562ae41d083a703421c4c02d80630826085c1fc8f731f163e147c182f90a9612ec5f447d98fb2001429047d9825e03245ee80f3261114b6015812f2606161c2c8858d0c5e18b430e820f02d6062c0da80330062032404c800d001214b4078812b113a278c3ec82c115722c940d0834705b600340048249042e0fe47b992ab1eb11f66107816b2606163407889bf025514b698185910b1a083c0b580c901322e045e5812b13ca2ae20e5c12f2606161c2c8862d0c3a083c0b58209019202645728bcd07120eac1d281cb01e22c940d041cba606161c2c8858d0c5a1874107816b0a5a00140958bc9039514b698185870b2616442c6862d0c4a2f740fa821507f23d346bd809104fe12ac230852d149a1f625eec1cb17b7084c0474bcda606161c2c8862d0c3a2f2c5e68b2580c62c925e6c20f02d603c40d1873103412f2e98185870b221634317862d0c3a083c0b58b81025622740e5808f17930174592c41709cd2b9609793030b221634107816b01922ae416083af264e2c9407882e502552ae657280a1013e2ae2572cae5013a2e8a592c12f17022c924f2c2c113c92e0698185910b1a083c0b58005022607d4163932704f608541fc8f4c964b04bc9818ae38b0e163429049e5841e05ac4dfc2e5264d07d604793191e99072e7a6821707f1062e0da812f006600bc01880d10132002c004802b0316072c1e09311137e07d2307c75505f74cec1de41f5825e026410583c103fe17e42ed82090c1e04bc04c820b078207fc30286030bfe187c30e9311063e082419d8335068625240fa82fb15ce06640ce800685f70f441e08a6283eb08245718951155a2b041b4839713ca4bc20e5c18b041604bc01780310132072c1d682fb03ea25dc0508b25130507d617d820b025e02640fa8b258c062c920e2c5d30bae071c0e283f51e5907d617d81cb07620eb41d483a3078e0efc0c5820b036a00cc01780d10412002c0068ac1265e2b8c4fe87690f5a2ab45c0861b0c3a17fc0fa81cf13822bbc38981d1022e048c574d127042e2ba25c0c2fb041604bc04c8b25937e07e2419c8331e76279e10980929067048c0e189e71f150bee0e583b107520e8c1c4818b036a00bc01880d10412002c00482fb128626444be883312f50bee0e583b1075a0ea41d183c30712062c10581d5036a04bc019802f01a2082404c800b00122c945d28b810c060bec0fc4b8187620eb41d483a3078e0e245c04ba5929a)))) (q (q (ReplayFast.packedGroup 6 0x3d3466086470442087c59182e5057e26241ee8f4b0b720ebc1d381bb132225ec3f082f926a507d6097930505e207d4228c0f10b510bc628283c5078e0e9c4bd8139130e160c2fd840f0c6e114c22784e70c7e14fc96041f5825e4c144a181f505e225f41b181b90fce1e5440c80f3025e4c144a181f505e225f41b18505024e001c02e845112ea025c13a83ef0b9e19f42554451857e14f42ea42f186e60d6a113c3ef089d07d6092812d000a07d404882bf07de17520e5c18b036a00cc01780d10412032404c800b0012072c113845112c2253404e81e303ca027c4d089eb0c0e1dfc65d8cb9196e147c16082f113ca0f744ca8375054208bc16e477f8016278c43589fd0d31181e4a683530a3e27922d4c05b000d114611381cb031600bc064809900160034004860713320f141e3845113fa3cb410b85a9164606941d087d88b53181c2288009001603240c58227133227f410b800d1e5a072c0978033005e00ac3c583af07420e9c0d2877f01f206840318f310b52160c2c784330e263cbc79d84bb0a96280a2d4c595005600bc019812f03161e2c005800d00123cb41e383c5078600042d48263053a3cdc5c084bf0862117c94a8f2e8b53110c2d4863688a326641e383c5044e072c0c58033005e0034004802b01e2049c2c48a1f00b6018c56083a1034a171c22885050f8f17d431b44518396089c0788127031626640158009001a00bc0198a1f00b6018c56083a1034a0e9c1418589006214f47b987c70a2a3d64127841908a12b062c483c7078a04bc3c58505158206942fa85c70c6d2b061e183c7078a02641cf83a5133a2c6c332824f15823dcc17a8f58958314fc57285fb0e262b0417c82f51ec12b0656092f29333181c11381cb031604bc019802f0192002c004802b13322d9c10989e3197632dc3c58ba505820f725d2c18b0c0e089c1b985af03492e0631b84530be610623c5c78b07652d9e4cc860705b6089c0c5803101920264005800d00122d9c1eb83d9058e278c796821704922c8c79381a5068e4aac7954b678426278c65d8f2d196e085c1ee81a786e62c8c0d2c1a7000a0692591c5050bea1dfc572863708c216241fd49998c0e089c0e5818b006600bc064800d001200ac07889fd13322c8c0934b258be618da591c2c116452ab6363863a8ddf1ddc28786ee93330324078812713fa04bc3c583b3155a0684031899916470b9429e8ae6955b0324078812713fa026450f8063155a26661ec83d70a0a162409780990492096c69a831308aa114c4ce853f081e2b94300871313320be4560c2ff1ead2ab61b98ac115ce0fcc5564ae799a633541ee4ac18c42188c1ee4aad8a0a29f63c384ea94c70fbc2e784ac943f03c400349fd8426278a4a8c5f50a0a0f1c1e285c908c218dc27584e7087a0a74131486b858e0a9c408c2150f0d1fd63bb86ee8c0f089c07c86068f9711c4137800b001a0d1c1ba8d2f253e1f2c1ee8d41092e34e23e5cd37092e34fa3c5c0a1013e4c3a303c1cb044e0d4c0c581b5005e0344104800b001a002401586070f960a0c1d081a50342165402d806326423ca4798826f04d2203c3c5886b13fa117a3e5c3c7078a0d4c04c800700b6018c65c8f2d12a2191c3ec87cb03491f661cf8f2b133a0bd411c8f268c0f072c1138353031600bc06882090132002c00680090c0e0a0c160800700b6018c65d8cb9264232dc79482a11e6209bc1ee822f06ea09a40d2880f0b2a1e2c435845f013e25744af87ad12b5181e1a9812f0132001c02d806319763cb49908cb71e62191c16383dd04fa0dd40d286070f9717d4572877f8b8e17241fd46079e6a32ec50f8313049e18ec79986771e6e1ba43e5452d8eea2dea1a9c0f10249089e0e5818b036a04bc019802f01a20824064800b001a00241a98005044e258404e81e3134214b45ee811b0efd14b6160800503ea1a642968699136e2534303812c8d330ebc1d083a715cd181e1b481b90fc61e4441d82c10baa2a8c29f89c506424c041de89f70ece1dbc1c1874d0d3227ca113c353000a06d4064800b0012089c303877f97b63c921d9c965013a2692113c7d9078e0f141a980050396062c0da8033005e00c406880c90132002c0068009005600040fa826f0c0e40dc7928d2304fe024481984710a16125c252903b14c625442598ae51022116c30e860108a621941d9824f0efe0ba481887f50516089a531c02f01a20824005828304d2203c3c5886b08b627f604f934f12b525461c4820912a22ab459283690372163c3f18b670f220ca444ec83b07791f661a980050396062c0da802f0192002c00487d9113a084c0478f25197e04bc531489d97b6330a3ecc353000a06d4064800b001a00240fa82c70c0e14b66908d250a5a3c92303c0f306a517566be8f4d1af214b21a9c1cb031606d4019802f01a2082400580090fb20e241a98961013a268428fc3af07420e9c5d243538fb20f1c1e281b501920264005800d00120d4c30390371e4a084c047809700ba12941f7851f036a002c303800d206e002479280c906a6084c04b84a7207e023c02e903b07de142c819802b0fb20f0c1e381cb031600cc017803101a22e042ea8283074e40d43e39031053a093c82086ed207a1f2e25f86d7140d1f1e17a92ef013e27222eac2131a460f1c1c4812f041225442ea89fd06da) (ReplayFast.packedGroup 6 0x173459249a38ed216cc9aa499f86fa08342e98123039e074c02d8517000d266e1be820d05820f741d789730ed21f844ae89690e062704389883312ce0eec4b585cd128a1f644ccc37d041a2ba40e849638bd61da4285850f12c625b42dd86ab0c32184c99c888e90670df410685d30246073c0e9908100b60fbc4194817841202643c5881712a318942c1858f0b1225a44b789670eda0eec4b5894d8a4225161be820d022e06440e748178a0a14b44b4839312de1db440c8967077625ac1a9881710d7084c4ab481986fa08342e98123039e074c3e3c05b0f0703e4003435d8ee21c4c4c94353841a1f1a0b5c02b0012003400580d301a200bc019818b034e04440da812f041202640b581e303ca027c3c188190ada18bc2c1858f0b1221ac43881bb058208344a289cd14260c843b687ad03ee27741ae8352928b0b04106813913a2272c3b68329128a0eec1ee9325139e16ec4a889c690e3280c3f08b3e90330b04438881907261f243f0820d129a2734509876d0f5a27741bb83a107ba1dc43898a150df6264a4a6c13913a225144a6877113aa1c4c37c89939a9e363c4bac1c319cd253610683dd075e0e844ea89c30df216c23e3c5cd0f8d2516194876d06ba4cc24a1c79110520b8240cc2c1041a1f844e4832112860e4c504876d0f5a276c1bb83dd0ee620645054943875e0e84506933513b521c64dd87c910d726f409c89b50fc30e9c3f047c98a0a17ec207845309da19745564783813a0834097820901321e2c4cd85050f0615b430e86250c5e160c2c78589135226bc4d3876d06520eec99289ab0b7a16ec4d889a308c22b9425684ab011a1a7411147838a0a02740f281e3041202641c989af0eda0ca429689a9027226743e487830ee626c440cc36b26611e0e10687830c6d1f262e685d313560eec4d347838ae60ca43b6860113661be42d8899f0a3e0b1c1678993135a0d9c1de8839107620f43ce87910f2623bc40a88d30c2609d4344c6d70e3d16c6194876d0b6114b628285fb081e0bc427384ed0ee21ddc597416b8056003400580d301a200bc019818b034e04440da82090132256c0b5828305824d3c3f0895d0d1214b44b74689834e08340c5802f01a2082400580010eda0ca43d6868912be02ac1bb87af07ba1e0c3b987c912e204f41b5857303ed1f86160822f05411a26194876d041a1eb44af837707ba1dc43b9877712e625c44b683970df60dac35582fb0d110e4e3ba8d3482d7256c106812f04121e2c987816b072618942c1858f0b124d0c4b4896f12ce25c43b683bb070a25ac0e781910fb30654003439392b634b4282820d05e225a43ec8d3512de1db41c947d985e225a44ad895d1a6a25bc3b687ad12be411c307c377041a073c2edc18f051d05ae4ad8d2d041a05ac30e86250b124d0c094897101e20e1499b81d08a6314c44b1416b841a256c6968b7b12de1db428282f112d205ac1c9c393208e18da1c9c3290eda176c30089730df20e6c1c9851f12be16c61af860e8a3f08341bb839f07b90e4e1cd83290eda0b1c167895712da0d9c356933c85e3141410685fb081e18dc229844f0ba6175c99f416b92b608346968b7b12de1db44ae87ad12be0ca428289690ae605ac4b39325077616c43e3896a82d725bc4ae89690dfa141410685d30c6e1804389811906ee05ac147c193000d05ae2e9820d03a2449c00383f30102088a088c20d025e05ac981811f022234ca0ddc3a71545069e0c581b5006600bc01880d10412002c00481a7063e06ec147897f1542291c19e834503c62c7c1788b4a851f0c7c19d8341068626dc4b0894d0a3e27d20ddc1a707a20f0418f818b036a00bc01880d104120264005800903760e4c4aa8943013a078c04f897713061f2c147836912f20ccc53d47cb8a0a0f541e887690eda1dbc4c8898d13161b243bfc65f0dd90e4e18f8099067a0cdc1a2839307a20f0453d46078c82088229fc3c907820d6a1c9c209072602740f18b1914860bc458e439394462a6c5548a9d15320da43b68393051d06ee0d383d107820c7c0c581b5005e034404c800b00120cec19a8341068606ec29f45d581320f441e081ba8a7f08244ce853f013a0e4c4a0895b05e225ba29fc959128a266c4d7851f83c60bc61b4876d051d072e050809f12b106ee12582a0834f062c0da812f006600bc01880d30412002c004802b0396069c4bf8aa1148e4c0c0f2856d0b1a164c5a28b4b0b7e1db452441a78396062c0da812f005e00c406880d30412032404c800b001a0024015930512aa250c04e81e303ca027c4bb8983034e06ec1788cbb1e5a32dc3238221043e2c8c1bd82bf034a0d4e1d083dc85e30024006800b005604bc98289551286260c0dd850500b60244178897906a60f141e383a1074e06944bd85f50b9204e431b8583130d0d4e4f182bf04322ab415342f19286002c00482f107420e9c4be89d312f50bc64f182bf00b602443e581f581f206820ddc12f1a42349481b8d230c8e088410f8b23057e0dec4c483dd0b720ebc1d381bb132225ec3f081390f3a261c47785830bf6103c2b586f50ea9069e282812f260a250c4aa81f505e203c41a981270b12287c0318a631302170c0dd87e70f2a21c4245867d034e115417286410a3d069e078812706a60fcc28f83cd079e069a28fc21f057e0a02178ccbf1986)) (q (ReplayFast.packedGroup 6 0x36b43b883d9078e017c6e68d1905420a2c5cf43899a321dc431983db07b232b407580cb12550d9e6e28e43051a369a1aec7770ee619c434f43538eea1dc4387431f80060114179877885fb1fcc179c8dd0f3d0bc63fe92d308150b762b18418851f03e402f8006844f1dc4300863683ef17340ca81d0838b0e8c0ce81fc836b16e42ee816a834f069c1b2836114a5069e525836f14e9065e3b685730bba18620c5ca59107905b6285822682d70bcc0e0411f8c421dc459e4111878e18840fe4033806600bc01880d101a6082404c800b001a00ac0da818b034e0834088831f07aa047c0b5895512fe02740f181e5013e25dc4c187cb0a0a05b44c283890ada187431285830b1e261c4c68139077625ec4c48333264a16ec4c0846115ca12b4046821a82db14141ea820d0ba6162431b86010bf626444c3813912f60ce4199898d12f21be42d8897d0bb60f24989416b8baa0cd408f8099039626741d9816b013a04e44d089a90b0614b20b5c11f03960ecc19a899d06860cec1ea83c9063e08244b0895b12de1db43d689d902d6259c2bb81f706ce255c0b6858312d20eec992896b0b76065c298416d8a0a0bc41a98969077625aa0b5c1cb0766141419a899d06860f5410685d30b1218dc178860112d225cc38987030c1e046414785d306760f2410681d1224e0fcc111808105f9047e1e883c9063e08340978209067a0d0419b8345038a079404f82dd163e2ca45a581390eda2d1c3d68587167205b408f8b450aee07dc1b3816b16290b761a2833706820cf41ea831f041a04bc2c8816d023e0b742828353072e0d745b08b5b16ba1db42bb85b326b90e5e09c8b31165a2cd42d9857726490b761e883c9063e2d645908b2b16aa1db42bb87ad03ee2cec1b3816b162d07161a2833706820cf41e883c9063e08340978aa115362a7455485910eda05b43d6811f13b22a942bb81f706ce2a5c0b5c53f03861bca088c1a7031604bc019802f00620344069820901920264005800d001200ac0b5811112aa25fc04e81e303ca027c4bb8983038a0b743b387730eea2d344c68613072e2612309c7771316048c65d8d390c8e0fbc10f898104fe19fc6a342dd85ba184c4c283890c4a160c4c383bb129a2622309c37d0a0a08342e98589024618dc0e781d30bf6016c4c3813912f60e9c1ee82bf01260fbc22a8641043d07160978979038a1d9c3b98775169a2bb44c641c592f225fc282820d05ba07144c283890ada187431285830b1e261c4c683bb0652262499285bd0b76263c4c0846109d62b9425586c70d3a18ea1c4c9850a0a0d4c1ae89890776261a0e2c97f0b12071216ec76d05ba26321aec505041a17ec207863708a6113c2eb863f07f50b7628287690ede26444c586c9058a1dfa0e2c97f0a0a08342e986370bf6261c09c897b074e07141ee82bf04350b0602d8092838b0e0410d416b834e08340c581b5025e00cc01780d101a60824064809900160034004802b022205ac4b0809d03c6079404f89a113d60b0416e837d06ba0f740e283af074e15b431289f9138a04e44f785810b0a27b44fa86fb134627c44a287d90b0218b430e821707f2445489382f50aae440c14e84ec86bb1d9c3b9877513ee27d41ae8123072e27b21aec77713e61dcc4fb8cbb1a4a34e4109805b132a024c34084a71a8d07161be82c1041a0f741d783a1074e27e44eb89c5027227bc2fd81c513ea1bec1ae89ed0aee268c4f8861306a50d761be820d0ba6048c31b81cf03a6140c02d89e6838b27144eb820d06ba27b41c481c50c6e184e283850313e627a44df836126990e2610b83f90e52445412782f522050d761be812305cd0b76160820d136e1a6416e83dd0ece1dcc3ba89f715da27d216ec377070a27dc3b581bb05b905ae0158009001a002c06980d1005e00cc0c581a7022208340da812f041205ac1be835d03c607941c4856d0c4a18bc2c1858f0b12184c16083dd075e0e9c3c58689139a285457789a3129a2842344c3af074e25244a688168c27027410489a9135e269c3b683bb129a26aa1c4c09f03ca078c10480c901320e2430987670ee61dd434488190f9228245058a01072f15dc1cb48198fc21dd43b887131032273450a8aef132520663ba87710ece18a409c881713aa27444a286f9133225d46a7478b939604e45074689824632ec6928d390426016c439461385820df410683dd075e0e9c69a89490f161f2450689c914121bec192899f140215dc4d18a050b9a17cc31b850b0a1e27ec50385bb0c32223c44888930f3a1e443c988ef10de234c309868909151e2e1be820d05820f741d783a1074e34d44a488710a0a0d4c3c58817139a284c50a8a0f142215dc57789a2902f04e44e583bb139d1e2e1be820d0ba6048c0e781d300b603e40d5438983ca0274097820901321e2c29689a91032269c2b783890ece1dcc4d883978b7a4d721c4c50506a626ac1dd876d1a6a26ba1aec2090192026440b89510fc225741c489650f9225a41c9896f0dfa0d744ae896912de1bf43b6850505820df410683dd06a60ebc4b58713077620cc4b343898fc225741c487670ee21dcc3ba877712e625c44b7896d0bd60e5c19286fb0d56184c477879d10720ef41b7886a87131f844ae82c106fa08341ee8389075e25cc2f5899b1a6a25bc37d899f12ce15dc4b189a312d6) (q (ReplayFast.packedGroup 6 0xa3c68c46898bb630222e0c7e311ca1f3a2b6c64d1c7915263ca88c08a6701f400343e18d4e18e4351439787b20f3c003821300a601f414041bf8eee1dd471e82610cdd05ae64c8c9508423282046c7770eea1dcc3b887670c5e18a45fb8bf317ea05ac5f284fd0af6192c046839713aa081c19781bf16f20adc34086df117e1e4c3e8885b0a6605941f0842e8a6714cc0338771072e27540b58be50c660f6c1ec802b007203b449545338ee21ddc5f9816b17ca13f43ba8bf50c961dcc5fb81bf16f21a043b382b70a631b7c45e8791102a12f61b7827487c30f7c3e441bf8ee21dd45fa839713aa0cbc3bb8bf302d62f94325857b09fa184c3b98bf70ece18cc3148e450e4219fc46b8be70f2a21741f0842f037e0f7c25843e18ee20e5c4ea816b17ca00ac01c870312550e5e04687710eee2fcc3ba8bf502d62f94325857b0ee62fdc3b3839701f604845e3836b06521c844a188d0872f1dc43bb8bf30ee62fdc3098e450cfe2f9c1f0862f07b60f540b780f7000e02141cb43e18ee21ddc5f986130ee62fdc5bc83898d0239120f3c261043d06fe03387710eee2fcc3ba8bf502d62f94325857b09fa1d9c197872111a61e4c0df82070f72299c043892b057a03620dfc0670ee21ddc5f9877517ea05ac5f2864b0af61dcc5fb87670e9206fc33f892b01162f9a046c7710eee2fcc3ba8bf502d62f94325808d046238f2046c7730ee22fdc3ba8bf517da1ddc5f9816b17ca192c30986330c52079c5f384b100ce39143408b79011602344958a670d120e220f3c67f07c237ea0b5c6130ee21ddc5f9877317ee05ac5f3867f1c8905ae30986330c5e18a40b583ef095612c402e92a90a8105ae3b8877717e61dd45fa816b166e193419681e70056184c3b98bf70ece18cc317862907b60f545f685770b7a1c84468879110f2122c3408b790e0624ac01b89d502e64c0c07d80ef0a660f7c25583f30961122e3098e4482d7184c0b58e44891303d400343f380ba001a0b5c1e70056184c3b8877717e61dcc5fb86330c5e18a4340884d16f21c0c495816b095612c422a805d00ce02343248a6707122fb40df81e700561dc43ba8bf50c5e0f6c1ea857f13aa05cc08a8006837f1dcc3b88bf706e217143bb8bf30a020af4104877517ea1d9c1ed81be87131dcc3b88bf706e217143bb8bf30a020af4104877517ea1d9c1ed8577037f1c8446888d30f221e4c3f187b9112606fc06a861902ea077c04c8111159905ae3b8877717e61dcc5fb868116f221340f3802b0eea2fd43b3862f0c520f6c1ea83cf07be0fbc5f685770b7a05ac324872111a21e4443c853301f605cc4ea81010f1505ae3b9877117ee0fbc5f685bd0eea2fd42bb877717e6079c015868116f21c0c49585010412184c3b383db07b20f541e78263042608e45e3836b1c7a1b5c726829f050234641c48085011a001c533853102123634088816b03be2b320f3ccad0ee21ddc5f9877517ea1b643268b370c92184c3b98bf70ece1f643fe804d0096275449582070afe14040f38be70b8219fc1f9806701b21edc3dc87bb0f7a1e443c987950f2e21bc3e88895118a122c24481630c321b6c1ef84bd17d649ac5f787130a92391a1f9c7710eee2fcc3b98bf70cfe184c1ec83cf19ba01bc1f941e78ee21ddc5f9877517ea1b643268b37009624ac02689d50ffa1f6430986330c520f6c1e781e7096212bc1f78ce50ada2de40358a670a7e0744031800683cf1dc43bb8bf30a021dd45fa857f040e18a41ed83cf00ce03643db87b90f761e443c987950fc61f4441f889502ca058c07d81e714ce020c3c181ce83cf04bc3b9877117ee1d9c31083db078e17141b88619037e0ef40f3817503f62b3236cc6130ee21ddc5f9877317ee18cc31486d90d0219fc5bc8be7109a1fcc3eb84b100ce022c046892b14ce082415e85c506e21eb43db87910fc61f2c0e0484d8ee21ddc5f9877317ee1a045bc877517ea1a2619683290d122cda3f9ccad0ee21dd45fa8bed0aee1dcc5fb87670e42234c3c987b90eee2fcc36c867f17ce1a045bc86130c6618a43ec87ad0962112471e47ad80ce022c49582090f591b663b8877517ea184c65287fd1c6a1104224877717e61f6436c88bf0f261ffc3f9857f13aa01341238b369067102c40cc3eb102f211c42847fd865a0cbc59b804d13a91fce3098ca51c6a110422487710eee2fcc3ec86d9117e1e4c469877517ea1d9c39046d98c261dc43bb8bf30ece18cc31486210dbe1b6427c84f30a021aa45f38beb125612c406d84ec8fb30aec15e8b37009624aa3ebc6130ee21ddc5f9877317ee0fbc5f3867f194a112471a47cb8c5e18a43e4c0fb0a811eb628080d88f3f0af428086de8f17299c04681d28e930dc42e287210e9223443bfc8e511c51c0e31983db07b2022c07646f38eea1ddc334469d911a213234cc6671c791a261098bc68c2719cc307c6450c7515b63b8877517ea1ddc5f9864b17ca193459b804d0ada084c09483968bab1e6c3eb45bb879e0f5417345b18b8a07021cbc771079e18a41ed81d314ce33946a581af072e36322b6cce50ee214fc53385311b1a06bc0798d4a8a7f18a41ed83cf03a603c40e845318ee218bc1ed83d5079e03d407882e702de352c5e380ff13a90e5e0038ce5072e017c1c4852d849a08da1f9c28116f10eee9538dac872f) (ReplayFast.packedGroup 6 0x15fc103877318de1d9c1e783c7025e03bc0b080070fa2016c3c9835b107a30541b2838f077a0ae4159893b00fa2e5a139c7710eee259458786890eea31b40a28a1b065e15fc103877318de1d9c2dd80fb04262e5c1b78273025e03bc0b081510fa208bc3c98bbf107a0e6415683bc84e71dc43bb8213172e25945878145143635b41398962902b0f541e38317011a04cc6b642738ee61dc43bb8c6f06de259458786890eea31b40a28a1b065e15fc10380670ece0f541e783c7045e2efc1cc82ad077a20ec41e87910f26205446982730e3a099437a8c15062e0d6c4b8c0f50b5125be1de8163107a25b646a87d092cb1e0c4b2800692d32a4c2e280ff038217040b04967907a0ef23c1c3db00b21e0a4b2c0f90c420f6c1e392e892af18a41ed83cf030e073a344c68912ae258607b800692af1ddc3b9877107b60f641e3805900b625841508111177e2c3c04e893b00fe01f40c683e10d4e37144ab8da692c704cc046496180b24a9c67b495d8c7e199a4abc7770ee20f641e3809905160a845df418b8e42062c1de411f8eee1dc4319811f0da120be103816501b20c0e3e888d50f7107a63208666828b07a44ab812f0eee1dc43ba8c6d0ece050c0a38145161e317404685730dfa0c941ca871d254e236c181879b105d255e3bb8771000e016402d846512ae2a4a4adc2931b5520b6478882c92af1dc43bb83db02222c3c1e783c71b1a05dc1ad8c1483d30f641ea83cf078e07a499344658ee61dc43bb846518dd07a60f4800707b60f5431780f302dd07a61ed83d50c5e05bc07d87730ee21ddc6378621078e01640ff8b0f03d22a4c232c083010206341f08b970d0a39120f4c20300b6019c3b987710eee31bc3ba8c6d0ece0f3c2e2837103821f8c3c8883b08ca2e5c0f48b69065a0acc1de8395071e02349898c1483d31dc43ba877718da01340238c3112760ad40f444658ee61dc43bb8c6f0b8a080c03381c10fc61e443db805900560f641e3807d010a24ec0c684fb01b20abc15c8bbf16d2093415041e98eee1dc43b98c6f0b8a13fc3b3857b040a224430c85e918ba20ec3db83710c5e0f5406c80d5005600e40f48a1b077a4c0c192814d0119118e3bb87710c6618a41ed83d9079e12b4232806100c6118c63380e903a20444628893b15262c3c04f817919e52556197871d02ca23644a8c8990fa925369388da2929336746dc828d1c31250e6da8dfd051a366249ac061000d1f2e32787ca92571ddc3b8829f0d9923be21384b9193923767088e23097238e245fc53d04611fce0a6930283830dc40e0474981e614820b5c74902d637b42138df88d130f541e38d6d1b5a37a418986888faf1ddc3b887d70c961fca3ebc7770ee21f5c61844bd8c9a12f243cc86f111d21ce3e888d5112521c63ca87ba90df23c43f6486b833e001a42ec64307f5216e473879310f614ba414c1650b82070205bc3db0472054405b8828909b0f6c20c8153017220a60c481108ffb1dd43b887108f07016c088474982d610ac3a446a78eee1dcc3b886a70f0631ba3f9c65116d11f6670484791c651f5e3268b4e8f9700ec65047ad8ee61dc43ba8c710eee31bc319862f08aa30d4325803919411e5e3ba87730ee231c437e8c608f071a0c5cd46a78eee1dc435347498846384236cc7770eea19bc3b88c6d14362da46188651007a3282353c67f0d0a2e5a34cc44907ed1a2617a808c8a631e6c3df44bd806e328216fc1d71a19063635387710eea311c3b98c490eee310c0c68b530c9a0b7c5c5821f0d02190471a438987b20f541e783c7054e0164003811b05cd0b7e16f82190eea1dc462387771886063436c42df8eea1dc46238777188606345a9864d0442190471e418d8f06019c3b88775188e1dcc624877718861d9c0c68c1f09fa192c16f8b8b042a1a6216fc2b70d0214c20c6c78300ce1dc43b98c490eee310c16f802b009624d410482bd0a0203643db8791102a06345e7821317161a0425e418d8ee20b7c02689ff0096063449a42df8f06019c3ba8771188e1dcc62486330c5e0f6c1ec83d505be24d4075805907122a1404a85c506e2084c5e783290b6203ec07f87488b63081499143898f061a9c3b8877318921ddc621808707110b7e35387710ee631243bb8c4305be084c1c442df8eee1dc46218501057a08243c180670eea311c3b98c490ece18bc1ed83d5179e0dac194818d13fe05cc07d82e1105220ac3c887930f6e20ec3f280d5077a0b7c2d88a8485bf02643b883db0386044457c81dd1b1906363ba8771188e0ca43b98c4906d61ddc62182bd04121e0c3b3862907b60f541e783c70afe1e5c07d80ff150a073c02d87ad0f2220a447182df031a0ef441e879311a61c7437a85db000e302407a82d3062e02320c6c7710ee631243b3868915f2063461f87c98b6e1d12344c771071e1a223d6c7750ee2311c194877318920dac3bb8c43057a08243b3883b077a176c0038c09030e0e3c57c47978eea1dc4623857f06521dcc624836b0eee310c28082bd04121e0c03387670c420f6c1e382e110521e443db87cf107603540b083bd013204bc0f181ff15f11e0e35383d9079e0a043c1478b8afe05923c1c7710eee310c353877318920e261c48b8a8e9305cc4ff47138c821ddc3ba824f0cd11b665a9864d0cd238f2353c7730eee1914339869e8d47))))) (q (q (q (ReplayFast.packedGroup 6 0x389c66e841508f610dc6fd411b8eee1dcc0c683e10d4e046a0e0c17b02ee2c2a0a2c7770ee21b2a08dc77107b20f3c66e828102362424039891c823701b40378a54808f0f3c08d862907b61dc43bb80471526074429f8773000e176c06881f71c8a19cc39d408d83a2017c29f8006808f046c3b887770c660f6c1ec808d01da24ec023818d00da3392066c3e10d4e3372023c633023605243b8877707b20f1c1e783d5008e04bc046932714360f6c076893b035a32b4672815d007200dc0358d4b18622da45cb8a63042604b2046c7710eee00ac0e08c57011a286c3b98c6f0b8a0dc40a2877518da15fc197824101fe03345e94241840a0902046c145008e04bc3b987710eee31bc1b885c5040a1dd4636862f07b60f540b7812101f62f4c0de87e50f2620ac04641458292011c097811b0eee1dc4319862f0c5218841ed83d5078e05d40fd8b0f02f2319c0a28a1b02de14f46728e051c5e12b423d818c8383011c09787730ee21ddc63783710b8a1dd463687670c5e0f6c1ea85770e8a239c3c9887b0a5e03ec08081c084e715dc102832f020209060b285c1037907b604f8d10838305bc50d41498ee61dc42d5867b0e6905163b88777078e1884023812f07b607ec58781350a2a3172088c64707f5034e32383f881a319f4319862907b20f3c0318281095e1a9c0c64047808e1e4447187730ee21ddc63783710b8a1d9c3a240cf80be1222066c0fb0b75023619482e0808f1dcc3b8877718de0dc4102811b0eea31b4319862f0c520f6c1ec87cf019a2f4c0238a1b0afe0cbc0b18161005603ec08080ed18ae24ec01b803916d230c41098b9700d6150415a83df07de063427d9340808f35b4468811b0ee21dd43bb8c6d0ece18cc1ed83d901a231742b9808d127603b41208167008e01245b4866f065a336c6a2871f035e09ca046c7710eea1ddc63680d118ba15cc0668bd311221fbc3b98c6f0b8a081408d8767038205141db832d064a2da404681110292059c58785e90c3207cc06980cf18f9051646887710eee03345e9877518da034462e85730382224441d87ef0ee631bc1b885c5040a046c3b383cf078e0ef42dd81670e3a1bf40468149161e17a41c78619182a0d6c0ba827303da034c63e411187b60f54317817300561dc43ba877718da15cc44887b70ee631bc2e282050ece013461884ff0c32065c06b85e918ce0264587814310d60442068c7710eee03345e9883b0ee631bc1b8820502361dd463687670c660f6c1ec814b029a2c3c0468325072a0ef4068816701da051449d40d18ee21ddc0668bd30fde081408d877518da18cc31783db07b20f540b980d1038224ec02380e9048219bc04c8d4519b606bc0f541c18eee1dc40a2c2b9056a2da41098b9681a31ddc3b88049009a24ec15c8b68819b20ec3f787cf0ee61dc43bb8c6f06e2081408d877518da1d9c31983db07b20ca40a28a1b0382182c2b9857b18ba30c46b6814b029a2c3c0468395077a07cc04c80e9127603443bb87710c5e0f541dc82b9019a2da40f9804d161e052c98140d18ee21ddc3ba8c6d038215ec618857318ba182c3e7814514360ca441d87ef0ee631bc1b8820502361d9c65e814b029a2c3c0468395077a07cc15c80d116d2013463e41c1823607046724241808e01243eb41c187b60f543b887770eea31b43e78145143618bc0e080fb02de0ca43b98c6f0ece234438e883b0fde0dc4102811b0c660f640d7827318ba052c0a68b0f011a0e540f583bd01320334120427391221fbc3b987710eee31bc2e2820502361dd463687670c660f6c1ec86fd011a052458785e90c3207b404c80cf048303a449d41c18ee21dd43bb8c6d0f9e051450d8d4b038235b43b8877705b606b408d863307b60f640b380ef01da24ec036818d0256001c29e846283831dc43ba877718da0ca43b98c6f06e217142d84145865208142bf80ff02c1046e3b987710eee31bc3ba8c6d00ce051450d82070afe0cbc08d8bd3038225a40e087710eee259458781451436081c31483db079e09cc0e7817500b6176c1208007182a23840c8838f0f3a319c3f685e303dd09ce0e08465000e03bc6b642418ee61dc43bb8c6f02362f4c1b5876700b6001c0c887c918cd07063b987710eee31bc3ba8c6d02362f4c4b28b0f028a286c197857f00ce1d9c1ea83c7025e04cc04683170dea1c7446887910fc6070454987c70481070610385c501fe0702120c7710eea1ddc636814514360cbc2bf87670ee631bc08d8bd3025e25945878133011a0f541e383170dea1c74468879111c60dac31483db079e073c23280070232315c2de874482371a2438987710eee09cc5b48965161e051450d83d5079e090417382ad0c8e087c08d881489e31f4c1c4c8c31001090613983890c6618bc22a802b04810ace103882884831dc43bb827316d225945878689044a1dd4636814514360cbc2bf820707aa0f3c17380fb055a059440a87d302361e545cb8801056609021c4c14500aa1b6208dc6890eee1dc437a871301f62da43ba8c6d028a286c2bf82070ece18cc31782190c76046c71e89550fae00ac01b84551276022c1fd411b8d121ddc3b8823501f62da43ba8c6d028a286c197857f00ce046c1c480070d8e01f40428c51127606342788037057220ba156c0fb0ee21ddc4b28b0f0eea31b40a28a1b065e) (ReplayFast.packedGroup 6 0x344462879e83db00ac0238501057a082403d83fd0ee61dc43ba8c7100ce03643df87bb108a230c44d88610fa607b461a864b0af610b20f6c02b00f61dcc3b8877518e2011c3b383db0c5e18a431083c7086e11042a08c590aee352c68c8e3d1c0a19342958b6d0c32013451086a7065e1bf40b141e383da352c3b98771056630d41ed83d50c5e05cc51080c900f61dd463880470c52022454a810118b2150421a81e309790ace3b8877307b60f543178173144200e465641ed8ee21dcc1ed83d50c5e05cc51080470c520f3c0e981ed152a040407f8c5917aa150432382b300d601b45cd8c4904260fbc5b686f30bd10ace1ef87730ee21dd4638804718fa0db401b8c3516da0fbc10980cc83730b9c5ea407b8ee21dcc31983d907b601ec075893f0c5e0f1c0dc84530e261e5c150811e837306e43b887730c660f641ed807b01d624fc3ba8c71008e30d432582b31a1a32840658cda85670acc217c6470eee1dd433342b38ee21dcc319807b0eee1dd4317844f186a07a40b541ed9976320c0658cea83731dcc3b883db0c420f1c0dc82b3162506e60f681b903cb017495441b983da03ec3b9877103ca2a5403380470c660f641ed807b01d624fc28082bd0eee18842738c55013e06e4684817902ee31a460b8d0509721ccc3658d14876b125c02e809083db1dcc3b881e5152a019c31983d907b601ec075893f0eea31c4023862f07aa05cc51081ed07be0db461a84530c7e0ed401b8b6d03c633ac69e809d013e4b2c3898d28876b01ec3b887730c660f641ed80eb127e079454a81ed0c5e011c3ba8c7100ce0f540b98a2107be0db461a84530c7e1ddc64181e30cd10db62bf8501057a0824325803901b210bc3df884510c107b63b8877307b60f543178173144218cc314844f0a8230d462c80390202320a0f2c7730ee207b41b68b1303ca001a1b6c3db0c420f1c159c1ff12e207f20f6c0f307b618a41e780f9039d07963b887730c660f641ed807b01d624fc02387770c420174040808309ce2e6c1f08c4918aa1a0c0f641b782662a8c5fb408987b618a41e780fb03c901ee3b987710eea31c402383db0c6618bc31483cf005601ec324864b0c9a30d45b682bb089a01340258a21127e081c197857f0a02022406c882f0f7a1efc3dd80fb11322114461884111361f4c0b181b703c607963e381ce83c71dcc3b88a95020203fc62c8a4d17a906de3b987710c420f1c1ed812f03fe2c4c07d87670c520f3c65a81d303c6079454a83bd036e1862044c7710ee6011c3ba8c7100f6192c61a864d16da012c49f804d144218cc3178649089a0aec01583db0c520f3c033824d0f2e1aa404480fb03a62a5403580ff1736084c5ea408980ce011c28087730ee21dd46388a210afe0cbc103876702ca1f5444c88c50db604b454a85bb00da2e6c624821307de02246a5412d87b618a41e7853f03a203440034089825214fc0964087952a03fc5ea407b8ee61dc43ba8c71037e0ed40df82bb0db2112430887710ee601ec49f82090056021c44c87bd01ae036404488c7108a2014123826116d9022603380470ee61dc43b386330c521b7436f87c90cfa1a246f640878ee21dcc03d893f037e1b642248611057600ac3ba8c71008e1d9c40188c50dba1aa43cb822504b22db4196824480f706fc36c8449057600ac3b987710eea31c41ed863307b203a4025804916da288419682070afe022403d8c5905662e6c0438a95020205943ea88991006091a159c7710ee63124023877704de1a0c1f08e4480f71dc43b9808918921dd4638857f00ce18bc314854101f603cc003807b00fa2a545cd85c306da0aca044c7730ee21dd4638857f00ce18bc314807f011602240038b9b152a0db430a8c5901e6150230ac1010b7e0aca308c02b0ee61dc43ba8c71008e0f6c319862f0c520f6430a86110a0213e449f8c4901d2012c024808b0112019c5b68a2117362a54196836d056604043cd46d9837e0aec02387730ee21d9c1ed86330c5e18841ec8d0d089a38443e486d90dba140427984f9127e315462480e9092e139a36cc1bf057600ac3b987710eea31c446088c71186211440286d9144201345b687cb865a091a36cc7d311ae31dc70887730ee21dd463887670c5e1884197857f0e3e058c37a854b025e1b6215dc0470ee61dc415d82bd16da012c49f47c98ee61dc431986210d5213042768c548f2f18cc31083d9078e1e5a3cec09d05422f123cdc0fb0a8231623cbc4ed05521e4a3cac2a917891e4e3b9877118aa011c5e286af0ee61dc462a8777178a1b440508d148f2322643de473b857a140406a46fd83fe079458946d98ad63182353c0f70ac6001c3c18152826f1dcc3b883d5078e04da25ec4bd16d90b7e3b987710f06016c02c8b1305be3612344c485096231221dac32d065e2db40268a20826f0c5c09b8bf68373082404f85ed01aa1ed43dd88f111861fb43f381f1076a06e22f4c7cb186917062b18152819b1ddc3b980cd031916ee02387730ee21a040358a948b6310dc1fb41378ee61dc43cb813718c113ee47588990fd1122621b8054826f04dc6b841c183822a4453b817d148107060e08ae102f2304a232ccdb1b0a06bc6a2446387de12c2192c0f724fd0b863b987710ce61cda156c79b0fe1090603086330c520f6c1ec84af031a046c35380ed0162)) (q (ReplayFast.packedGroup 6 0x1bc06641058c921dc43b98089189218cc1ec83db01da24fc10480870092026402387770ece0f1c33e863d0f3e1a7c1ae88c50e2619d444c82a30f7a2f1439d894308f636f46d0828d1c55022631983d907b603b404380490c5e18a41e384ad0962018433a808909aa030c0a282a3082a1c4c22a40898ee21dcc31980870eea1ddc317844f186a1914333816a810f012404c87730ee2011c3bb87750ece0f6c319862f0c520f641ea83cf010e192403d808900b2017c03081d1152a081408280ed127e0af4280811b0cfa1e7c46288990f7a035c39d806d189204b46a58173144200e40808c3502da3162096c7710ee618a4024808900be0f3c1ed805903a22a5431983d90eea1ddc0438061020a03b449f8047040a02643b38649023619f43cf88c511321ef439d806b173601b4624800500f618fc317812d0cd205b4109812a823718cc31483d9079e0a04257811a825b22fc04341058c7e112433340898112001a068c2f1045502260798d4b010e1dcc3b883db0c5e18a41ea83cf01f6034422481731442041462c8101152a02240e941058a2e03dc1a9813681a310bc043c04901321dcc3b8877518e2011c319862f07aa0f3c04380d118b215dc71e864b0c9a30d45b684530096013401582bb127e2884104850101ae0cbc3dd88c30fa6059407d81050371034671e80d1010e012404c87730ee21dd463880470c6618bc325864d186a2db422983ef009600ac15d8c49000e24fc27c820901ae1efc422889b0a2e14646308c690b6a065a068c087009202643b987710eea31c402383db0c6618bc31483cf00b2017c0e88a95040a0344325864d186a2db4229804b00560aec026893f14421404197857f01ae1eec46187d302ca040407f8c5905522f5205bc3f507f2190c2574087808e1dcc3b8877518e2021c61a864b01a2001c07c80470ee61dc43ba8c71186a192c6c28ddf0ee61dc41e783c70259021e02487730ee21dd4638804707b618a41ec83cf078e10dc71e864d16da021c945800700be07441ad82e105020902043c0f9000a0f543b9877107b618bc31083cf078e021c07781fb02e228840a58d511ab20d6c05b8d56810f1dcc3b883db0c5e18a41ea83cf02e6352c0e782e7010e28820a5c7730ee22c4c02483d5078e04cc0f68bf7081e2a8c06340d19bbe01243b98771079e0f1c02f80d0825b37041ad80b681a30d6c6c28dc1016f0d4460b407b8eee1dd421a895c80931dcc3b8877518e2011c1ed863307b20124075893f03d201ec61a81bf0c96343406581e319b501ee68c807b0ee61dc406881b701de001c0f4863307b20f6c02480eb127e0f1c0658ce50f061e74589407b8ee61dc406881b701de001c0f480470c660f641ed804901d624fc280820901f601ec3ba8c710ece18bc31083c70e261154096840f18c215cc05b81fd031206740cf8a95182e31a41b18d19019606d205bc6470e2602dc3b9877101a206dc077800703d218cc1ec83db009203ac49f877518e2011c58981591a32032c04e8bc5045e2db4110821f0c9a048466d808507f504b603d80b7036e1dc43b9863307b20f6c02480eb127e315420c814b1626027c68c40b78ee61dc406881b701de001c0f4863307b20f6c02480eb127e01ec5108039006e30d45b6812d049e1eb416f840f0f2608bc0a880b705650b7e077863307b20f6c0758153109a0ace3c18127024a0aa61f78213023504b63b887730c660f641ed804901d624fc10480d101f606dc097877518e215fc19781610fa223543dc87d5113223140f4803716da00e461a80ef000e011c28082bd00f61d9c31083d5078e098c32484350dbe1b7409686a90e760aa45e28793052a13ac02e8cc6836f07a43b887730c660f641ed804901d624fc03d862f0c420f541e3817103fe28845898039006e30d45b681ed081e31543c9809f036e33ba0f6c7730ee2318409a8d6c83d332b4024c0d101f61dcc3b8877518e2011c01581e9057607b4025804916da2884326832d0f96081c2bf84f102c907b60f4807b086e184415d802b01a203ec3b987710eea31c4023876707b20f1c49f820903da19345b6804d049a28846d6832f0afe05944178d190faa04b444c88c505661b6a096c0670ee61dc431986290cfa04b42588a9500da31220f6c7710ee624fc10481e900f610dc30882bb0056034407d877518e2011c3b381ed0d521b7446088c7118621143e988050f962db40268a21065e1e2a0f6c07b03d211041ec83c703da0934153823483db38e468687730ee20f641e381ed1b4507a6015807b07fa1dcc3b8877518e2011c3b383d9078e30d427e864b0af610b442f8899118a06fc68681e9127e014c15e824d0dba368c159c6a903db0a543ca41e987b618cc1ec80e903c701ec20b807b037e011c3b987710eea31c461a864b01a203cc2b1800705be35920dfc7770eea07a2068c07b0ee61dc43ba8c71008e0f6c31983d901a224fc07581e3186a192c0df41e38ee61dc43ba8c71008e1104025856d16d9034603d87730ee21dd4638804707b618bc31483cf03c607b40e98a9501a210dc220854118b238f46a58ce5021219340358bd516da084c5cd40d18ee61dc41e7862907b6078c0f681d3152a00ac0238501019201ec1fe877518e21d9c31783d5186a0144029864b0af605bc1308465085a03d442f80071132) (q (ReplayFast.packedGroup 6 0xe0c3a6483f8966105241ec2830daa1b3a41dc23b10730a0c11a483785b609bc111483586ea0a02418c27108fe1a32417c4b308b520ae22d88298836207623883f6902b1df4941840a8767008c1d9480590ee130a401c47f08b50ece25d840c86db1ac41b64089840e02220ddc3350375072e0e583b28eaf0cd455147218eda1c8238fc76d0e3d1c6e3b6871a837b08140de47558ed21d523a9c7690ead1d0e3b487528e3b1db438e42098ed61d0a06cc20901b1035610480d482cb081c0b24161840e05820b1c20702c51d163b587448e8f1dac3a346db8ede1b6a00ac84500291fae42287ea8f1b20dc3c647ab906e1eaa3ccc88d0f311f7e44687de8f9b22343e647a9911a1ea2400c8d511011ffe47288848fe3239441a47ef91e2220a3eec8b50fb91f0e45a87c28fdb232c45547a591961e923f4c8df113d1e8646f87a08c33226c30c47e7912a18623f2c8930c311f8e44886188faf223c30c45f1911217c23ccc88b0be10ef642083bc8ef320fc1de433190620cc200ac7990029000e3bc80028f1b1e34001477d8efa000a0f7c20303dd07ae10181ea81af082406b41f3840607ca0cfc211033d05c61088170810f083c043473b84121cea0fbc20d03ed071610581c481db084407640e78422039a075c21101d5073e10681ce81d3084407441cd841a07320e8c20d03a107fe10581fe83f7082c0fd46ed8eee1bb2375c7770dd51ba63bb86e88dcf1ddc3734173841e05ca0b7c20f02dd1d363b9874c8e531dd439447658ee21d92393c7750e4d1c963ba87248e471dd439141f9841607e20fec20b03f904de10781368fab17344a247d191aa1ffa3e7c6d509661b3a3e4c3bd0c322c9c42147bf90720ef23dec3bd108a210a3ddc4e1083113be02c80db012513a614a829322910aae277861f09d10a9615283c305551ece3788dd68f6318a431984ab1a1234446808479037d1ebe478881c8f5b1bc472840d1805203423cfc02325311e7640b840a8f0b1e14001479b903210223cbc8370f651e5644687b08ae703e42b945bb8ee61dc42dd4793892e11aa278c77709e21e4c328864d18411e4e3bb8775189a193c611478b847e08aa3c4c0f702b11b7e3b987710b561cd2278c7770eea13c230ac7750c2915de2bb86df1c31185630a8b650c962d223c1c7770ee62ec43408bb48dbb1b7414582951b911b764ad8d92885b1dd421686dc8dfb1034379d283101115de25f84c11c1910b63ba8577258610b236fc4bb1c551b762bb8c2b0c9a2d1a36cc40d0d6a1a9e34488548d3f1ddc3b881b88d3300a4973926c8d13232c45946158eee1dd46168c630ca22d8a308c22d0bd3000c3c487fa885f00a421745db9ca2152c6b445c398a62ecc3568c4c8aef1ddc2bb45bb8e6a1cdc1e783c70b5e0d6a2bbcb5f258630a225ec7750ee2011c3eb84bd0c9e30ca2b9c5ad0a4915b694088b28a7f103427ec00310a6237c3be44f98eee1dd427c92c517c219345f144f98eee1dd45998b350c962ca2278cb5716b2192c5a144bd8eea1dc43eb8b6a88cb237c458442fa5aa08b2216c64b16c10f6e72184b91c290db63558927013e2afa1b4cb730d562dc21aeccc704e2369a178c771171e18cc22b8629095e1ddc5c18b8d16e21ab415942e185d208b216fc42107d10aee67082711c850ace670847f1c850aa697d826a84e7003c03b42418d621abc02341f188a60fda0f6c9231266029448941e9813e028455e41e38eee1dc45808afd0d5a2aea0e9cc3d18761a045c241bf831a1ddc3b98c370d562e0c3408c3880ff1e0c3bb877317622bf4627809d126e01fc03e8c370d0a2e320dccba3184a1ab461041b7957224c20dac1d7003e02ac00192a30f5d067e16480e8833b1ad422d929d116d065e28585c90c6d06263b786dc82e31444074416d841a074a0a5c2c90501051631f8698826f053419b80868237190c1fb41058b0617ec2828636819b186443c81f2811b000c970817e81130cbc2bf861910e60582043c58702dd012604480870092016495440878092016404c87730ee2011c1ed8629079e021c01580db000e24fc0828209057a140406b8a950f6a073c2ed8957032223c40ba8c17162631a43f6838f0bc607c2043c7710ee60f6c1ea862f02e6288404386290a8231641e78cad1a9604040ae8a951ada25c40e740898c5218cc043808d096212b433a804900c2022401587730ee20f3c1e380070a7e2a54066835b0e6d041604387730ee218bc31483d5079e150462c8d4b021206e2066c0870ee61dc43ba8c7107b618bc31483d5079e05d407a80f102de15041738a2118b22f542df836904e5023602487730ee20f6c31483d9079e3124082828117360334039808d1529041602387710ee6312427c80890eea31c43bb83d9078e19f41f086450d3e0d7433a8105127e046c0258261049a30d4151864b129a2f12096ce39051a368a08dc0870ee61dc43ba8c71008e1ddc5b686690c9a04b2082c0890056012404c87730ee21dd463880470ece0f6c31483cf04120af406b87bd0f76226446188c50fa61e7c325864d186a2db4026821314422f54197857f02ca03ec07f81d31529022604387730ee21dd463880470eee0f6c319862f07b20f3c076893f0112312408d8281020a191422a869f186a19d4325812d9c4637e423d8cda82371dc43b98c491736) (ReplayFast.packedGroup 6 0x105431d84b30cee1a8c2bd826d068e1ce428d80068af7202423289b91c990e5e1cb83ba8aef145c94543978af6106c20a86330c42299c50b857b083610542708a67050612cc2bb85950c961dcc3b88739068e0e5c6de8e2b0d6a22e43c7826c872f1dcc2bb85950ee21ce41a38a670af6106c20a84e1072e0a0c259864b152a372453b83f708e2067254ac61304da20244078465253a1ad422d8e4308e211e41fb8dfc94cf15ec11c841b082e158c5334a17955a13aa1cbc41b0af60e5c20b48cf86b61ce23abc629079e016402f81d08d4718cc31086c7017613aa1cbc6131532093410f8221046e0e5c08981368af71dd43b8857b0e1e159431986210ee21dcc2bb85950af61cd433b84e50eea1c3c2a1864b0836184c3148e2f1c3a39346b68421084e12e40138e05195a1b641fb86158506286c94684ae8af71dcc2bb85950ee2192c02387350cee1bdc319862109ca192c02385770bc215ec3bb87730ece31e47198e1f1ca24ac421292c7189e11c42db819d0bd7225c1cd88f30ea915de32580470c2618cc31486210dee2a542bb8e331ba2387c2138cb10c764b1c33b8471095e394427292b1033a0a0c149928d1a3915de325863b0cee1dc43ba870f0aca4ab43888a95083618a41ec83d5079e0f1c2f58137264e03cc54b80070aee14542d7812b03a2020452a45778c66188427287770ee61dc41e783c70e72312c1ad85770d4517ae3198a950c42192432586510c7619dc27287710eea1c3c2b292ad0e22011c37b857b08361ddc1e38a9b0c2a285c6258757065e17ac5dc871d0736233c99c87549537106c28a83f902d62a661268054952f184c1cb8a54952b192c947804715271bdc72a4a9187b20f1c15187771c0a36b47268479051a2eb2542c47108f20fdc7024a7b8ee61dc453d4a83a5ae116a53dc7350e6e16541a392da94ef36d42158c8e94cf4a3c531c3d5078e0c5a52ac24d043d294e70883d907aa0f3c1e38409000e009c07b89e4949b0fa44238806949719c431d491d923a116a524ce3908423862523c1d70155290e9478e5494830a5401082288b5318cc1ec85a901d128163bf87e28b8728143bb87750ee2170a510cdcd1bd20d446c64a1b9b9a0a4c68c4a158bd208aa508c5771421284e004878c94231b749654a0f85260a3467b4a0d8de609a21b4c7770ee20da2505c00925b928261268234940b09043bb87750ee22eec3558bc29407388c70684211be128063558bac86d327fc1b48b7693ff09043bb8771171a1ab45c7469f8eee1dc434f8241174e1aac5d449fd8c8a19d431d49fb803a27c240bc42107d2073640b8408825307340e8837d025127e61c0828093ef2bdc0bb8a8293eb0eb40fe404d809a0d040b949f38b5e03e429149f189fa10224f7c41b0cd527b616180ec90c30a0c43049eb8972116a4f4c24f133a08dc110833313cf0e9c18b49e59aca35841ee49dd8d12219c40584bf0526263413449db88f20fb422e89d98a4e275e2ca852293ab4b7c13549d3835e01e44e8c7a50f01250e32082610882263c10f84150596250a4e7c0f7219d273629385209397006443b49c98a4e14724e3c5af01f21492458c26f116127061bf89c112ed271600f8980938314ec17349bf8f0a1f740c049bd81f2017c0d449bb83f6031a4dbc33d066607f40a849b586f60afc1ee49b3803226024d8c73f0e6e172c4bb49afa5be09a243dc23b10f526b623f84791ee526ae16586ea935309bc458822a934f109c204431d80460c724d1c025045526862118eb4933f141c20a488f8036223a4cec24f04690bee17d8752933710ac43949998676098a4cac50d033d264e27084150dde1b3a4c8c27100ed263e3208261088219aa48ec91d10d9263622d86830d69262e13489898f1e22e2118c4490461260e2b182dd082e14144c1498787da149c2914985801a00643c04983882e149421e895a93031e044a68867105d25fe29185210aa2256a4bec4cb11e125e639f873506f21d324bbc37f0e9925d619c8724905710e420a431d897620aa18cc31d07820c62415c82b081125ce3a0874f0e6925a6293896591860fb229dc0f30a76148a4b1c0f30a7a1d2429183f50aa210c44ad482f883620ba4aec5950a8614924adc59f0b4e18da4aac73d0e9a0efc3b2494d91860fa24a2c01900161e124a1c5070dd5094e1e183d10532094c18b8232927f1b5c32b493b834608340e38636926f1e5440749338f56213a498c419082e12cc20d8927a542116a491c2ff004a08b248ec78f04d1242621b83f891e310c420a48e5852609a2471c4b90809237e2ca845e91af0a2c010822c91ab49ec13448d38052102a468c435082d232e31f863a918f4a4422d48c3908e000a460c00f25b922fe1458268916b1d0434348b3884e102a44fc64704de227c458c23b043d22ae174823b046d227e238868307ee106c32b489b88563aca44cc24d0435225601184bb252e116a449c15d00160064448c13f25d61e12447c00b0f190d6619a831686af0d5c1ac488d8a1a03aa1acc35907b9222e2ec838502d9222646888858efe1d12441c299049208d2440c4a507f521ee16d821a90f3093441c487780164b72439c479001a0fa2435c50710d520be417841490d70b3c3fa486185d208e242fc54310a712cc20c484d80324b72422c7a9101d210e14f82349083)))) (q (q (ReplayFast.packedGroup 6 0x12ac03d8047077638f43c386d71c9904b6024818c823f1ddc3b9811f170a2e4c33f8b90823f09bc3bb877318ca074a08cd2a71c5e1ddc3b886330c420f641ea83cf078e046425984e509ce19dc49586cd085a376a08cc3bb023238bc0968da31b82050c1ed811f06ba001427c8e3902d607c41418269123a2024238928307ee106c52941f18776184c319862f079e030c1b4814b01b61c0c0f8416b9c72184c71a8dc107b20f1c68682a70526176a08fc6130776046471a8dc11c5e1ddc319862f0c520f641e784ab089a37e423c818d1706247461b8c1905020a0c3568a4902d64a3408f43db877604647088e2f0eee1dc446e84bb0da20a7c686435d82860eec30983d9079e0f1c1ed8a5514120a04945835c87b70eec08c8e111b8238bc30986330c5e18a422983f708e212bc9458d0d0d3e12ec141891c8287184c1dd81191c6a37041ec83c704de09c466d8a5502864a2c34f835d89f20a9a0a1c3bb04de0f6c111412d9c5e0eec30983d907aa0f3c1e387131bb604b4137835d0446050c94583db87aa0f3c07982e6828736743098da707b20f1c1508cf7023e12ec36e8782825b1c4c6ce86131b4e0f1c1ea83cf07b2376c717812d054233dc08f84bb0dba176a096c7131c5e184c6d383db08fe331c6ce87750eee0eec33483c707aa0f3c1ec8ddb04c2322c00e928b025a09a440792dd001603cc3bd412d8e2638bc3098da707b611fc663805907761ddc3ba8669078e0f541e783d91bb6098494580491b3a322c00e877105061b4409680c71b5603bc0a1895709720da4356877b04262a1c5e880ff140d0f6e3898d9d0eea1ddc1dd86691c5e0f1c1ea83cf07b2376c1308c8b003a199c20d877107b60a0c3688dab0ffb12e427843db9c5e247425c84f91b550d9e11d8228825b0f6c71783bb02320d9c3bb87750ee61dc4319862109ca176c09689490cce106c20488551016219c135845f068e165439c45db8eee1dcc3fe8bb487b70eec08c8e2f0eee1dd43b884b30da2237433486670476106c1ed8d9d12924bd21edc4b90bb50d9e30987770ee238d470a836709661b441ed436787761ddc3098da70ee24b2c1b38a118cee1b323fec91d0cfe2ec234fc3bb023238447178d0d0976184c71a86330c5e114c31084e7023e38e434f82f107ee05aa2edcdab1ad2176c06882e905fe1ff472845db8a860d4c2ed4a038ad20c5236fcc1102ee2a3a1ddc3bb0dbe38ba1ddcdcd0c721dc43bb83bb0d9612cc21686cc93ff280c62041d38eee1dcc0e9465da5fa218a328c3d907aa0f3c1e3865108fe2b9c23c86518c2637ec23d8cdc8777194431789ff0cba18cc3238455049a0eea4ffc6df13fe38ba507c6330c420f641e384eb054e0da24ffc64113fe38f2501c7750ee631143408b8893ff18cc36f8629261a191c3098e4d13fe391436b8a911b9927fe72686330dbe18a498686510c8e093430987771c8a381465686d708f210ac60d498b94b21f92328c6131c8a1b7c71786411c9a38f4323865108f23812328c6d7008e18cc36f8629261a190432387770eea18bc6208b510ca2306c226928f152524de3f6868a8093011c33f804891df1e54055481d803e4b423d9c1d70f5b09b449b80aa8dbf18e436f479380ba1e4a351c6830d02301a178c47108b6219423282f1143626e2178c6330c52184c25586470c6618a430984ab08e20f641e382a70c4213ac3bb877505e21e0c1498dc100f6199c6dc841b0af50bc631986290c2612ac23883d9078e0f541e782f1123a370403d87131b7228446ed42f18dba0a4c3898dc0837f184c319862907b20f3c14084af05e21e0c0df8ce10526332a0dfc47f04e206fc6e442bb87b20f3c3098281097e372415d891b01422dba30ad28f1ca115ee25d802309e34a5422d442d850629ea08cce2f091604dc32486130eee18cc31786290c4238743518453023215ec2728e4d0dae12e461b86150339046632486330c5e1a8c2298e2f1b9a3874278848b0eee1dcc310847108fe339408c84e51c9a1b5c25c8c4f0d0a10b44c589b882330fec319862109f2139c02c80db012218ec94586c70232255c05f46a389e238bc24581370d4620742bd46a39c3a1ddc319862109ca39342ddc6d7097230822bdce1d0c66188427c84b309ce116c4329283081200a46d68677125513e63bb87710cee1b2a278c137091618cc3148613095638bc31786330c92113430983d9079e0f1c702847909e22dfc14087c714420d6c5fc44f18eee1dcc60d8681183912f665e8cbb112631f2216c61307b20f3c14189ff050228249468a0e826f04dc1cbc6770b7504de216839708361dd43b886330c420f641e384e5097a170c15184f90e2208bc27881370972387209bc42d0c4213e43b887750e1e0f641e383970c66139425e85c305461c4420d822f09e219245018e0d07f214f4477813700a913e621683970c66188427284bd1c5e13e495884b90f6513e630987770eea313436b8e44897b18cc216862109ca106c32486130c5238645248e2b1bfa37942138ca907ee11c425787ad0eea1dc41ec83c70e1e1c442a188951a2a4a3406d82a3045e014a216cdcd148638bc245841b0af610b411d841b072e122c41f863b0cee393436b865511464a74542845a885b4a3c1ea83c7097a1c0437f84f9085a158c11a831a8af71dcc3b88283082e) (ReplayFast.packedGroup 6 0xd5a08cc047032d0416023810481ab011c59140b9808e147a059c0470c6d020e1ee80478292011a040c023081101fe259846a80f705e453a40498cae22c43454047808e012404081191c5e0eec003807b00b201fc32885b107f6046431783d50ac60b7429e80b902e6054a03fc3bb02320204003807b00be18ec1cb83d9079e184c02c82810eae122c023812d009238bc3bb82dd064a02e439981e3198636246ba827104822e1a03dc3bb0f0e046402486330c4213ac16e4047809202041cb8199023218cc3148613095601ec245862107b20f1c27582a700fe106468a8d0d0ad2170c36b8d1d0dee011a03fce2f09160acc7264049810201242458e2f000e0e5c6b4807f016606641598cee80ff01241cb8d690916046471783d9078e11fc23c8cbd1ab6016403d808319de0a9c6b284bf0dae01fa059c0490102001c1cb8d691aae38bc319862107b20f1c059805919de13ac15384bf05262eaa059c48b025a18841e38081000e02cc0fd86130eee1dd431483d9079e0a040e8818f13fd02ce0248d57091638bc30986330c5218841ec83cf078e016c02f84af197a0a040ff85a919de11fc1ae408181ee03e40248d5903220d4c95940498916184c3bb87750ee60f641e78081032602cc0248c5f18d61a0c5cc828101aa001c3e3819081ab020402487750ee6035458883d9079e184c24581930eee31ac3418b9905020eec3c383c700b201f417882a7127a345404e8bc081ab04bc3b98775010201241ec83cf0c26122c0c9877718d61a0c0c68b98809302cc717848b032611e4238808102320eec30987770eea0f641e7867f0d0a316c5ca82810f0e01244c785b11bf237f409b82f1185e016406d928b081e02440c88187018101260978775010202cc3bb8193091619fc62d83d9079e184c3428b9505020eec3c38e2f08f211c431783d5260603540248c95195204442bb82f08093081c097877501021ddc0c9848b0cfe38bc23e847500921d9c0af8369161a04cc15d8bf10dea298a1b4c12f0eea02043bb8193091619fc1ec83cf0c261a145ca818d831a0a0215dc5ef073a4d5206ac7770eea1dcc50c867f143902ce245819300921bfc0c98471010204bc245811907761ddc3ba862f07aa02cc2ba928f0fb201ec2d882bb1c7e4c0c36b8a188167150c1b481190832122c0c980490bce38bc23e847f08ea02043ba87730ece18cc31088970fce23cc43887430eaa1aa41dc839d073613ac04c80d5016619fc5e080b5127902ce3bb8775161a02cc49c436986a631e20c9c19305770eec3c38e4c832718cc3148613032612ac24582bb0dae046403d8e3c857718cc3148613032612ac25782f1251604bc0c680810eee1dd458682bb0322020409781190eee1dd431783d5082e316c21b8135260628620c8c51b03210bc635480810c6618841ec83c709d60a9c2e142bb8c2618cc31481930f8e12ba159c4bf05e1063631083c703fe07ec0c6928a832738bc245812d01021ddc3ba8c410ee6311434083bb0f0e064c72682418d561ab448e41938eee1dd4620812d07b20f1c6e486d70d5a37045d78713054505ae975813a810718cc310928b072e13aa040c16b025e046471786330c420f541e380810106064c003928f02860c5c1cb8191254e146c20c84b309d636b411c8283016a0244047847104de24746e641f78fd224fa0dfca7f15e605dc60141938106001c1ec83cf0c260a041dd83d501e64c5a0c8c7730ee20f3c1e388ce828703e42d781a281070014097814302d60204041818f00be16a41dd81910f0e0f641e786130502122c3198621078e13ac1538193196a3454507827119f5064e30986330c5212bc2458e2f057606fa0c8c3d9079e184c14086330c5212bc2458e2f0c420f1c23f8cb5072e13ac15381bf03260aca0c7c3d9079e184c14086330c5212bc24581191c5e0eec943928f0322078c23f865119ce0fec37c818e83c71ddc3b9819503c61a8c60241e38eee1dcc4fb868115ea05dc540419596fa293c0bb8aae8323046494786f71b1d063e30986330c5212bc24581191c5e0eec23f865119ce16c429e86fb0979020e1cb8082823f2894559817b1555020e0a1811901061bdc30a408380b20f641e382a70c661884275805b02d6050c2458e2f010609bc08f81e31a32075c03f8d750d5a176a08fc11f1c5d020e1ec83c7054e18cc31084eb1c5e0da4041811f897e3462041c3d9078e0a9c319862109d6122c50d8782810305ac0a1848b02320eec30986330c420f641e783c7031e1d5c08f81f7032a020c040878709d60a9c0c884190a2a0fec726836903260f6c3d8419384822dd427c411f8eae05ac0a18e2f09160eec3b987710c520f641e783c70e72064c0e781d10106020408f8787054e064421684591c9a13e63bb8241140110b6319862109d60014245842d03ae0f6c558442d8c66188427586131a2a18243d843db8ee6075c03f868115fd06461ec83c7054e18cc31084eb091638bc6798d751b1212fc149878306d1063e3b9877103221ce40038629079e063c1ed41918c520f3c003819107b703cc0e7435d84e22abc48d81f1813e027448e41d381b601420cdc52713e5066630986330c524a2c257418d8ee61dc40cd81990e7105ae0978621078e07ec0ff805f000e04bc31083c701f207ea0a1c1190c6618a4309848b025a)) (q (ReplayFast.packedGroup 6 0xcac15c8037035e05943e983890f9506fe19582b9006e0ef40df8791071d07a6108820b122e080431a83d70dd61af435f8afb018a2af427a81e9071a31cc3bc435792a60cac108820b02ee245c15c803706c6080431a83d70ed20e440df87bd077a06bc47a879101b218342808753160a1aa437543018416062c0bb8211122e254c100820d079a18ac1808357076e0c8c1978acb160e198458285010e12070447686f50e162c0c2f3875511e6225c3a6896a91db18c44ba47098c621c244ba4357831605dc105820d06ae0e341c58391157a2b2c0e088db845e20b446d86c50e79236e1eb83c5054520b61e6862b0e991afe31a83d70d7e1baa1abc18b02ee08441058917041a18d41eb882d056a0abc15e811f157a2c141ab86eb0d7e1cfa416c18b02ee080418083630f7a23b41e6862b0e9a062c1b18177041625ac3a28b08900318d41eb86630fe91efe01c84ff0e3f05941c7c1af01b10c06105876f0eda2c143308b06841319ec31d418b841a0f34315818b0e9a2a3a0dfc0370572290c0b2418b8416083451c838f0422241c4a986350e820d941808a8d0e7206fc324818b056a0abc15e8a5114ba2a2c35f89aa831715fc197876b0402062a0dfc741065e15fc39c876b041a08444838623040218d41eb83c50fea2a2c15e85010f7a236c0df871f05de1bd43548764837f23b43a08739041208341eb86350fea2a2c3258a7911da236c105867f037e1d142bf86310c46083431a862b078a16f44bf8a890dea0fbc3b284ab0962113402e84d315210c063a087390e82188c1e283010eca19dc39e430186ca1dac105820d14720e3c108890712a6080431a83d7041e1bd4384870714ca055c09983230eb61bac5458d55057a0d443df882d0601153e3f288010a9d2b76108820b121e0af456d4a738416083456e817914e501ee105820d00f5257e105820d041e252c0bc895e82c31cec0d7816092d705dc2e28b0892a7082c106820f12d605dc4a94ae58eda0cbc2bf898b0e3d198631a83d70cc21fd23bcc0d710e21de203dc07b15bd045608a816e95c32a94014885908112b36002867b0b560f7428e85cf12b602ca560c01302120fb22e6c5cd07011e0e55187829567081410189be95630a4c35a4aad8b9a07420a7c14f0bfe07ea555c33f0e512aa624a846c954b00a43c645e5897e0a542f24aa3882e141420c4aa18002075c09d4a9d88da140c2374a9b886e105a31bc00d0c6d2a5e436845e952b125c2344a938cf625e2245c503033214942458522952319e42374a87849e19aa542c6350c5612ac540c211041a024253fc41b1435280e1e9820b078a083c0a88a0302a529ee3ad86ca94ef18d431588cb0c7618f42584a6790ae1022531c21104160302529c211041e013a527c211041613540604a49883601420a1c20b041a050a2e0c20b041e03dc2e04a4392da259a510c3710e892876179800281ff03fc16c4a1b8422083c11d803700ae31ea50cc42b0842325a50bc33b066608da507c27f0445281e2208414940b013c02a8511033d28066cf82ff1abd27fe01184bb0a7d27de1e883c9066633424dac4c1255d267e15e850103110c0e197857f02c60c0c06b4983813a0e640f9497f865e1c724b1c60503fd256e2c48581082d255e30d862709d5252613e8279010509de13b827b010524f602c829b017e0ea411c493b80c213542354743881e1d0c1fb85cf01a524e633b86ce92571bbc4cf87f49237105420c858308a923be33c84db08d523761858238919f0934320899d04422954463c237074e0ccc023489d8c8e0882435c8ef116d1ec63d887d9866e08da3d8c04f02e22a623c1c455082d1dde3bb8783097e13048eb4783a3ca12ec8ee452d91320ccc29647779fe63fac25c8fec8eeb093c19c82368ee7191435047718b1e162c06947678d961d5e36982c50fe91d0e08285fb01a6160405947338c8e044423683f70b1217d42e3850501651c4e20a8419023317cc08c47038dae1a2a37fca050e891be623d88c707d9175e2eb816c8def174c0b646e784460cec10f425d84ba087a370c25d04411b7621583e88da3143c37646bb849a1a12355c29f04711a8e8ec842323991a7e2e780b286a70b941a94685843e0dec1104667849e08da328c7110e2e1614394463788460fa2319c15d008918be2d585248233160c08c4629897e117a310c3390e51179622f85e501551856163837501051826127866c8bb732142d4c211041e16a22e1c1af190116a6126804e8b27108432b84090aef215c451451f8a1e1b9a27cc5ff03f112f631c84370b620fe420b8415094a140c245c58108fb17ec05944758eb61c3a216c6cd0da621ac11a43dd8b5611b21edc47908b50f6617a8a1487ab016406d84ef01220e061c081ce879f018433d846c878f1c2c4ba42b78d020ada1ddc0f70aca14821c9c34307250c861c5832111390e5e194871c856f0adc36d4369818a030c2ff814f0752017c0fd435d8b2605ba1abc68f0d761baa1a9c1c902490bc62b4841885bb09c44c8884504d10b262c98728856716ac23680050a45090625383f683c71b8436741998b92173c2914197812a024416480ea83271b843504191803e4b3c99980ab10be05020c7c307046d011e02389b4831b011c4b14187808e260a0afc04712750526023897e826f011c4ad412d808e) (q (ReplayFast.packedGroup 6 0x33451d8501057a1dbc10789410c4608041e2832703161d9437a81c10fca1f2452c838b072e28ac3848a3c83830834105820f128215d42bf8a37060228f20b0c08900f605f4106820b02f6188c1e6862b078a17742f085df146e0704519816103d106fe3a68a3e82c301ec044817d02f6082c10685e10382177c0f08a32819b022403d817b02fa082c106863507ae1bac06685e10bbe070435e8a32819b022403d817d02f60584066820b041a20b451f83650b6e1dac10086fe82c3082c107820d128215f42bf8a2f03ba28f2066c07b041602240be817b041a18d41eb86eb105a28fc1b2876b0d52084447f820f1282080430684f509fe28cc51781df0d8207740e08a27147a0e44157832f05f501ee04482110416080410683cd0c6a18ac1eb895f019a28b448781bf03b229cc19781610c1a140427a8adb15a61bac0ef86c10e9a1aa40e08ab700f60e6c157837105f505860b0818a848b1d3439c41618112257c0ec8a730afe0cbc0df820b041a033451685b90c4608041e28245112e23640b087650dea1c720b0c1bf0112257c0ec8a730afe082c10680cd145a16e41008245112e2364197863507ae05843fa86490e41058610580cd05762b4c35481bf0112257c0ec8a730afe083451685b90402091430c85d50a621f5c43a832f0422243c318863515ba05843df8247159e00ac22a84530c8e0ff426180a1156e1b1431d42bb837e02244af81d914e615fc105820d019a28b42dc8201048a18642ea8531065e084448786310c6a077c3618add02c21efc5678247057300ac43f8454848f1754298871e848b022410580cd0bba177c56b8ad3048a078636183cd0c560782122c623079a18ac1e281e98eca07a431186350ac213920f4c67b03c31d3439e41618c920334105808912be0764539857f065e083451685b9105a01ec1b8816083bf18d41eb86bd0dd507660df820b019a022410681df03c207642ee85e115ae0c040e041bf841603341e6862b0ed606fa0f0c20b019a0834044895f0c620f4c2bc85750afa2b5456b8acf060207040f0872903ba2b741058adb03be084448783d7078a19243328a9f006e0cac06c87b90f221f4446282450312089435486ad05462ada0f0c20b0422243c1068a2d0c6a18ac033806d08c62b420eec63507ae07720efc20b0422243c31a83d70a0213fc56d8acf03bb197c3fa41d98112082c10680cd145a16e4100889711d60224105820d019a28b42dc820b041a28b41e6862b144206fe3a68ade834f19dc39f40cd819a062e4168738819b0844106808902f2240c105863507ae033453886eb0d7e1af452b80c5013a345a066c18b011218c41e980cd034e06fc539875b0e4906fe3548211041a05e44818a57013a140415e876f0bc6257c100857f03ba225c3eb8619104223144378531052e06244c180d70c9a04cc09889a3005e17a20d3c08902f2083431183cd0c560f140d340cd831602240bc8623041a0f3431583c5019a069e3b286f5037e29cc0ec808912be15fc1978211041a05e44818501057a1dbc0c585e304020f343158ae50f921934522874d00f6069c1b5821314bd06fe106817912be082c1078709060229840ab81331ad50336108820d02f2240c280876f0bc6257c10086a90d9229ac04f81dd037e29cc384830114c229b40998575019906fe2bf81be83bb08341e6862b03b316dc3a68a74837f084410689030a020af43b78631040218d444b87d70c32231443a85310312130c06b86490c960ff4015845314d1062e108820d011205e4481895f04160ee41ce81dd03b20e641ca81c114ae298435f870914e229cc2808303006e236c5224089841608340c58ad9011230340df839d0732070435f8ba0837f08340c58a6f04162b6431a83d701123034375882d0dbe0dc42e286a9041e277c0df8c0f0afe0cbc0f48211125a08040ef81c10bde1d4c47988f5112e1ef427a82af18161b045d041df8c6a0f5c3758211125a082c56c82010d7e1af45d08c0b055e17b427a87c882c322243904089841e062c4ef81bf181e07a41068a6f042224b41058ad904020f3431582b9057a15fc1978371011207840ef81db077a1e444a8816081130dc42e28501057a15fc19787c90c3207740ec85310e7606bc04441bf83d2062c10789df041a29bc108892d04162b6431883d304020f3431581bf06560c8c5a08bd70cc21c2460681c10a021d3439283930dbe1bd45ff85c50afa0aea0f4c18b04162b6410683cd0c561dac15c41bf83160e241ab81bf041e277c108892d0c620f4c10089670fa207a45a080370e52192412341e983160e241ab81bf03d10e261058ad9041a0e741ca81c10e122f5a1abc20d031629bc1058ad9079a18ac1b882b98e9a1b7a0f4c20f13be08345378211125a18c410083bd03d20e4c5ff41e992a21e442be87be837f084449682b9057a2d043308c0c831708441058201041a254c0c5817706c6245c0df860b0c2e15d42be857f16062bac58381e9060207041ab83890f7a0ae415e8aa710022c121c4c63104160cac1c98aa686af18c41e988f50eaa1bd439243018c620f4c383872483d3082c106838b07222b2c38481c0837f082c0c581770422245c1b18953040208341808aa7006e0ae41958357038207a4582876f0a0206fc1c58acb0e122c1c326838901b21ee43e887ca8713) (ReplayFast.packedGroup 6 0x19043228639000a168c0008013001a3ef484d90951d2a10842f384b309b6102484f885110aa4bf434487468b4703cc07b80f9048e19141fe8639000a1c2421087790de21f2c03f802712be35ac88085e7093616ac4e485a280ff108403f4779a1f6009c03f4709800a190407b863921ea38ec01386f124be126c1c785ab12a5179e002877908dd01fe31c80050f1a01fa123c0f301ee03e432088db048e004c816904306a21ecc49b909e848f03dc07c802301321904002878d25ba1e0442c880f0fb6091c1a888d921ea075c3d992e304da09ac0bf925b12820a0c13781ad1106282438443d98c7200140c2817f0b2a0f64560424787fa429c89c8421048e179a46dd06111b646e24afc01d004e3aaa4a9c51d08e225a22f3c5e722890cfe19f82e692a323648f7494191b245d249bc6f10aea428a496c421002625323d9c02709820a4c3d947478c7216ac23784b30e8d245e36b8ab0920f126c28e490383ae2bf20e6c42303991f4e00e87d291e700744a648ed804e2532475c80f04d5236e00988d98842008c31c8005104201fe4a6885908e201fc20448cf8a4e14fc2a1851c918b203c45f48c3898214fa45ac29309821b6244bc7190cb1223601192dc91130bd495d48878e9e1ada43ac647242d20b606d804e8b4710841f5884b0fda212423284b309b61e6c87e801d0e8e168c755482180461e32400c0db011d1f9612688428fc70d4413547d782b604320e6c1cd0c6d1f5611d804e8fa7009c74e4577881215dc49f47cb9fea1bc42f390208e7711c439d43f18e4e186c30f861d07aa1f241f8844d0c7a12aa3e4c0db03a60ae615c80528f7f186c31384e48f7b1c4c0274779800a1de23d8c93710951de606d87270bf203023abc2c301051cce36b87328e8700943a14727800a1c9a3a9c6390eb61d5c1c947478dae1acc3a7863908da1cd423888b48e870a344d7473b84de032404945a388c2168c1ea42bb8576006446147338c7211b423883ed1092212c23287ed0d6625cc343472781b64a34060871f875a07ea389d07b02de1644029430381d6025a162ca0704b208d411b830305891c3623c89808e170b2c16880928e13023c44680948e0f110402a46f5867a161c98146e3841a0844047468186fa0dec34083cb06fa0dec075808e8dbf16042a046db804e4b72364c7d501291b0e2ca851b10a6117a360c1370a391afe31c870d0e7e1cd41bc93128d2f12ac04a4681812a1434047454b873e020a248c4910a950d6611c835904690e061c080928937017428d855308da126c340468f8aa2256c290468180ba11f62378a9d08f919fe31c829d04720eac369466f8c3618742a046618c4e18b42a0465f8eb61cd2326c5f903f1192e19b816e8b8f14842e38524881f132c3718938824b083c1068124858b103c162840f0cde141c36086ea8b8f171c2a046198aa210f420b461786ea025a306c35104d90b16162866e8c1718e41c280b90e6d182631c874d26261cda2f6cae302dd179e2ba85d48bc71d6c38845e189a61776237871308d5175602e8639085e16ac2378a9d0c0213b22dac5c70b9e11b22d9c42111a5161602e84c7092211aa2bfc5550a41122e2d5838f091611ba2bec5c7016515e622084168aeb1d6c217454b893602ca298c2c3011d118e08c846e885f01742d5838f019a126c54943dd8fda212a1ecc47108d9081e238841b129905f6103817c878f00941ec415f80b6057a1dcc24d0f610d7e323874286430d7c19043b78e6611aa0ecc2b103b10e6e19a89f68733008c4da43978b8a288208ac58d02290e5633a8aa8872719dc53d439180ba2a520f1c67103c50e3e33d83dc871709c413443898c821822159c67b05650dae014822883bf19140ef414f8752053a1aec061149d0d5e3228a0e868b0ec44b1432f8b52233a195c58f07250b261a282c8860716141e342418c860902180c34506b901362c8804c85f7191c1fb42bb801a10ac1f542b9868205ba15bc4c1052a10ba123c54b081507a6188823883c30afc15041df84fe087a0eec2b10311076635781888383400480a84b9201506fe29880d6834f15a420b418b802225920bec57f065e25ba01bc613006d05ee34b868f0c7505962b0852482c319c482f411f89b62a42066c67500ba127423640898a62221a03dc4bf0526247201bc20b006e08340d28d8a806f00dc0d380370d520584106808900f605f4108820b02f623fc0668a3b0a021dbc10083cd0c56070408f899f118a06fc44b411f811201ec0be817b006e0584106820b019a28ec3ad864903820834108820b11fe140415e876f041e250431883d3079a18ac3938677147a0cbc3258a2f0316047c0b281bf8b6e06fa0b2c1c10d520834108820b11fe140415e876f041e250410083cd0c561f943f3896d10e215240b280d701b21b6c007801f0f021e940df82b70cfe01e20c5c6310c6a0ae208fc20d0422082c47f820f1282080431a862b02c61f4c4b688710fca03642da85b300ce28c42318a34806f0f34315874d0e720834044807b02fa082c0bd818b145218ac1e6874d147e0d942db8161042223fc0668a3b0a020af43b7820f1282080431a81c10e7a1f8c3f3867b0efe21c43a3867f0d0228c408f84af00ce084c06c80371445062e03d820b011205f40bd820d0c560f343a68a3f06ca16dc0b0821111fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c04a80c9035a029c22c8180957b15843dd443f81b624f426f822f00a6013c21f864a89bf036c002928d017e137c0fd4ab3852606d2554c42b0c652a3654691b0954f3ef4544908e953f1bc468b84d120412a5e378916e952b2a2467a86f11fb613462b084d095230a4c1364a23846e08d41748a228fd71fac43e467f8c72001414f84db085a11bc33f80c70bee07ea266c4df099a02ca2b3c56709be1062268c419154613445664a8f8bfe0302546ca891fcd231696e88c495171ec41f6438387061cda53cc01f0c72001488e91ef1bce46448fc81d714f12a2631c800512d504e631c80051a9204e47de4a7b8c7200148308d49213e29e6149886b0966177253ac29510d529ce25f819c94e318943e44a658c7200146ca81391fa5295e06d80909477007c4d7c293135d21ae43589b8858b0b142bc46ab803e25321b4c7bb09c20a7c355884306d2012c20a4a398fba0612511c2830321283e1a892728aaf155c21f84168ddf190431c800509a6178448d8415078a0f5c1ae86ef05421b3a4b5c35d0271246e00284d30bc218d42d4891a829f00143dd829f0d5613840a780c692770bd495a492d8ca61acc38c874f0e1d118e00f878c827324ec26a841508c6106203fc07f027225aa022c027084e057411f80448c4b189431684ab07a901fe09c807f141d23ae079906480ff04e432291f5147601fc013864102721a5c8f7407f80fe04e48f347bf847e08a23cfc0f320d11c2e079906c8dcb03cc83846cd8dd2147c16882cf00a51a5e23c892c8c4312ec4108a968c171c5c310870e8c1303e488b45eb81ee43122f1c0f901ee42922a2c0f701e64092212c4bb0f3d04e609c84250c8a191c90e44258c8e04e421280f712a11096320812f027201fc1fe919d241e37fc701921701f203cc49b934906a21bc42f192210f663fec212800b14463bac1f887bf07aa140c98644258972009c3c6853f10da151c2a2845f0b2e10922f1c139233a01fc907864101e603e449b86f1244a19f4002875b0bd6288c1bc851b0b3e11d43fc83390c121ca41e5827b0c1618b434b43798eb618e439f873506f21d341ad93130c4a0f0439485e28bd70d44013867d027218e4002878d0f961b6c4368271101e23ac13682830d9a1b4c259850708b61fd4238870a884b1b5c42c88b9081226e435984250bd50e4e1c987530dca1bba516c0f701e6409a4fbc0f701e6408a476c74d0e6d236636a8392865b4d54359413982720cb4527413991b210844fb8013004e0cb44768a4506a21e3436d878510b2213c41387dd08160fac2a185270a3a16540c281830272042416c49f78c8a0cb452b48d9865a12063228a2c865b236421088ed09020d440ba832d0cfa01fc51c80fb002629a423c857b129a0fa4425880b10ce09b41ed8283096603dc7e789f7251a257a51cc32d131703dc079902c91b30cb407b84838c8243d2240ca43065b23b453280271476004c378878d114a213c42c87cb11b2108416f83eb0816120c24086830a4e14a42a185470cae194c28e876d065a165438e8ab3131523664768a6506a228ec00986db101e09b4141802700061e8c3c6884f10da05d433e807f14da11e41ed8a390c6e12cc32088d9202e4a347834a659476004c0138a6508f2253421080f914df190489c4a3b92a605d44c18421004e04bc03f8a2f08f22534278857b096603cc006801100fe0ff451d4a2b81f228aa536c641248929ae94882de94d303dc8774a6580fe297e07c913294bb03cc07b902894af03cc84d48ed91da294632291be949f191407b90fa948b191407c913c948703e407b90a6947f3f9442191bc945b190492b48ed91da004c51e48ed8c8228b423c91b901ee108447690c2947b03cc8304a3b9e723a541f88fbc9473008c51bc78d097621b422d4a3590da27aa517c0f3211d28b603f91b0945703cc81e4a29802210844a64a218c8a4462123c0f9223901fe03f8247141f191c8e94247848e03cc03f8a21141e288e475800f2691288603f80f7004e2542507c6470c8a4b74407807f01f2091c49b88eb243a25cc8ce407f81e6091c03f801113bf004c79c407f8c82191407980f701f2091c03f8027136a277c4fbd0fb205a3d1c8538967835e259a4efc0f721e926d607b90c280ff190432280f9048e000c03f87a3136a260c46cd1391f4a236492b49b580fe268e32091b893071904079909492ff09c403c497386a225be138826a92cf0044138896692d703dc8684967890a126c499c93300f1258e30181fa92a703cc07c904292a3191c86e49418eb61cfa49bc647224923ae3238f8891b7191c8e64887910e1c5a46cc1af04e2121403c4879890a2592428c87907151f2e36d835111d51de6008800f20b1179e2f38011001e409a2f3cf4100263c8a2eac29f0859168e027817100a915d6242894c8937121416f42478c8e126c12391d2893703cc2d1824707fa18e40028e0120fe002c77586f1244a126c2ba842f071e16ac2ea875d0a3a12440e9c5890b1a074a2d1c64501ee168c123800521ba487401392dd115a22dc37892250e8e15d491045a3848e190490b4247848e03cc2f385a301e603dc123877900fe00a401387d3215a3f1406d824d046e013c19b87128ef3091c384c64123dd168e07982470b46179e00990708b47091c3208950848f03cc07b80f9048e) (ReplayFast.packedGroup 6 0x9417a856d0d6908ae37892530026158420b841b045606bc24283e910961e9403c8271236108ae07b90ef1f3a02d431d86770ac2004c33e800507be2a14115924f07be19f42b084170c9202d431d86770a3e03dc36b916d236229941a8900f087e3bfc3c1815d0b1e16444f0872f0e1d08ae20b841b1546009417a83c70f1a4b7411f884f04563b341f585570d83149c36048c587d2212442587e90fda0122268c641246502d607b807f016a134487440bd85e2069c05e81e88e8f008446244d181ee134405a90d082fb1db40be44d18e8e02d452780f709a2004c23c8931016a158448bc6f12201241e1a8802125be4b8a43dc0f31d05069e188856910f6069a3a3c0b5131513463a380b501ee35ac37884d1220121ee11b804d02ad1d1e05a8a68832322dc4dc40b580fe02d40c891a881570a540554191832202d452846efa59e02aa123c37305cd064605a8a3d0dde02d40c8824708f2004c49885610e4f1bc48e3419181e602d48308191004a004c386419181e602d40c890570de228bc6a484d12145064637782f50026009407c80b50c7200146e591b122222a242f08fe72386075c14a81910ef91bbe05a91908d8700940eb84bf14e904ee14a89b8816b04ec05a8ad6873703cc84340b582761914079909b01f203cc05a839b05ea04ec012812f0d8608ac1a8929d25ba1bc433f8011001a2a9c1ed84b30832156c2b08e9720421c9c79d46c38276254a33fc28b03ae4b8c0c8880887371b9409dc13b002602d4012839b05ea01fc96e822b01f244ba1cdc07f23be04ee00980b5004a04ec1cd82f525ba08ac522439b8e8e04ee00980b5004a1c3409d82f501f24b743fd822b22662a2446b8fd08457209c40787fb06a21f8c16c826f10f608aa1bcc28b036904ee05a802500261c34320864507be03e48f386ef151229e47fa40b580fe03cc09d80b5210d04e6006867e816b04ec0798645213604ec079905302722b543208645027603e4079812f073602d400886f11a923a5479c90a3087e15842ab891706f22a8c09b40b5873604e456a8479027604bc4e289310ab6158405a8952873704e456a84790c8a04ec07c80f3025e18e481a8e8b049a282411b828305d20e6c0088f2b087e3ecc0eb81911012219413682690d860d1c137873d113214b44e0439b9412093411b83a7027604e4079812f138a24c47d98561087e0e6a3d6c41706561c5209dc07f027645a409d864522f604ec009813908f224c42b083f1a2b60f6637891828277191403f83d9246e0f643208013027203e4079812f00fe11e489791df246604ec80383f11dee19fe215801912990fc603f8641246644bc22b824d1412210c141923b0dae2b3c0ce827109660fc47ca43d98c8219140098139025e0f7c1ec867f0f5a407437892650ac2105c498847b1f5210fc7858783130a162443386c30a3910fe07c80f3049a10fc11b47ad8cfe1d1e32291f48e671584498467f87b2004c09c80f901e604bc23c8ad51262158433f8ee11fea09345048237053610fc1cdc39b062d19fe09c801308f224c42b0855b15aa0f6407c812f016a137e3789144816b190433f864101f21bc405a8f1324be1b5c26f8acf0c9709c47d840b581f2053c0798f0f24ce093450485610aae08dc20c864b016a013a33fce7f049a245c11b86f1204215842ab83070e5211d21ecc645002604e407c89c5003e11ec23c87850f021df43ee88c907b228847bd81d715810f66009813b148904e61ec867f01e601fc517908701e604e233fc3d900fe1d1c8b4864500fe1eb491b807f23be1904322801301f204bc03f8639000a44bc70d9233200e19fc91d86d70de248fc1c785ab08e211bc56784b304e21ccc7ca8527120d1eb603f922c8e8f0f645118639000a1d1c4b587ad1fe9245e079824d141208dc1d382a707960f4415f82e704351eb6002863912d62a7a3a3c6452496479c00980f914da44cc8078351029e493c36b86f124a6158420b8419083612cc2ee878f0f1a09b400c828314123bfa2eec8a5117224b21ecc0f300fe0f6484383d900fe45a407c807f23be004c03f813b225d0f6607983d920a61904322801f01f203cc31c83df145e246c2ee84b30e8e40fc836909903ae0d443d6474787be18e4320891b01e6007c4a9898303ae29ea1ecc6410c8a0f7c00983d922da1bbc3a3917a87b31904322863907be2a3448d85dd0966245c522801f00261e143ee92dd104e203c3c6884f03ae06d41ec829323e5245e1ef85dd096618e4320891b003e004c3c688b901f22a54537891722812a561ef86390c82246c00980f9027629e2546c0f92266299600991e70277075c00f808d8f0a4bac96e8827101e0d44136808d050608e417480ff02750f661a883d904da218416c47ad85261eb2511d16d152a2992123c24722a11d1e002917522fe118c45788b90e8d091e56c8a8d01e641845118add048d288e009801f0c82075c3be87a1144608ec1268ed3155246e256ec0f92266362c37884d122892b6603f91a895af03cc03f908695ab0034568c0190e192b3e3f1893da5fe1a2a26fc0db0e4e24f425984df05060672560ca23042a2b022eec6410c72001420c841508d617742c1850b0b521152566c1d706a21eb24c9c6410c8a18e4441829f13252b06238800515811aae23886aa95970f6c94892889583)) (q (ReplayFast.packedGroup 6 0x11f24b1c54308491fe605f896301850b4616880e8821b0574005810c867311d43c387f9067218fc394447d8b0211f232fc6770cbd27ee21389fa944328841fc4a2f88f61172515ca9d044e11ba511c6f122a528861fd81190a451a7e1fc83f70b021a7a4fbc49707ed27d68cd8295228d27be1458295231d01160058044916b008c45a449b8022126a319c00b0c65122e33d848a87730f441dc41d989e607622c2c6790b092786146901e86d31cbc421836912570b3c495499393261e1a4e2c37506b52706269841893671104336450f8a1e26aa2f1c6410bc5262e98d914e93070984110496b89aa1062462c06112d51c1e38388c492a70bdc46b46a793721a9c20440cd800a0332462c029250649dc20488c506d5250e17f88d692730884111824b04ed0a6e186829b047124c64178f80925b00443c641e3853e078a48dc029057d1b16362823891eb09840ef48c7977a1df2364c62707a90336066849d04fe1b241ab440f859a03aa1b4c4e10f760a7c1b484150b06103c22a48c5847627ba38ec0130e3921ee1d887648e0f1b5435a45e98bd24ad22bcc5e911ad051e010878c8227044c2bc8261028e1c1a3c5c01b0f1521e6127821e909b0034426486983ae0612417c23b03bd1e7e13f84ee817b03bc07a80bc8d8312141f44655909e21b432a46bb85d2055a35cc01f03ae28e43c2467f80224b72214c67b08dd069e2d481a680931b5c02442ad855a23d215fc28d25ba1fec40782be86f3004443c4367851a0afe13488b10451044e130844102260afc383411384c2181c0898706860310e437542bf860219b207dc0b5041203ea132c24f0bc6088434283d305cd069e35d8a09049a295411b8221057e0e9c50b808281f702d40d3878701f6099451580f901e619f44a18e85001a10a20d3c0b504ca03cc07b80fb0cfa069c8148d1f205611e42f189f706ce21ec35c894286cf003400d8980834f02d413280f30cfa00141ef836706f20034360879f034e1ae44178e8701e63a2c1a882f50de219fc74b8abd1cd91ae635c863a8f3f250c74946c186ce02d413280f301f61e1c849437986ce02d413280f301f203ec33e800507be1b0443481a7118a0de43cf48c581e602d423c89810032009431d86b91d0d0de682683790de242421bcc56108321eec2598fb906f2416a434c67d211a250c23c89b31d251b06845909308f2260400f80251f76053c827436784ca03cc07d867d0d5221a4006836720d6250c745436790d2003435480b504ca03cc33e8367128632042f18e87033a3a221b3c26501e603ec6a1908b1d220d9c23c85610aae105c20c8aa3083612cc22d8863108e1b041f248698d52099407980fb0cfa21a43cf906b128611e44d98e8a90d31aa405a826501e619f4462886908f2260400c8025128632042f18e8690d303ec33e8868918b099407980fb211618442b083678de2425a132c0b504120d9c00980f701f619f405a800507be099446290c9219e432c0d38479215a260400d863b0d723a72462c26506ce004c07d80b50c76231433b867d12863b7c56891e4918b02d4304c63b0cee47b2132c36701ee02d430482650de218ec33b90fe84cb18241b380f7016a099431d867721d91ae650386b9131d195623c86548e671a14173460986ce004c07d80b50de218ec30487330cee19f44a1925115a23c42399c0b50c76099433b924e8c134914132925e8bc726741278221118e087a28dc6f124bd0d9e28d86a900260d9c214c0fb14be11e407c867d0852178c304894313663aba214c0b501f6297c23c867d000a0f7c4628733034e10a2462c6f101f21ccc89d436781f60d9a023ca17008d0d9e354801301ee19f405a800507be23141b384791302246c86589431d3a006c0d390ac9237001400c802523de250c0d38eba86cf02d407b800507be47848648367034e455a1b3c3672311231605a86a9002603dc33e800507be1bc4434847913020994462891b003243dc0d3c24f034d246e0d3824f049a3c22462c8c5217243dc00d89431d59231600c80251d8e250c8bb4869816a00141ef8a6910d2069c127924490d346c40ce916c905f0034744474383ae15323a0c3a50ec918ce00c86328e5f138414f89388e3b006455441a78442087c3428237046a285c15f8281074e2a1413b40bd834e07a405e82f10c0627d22f0c6790bc11a1e00c815d08560c7a32ac82f07d1184623c8930833b00940ce40fb81f6146e05a820881f703ec37280fb145e146c36b80b50adb03cc295c787213d146e07986f10a361584851451b88f202d420b8419083612cc22d886510c61fa497e8048833b0d4417a927c81f7067429580b50c7603ec33b91f881f7004c23c89310a3603ec05a86d70ada106c20a84b308b62194431846525fa1acc34586870e9e09bc3a082230dce091c39c452b833a479a28fc8a3127d0d9e14680250e861df4137927706ce087a214c6f101f203dc8899143221642a41b7c28d05db009417a8610845712fc559419d85da08ac07b86f1238e440405a863b0de2067433b926685db08ac132c4790a3d067623c86f1002602d436b856d083610a420a84b308b62b2c0ce886510c621a429587e925fa2094343868b06de09bc13287450446087c47382db0476296416c865505da1c722b6c0b51189147e0098732845708ac52f443f851a) (q (ReplayFast.packedGroup 6 0x1d1c0d180fd01e234ea038c26f08e22a0466b80710e8d01a645f880f253a0a2c25d820b041a083c0e5809f144e01a422e847100da2a0466b4069879a0f142ca80370e8e03f40348d3b19ae1ac40af409d84de028c04e8177253e247422d81f106c60e341458287013621944338d9b2506076c034878083b7082c10781cb010231d4108820b0402083c20d803909fe322406c80570f22084c1de8327158505de04e820f0416072c1378471150201b46628cd7005222fc1458809250649dc2048a7f06d50276105820d14b6027451940a384de0844105820d079a0f5c1078925122a23f4482828b0146366c0bb847115020a04662864508f601c46cb83f70836068627e808082ef0f4c105820d079a0f5c1e2929f08b60d1c0bb88671ae60684078878101fa1dea0bdc0150c4618d427383c503c203fc1e98211041608341e683d7041e36ec6ed8db719f212ec0ed891511fa05ec04884710af6225422d841b0a8604d44328d5524ee055c17492bb047600f402b8c8c82f736dc25d820d0422241410583cd07ae0a04664864502f607b423d80711b660bf61fb841b15c105ee338817a83b7076c25d820b041a0f341eb820f0396027451982fd05023324338806d02f62bc217ec211041a083c17e41db89760844106820f134a24940ed82fd812211c42bd841b0072014464641db842224941068a5b079a0f5c1408cc90ce201b45d5817b8d361b3a07fc0150c460f4c108820d079a18d41eb83c5041e13941518a6302f609fc07f8dbb1b8e376c6db8cf919922b6414a8a5b124a032c0368c8d149215ea07fc17b04fe188c31a801509ca298c1eb83c5054609bc108820d01fe076c1788e171b52344c66f84bb05160bf2178c1db07ae0f141518211041a2b641788cf519660a3417eca5b00da2492178c3d7078a0a8c108820d041e2b7c1348a5b134a2494404806d250649dc6628cd706d6286c20d808081ff188c31a84e501fe38a20bdc17b000d076e5468d0300f6385a0bdc3cd07ae0a04108820d012211c43118635002a139453183c5054609bc0bd8dbb01ee2a520bdc17b1c2e38a453d8d1282f7188c31a84e501fe01ec5468d0281ff082c106820f1c16367c68384c1052a1d1c52d89a5157629e407e81331a7e4adc6af4015879a0f5c309828105e209bc10886350c560f14107835b0b82005433b836d0c761d3400280590c8e190410c82150e6e07843fa8125009e1d6c36784b301fe37bc7188c9b1b3e357c69f8a0105fa388207fc3cd078a0d6c01b859508be21b4227878f15ad00561e983c505e2170418983cd06b600dc2ca83d70c260a04033817b07fa09bc108820b041a18d41078e291b8e36a46f18d871ace1bac72087e306a2009417a880f101a24a44e182a9158a29845ec929d25ba2094280802f08f2075c0ed80ff08be005440242f182f609bc31183d30422082c31a83c515ca02640f08aeb1b8e36a46f184eb051609a4404927712a6393c17883131ace0bd45ce891f013e2ad2572c17b15ca2bae1e683d70286016c574c28115cf19145254ae58422082c1eb83c50546344c02f80be82f705ec1378ae50b82050c02f8cf919ea33f4676828d05ea29e417647d58faa33b2572c17b07ae0f1435482a30422082c1e685c10c260a045728059017d2b9667c8cf519fa33c40ce8cec8fab0a34134880924ee203c108820f004a272c52287d518fd05ee31186350d520264275817b150b158420c46fb8c260a021b6c3cd07ae183c31d82810c8e2a1218dc3cd07ae4c6c21a8a85050105ee31a86a90b820c6c0bd89aa86370f1431186a90eca2b7c31a809909d60f5c151863107a6082c107831b06da269455d8bb7173a04cc6b786fb0e4a2eca56fc3d3079a0f5c1e28ade86db0f4c1e2831b0422082c25f836d1c6228045cf4adf85260a546ed4add84220834002809095b312e425f8d0295af362c3f18de695ab145401b4acf8042007c6a94acb806e0f341e2835a95830f5c1e681b905021a443074abd80222532052c2110416029255cc5c119d92866108820f00a11ac6078835a889f373c3788dae837302141ef827f150a19ec31d80b5000d06de0db892107ae18d43fa83df0c62113c55e86b10372342c2608e0e9243286464f84231c1d2446006801319011ac631a83df0c62113c50c86d703722e9c3588c30836f18d431184ed07be18c422782110416385c6538d130846029655c81b71242029448841b78422082c0db4abd8c6a188c27683df0c62113c6878ca31c26390421184c103712ace3118211041618d405f80c1053e1392554c595068e00da553cd671aaa01ec676415f8c62188c10583cd0c6a0f1401b815f06b52a7e952845a952b2a5470b8d0300f636da54ac3d304160f341eb83c5041e2a346e38ddb19f2355425f8295112a269409a8aba951b29ec6898cf515130a3425c891c94f712ec03d891d051636a253cc00111a9260e320898286571dc419584351556227253ac421106528e62c68a388b07160c93441e78c82079a536c5810ba202ca1d4c3a902aa07e23abc3a70ead2996323821e8a2708d418942d18a260b4252fc2c713f105b61be816c8b0f0cdc2c34a4f801e1df22a5c3330a9515e60108578948b0a341144a3d853a237249ec93d04d11fce0b38a0485fb1e2c11f82fd0e39161e2c387f2947304840b7447d8b6a) (ReplayFast.packedGroup 6 0x38da019c21100f60a4c51d8c9b00662492052c3d7078a188c31a806909ca02ec15380150b5232346db80351b7d021631a83d70dda18c4229862309ca341c63f8d0b1a26343c68184270b7500e6318863508a60f5c1e282a7079a001431d8613010a0a0417d815f00721cb405281b719fd02ee108820b079a0f5c09a80c080d30f341e2806906b60f5c0924069806e01a401783cd0c562b9c33b875b11d901a600a802f0ac2106420b86230c6a13ac034899d01760c6a034c6230c6a00bc2b0841909d612cc2ca80bd08be21b43c7886508ca09bc108820b0c2601a400280bf050609a46e38dc3137236fa05ecdbb1bb202f41a38351006e16bc6c040bd802a00bc05e8d5f1b7609bc0688283133a08d4710823b042a158420b841b04d6184c3c388091c4a07dc71440bd8416083c05e856902a5034601780f101a2158442940f1805e03c454241258c261f1c14040f1802a16a464d8dbb04de099c407884d1bde191c3118635051e29f2068c0150b52326c6dd802f04de0f341e2835b1b02099c3098561006e20244078e250b2a1194426881d1bde341c46889931c4226e4714409d8dae24f2017c02f079a0f5c09a802f04de0844105820d079a0f5c05f80c1050612cc3098281012211c4716891d1b9501a61e683d725161bea01dcaa71abd00e606889211bd500be0178961005e00541e983d7078a0c5c11c82a70cee0db2017c01507a60f140178039062e08e201cc015005e379c31186350b82139c70d86310b5218d44ce85c108a600ec3238038807718c431a845301a202943788d1a80730bec042863a805f38b401c802f007636dc2e08d54807700e4141802f04de09a401d8ab91a0500ee407929d0d3a00e41eb83c5054e00bc00280150b520f4c01d83170fc203c404e8221113a01a43228001002e328c4ed8c9281e30014092809d84321e1a034c0150b5222742e092dd122237aa01dc20b041e054411b85db0426005c09288771a3d00e6141802f002a09bc1e983cd07ae0f1401c85db062e33b46af8d55002e08dc25d8269049e20244f29283134d00e61418de7000a00542d4826f0416083c0a985430de238c46578dcf1a3612ec00b8269123a20242389283080e106c21182fb1c0d00d631886230c6a0ff421384e708a60292017c01507a60f140978317005e08e42d48c911b5e0014137828304d208dc407821313960494698402f8de2001400a85a904de32bc6e78239046e0a0c1348213101e04944e58d4c802b00d40178d531b2a367c6c880151b3600ec002815719ea12ec01c805b02be35cc2ca83510e8500e60ab8035005e005413783cd07ae0a04573809c806b00ec002803187a6082c1e2820f02a2054c2b28314805f005413786230c6a0f140178d5f1aaa3574014815703c2139c676828b097600e2017c031005e1e1c00a86230c6a0f5c1e286390c8a055c3fa80f0805f0f4c1e283131c5a009401d8005002a09bc01a8069024a0864109802e806300ec0028031024a01a40bbc6410f0d055e01d83cd07ae04d602c86fa806319041e983c5062638b4012801504de00c43c380359baa36bc3118211041618d41eb83c509ca0a8c6f180c5051a2b6401c8cfc8063084c320826f005f0bd41078211009e00c40178caa8063009496e880f1b961e1c95c8e4a805f08441078031123200bc4bd40318422083c01a803111f103c60f084e70d9d03464908df5084e324a051c3d304220f5c107823b04c629240684069807600541378069000a082c10780f102a6028c2a18d9f1b2236a46cd83b315be2832078c2110416188c31a84e507ae0f1415180c500d203fc56780f102ae00e414582931b5100e6108820b041e09a44d28925157620249418081081a106c01c813500a232120abc3d7078a0a8c106820f1c2e13a469d8d5d14b6269407e8a3a81ff03fc7058ad91c2d03fe25d84c11c5103c61eb83c50546188c31a84e5041608341078dbb1b8e36dc6aa8d2b09762b7c52d89a5157603f409a853e8147082c107815102a60ba42a180a31b8e0adc6db40a3917e027e93c88d680d3084410586230c6a13941eb83c5054603146818d1319f2341c67a8ad9051a027c0348cce810b0f341eb80850d220a0204fcd1319f21f54674409d8c4618d42728d9f1b220bc46d4403b8076084410580bf01fe0304363836c80e303d40d140698052082c107928324ee103493685430d7500ee00a826f078a07840bd80691c16367c683828b00e20274667828b0422082c107928324ee235c1b582e90476055c52985430076326a04ecd811b3e0a2c01182110416083c6af81d712b224341348809101e49dc96e836b005e08ec5298c9a80e301a4683817b1b3e0a2c137826900d2341c0bd8d9f0516005470583c503c20844105820f1012203c941927711ae0dac174823b14a6326c03881570a8600ee469803d007623da038cc9b1abe287c4e58d3e80d303fc1e683d700d211c45408ae880d300541e281e10c4618d4273817b00d233d413780710b2a0aa41a3809d19e20d4467e409d841608340fa40719a0609bc105820d006e0d1c1358809101e49dc56581a300e203d411d8ced111233f2038c2110416083410781a301ea03c40278ced19d2272c63f406984de0844105820d041e027425d8d9b117e0a2c407929d00d2243448088f700e211742ca81791afe)))) (q (q (ReplayFast.packedGroup 6 0x56017887f0cf618e401783cd002a00ec1e99316806f4a744f5402f80da010c017806f00da01a41e683c506b610542308036805f01b403480bb093a00bc052806f06ba3804238841b088201c44a6402f80da01a405d849d00de0d74700806b19b2342c0088073005e106c50c402f805e3804355806880e7380401780f100da01bc1ae806b1a16007c03480bb093a336400887811192075c318863508aa327c06580fe80d700bc078806d00d202ec24e806f06ba38042388139010a106c50c8c7b18fe004403585c300da01bc1ae808508362864038802f1c0201a4238813900da02ec24e820d041e31ec0088072810b02140178e0100d211c409c806d01761274037835d18f601c455e408580da01bc1ae802f010a009400f85a919e902160368069017612747008471010a2532078c211041e03c464380511c0201b403480bb093a32fc008802f00de0d74678801f040d03fe41f80a681e33804017806908e204e46c1806d0176127407840bb9c0201b43158635017601a2037c06d00d2380431a862b00de02ee258805d017501be0348e0115821914037821e81eb05744a287c3021501be0368069093a01bc0178e0108e208ec07f8c97027203d470740ff9c02335c008802f0b52366c1e38dd481eb01b433a8069093a29da037c06d00d2127403780f18cea29da052c0691c022b04008800d03ce31ea037c06d00d21274700806f010b0044671406f805e009c0348e0108e2253470089210c6a18c42268a1880db18ac31a8069095a02940368e01122211c405d800500b201c43c08867010a149c4eb806e810b02940368e01122218ac31a8069095a02ec02c80710109029603680691c022b043158635095a12ac108820d041e02ec4f1800500b2049c293802f1c5a372c6c58d171956003415d822b1c760584725408588e22592038c0f1005d01b60348e010c5618d425684710422083410780bb000a014420d815f0b2a01b4093852707ca212c433806f88ba38b2036c3cd0c5618d403484ad09560f4c173835680d700bc00f87850fba0292034ce0100d60044034808480d701ac034c5ab0cf600dc034846c80d70214038802f079a0f1400a806d01ea01ac098878d10da01bc6c0812508b901be017801500da03d4035813112d227ca036c06f00d901ae106820f129e0844107899700d623ea052c1d702fe2aa4052407381e625a4093406f8422082c106806f146201ac489406f8422082c106807300de23fa038c08500e238b4496886d02ea0f341e28125145d03d623d8e2c810b08441068015012e338a038c211041a005404b80f500e203fc0428351199903fe0178019004a0f4c1e683d7078a04d407f8dda826b0d1c105820d08f60654017801906a209c409a85a90c26328a09ac02f004a365207ac02f0032009464d85a91b3d01c6108820d002a025c0178019004a18d41eb80f5198a3644644847b00e209c46d286730c8a079c35087870dd904962ca835b006d03fe2d48c8c81eb084410680f5002a025c0178019004e18d41eb80a30b5231ec6468c9708f601c41b482710dda328c339877281eb00bc00f8019004a33d42d48c7e81e3006400f8c7e810b084410680851991034603088ee80db0844105820d155e2894036890a80e300bc105820f04d6265c5578071101d02fe14980bda5be09b2052c01f03ae26fa038c13125b9017e2939292808703e4021403b81e600ea021c20b041a16b403181a28073106c069402f805e35aa01ac561082d00ce23882fa80632874021402f80e2005407b8039006e00bc3188211041608341e686350c560f1401980310b520d6c6ec815f1922374c66681a300be12b423d8cfd0146032c22a8ddd085624ba018c0f7006100ce03880150c8e087c019824f03ce01c407b8039006e00bc3118211079a18d41eb83c51b5e0d6c6ec815f1b2a280c64880cf199a139c6ea8cfd054212ec14580cb124900ce03880150c8e087c07b8039006e00bc10583cd078a083c0a8835b1bba033c3f08cfd006616a464880350b823752019c02f07a60f5c6ca8a0304c600cc6ea4071807200dc105820d079a0f141ad806900e1027e04f92e280731654017820b041e00e407a85ad1bb2029467e81530a8600bc2e084251ba902ee108820d0dc606e40484039879a0f141ad802f1aee36bc2ca83d30416083c07b85c11baa02ec66685ab002a376405e803b1a62003c3108cfd02a605442a18565062a2acc01c841b102a00742d48c90817b3764666820b041a18d43158dd3095a11ec0ca82710c26378205dc02f0b82375407b8595017a00ec05d8d31001632442d480331b2902f60178dd3017a00540dc805d150102f601785c11baa03dc2ca820b041e1b8c02e805902a637644b18cfc8177084410683b5002a3764371862100b233f2052c05f0285028e3208878810b005404b4069879a0f14031835a80770834107853d024d00e61e686350c560f1402f8059126a0d6c56a80b680670844105820f02a2054c02782e90a860984051402f8de2394c07b820b041e15940a94015802a00cc0178811108500be01d803900d2188c31a84e7006600bc322875280771e1c019403982ee00ce00a85a9005e01a4311863509ca02ec1eb83c5054e267411a8215007207a413783cd0c26001c1408add08e200ec04280ff014a00cc70b8ca7006a) (ReplayFast.packedGroup 6 0x15fa2b4c00d0ad1073600e81cc900b00a40e646f98b124d1a178c37105e1179600886f889ff19044f4439d80421792167c647059d07ce1ce81f2805b13fc01647f5803a22ca272c0f309c9160e282858282271904089413181ee04c23eac4e10829110e07c8442875316241d446058c0a21ea132c64104c90aee00682ba859f0904253827f03be0b3c994440f86a20b62025c5110096103a020c01302ba01023dfc2f922cd143628689ec827f05743d093330c6622ac09f479d80361efa0c1c351030609b21e5c3cb039d1dee26084bb24911dce3788f608ec70d4405e47579e421bc478b42dd890a0b72365c5fb0bfa1b2a283c5070da517be3ad865083e717bc0f944e39ff20a347ef41f5805207d2267c0c109c6133a3aac3130e291d4e25d89f085e30e5c2e282f08e87434417b91008e830a2c14991728e430494292471f874213cc1ad44cf899e02ca37ace810de239da379c5fd0e8117262e485f30165152e2de854a88231584208458d888e034c2c680508ddb0c341838082889f113c29042318cf616ac23341ed83da105a02bc145046211240f3898304c2022c02b86e3867a28e2368c26f03cd1b3e092851c819b017406680068d8f007421184b913e11aee02c80db0ff11ac614588bf00424bda07ac00b01e901be130844900dd1aae00e8a0a886b002c4fd420f886a083a352c6d7176100ce20d80328d47059c02846a1871e19ec2d5847108de12cc40b40c381821c7c061409b852623944c489b8805b00b4157809b01ad1a7e3788ed48d371234059447d81ee11f2348c0f908860a1a346c5250a4619b62ad85cd8a7202ca049c0910b9a024a2d9c421103216ca32dc4c908d5083e31f8417082a083c31f81ec8c6f4bac09e4635893a102a020ca1d0081137644b87148637137418d46318b9e02ca315c00105ea0d44942462393f24c22310c763061a194230bc23b0bc308dc1108235008e087a193c5e1034200340088617000a0f7c1938e6900b201743098ef71cfe3c2c77f848b08423c1a30bcee10c2b1bc478945f99cd61bc472e43278ac2105c19387828beb0d4496d45e389f214921d5c29d085a0eac11c45e1a5521762119c24b060e08ca2edc4c10d4d085604b86a5058208522ecc00d00263a522e1c5c3002600440068e568b87170c74680091e59170e007800b1cbd170699683168b7718b49a245a990ae4a7418e457f80524af22bec561081915a621188f28a97216c3a241b986e606e21cfc58f0e490c0633683010cd107b62fd81ec806b10d401a43358c8218ea0a4c39f0446088419a81488a67191c0d344fd8de2470227dc41b0c6513ce1df83cb0541043624282710d1900e63238223043e0b6c11d810d0c66149c01c44e98a4614842ce85530165139629b857e8103239426086f3010113362428636899712fc23d845a89870c1c186817882af105420b850302ad0eb6894805d1e9d089e46e830b075a0542056c1670a4a089c05685f9061112f625e8421134112f644d912a895b059c1d1c055009e144422641a383460e8c0d444ab8b2a4a4a24ec543139a0faa248c595130d017e290859500bd122e23c857a888716b422185248177159405d83ba88fb158c20644618de23ec222ac53d13e504a609490f10ac648ba094c5610aca4382093c129024d113e37a8126888718e42d6806303b6148a220c4210f3a126a206c0f10a49101e20c8aa301fd0f962d58522876305ac3c241fb876207ea1ebc75b142107fe0ff897103f9076627986af03b222ec26143d380b601640fe43cd877e0f2c15343c5886e10521dbc5f509d50ed625f801f25c90ca629c8110859f0b3c33186d086470ca439041638bf207f2099c1330646058a1d1c3a303fd07ee30281fa8753173c28580b286ef0ddc30b42a98a020aa21c2d1a3234a1b5c8d3436d8aba14921b5c235046e22745328047874e011a1afc535016504de24b813686bb1414059434385f2251a19bc2f905ea3b1a156c6a3084e10ac8e441ef869a17bc1a881ef055a1d52193c5890a410c6e26580b2862b1dfc3db4309875207f2178c4fb0379060e40787df03050b268e7847b23c50ade8d6847b23310aa615e80d685470f2c1e882e6850f03cc29e801484ef01f402742698042248c0eb92f884cf01fc31d4255804a08b49768140844f03bc0b381528433094412a8082842b17641c281ce842319dc4a0420f8a06083622183f6841717ec1fb850303d9081e0f3864104c2044c29982018882014a0fbc67b1189005600a852083eb4b541b54015802a2882023c015008d07c600a875683db005434f41e9802a29b20edc01508f9072e00a8a2a837300542a541b7802a24e20d0c0150bc5065600a84cc831b00542454187802a12420bdc0150bc105e600a827682bf00544a44119802a04620abc01506bd052600a86148287005425e4137802a0eda09ac015031904c600a8186825b00540a44125802a04da08fc0150259041600a810481ab005406a40ff802a089a059c0150165020e00a808281e3005420c85f515461484347857c8197162c16487290612055205dc311046e1c5432d80a58686162c39440858046205a039c01114e901c6030811e80df299432082fb0d3619aa036c279059e2992035c023034101a60a9833702e5010e2b089c6807719ec31785ab000a11ba017c4bb08b5)) (q (ReplayFast.packedGroup 6 0xd40f6472f88f22a0a331c7d50e5e198c42148df88f228da3cdc79b0812149c42a852310ce237a490c4b9123f14fc4ae92e4923312e493a885d92ba117a188c565062114ee2cf853a84b309644d94439816610e416844d9894e21720f6c5610866105c55184190c1604940f6832909b117de2fb860a8aef12e42bb491589420fda489caa514692446552887881e3158407d80f102c91c1e23287068b9304d429e80f3153623c4347855b0b9223dc059490b8ff6248a105ca9b086e082c20a45df88f200ba0ecc5df03b10b464858416831711ec0c54207840e137c88f42078de244720abc15705f50806260829503e902c61308a07040e263c10080b105a11cce3238287049e18f4399889c862303dc18880bb0a4a1c5c396863a9067149c41945e9804217a2485c90b08292436396870e8fb30a542ed4575802215d23cec0b3063610ec20a46318842122a02fc47900bd111e2598498888b111c222458b8eb611d42c5860a8a0712e4146879c895f006c3ec42b9857201420e5c4b1095e14d433d81cb15250946281863081c7038c128804e838307044869243097648c2486c4c1097e489a485c551032919368d9828d24a1178e32685e286130c240a941db8a46076c292479d8052109c973879c832709fc0c9406981ee01a2462c53911892416173890186fa025a274c4e90b4a148a26bc05d0125119e33c8467098e135a26cc50501fd132626484d891ff01fc20648fd81ee4b3247dc07f07ed196e29c848f016611b432d80050a490566336872080d301a40ac45198a321a6a0f6c50302ca147403f83ef03d90d7e2e7835e91f314d424748358dae0a34434437b85460a061bd8280848f4c6437382468a17142c22645cd8b02173231fc2c71069061e08289f681db018424780b308d2061c0cc80f901d90fd62fd8a8e878b14241e240b7886e23c434d83f5033202da229c0b3110202d431f845291ef14e429140b58a7202d2440c53911010d161a2873891e310c41fa850311e123ce4bc86f312a9111622280b28d3701fc1fc435d8d3614e4118835d07ed1fae2768230878705ec3f540ed818603b44f683c31375095617f8254813b0a3404e469b89261a6a3f5c5610de5196e2f985fb08cd127e030865a8237127c222811a837b1fac0de44a38c86128c29c83fa91df02cc092855f0a4912ae1dd85650a4e12ac292487990da21e202fc56100be059221ecaa3087a105a468c011001a396241ecfb5001639e2331c6631255134e008848509a5206624287b18f620fa224cc79d107a2342247c5a510310ea624c848f016505ee0bd83a891db004449983e889a729341c5417b800a05ea1d4c4d3075208c246ec011002e15d2469d1851fd20a2c8aa48d1847e195a18fc017063d0ea626989c107ca10542ad83a8887b10f4059468180fe00140418681036d1bfe124824b0105171610285c50dfd09560eb828b04a9231e00f92dc89bb150c26e475380461d4a462c4070e1d183e7d486390c1d0b0e03f800682e301fc2be40af8de23eaa02ac055009e02bc16181708dfb008c26086fd152122fe03180f9031922ee14a893b116736c408c44e589ca12b2101c203040a0602455c0c9012d225e2ca857e91131e043c6886710f3213c4ed467187420f341ad408b8116265231ec3070ccd064e338863d0325086610c823490ef0a2c463486984e224f2429c63912f116d623f81af001e25fa2c4c07f000a4b044fb87930b6a162426cc4d9016520fe31d807f8c8e01fa219c4330aa2105a3ecc23f148918de0eb815d0c6e2512301c7cd20f5135e26b80b289f3224c7894119803e291a07ec119004a03f208cc1191f82006c73741198042007c08c41f989f207e430184188f9b0d043ec44a58526138a08cc0171d3503f600f80191ce502d625283f4814b1bc489f408d8de248fa03fc87901ee01fc44480b5112e02348ce8351013e0bd486e408d816a45948ce807f111203cc41f864910ee21e407b80b506a2254400f81d7011a04643e687df072605fc2ca80fd154204f417482f90a8608dc912851d014a1c5208cc0b5113619f408c922110f20d4441f86490c72203c13686f1050648943ad842c8bbb003c3c244e3803e2b321c9c35110d1046641f84e300fe222405a889b01f203dc49b895103ae0e4c429807f111202d425984bf0232483a271c07f111202d400f80f721b90e4e435814f8526467203fc85301f203dc03f814f016a488443c88ab0c82138c1c980f310ee02d4378889b1dd6489436b801900162a142b0878d0bb922ae05a895088d71bc489342c58c7a0b121c9c07f029e02d449b887900fe02d4504919d05060d44378826d244a20245428465096611aa03fc07f016a459203fc83f0c9202d403f887901f203dc455893712a2226c0ce867d0de2481c91092250faa13841c948ab816a467244dc6452439225e05a80f92249222605a8ffa90ff1bc47fe487b898608da43cc0b523a5177625984170836177243bc0b520fd216e174888690a702d403f9206907f1904271481d8de248923dfc2f50f7d138e05a92168233046420a446b8c8a190490b92211372487208cc639000a1064237811908d5113e22784e31fa9113e4fa828b0526458a095c44f025520662ce80b2902f0a54539481188f604e2020c0190081176e01185da8b830ccc2e0457f801e) (q (ReplayFast.packedGroup 6 0xd4055813b0c26071c0108609038e008496e87fb015604ec309822505ea0bb446b844f0e1a46f209dc677066a265a055c0ab0c8a216c0e38021027611f417091fb25ba1fec407836723250b8648b82f505da17a414591c482771bc40e3885b0276008496e88b723f212fc14a87010d6d04ee01092dd0ff621da055c0ab10b6071c09d82e105ef11f448b42e1a3f60b84869413b8156216c0e3802105ee083c96e87fb116e132c8fd91f7027647c2265c93b24cd0bde42d81c700424b743fd879d1276132c8ea40ab9286216c0e3802125ba22dc055820f08fa1bc486590cf219a04ee25f813a8157008446282f70e8603dc055868e9287071c17f885b0bd224c637891f8918b008437888c490b71e1c323847d15ce071c010885b22021bc4862870d2199216e3c3864715ce071c01089930f0e191c03f8ae7038e1bc442d89432321172e3c3807f0b95216e96c91f510f2474a314c295097e008496e85e9116e216a1cec47d006a436a170c92f052a0084314839d10ca075493b82e111f902ae0108781119217a405582e903aa23f2265c0210f1a21b496e87fb134221dc17f91fb099624c452049a180421c341ef88c505fe47da43bc02113de08b2195c747116221da01ac0350655181e1108a5f04450b8e17186068157008425f80aa932f15842c54995a33e1c348e04993a44a1c34932493f85fe17a202fc0fb00bd23162f48609a3e61c348e844f989f2428a10cc083053208621f8cf7b0c1e4c2a0e3c457038e0b062b087d502e21e1c1db41c787e20b040e38ff50c22071e309847d118a18244c6899306d6055c29986cb0476106c0e392dd114624fc8fc4993918a263423e91d30e1a007c868498d8c2647d2304c47d23d6432c00f870d0f02236c30489dd23152316309847d0a362634462836b02ae08ec20d883d122e231c451893f131f1bc493348c588fa23124c6c47d0d9623164628917003e1c3440e497d900611fc1c580a113212316309883c8f3b488c38692628d971e1c4be807f11fe18dc09646118de240822d0c6f124b1068e0d186de876f1064551840d09d60edc07986ca8823187427543f185820fc420885610c263f5c0f686111fa910462d083f187e21e741f882c108220cac8b2458b8f0e162c03f85208823184c386917a8657158419585950a3a256c29c84070c150cae3c6886d0ac24b9422e84b308e210440888433065623124c5c6f122cd25d68b38ec71033191c105479d88fa158400f88190afa18444ba90b28b4316847e943378de245f217cc2f9066e1e748c045cb8a76172a40cc01f01fa2a6c85742c1834202c43208131041e4c6c3c380fd058242bc7ea9161228e113c8b192dd08c628ec25f88b710da2632160c0b1026203f432087872636262c3c687810e1a21b446490b31fae45e440c8293147612fc25184cb220e02a413784711eba0324160498b816204c407e870d1315044e23c89268163044c058800692af1bc484e454181e6255c2a086ce907b1bc49324819a2f208ac7eb45c586e21712123c647048d0d7629a835c8cb714d432d403f803200fa391c0050b95032e07b80ca8ab318742ac46f98022206212bc2570e45046e07b811a8beb03cc2fa466d8bb220f231bc5350cd9124e00b86368653124c19445cf8b9e1be236ec00d0db926263208a8692eb01fc985413f803204fa310c3c10c4104ae079812a8d8f003436344398aa210e22d0c6f11fb5095e392897504ae08da0e3c1c71cee007c74e41c7802e00647e241a380b603e430d81c70b42068a3ebc4210d4d1b2616b92e28a17142c364844c82ab15941dd81550a4e1f5a4c3c6f1237500fe0ae803e818b032406244998ff6228c24c497f80fe1e1a3e4c857253a23ea0e9c1d30f9123ee25c89eb11f6102221cc55b087107d614684b903e925ee3c38ea892f31e1c87349698de23e7a4b2c53b11dd1bce39a86f30e79258e3c6886d08f628bc4ec8964836306c42a549618f0e39f24aec7871de915e61458021017a0b5c2bc49598f0e3b7a1c1c6770eb60e0c10849558f0e41ba4a9c78723a122ce25f829511662902478c78723b9128e25f845a8237190c08d84a3002a14d447748bb864a158c2cf85a70a4215642a041358a7a04d4250812c8e9b48ac09890ec8e6f3bbc0988ea28d1f474444491f28403290410087fb0a864a7429285950c51141e33b875b0a0e0f5a23ac4bf1175032e2b283bb019611d22fac53d11e1172e347840d0ab61e72237c28b0be908463ad867704221cdc2e5874c87f3130414a870683971bc48d941058b5619ec002807f071e11bc0e584930a3a04141fc43a9801227ea01dc03b046215542af83a881ab03544fb45cd8cf601742e643cb81ee0fca075c197079603aa41fc0610cf6173641f818c891b1bc47b841cb891a173c24a85ab0b9a00140e545cd8b5618bc2e6894f8bfa2a4a467c8cf12c9252603f82088ab315640b4c1690611251e3788fbe8b1340643788fee893f125c24f85889283006c73d4939804a43a2499d2390de2476a43bc02110ed1fae80486f11fd51b2e337851c878706643f5416587ca18bc2d5867b02ca156c47985d10e7a0f0c39a469587521a54365492f8b2a0c9247dc471083623ea495c0f7251523be07b88ee9253142c04b48f191e204b23cdc4230f35249629e87490eb2150c2ca929a8fab) (ReplayFast.packedGroup 6 0x122078c0ab07d6213c3c680190de23b82055c6f123a5028655b8ad30142243a021c7cd260500d601a8209006a05ec03f864502c900d6021803503f20b04808408b838e494a021c04303f206d2021c08b034202c4320803507fa04c43c380fd0156010c3a6873721ae42fc14a800d21921bc43b1812901cb271c89940438156022c05881a1026203f43208787006a0394021913305c203c48c48edb23ca04ee00682be81e30bd412a87fb109a3bf40ce8ecc81cb00d492980ab011619043c380b1006a483c3788edb23ca003449f40ab811619043c380b1034204c407e80351d7e457c8a5916b001a455c096913300862a5a045c1f9006a022c055813b028102ae01a81f907fa022c09489c7226602ac078861308fa03942be40f1804246cc8f490f10c9a06143b1408b83f200d4045813b24a5022e0fc80ab006a184c04582f5239647a407891e2811700d405581f9004209543fd8269059a010c89992dd01160b8617091ca8117022c2ec42e1a41a06748ca42cda42246cc8f492512122004c1b74269806a07e4079857d24a5095695a88d7235d091600980111e6108a600680111cc502ae11481f9006a04ec3c3847d22de4844923807f21e247a405591b31e02261415d87db0a4e27cc29191330b2a0e4a114c1f9006a0edc2b092528337066c89941f9806a071e37891e6836b00d43ea9252833304143174143898a20aa0a0c47d21e104d61cf8668825b0d4405f41158ba21bca072d0d701f643aa05bc8610369021e3e68086813f002c773405f873a0b8201ac05f006a115c04580b7013e1f5431440b788ae017c045809f0faa00d42ec805f08fa010c22b86090cda1a3c09d80b70b9211d483e800b1dd102de2b081a1150a2a8c2088782813f13ac02f408b8ac2155c0b88a9b0afa2a8c20c87870a81017e01a809f08fa022c02f80b701ca03fe07f800b001e397207fce8b00123caa02fc035013e022c09a831b013e11f402f408b85ee00d404f808b016e11f407280e98de2071a072c0f30a76115429e87590e9204ac0938551155a0f2498140b788fa115c2fa8437016e14d415c83c50a6a11f409280e90d1a0f4416681150911022e04f812d0c8e022c3c38135006a1f1c07280ff0016251a07fce7d1ce639c40ce8e7481cb039400586f11d723c4423a8ec68117191c440813508fa10dc0a189090b62090429a84a1057218dc04584132632091c07f89b0826b03cc09a412d813e11f402f93070866191c1b58157110209241258431024a02cc346855b0d02101c1df931d0489027e01a85f90282027c0cc8013002241cc79584610f8e415c8249035025a151445d9024825b3ecc145812c8333027c0a085f9006a3fa483291d5001e3dcc23087c7230a234c8aa9115025a11f4862412d84aa217c134409f828200d404f812d0026004420a412d806a050404f86f11f16003c840409f828217e43e38461013e04b401a8013128e00d400986f1205e41548318185208904b601a809f002617e423087c7028204bc1a181f9063208a433b878700fe0b0c47f87230ab6189c2cf8199208604b40f4873d0e6a0e941ad89c506ee0dcc10d804b05f2075c4a342f995920f8c56342298026251c072c6f12142415423a9044813f17e4230802b01ca19dc3c3847d00fe0b0c47f87230ab6189c2cf812d03d21cf41a389170f7e1bc44ba919f013e3ff2072c5f908c21f1c17c846b006a113c3e380010ac603dc19285590b2a049421d80e50826014c259823b08be219493b8229131511ae37890de88c311f405a42f9825e02ac18c82a5089e07e4235887e828300d40a082f923a600447bf42f9828217e423e80ab0162172c07984510bc60a947fa831921a2456c4f782f923e247ec88f86c3116620bc8fb42f985fe2ad40eb82068283050401a881d002211820a0c5f908fa02ac3088451006a137c48b85cb0a7603cc015800103ae1d0c1a886f10f3a202440793330fbe0e4c2ca85250a8615442ad814105ea1c0417c479d95224b8c8c047438b961bc48a98475238911ae23587bf03ae2ad2380c4bf094917e62fc91d3103a17e601a85f9001a3b822fcc00d0c2909de13b85f90de20b822fcc00d002217e2347c5d91d62002c81b46298bb23b5c00590648c13176474f800b204d17a62ec8ec9001641622e4c5d91d7a002c82544eb81e615f220ac6f11e750616145800106a24a1413682e9101e23f43ef81d5125e06120acc1591e32003c7da41598026004478a40ab816a02aa02fc43708ae105c20a8433041617242ad807f057214240ac84eb00be02da296c8d11e82002474f43a7a3aa0034771439d801a004472e431b9dc2002c83842e19dae00247b9427784ee3bb40088e6a84ef00240068f8a838f071c735800f1d2d071e004800b1e7502d60d3824d14120b0c11b83a7062e14b43e68276815709341dc8a0913ce08da02fc4370866105405a831a806b02ac170839d08fa00d47e3861300be3f2a01ac39d08fa071c1128647041603f401a44cb8c8e0a1a170c1c7004a0e7430982e1073a071c0128035073a04ec30980ab038e0bb40128225089e1c3480d836f1fc90d9e3fd880f06cd0b8601a82e0873b02ac7fa80ab0c210b860558fe90e1a3fc2055c0ab0ac2071c31480ab05c204ec23e8613038e008487c870d07390b860558561038e18a405581c70042))))) (q (q (q (ReplayFast.packedGroup 6 0x3412b44138ed617121adc03508a500fe005803e85c7009c1ad425f84be0b8a0aac0f702a9104607b84aa815b0014056440d925a0b12203d2a509450fe61c592ff02190fc63c385ab076d0f763c682c487b318b42dd876686870d0c7c840a784de029a1dbc75b076e148a162c84f10b20b121ebc7870cee1d6c1eb842d0d26197a1aec78d109e01fc2408421093a20520ccc5390b5606644a7835c87a3110c40943c58daa164a1dbc65f0ba2214a1d8c7871f350e9e26084bb249d076e238856882af055c0ed4381899a0f7408642558f0e47ca0cbc3e504aa18ba075c0eb0702065a0fbc1f7124104fe238813e874b0074737439fa01e248480f4215809608520c3c5ad088603e42b988f7030e0e4206ac0d507e50e7625988d912790dde24283768347271c0d189f2872700d491643778526021a06ac07f000a1e4c24b80d508d90dae01a91a886d300d4874435b803e006473d43438c1e292a19fc4b90bc90cb6378923c864b009c467431b806a46a48ce89b52372009c35042578846007412b43198e0619744f543138972200a180c4790ad10bfe01381e285f34b7c3f142f7890a15a20b5c01902ba05ac4a242e181b61ef209ac1350cd5030603080c70182143423442d1933611e4425886708b9082e07b820a859b24d433d849f02090b162108634858303dc49a420d89420832159c3f910c90a4625c86f1004e1f2c3b1878d0a7e4b944f88a9f052222e42b885470b2e13dc341832c84ef145c38a426988f6244a132c6730a4a148c37985d10dbd097621182598a4a09542914257938e27cc12ac5431065094601188c2841f0fe4404420b8aca1492103c80b04d907e600581e283ef1e3442c886d11f507b646492cf10aa219418e41e3953e20a44f841cf92de002496f41b5892a190c33a82b30cb6187c1ae4195801205020bdc00f02f50616146926c82f74b7c1c54175898201aa0b8c4c11561059629a872082b7008c03941438052109c0a14157891e14dc2744143888e10220a0c01d084e205209fc5270565029e23887810fb623240eb86b902fe11640d688ab014d049e242828b04e2134c49e864f0d61045e16b80bc81f7007c23188c7000621b440787a312f90386322917a81bb056c00f81d705d20ec2061c485010d02c62518021253a0d9a04ac3511505024600280db04fe0d5c277808f09520df408b81ce810f1b5c43440418dae205a01ac47d0082158401a8567010e10f430c857d01e6001455187bb02e22a1498d86cf0ba6094413280b1044202441bd821e81230884048809501ba09ec19f83008163105c3d6825f0cca0c4c3af870e810f010404381710c76158420b81ed0f06256c2c7890d0a3902ae008800f20c9021e0208087006a2a142ab819502e218ec2be80f3000a158455185670ce61b3c2e982510c16295c3af80ab06f62aac12e875481571b8411083130f59021e0b881a6808712c407080c28083021c07d80ab008647a4869804122ba009498d820f23ee475405883a70e1903ee04390d1010e02ac020804322b646440e381772636083c09380b1004a00d409f80fb08f2103421c853b0bb2260209fd1f31dba0a34426890a824f009417f803523a2473c14680b11246235476b87fb04e2272c7b988eb2515021e0558177010d02ae09390d1008202ac093817b22b6479c012878700fe00d436591d315ce4a2c8fa8f7f00222222098c3512265049e055804107b2245c01a87870d961bc4012807f02f6494c912928b1f6203b600889628157021c8fc808721a20104055808701da456c01a8025024e191c1b3828720e6272c4608ee31f0210dc0e98908824f0a3449187f710164ae413786472632299414382a30416266201cc26f007102ae04390d1010e47e404380ab01da474c8fe828d004a248c3fd92dd006a004c0088f7f01e31b9494540ed810e4642055c04122b6021e48b898f006a0a3c020872707b206741034041810e1b2c02080ed23f1021e01a8087015613840f186628157021c0218619008203b48f291d104ae02ac76f8327219e00643c68655263647ca076c041131d02ae1628258810f00d41b48087008247e2043c041006a0da44c740438c3200d426a896b0286281c2ad80ec8083010401a828f040d01060218041122e4342021c1f700690106020820f0bea4c1c40c80431e26428c00c800b0efa0dac0ab87a1047613ea021c6f106d6055c11d841b1dc247d483891ef1396147a020c1750086184c043800500fe13fc0d380ab244a176407d8f0d249a427492c80190856204415d81390efa04fc02080f11f5502ae03f81a709fe001430981750156176407d86f11dba478c38591eb003210ac40882bb02721df409f804107e203c629384710a860324049851c810f184c02180352516103404381270b8603c4098814102ca47a47718ad123ed059620685431e2600643b1828304720ba427c41418b861bc47708019038e22248fa4131806a4a2c09385c30c2602ac77692112102487c7c58019025327442da40f1806a4a2c021840d010e049c2e1861301e23b548d980191329049e504824d00aa001a07ed1c701e31bc48c8404382ea1aa401a80f30a764a2c20682d10aa2156c21c841b016610ec02181270a4e145430988f30c7209dc078922507d62124425884f0fd21fb43c680191e0239ac7868f0908fe) (ReplayFast.packedGroup 6 0x96621180290b560964002838f07fa10a222fc6a1000a103210ec26f04760b6c10e41e18052078440a884f0a860fac4e385272266148428e8351112e297222bc47b0f1a2054436884f0a8628bc1f385951391049e2108126887f407480b849b1e3d10ee10f86850296013a0abc58501e6055a0a1c14323a10ff6259847110090cfe23d8410859700343cd42298c3a17cc2fb412b80520094863412788463b3a04ac0091dd50106265809500fe19143208041006a0fcc49a80cb025648cc8d490071f2a049c91b420fa30e47647ba8feb024e476a095c645019601fc317854307ca149c49a83f30c8200a4114812b041e01cc78f4229a3de01cc7bf412b805201fc317854307ca149c49a83f30c8a04ac1f8820f084201cc30787d91f59083e320864524ae0de47d2420787ca149c1f991eb06f23de2065c035240e01fc3178543126a0fcc45f91d3233a24dc7fd812b06a20fc437e92208083032c02081c7806a477a0e1c5530249032e10381c70386032c02080950c8a01fc9458ff50c6247d2103c0410e1202520e3c1c3019600a4020809500fe03b47bf41c3838e081c10780cb00820254320864500fe18e421091e92516478c1fe822503863fb43ec91e4840f01041038094841f071c06580950082081c3208645084200a48f48f772312478c22084d30a860a342c591e4840f19048f040cb8082132c8e9405188421ff2020c051012a1bc4320864500fe18e42658225006a1344916923f240e48dc23c80ad1f2a4a2c0e19007008248ea056c035002203b4208893880a3025403f86450c821bc40288211015a022c7d89265041e146a056c051012a01fc32286410c720894065822903ea081c056928b07fa070c80f863124c102b61fe80ad24b5081e01484b9051a0b2c21084090d32215416b82068597495c23c8a8308a20d4453741f580fe268c0fa8a5084530ff4112924b248a08a4056924e845310843ec8228819701fc10880290c72183c7b78fa51f3a11e431884211e3e22243fe84f11f5a12cc14780cb0eb61b4c7a98f47050618aa108c029002203b422f924480a3025403f86450c8214ec1fe86f10c72132c112919d241e489490b889b01663e240289221015b4a2c0e140518052132c25c828d0dae140c353843f0db23bac20d90dd0a864adc0b3805112e202b2059c89b242e01fc138847f063248841db858b0422169c2a982830a0e02ca04ac209012904ae37891c71f62489430880110af1025601a809502560b2c47842ed8f0e47e2165c029012a04ac15980f3006a132c3c3895323ca0b2c7be82ed12b24a2c3bb8ff305160c3c98591f2861f11e4318891d0da247b2176d1e501e600d4006879b25161dda165c78723ca03cc07642b38f0e463a095c095006a04ac8ef42018d3a4a74229412b899603cc04a812b0402113c8f3420180521aa48c484b901da3d8c9458fdd13de080411d81df231a10ec31888650e0e462a150c9f3222104ae8e5844f230902560958035012a097e3c3923a84b700a40068aa50589083e37880f30c624a2c810409581e604ac26581d10052083c3c3924f2386025423c930b24c10256079928b08a2407c231914109760252107c787249e03b47d641d18f0e4882095c6f101e600d4095808b011a113c8e3413186de1044874412ba616132c079846d006a04ac0989237245a46a423c80b12516401a098c12b099603cc23681d1043e09bc098820f089e4914210808104534a2c807420fa36246fc8dc81f58c624a2c7f341318256132c079846d03ea113c945900f041e04c20fad1b1237e11e49458fe7056600ba0e8c23b03a2098494581f5089e4914150900e83eb46c41008fe683a30744227813b1dfd07468d891bf1da612e423c88048257132c079846d006a04ac7ca9237245a46a414684568257132c079846d005204ac110821f05020b2c0fa844f03a2106c210866b24890746227828d2496134c7ce412b899603cc236812b005207440fad1b101da3dba0e8c44f051a492c7ce80c3248904ae11d84cb01e611b429d825f04c2096c31d81f5061e11d411182e503a204ac293833f089e0a3411482ed21dd0cfe8d8833f1edd11d61098622861f159410585950e5a1c5c174830f2576020c3fd87f705ca4a74405822304de4ae493791b083eb271c12b85431da607d477f446d806a481c8ce844f241d11ae01483670972299a01bc029006e0d9a234c67b152617f44794463851627820e1c1c304c5118678e900d20161214514445f83c20b12098d2e308a204c222bc01107161e3c43c44558b2a082a229c01108f61244517444f80520d9c42b929d12311036008840c888f47cc1388f7c887b1e1c88d443b9fba177c8c64439a39a19044a944378f0e3b421d0c7e10bdd0e7600d8a12854310dc1cc4211873a24720f0c0111549070e27982110e3e0e8402d81c303c214c415042638eb6141c36985bb09ce17ec305413b803604ea0c9c011057d01b632384a704fe077c373932900da098a091c05d024504de0c982ce824719ec09b40338c8e00a425c836710ae4a74204803313d5012e091804b012d064e2538192886f4b245204431804210c20ecc1d908b90ea621383a90d5612cc24c443384462274303863f035110c6014894088330ba411f842709ba1fd220bc7710e5110563238223113a09bc11d86b084af)) (q (ReplayFast.packedGroup 6 0xa40ce414b84c21904170814a83c31d7c328416f8c5a05ba0cec01b1d95066674780091e5d065e3b88aaa807325143be89d50f861e8401c41838c8e0afa0aad3190c7e2272092c6470c0e0df40924137801e1b6a092c6f70bae0fea087c00f00123a52062c22906d902ce32382b280db04dc03640ad8db627543fd89a8815722042d38125088a245203ad28b086101160558f2b00263dca012c03500820094022807f0c8e19044d182ef233a3dbc8d48421042200a40cb4045804a01040229061001e3dba022c02502aa00947b78041004a00f48d48029233a1e1c8e18075008a117c8dc407584d246c2022c8bf03ce260c888906104de0b6c2ee87810f861e94087813f257d009602080250c8e1914320804500ea277c7c440758022003c83f404580fe01147c48f951f4a00a41ee404580fe1bc42bc8045154a045c4278075126a10fc065407580fe08449079225244202cc2cf83b6808b481c0469007246e24d424280ad245900960228105004901160128045018a05fc007807482ff010484780330a5503160208f95001e421a022c025008a3e5403acf9d0f0e00cc7d640458af20094022809d0f0e01d204ed00f00660cb203ac0410af200a404e8029022e1e143c0924f063a427c3ee87a503c60d440d7857f0ec605fc2598459050607540628074813b03e4147839e808b1bc491f804500821e1c843912f247606bc146836f030611548744045851e401a012c2090082009404e804503323e143c38f87089e03e407b8f4d033a179a0ccc0010082004c12287871e6e0d9c01b84b910ae0f8c20440458082004400790770f0e41f4022844f033a28b204ec09d1e5e004c7c1409d8022003c83a4025807a15e43098025022e02741d88aa5109e045c02082d503c21e1c0cc41e18f0e3e9c1a48fa2813b00f401487810f4a045c2bc804105aa02740f0828f0f0e3fe20f0c7872246486c90685b520f90276014809d01f20a3c0768460813b00a43c087a500821e1c0f0842124aa44dc92185b52125009601280f9051e3ffc7fb8f1b20061e1c1388879200a1e3c95c40258de201040129239245e42248988f9704e20d442da884504d5009602082d5004a3e347c18f910f0e11e47c9841106de3d0a012c787004a480c8ff9205240209c423f809c804b0094146836f067e489c0619228867f11ec20890e3010e4392012c787050a48d419f835104e200944ea433fa4560cfc873434988f20b7a177c7791eca004c794406f80de0b560f3837b13050ace03782b2829709840f389830d0a10ec0a5833d0e250ace13081e708921a140a58052850b1e1c8964045808240dc83e80f9117e113c83b403d808a00f477041cf8066256201ec045007a073c3238eea839f011401e8ed30082073c01a81051dfe087677b803304b1073e2e180350f0e3b9408b8ee8830b1ea495f4045807a010402286470c8a19042e180cb006a01fc31c801b241e3e24903921712420ea491040458082011407f803d030a073c01a91870566041412d9188839f010402280ff007a0614195801b020a4b741b3878720de3fcc8f293071efa000c3d1878d10da47cc22381cf08fe16d403c834708ba10f40d685951379061602080ff0036461496e836712a5011601a80448093106c0244045873a0104022821d02ab1e1c08291a92386096c8d84045873a01043c380450016002479c4045820a1bc400d80410f1a000c96e88af05e61f043fd83672476493c9338fad213e06140f184b5050a496c022878b05fa0ba416a8154850b392400d8649119619cc9308271039e05ec23f868b069a0d2414282ee873b00d401e919d0082170c01e9207022e07420cccf83022e3e1a082c1b5020a06641f2435d8f0e498212dc4b904b6244a196c787203d0c763c3914085fb1e1c87e42eb8652018c2d6843306f605b412381a884b711c417e423d90da21647f3831d236108b639f86050349087600580091e510616175823d257500f601e86450c82061401a807f1cd23bdc7858f07042218bc01485430881061601e80410bb200d4320864500fe06147ca825b1f49061600d839d109e04ec26684850dba134209dc35d246d00f60c2803d065a01042ec86f1006a3b2c7308ef912ba0dbc7508257067e3bba01ec185007a00d48c3813b11e100f601a8185235201042ec8209003600f43c392dd1f261fec116403d8036010401e9083149e1e1c93b922b095e0a34913817b043900f623d801b01da0e740c5894d01ee21b4293813b12f228bc17a83c70b2a00f428e854311210cb601a8ed8845b0a3405e82d70459095e2d5820a843b48b43c6886d145e165410e819306590876105931b246a0dbc87241858082176410e81851cb639743c381171ccd061610e80410bb2061412b83fd1db611ec489895887fb176408b82598f0e3c3a08bc02925ba1fec08b42578bb23b3423d8913086d06167698ee1005201042ec86f10af24b7c45f85ab030a3ae47408a0f00e23c420c2c8bf0b5619ec01480410bb21e1c19a820b030a0dbc5078e98830b3c1473e80610d41045e14681170309087602085d9043a09641fe825688af1e1c7be43fd82761e1c7d642579ed21b1c7b6421d884601042ec825704b20ff40f084230052115c8f341e180524b7422b882703c244cc17a83c70f96087420743fd84b2108c01484572361) (q (ReplayFast.packedGroup 6 0x4642015c647020900a601a80590062010400d802b019a00940da80450c8a0cac0148f7523ba3fac0c982c1025500a632280290112064c7bf40598062006c01580cd004a03343228041036a4744022891b239100c6573802b805601fc00d803107e6009201bc95105823fea018c02b00fe006c1f9802b00fe006c49a80310082191c0228641006a083c014862f07ca150c29385b3040d00c632380cb0035008601092c08057082400d40218a6a061c194849709920e4447c80df09ad006e00d91b10036010483080370056077c11d803100ea00d404e801b233a3f9c8d48013004212ec4ff92e5078e150c2ca89b50a4900de0188035013a006c8df919d1fce46a4009802111bd00c601a8031013a006c015919d03ea46a2018c02b00b2027400d8041022e0d5c0ef827f04760cec173837d006e023c2f480c9006a06748ce91a91da6108c01841178036027401a91bf233a46a423c80130f0e244c8e1409d803646c401a801b0082418400d91a9013a010401580ad0c8e006c8df8fe7047a12ec2d48787111e22dc8e18ed3052a015c4dc91b8815b191c0ef827f094e09043398214813b006c0209061005601643238041110224ac04e80db051e163415c83d5015611141f783f50a390276323801b23523b4c3c3800b04b6470a03ac01b232101b60f786ee806701d413089830d0a20b419e82e68037027400d803300da0104847920f201e004c2bc409d806a006c019802b051e4a2c89991e706a201fc020922d211e483c534802900260bd4056407580fe4a2a036c03323cd006e0158041044a191c00d81df04fe01b425382410ce613bc10a401b808200ac019801b00ea015c01a8647044a48b4925900f248a1e1c20a828b249e0a9415583a705461ba435240758c8e04ec045401b8066006c01a8647008248b477f908f0f0e002c08b924e803700cc0208edb20d2002c00d86470f0e091201bc059100100ce015803300ea01fc9458647006a0104058809d240e44bc8438037200d027637886410c8a191c03f8041005202742bc828b097604a489292250232115423741298026426c31890948233449431590dc813b40747fd8fbd0026222203ac07f251619143238035008201d48e4906723b63fac009814710f101d601486410c8a191c03f80411fea12ec48f91d3002641b4318906a8067184c01940378026241a019c02b00ea050c0198035008200dc0468183240e421c91b801308f204c201bc02b00ea050c0198041005202740588129051a12e401b846b089e0afc1b383e301ee1e5489290dd02323fea094c1d1065a0c742bc828b09760d440098a8308f2426a058c97103450276014802b00ea050c019803500824a2c06d828f0c4a03dc15c841b08d60bf418e82f506a24a1414186bb251a0f04282814b089900ce02b8035008200cc91b808d030648cc09d9007097e02c2019c6f1008200cc04e832d0b521fec40786c911ad0276945809d0252499a0a1c0750056184c0a1409181224a2a0a1c03523be050c020817b01f203dc0bf841b14e2051407c8029051a12e401b82bf06ce0f8c3ca85eb1fd2046488a417f88d60bb20bdd28b089e051612a80350f0e254c7f9877705160c3a0a1c035039e477a09dc09d251502c6058809b13ba228444f412981ee03e4002888101b60f542c682b9099e02ac2e784450bfe147204ec0f701f2220406d83d50b1a0ae405585cf088a157428e405780ae079c0a280f7114d01d601a802b0082027403f86470c8a190403a814302f600d409d878d0252213c91b92331336481a09dc5d9001641fa094c6f100fe00d40948889027504a69128129242d05ee322864700fe01047858eeb0bb222220a1c6450c8e0104314817b006a477c3208647006a0ab403f86390efa1e344908815250649dc3f4884f0a86148429383eb0286236a0bdc07f006a3b7476c89111dad02763098035008202740bf908702fe01040bd909b060241fa0bfc03502fe3bdc00d800b25ba0d9c0c1c03504bd05fe014817b0016223c15f884f03a2108c439835c82f709647858eeb08f200da04ec035008202740bf9086813b05ec01a802b03b2006c00581830656097c00d800b0306027449582fd05ea00e444983510a86271c18e41d9806a08720bdc17b008218a401a81d923be006c15f878712a60c048f941d9806a3b7476c8ed708f200dc4ac417b82f600d4134417b82f6002c00d8035039e060c47841cf80660bb20bdc035039e3b62094c23f00522a9450a8859114a1062015c6130055022652591f880df09c423f80030f022a7c97e880b10ce1a2c0ec838a807b00d4478864123b100ae0158025232100ae01291e7004a00d40378f7f008200ac833906520da00a423d8271151241bc33b826701d900ae012803d006a01bc7bf91f5008201144d6802b23be09c43a38029154a04a4001817b13aa22bc3d1828910621a2c03c827306e20aa41aa87f10f6d01be012803d006a0104323806f01123ddc834800f0f0e475c014824583064792044c035048a00d401582b304d2003c323832b01110ace32391db00660952044c47f0112476441a88f0811309c423f800f0052078c5528003025212dc43688af0f461174345899100f216e415480890b3109a6323804120ce00cc4aa42458c8e3dd401984568453002c0078e608423002c0078e68833b) (ReplayFast.packedGroup 6 0xd1c3a780cb26321b9c39c82a305ce169c1df837d0d02025c00a806189420d7a02ccee1099612e4323801d03c603fc00580f0809f0d1c0d481ab035a075407a82d302d500ce0278061006a45a402b9165007645fc8a8863901c2190432291750842016485b807b010a008c00e8fd91d8a24ac7af803304e2134c242916d0f620a0c3e78926810b01ec01a916900ae4594320917500fe0f7203dc059216e19048ba80e100fe00d48b4805722ca00447af83cb251645b43188fd880b300d48b4805722ca19048ba80e100fe00ec8bf8027081a3d7c9458fd90c6201648b6406180c200ec8bf83d122d901861478fd9006a45a402b9165007645fc030863102ee45d2030c03b22fe45ec0708a4a80af191c027c03b0f0e45fa024c0f90b5e024201dc03522d2013c8b6804922ca16ac01d8fd900c24aa416083cf0852414c85b84710966004c192403b809e45b42d580571d8a00d48b4867b00924594354809900f642dc01d820b01ee18bc1f2811508d101ee01a916909824544149804f22da22fc88484e322b5015e01a9169009e45b4024916500ae3f6403081db071d015e01a916900924594211800d02e9013e0249165009e015c762404f80f601248b280ab009e11c423d879f1ebd013e055803522d212e4024916508b6219443192830f46211c042917504c2079c47a826f1ebe004403b80c9009e014c2c8841b0896238c1f385430a4e1b3a055c03522d212e403d9151009245948bd847907b6218c43688470f1e02148ba81e704de09ac8ad8351051e4422042c42105be00043fe407b81a602ac7628fd9097e01248b28023010a3d7c03d847108f245ec07088f503be09fc8ba823b078a4ca203dc0ab1d8a3f64024916522a215ec03d8421016502160558ec51fb212fc024916522a2004423d808500f602ce36891748163114405840ab8092459402bc0350d8e45a2024c0d302223b1432386a922b601241678f5f00560a1c08d916d20a642dc25c800f05fd01268bd81111d8a191c8a8802b050e45b425c80b300ae45d436b80ab110203e407b9109216e009c25287c91fb201241ea83ef03a502ae00a853501564a2c2928fd90a8622d2059d151005645b40888ec51ebe02cc138847f063245d2088c01d0c8e00ac143916d20a612e40fc40d3806a45a2024c8ad114604440698471009104ae3a0914c8247093443d8898823f18b4392838882331b544c440ad8586069a025c0ad06ae077c12084a704fe012c26c40d18b5a018c07c8691072a061c175403b81ee18bc2af82570b5619ec1ef801b006a19f401d80d109da141428486a304c900de01b815e822f0ee450281190dc603cc1f240378176069c01b40db84e20c6201bc037006a023c18880350fd600dc00e86f4809b03dc1438015000e14e406d861f022e1f1c25082fb0a22047c13d812301ee005429c80db09420bec143889d036e0134113412385ce0f044db411fa6321b9c482411781ee005429c80db0c3e0a1c3c38065138e16bc08b9319048e1b9c0b681a505ce18141bf8738822f045c3398f5501960dec3b281550e71045e37988f3111609e408b822d023e0714091815080eb03dc03a8524817700d48038037004e3f3c05d8164811f0b8c1d28fc8806f00dc039c035200d00de0b2815f0c2601cc01b901f201e407425c808f1ff611e40e68e7f065e282480b82830fad023e32385330e660a1c73f9017086a3ef2039c03702be00d433b878715ce099c0b280910b5e051403282c2806f00d433d802b0b560cd4095881315ce01fc1db808f07e60f94317812f0a4e150c3f5858900e600da095c035025619ec0158ff7066a4004802863b006a01fc32283f307ca400c78d8fe10a4e1b5c138848500222a2a039c0730ead04ae0af812b02cb40843788ff482c301fc322808e825722fc2d5802b0cf6184c31d82670c5e04ac35f853b047208dc54983cd075e1bfa095c0350b560f94317836d0256198436f865f0785057e00d8fd882b7093411041578c8a0884111827d0dfd036e07b88ef0aaa036a0a5c883147a020c182814a822f0c1408b414b947a1bfc11b4123867a0d04110402b824600aa0a3c29d133a0eaa0a2c33504c60a640a2824b0741051619a8621031e050e3ad85ef02f2086c0dc89b0827703dc2aa8168825704ac3308522826315540a9412b8a46149433781e882531d8439585230a4a19840f441198f7a28140b7819e822f0c2c0af40ef94120a7412682370fca0864172889902f20dd43f98383062d037e32281a681b7059429040d187be0f941f989350c5e16ac29385430b021e1c30780d102c21a541188467098e160c3a587350e7a1af41f0819f06ea1bec16380531ce6056c76040d187e6183c1f2862f0a86149c49a8fd7004601cc24040cda1ae436474f84b913f5032e42089772631027601a90b081230edc3c3408f8b5600d429283e50b0215ac30d894e811303bc0b387c70aca082c03ac5a7061101c601390ac808b007c2034043837a14ba020c05d0cf2055a019c06100e2136c16080d10b4a1674021403192560a3c06d80910c4a142c15c402989762164436885d0765009600789d2803700d4014804120c200c4014801b008a0094091867b00ba01042d5818d085e0e3c54e84290c0211c425984ed233a46a40e680131da600cc18d405980ba25fc0c640458052)))) (q (q (ReplayFast.packedGroup 6 0x43bc41f8fcf06d2430c02b809d02ce0c9c01a883f002e039c41081070906204c01c90f281cf1bc4036409d80ae0da40158e9f0072039c2e690d90a8614b40a0405786d202742998056813b006c85b80f5013a04440d380df21de045e08a81608223006c86d90b521da0cbc2e6883f21e63d140888fcc813b027407a90bf006a42f400d90ab107e0cbc2e685331f86430479e90bb0223008c08d409d81ea00d408890e10036027441f824d065e17342998fc921c63d0c86a837721ca19140ad811714a9044608880f502d643bc2e6853321ba00447a3416b803642da088c0f50de201b4088803682d320fc8b64111907e43ba036c02305262084260877d017e22e403686b681eb03d40b4816706d2069c4af810305f903d60b4816701ea04420b4c11106d219140b48011090643ec7a3863102b905a6322816702220da424190fb02be108423c80ff006e249c4af84b90fca43f2088c11102cf006c01941118222437204bc647012d04463238369050e044481640978f0e025a0b2c33722b1057e4108028813f027c83c415d816e00da0abc08d23bd04d60fe81630bfe032208fc0d501d902160428641049e04d4287811f1355021632080850eea143c1c44155a09e3d6c228910482a7008c07f404f8a86149c0684005800a013a0a8c00504b904a60028128826300140984091800a02420a4c005040100a60028028818b0014062413d800a0b2a09dc00508a5046e002840c822b00141f84107800a0b12082c0050bc5040e002892081ff001444440f9800a21e207bc00507c90056002801481e700142f640f1800a0d4a076c0050b8d039e002862e81ab001457140d1800a1482066c0050a4503260028524818f00140a940c1800a054205bc0052515001e0028006810b092c04240a1800a03b203ac9c700e901fe22180d080f70f0406a40618c3a04ea01fc01105b900e633d83348063006c8b64021806a1392002c01b019a01ec01981150236018400281a100fe069c7834005800a0d440d08031004e01fc00580ff0072108c6fb8df30f0e4c2c31d867b242a484c1489208800b0684018802701e603e4097807f01ee1bc476791bb02ba002c0aa823b0142001414181bb053e46dc3c280f1007e4bac20d812709660ffc25c813d232e46ac0ea85190042030201fc031004e1b6c29f88b70a86221a002c29b02aa08ec0058031025e00143fc80c9143a00fa050c1550476002c018815d03423f8c24981d7063e0ffc05b816a80c304140af80a10842106c0d08031004e01fc0d381550496031c11c828301ce1d8c03f86511dd608443ae869b00c20fda073cec9082e09dc34d40c7806204bc03f81a701e6180c0508421004e0ba41868ed306a2031c3f1826f04460b6c2078eeb104e1e1c1048f0f0f923bfa063c2e9006201fc407880d0db6209416c82db020e040c0ab81b70292181c4a540a18062009c07c812f00fe00140af81a702aa08ec125824902ce0d440b282e9061a08bc376816925061fa420584090cb2195c2a184b30e321c3c0fd80c70d02039c050880f118239a2050c4b3000a031c1a8803100fe1f8c136826f0d5e088c4b0837303ae02820b4c35100fe202441187e3106e0b620b2c23905060594404826c82cf01fc0d38ed282cb4a0c3f484dd0815057e03f81a70c29041601884270209055603f85e08237033408d8033022a01fc0d381a10062009c07c8209226612e40aa8eb500161b1c0fb912082ab03e421a8eb6823701fc07c831c822b00cc07981150342425208ac115019a00cc018802701e601fc98581a70412426c74a908f084e12e42bb883b0d4d045603f856c81ff002c018807f0f9622c4078407b806603cc83880ff01ee068401a811500f60ab208ac031020b01fc30b80f081ff03dc77040cd838e033401a839a819b00cc1b58035034203dc07f9233006a3bdc1a880350062006400580cd0072481a07fc0f9006a44ba07bc07f034d0336009803100fe006434388b105f1011e1098237008e08d2018c0f7022a006c01890af03420da44a4807f01e61e1c86d81a70c120332018ca43003642dc00d803101fe0da403f81a1020a05540d3811a82ab108c00e856925ba1e143c689f1102a11cc23b88a30fba213c25b845907d6080c2b7854f0ede1db43298d62823704140d0801b01fe0da403f8ea508424c2c4bd8ea7022712e40894105929243ba018c6f10061023e53589ea806304548628545002625248648105011e068486584210ea63f1401889cf15ce1f9486687d30d2d00c608a90c5020a023c0d090cb129243242a2801308421d4c7e280f3006a12e436389271d3a11ec0188f3e822b252400d8005255200d403f90ef205a00cc8748111834243d417e84b90a6610d4755408f803642b200bc017011d041601a90c681ff01fc85b80f5834e0c9a078c0190c66002c50e40e180b60b0c10f4099852612fc4d780450e7602a200bc09900460b8c00b8ea081b710ac46e4095812a3e2206ac30d03c1034e1148198816711fc06d40ab859a19ec06a810480af006c02b40598a66016204bc2870146093c98d889d0d0a0dec15182e7041a1bac042c7750cd101ee02c864705d9016601a91df00b200ac8f340598036015c8c88059006e12e4011864703da0a4c05480c90d52132c2d481e3101e22dc07f88e515221adc44082cf04de) (q (ReplayFast.packedGroup 6 0x212004c003016e18440b38005000602d40048057004e003c2e6878d0052491c02d9210801f059c0028003016a002405b801902be022a005c05702ce001400180b500121bc43208647004e146c02d922480131bc4789800b02ce0c9c91284cb2145000e00480450c26000c0b3800f049a14cc0d382c3141208dc1418055060e03cc00f8011243a21d48ce80ef0716488440486d7010e119435a847108fe12cc118920e803f007c0b380050c26003c5048283049a08dc18381a705860154079860f0a66015c0138f8901de3eb43eb84c1097200dc41f8f9c803f01147d2400f8006007c323828701561e1c087800302ce0c9c02b8005004e0844007401f8006007c0b340458c26000c0b3832f0096007e1938094801f3eb479c8f89124a3e72004c6f10006059c7d880111f62489400780090a66132c74a40038c2601dc00f80450006019c037820880ef01140018067241d01be037800500ae1b6c407919d12e64494221920e80df482c44d820880cf000c323806f00ce02ac925406f8c8e02ac8d84067800a191c00180570db6203c00f896f12e60d1c05584cb002a44cc09285390b5e0a3c0d280cb0689000e022801f00ce191c3c3800500ae009c001810324c1000e02b8005004e1e044338167044a0c4c00191c280cf015c00280270f02219c0b3822500ce01bc1898003233501be01381032435019e02b800502ce0894354919d243a000e013878110ce000c3d186db115a203c138847f01f625bc1c58973100620c403b845d069a12dc2db82af00dd012e025806680e706840b3406f852e16643ff881e808b015c00280270f02219c00188470db622b400f8167008a184c037832f049e01cc027813b02ce00141978057004e199c12786f1249a3bec31e830d0846144c40a82830a861d8c072407380ae00140138003108e059c0398ecd099a46b2039c78110ce11ec4f5802f01fe28fa037c045000a015c013805b003e01bc05091aa80df184c022800500ae009c02d86db101e007c050924112e6066c1bc404580720112027c271090a15d4345841b0231011600f804f008a001402b802700b61b6c407803513fa01bc781857512e622fc25e406f800a015c0138003108e108c1f5813f0ad1017692c84cd1e1101160028057004e016c0b3824d065e011445f835101ee149c1bc86132269013e0028057004e016c00f8167009e093419780ad141220fc45f823700aa00dc06e910e809f00144fe8057004e016c00188470072049c36091b4803f007c7b7404b849e1ccc051889d15ce094c140401f800a015c013801f0056191c3c38f9d02063eb200fcf8900ae00140138003108e007c2118815009e0faa00fc00500ae009c02d81670096007a02dc78d020d012e320832f0f0e00e473381031cc5007e0b3800500ae009c732824d008a0d447a888bf0c263e6407f8fa0800b00d400f80051f29011641c80bc800b1734002401980ba01fc24b81e506520bec07585110a0a024c1c8400586d6007c01a8f95016e0e4c00c8045000a012c02d40678e6601ba02dc16700ae00d42658ef7246e00dc3c38097210e48ec91989cb052612fc0c84005806a00149034045806a001404e401982ce001401a809d034d001600f816700ae00d400c80051ece46848d380b705563f8425f8045049a0cbc3e381df070a443408286cd1205011601a8167003e3d9c05b8fe100ae0c9c76583b5008a165423c91a503be093c8d1811105750016002801f006a3e52002c019003e059c02b8035016e0014126832f000e1f1c0ef86cd020a016c9158fff244e0eb491482930dae0d440eb8abf0ce22b6a02dc035016e401c01a87c700ae48ec01a8701225d00160b380b70032015c01a832700ce0014039805b1dea08ac759405b800a015c0b380b7006a0b8c19381a100b608ac897405ba25a48c41a882f9014e04e2002c05702ce02dc01a82e3064e1df4967805b08a202fc002908501323eda05fc2e31dea026473d400580b61df4967800305e6059c05b8057006a00144ea826f0146038411d871d2462026480040058b5e0012033c03505c648ac7ff8eef017e04b4899805b08a216bc0029082803300d49168167003209340038a0901be1f9411b829d00ce0ee40328049062d019e0b381a70c721f9406f8035028a023200cc01f02ce015c01a80191cc2019c05b82e280cf0c9c3c380350c8a03fc779401982ce0c9c00f80570032019c06180350cee184c07f81451265030e01a80ff0685019e0018847006a210c05b824f1f1e266c1a1401f80ce059c02b8035003e030c126922d01ea028200fc01f0411030e00f85e102cd019e01a8067240d01be04280a280cf007c2658167012e00ac3c3836b00ce015c01a8613034e034c91b8271018648c49138ef11476006403740c3806a48b41b5827100ce00d4069801f00ae03ec01b828f01860a144ae801905f1030e23f8703225e22b40c29086803f00d400f809d8c8e481a00fc641006a1344008836b02ce015c01a80c30c8a027408b8141006e007c96e80a1101e48a44288eee8283191431c829f0baa051c3ad835882370a7c2c5850703860f5a061c36b02ce015c01a8645022e48ec01a80c31ded045e01a82bb02722044293848501ee48a2061ca090506030c3228035246d044629380cc81eb006477b409d8cf2045c31d405781ea) (ReplayFast.packedGroup 6 0x493c14987d6802311e4028400d8036184c00691eb22e2000c18885a0801b003c3098421001a00647b5918d237a02dc00881751fc90066007800d0842184c00c8f7b23e602dc7f8802301020a4c1cc84c110aa2324405868901522a440b882b506c2140413a881b0b9a1e448f1813d01b10066007861300060c440088019016e02ba00cc003025e184c378861100da498a008c00306220f7c3098327002609340108956801b108400d861322b23d748bc800312563f640ba800d00260594761808920a1003e00f8019002a003c008861323d644648f9802500c616b40568edd003a0542012c01107be0b2404791e2803f006c00c8015006100660128015001e004400c8421003e184c00d9106804b000c00a800f0022184c18880190842029400fc0150c26000c00888bf019e00dc3bd806a8033184c00f9135138e150c00c401f8c2601cc92a40198006184c12880732026033c89a4015801e00148888015117e46c200ac0050022121400a852707da212c433800f222200bc01b80cf2186009c0c54015800a003c1504005890a003c0088271002a00644768079083a10843d4880f115a0e2c4b7810d0d160d942de82b1000a062444288bc800b16f4407838b12de0e341b2852704e24ae43a288e10f8a0d5400180050776146a00cc0150a4e12140078011040a16fc00f838107f2043445488ad115e1fb423287a90d3a1e3c4c8849b07d225bc157841f083a0d8c1c680190212040409b888d25ba2a9406b840108061ed43dc879110e221bc3d787c514b21f440f58297048603342ca80250d661da41de87e706aa1d4416b871b066100963b786ad0f321f9a00fc5bf04e2121400882f1072e14a4474856910e2007c1f486f90aea212c01187a50552264200fc39711d2152443888e10fde21bc242856904e2004420e84210826007c01f89910f4a1ea43d18781101e22b44318023004e1004201896f0d16200c1c681dd0b3607ac35685f0803f09c400f880f100e223497e82a90d15007e138838b055e00b406b92dd11ca22b44cf868a803316fc021401584e2121400883ed1516212c42787a50fda264403c810d057a14041cb88e910e220842b480d6801f004400c801f04e2121417b801507da2a2c425884f0f4a1fb44c88079021a0af428083971042003c47440158032005400f82f7090a09c40088527019a03442ca8543004a134c47683e90df20ac4424884b25061e943f6840b080a2644086802309ea035c18a8396804b0bdc24282710022107c20e8421007222bc466810d0d16121c2de80410f4e1ea43e187dd101e0e2c4b782b1069e0d2c2a58745035e009447088e70efe06041018023004e21bc52c896d03e60114382832302fa042a022c3210266042a020d2bf036201e201cc2710f561e3c4c892bf00f20e2c15781b30a5e20840df887c803f263437880158082203c01c8015003e0c440088613111a00dc0a4883f2499010601c8015003e0c4400c80110c2647dc30682830342496402d801d14123c3201cc015003e0c4400c83df04e2121401c832f049a0084020880f12e647c44b39072808300443d4869d257e0b7c84b403980320bdc2428015003e0c4400886130082203c34e814905be017401c8f00808325cc771401f8006005400c80110c26007c013867f00b622b402091eb00720cd48f18677020647ca020c01106f203fc027852701ee478200fd0cd090a15a474e832f1412432c141842109a5005600f8003003601c4020801b00220de407f80148083000c00d80318c26456200fc01b0c26007c8b6816901ee095c01b852722fa008c1bc401f8032004423d84110022184c8be915d01f21e3c4b94019a322006c008801900b6028400f80310072453200fc003062206844c34019804600dc41f800300220f7c3098019235a0adc20884fc8033008c01b883f0006006c0088485003205a418881ca8033008c01b801d00061044511869f03421f9437891bb011e471200ac52701ee45b2007c87101ad002600491e68017006c0018311006500160d080328007059c0d081670012000c01a86130016006400784cb000a0c9c1268123141208dc50b804705ca0c340228082800b184c00c8167000a000c05b80090016003c22880370996015c8cb912106a2075c3d992150082482425d854d0b2a0242007c04b0c8e14cc00a80c50c76003c29a862106b606dc25082a3032e007a025c0b7009609340d38123141208dc50b863905460c340a182a680970c9c04f40198006173400180090032184c0b380b7006a012c31c814480971e1c00c401f85f6144400f84c312021bb200fc6c50e2100660b38009000602dc01a801f0c8e00641268123141208dc50b8047079a1bb4173804583e2038c02980d5023a24a200cc167000a007c323800b0c26000c05b8057004e0c9c00c401f8016184c0048167000a000c05b8057004e069c193800f003300dc910921d1dd61304213814f0d4d003e06280b7050e005429a835b00f612840db82fb05461444153823302f22412005c1670012001400180b700ae009c007882110b2002c3238533002a031400c853506b6128417d841b0812102c2a18339074d002e007801f000a057c005920e803f001402b80270016003c0af805b2489003e0ae80028017173400140098de2059c001800b0012093c0ef80a30f0e))) (q (ReplayFast.packedGroup 5 0x1e00580010f0e02dc05d85cd0c8e19dc309814b147a25c444183c904f6001c0788075001a04d42a1821b01821f84009842d025200442ca808b112a033439e84710cc202e41814007800e004e01a8156800f000451e800701aa002c0a583c902e6259430f83d300261e242a182390506072413d8787016e02ec2e680230116225401484bb08e21e5c45580a8802700040a5827b001603541e4817305ca086c4b880b70cee184c3f08587085a0324398872b0025002e05b80010f0e191c01a824d016202d411b8061095a002c1d14013816e00040a58a3d04f6058c06380d50026003444c8068802709ec17281c9070d003e0008613006a0f62006c0010f0e003410b8236801b0a8c00080350b820c2c00786470c82085c005800d1086004c2d183a303fe04c2009c5c1001e000410b88430c8e002c320863906660b9c1bf82a3037202ec39e80750b2a16ac2a180110c2600d4046808b1dc247bc8e482d123b50046212808a801f1e1c000400d8c3a157c076400b829a047a000c073006a000491d800b003600ea005c001006a071c0018311011900060b3800b00220004007802b0c8e0c4402640018022002c01b800d02ce000400984c10526008c3098311000643148e791cd013621ac13881d71ee61f1c88a40138002207400091d28017004c0b3801100b2132c147800b016e003429980e90c26137c1a880190de2192c41e401993aa007430a4013802200340008613016e004c8e791cd1ee609c441f91cb135a0c62009c001001a02dc008861300161bc441f921f24323e2c05992108023004400d80330622000c8fc40119262499a006c00d2386006c8a880fd0622003e0018058801b4674000c001001e003400d914c801b00040078011001a004c2e691aa802702dc7f184790916054c44a841b024e004c2a18a99049a001c82e80d10242014c03e8898801f0044000800d006a0064001800f062202dc2e687c7038200dc378925d248e44ec149801e801f0064001812f00220004006800f003602dc8b98fd90256039c26080130b9a05548b6801f86a21cba00cc00123dd0046000800f1f49000600c800f0002004400d8f568023006c00587728003006400780011ec6000c188848c80030064210800d001e00040108f7d003e004478b883f1eed0086007800d0032000421083df00060c4402d8327002609340108f37003e0564008883f12d1000621080010046009c0128311005a00bc4b486f1107e3c82017c42108f2249c37884b91f5d00b601180011efa3c5c41f81131eed00960018f3e8033108400680b7006e122c2e680192361007e14985da8033008c210848b074e) (q (ReplayFast.packedGroup 3 0x19dc0a2400380060004421824f000a046c0004003800a0c4400180010d52184c01a87870092045405d864700ca02b4003803d23b63dd48e480db1db1001e00280010cee0cd418880030c26001c0048f79002a47aa004c00700021e1c32380050622000c309811500920194056805f006a005c02d40078002001433b83350eb6184c08a800f0c16150c0248065015a1e1c323831100061aa421c8f73032a3b5a002c00102ee00043c38647000e004c3098005107a1bc491280151f61001607e86131efe47d400291d2800f00d4003800323be17340008787016e02ec00380030016002401a80170c8e12ec770813d23a5) (ReplayFast.packedGroup 0 0x1b0066000c05b80030b9a00140008613006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37783 : (runProg 6 (evenMask 217) (s37783,get4 s37783 0) p37783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h58 h66 h67 h82 h85 h89 h105 h115 h122 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s37783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,Z7139,(R u1 Z3 1)⟩,⟨Z777,Z5029,Z7735,Z777⟩,⟨Z1772,Z5714,Z1772,Z1772⟩,⟨(R u112 Z2435 112),(R (R Z6558 u58 58) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z281,Z3719,Z7255,Z281⟩,⟨(R Z1145 u85 85),Z5161,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1936,Z5962,Z1936,Z1936⟩,⟨Z2749,Z6746,Z2749,Z2749⟩⟩,⟨⟨Z472,Z4754,(R (R Z7395 u58 58) u122 122),Z472⟩,⟨Z1383,Z5291,Z1383,Z1383⟩,⟨(R u48 Z2050 48),Z6132,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3012 57),Z6861,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4943,Z7628,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5466,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z6318,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3321,(R Z6990 u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R (R Z7170 u58 58) u122 122),(R u1 Z100 1)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5056,(R (R Z7763 u58 58) u122 122),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1821,Z5764,Z1821,Z1821⟩,⟨(R u112 Z2475 112),Z6606,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z310,Z3795,Z7288,Z310⟩,⟨(R Z1195 u85 85),Z5198,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨Z2783,Z6770,Z2783,Z2783⟩⟩,⟨⟨Z501,Z4816,Z7447,Z501⟩,⟨(R u32 Z1414 32),Z5344,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6174,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R Z3078 u58 58),Z6899,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z665,Z4969,(R Z7652 u85 85),Z665⟩,⟨(R u96 Z1600 96),Z5537,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2328 105),Z6420,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3352,Z7022,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z163,Z3618,Z7198,Z163⟩,⟨(R Z1010 u18 18),Z5072,Z7803,(R Z1010 u18 18)⟩,⟨Z1854,Z5811,Z1854,Z1854⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6674,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3829,(R Z7337 u85 85),(R Z348 u67 67)⟩,⟨(R u96 Z1232 96),Z5237,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1996,Z6043,Z1996,Z1996⟩,⟨Z2823,Z6812,Z2823,Z2823⟩⟩,⟨⟨(R Z538 u9 9),Z4904,(R (R Z7483 u58 58) u122 122),(R Z538 u9 9)⟩,⟨(R u96 Z1456 96),Z5368,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2188 u122 122),Z6204,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3158,Z6922,Z3158,Z3158⟩⟩,⟨⟨Z697,Z4988,(R Z7680 u85 85),Z697⟩,⟨(R u96 Z1644 96),Z5584,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R Z6472 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,Z7055,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3660,(R (R (R Z7235 u58 58) u85 85) u122 122),(R u65 Z233 65)⟩,⟨(R u82 Z1031 82),Z5127,(R (R Z7843 u58 58) u122 122),(R u82 Z1031 82)⟩,⟨Z1899,Z5862,Z1899,Z1899⟩,⟨Z2672,Z6722,Z2672,Z2672⟩⟩,⟨⟨Z386,Z3873,Z7362,Z386⟩,⟨(R (R Z1333 u18 18) u58 58),Z5267,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2022,Z6088,Z2022,Z2022⟩,⟨Z2867,(R (R (R Z6836 u58 58) u89 89) u122 122),Z2867,Z2867⟩⟩,⟨⟨Z588,Z4927,Z7592,Z588⟩,⟨(R u32 Z1521 32),Z5405,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2229 105),Z6270,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R u125 Z3251 125),Z6969,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z740,Z5008,(R Z7706 u89 89),Z740⟩,⟨Z1723,Z5668,Z1723,Z1723⟩,⟨(R u48 Z2404 48),(R Z6514 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3451,(R Z7109 u85 85),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3519,Z7143,(R u1 Z36 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5033,Z7742,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5724,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z6564,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z288,Z3750,Z7263,Z288⟩,⟨Z1159,Z5173,Z1159,Z1159⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6752 u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z4767,(R (R Z7420 u58 58) u122 122),Z478⟩,⟨Z1396,Z5305,Z1396,Z1396⟩,⟨(R u112 Z2065 112),Z6140,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,Z6872,Z3032,Z3032⟩⟩,⟨⟨Z646,Z4947,(R (R Z7635 u85 85) u89 89),Z646⟩,⟨Z1572,Z5478,Z1572,Z1572⟩,⟨(R u112 Z2279 112),Z6336,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,(R (R Z6998 u58 58) u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,Z7180,(R u1 Z104 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z5060,Z7771,(R (R Z959 u17 17) u51 51)⟩,⟨Z1832,Z5775,Z1832,Z1832⟩,⟨(R u112 Z2479 112),Z6614,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3811,Z7305,(R Z323 u5 5)⟩,⟨Z1199,Z5205,Z1199,Z1199⟩,⟨Z1970,Z6016,Z1970,Z1970⟩,⟨Z2787,Z6775,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u66 66),Z4838,Z7453,(R Z509 u66 66)⟩,⟨(R u32 Z1426 32),Z5353,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2151,Z6184,Z2151,Z2151⟩,⟨(R Z3104 u122 122),(R Z6905 u85 85),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z669,Z4973,(R (R (R Z7657 u58 58) u85 85) u122 122),Z669⟩,⟨(R u96 Z1604 96),Z5550,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2334 105),Z6434,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3378,(R (R Z7028 u58 58) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z185,Z3633,(R Z7216 u89 89),Z185⟩,⟨(R u82 Z1016 82),Z5080,Z7808,(R u82 Z1016 82)⟩,⟨Z1860,Z5816,Z1860,Z1860⟩,⟨Z2628,(R (R Z6689 u58 58) u122 122),Z2628,Z2628⟩⟩,⟨⟨Z353,Z3833,(R Z7345 u89 89),Z353⟩,⟨(R u96 Z1241 96),Z5249,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,(R Z6054 u85 85),Z2007,Z2007⟩,⟨Z2833,(R Z6819 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z544,Z4909,(R Z7569 u85 85),Z544⟩,⟨Z1471,Z5377,Z1471,Z1471⟩,⟨Z2208,(R (R Z6222 u58 58) u122 122),Z2208,Z2208⟩,⟨(R Z3184 u58 58),Z6933,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z714,Z4994,(R Z7688 u89 89),Z714⟩,⟨(R u96 Z1648 96),Z5610,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R Z6480 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3425,Z7059,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z258,Z3666,(R Z7240 u89 89),Z258⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5138,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1919 u97 97),Z5868,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2676 u115 115),(R (R Z6728 u58 58) u122 122),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z403,Z3877,(R (R Z7367 u58 58) u122 122),Z403⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨Z2026,Z6102,Z2026,Z2026⟩,⟨Z2888,Z6844,Z2888,Z2888⟩⟩,⟨⟨Z600,Z4931,(R (R Z7602 u58 58) u122 122),Z600⟩,⟨(R u32 Z1531 32),Z5414,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2235,Z6280,Z2235,Z2235⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6974 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z744,Z5012,(R Z7710 u89 89),Z744⟩,⟨(R (R Z1735 u33 33) u50 50),Z5681,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R (R Z6524 u58 58) u89 89) u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,(R Z7118 u89 89),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3525,Z7150,(R u1 Z42 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5042,Z7746,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5745,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2462 48),Z6580,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3759,Z7270,(R Z295 u66 66)⟩,⟨Z1163,Z5186,Z1163,Z1163⟩,⟨Z1954,(R Z5986 u89 89),Z1954,Z1954⟩,⟨Z2770,Z6758,Z2770,Z2770⟩⟩,⟨⟨Z486,Z4774,(R (R (R Z7431 u58 58) u85 85) u122 122),Z486⟩,⟨Z1406,Z5310,Z1406,Z1406⟩,⟨(R u112 Z2074 112),Z6152,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3047 u115 115) u121 121),Z6879,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z651,Z4951,(R (R (R (R Z7640 u58 58) u85 85) u89 89) u122 122),Z651⟩,⟨(R u32 Z1576 32),Z5499,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),(R Z6402 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,Z7004,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z153,Z3583,Z7189,Z153⟩,⟨(R (R Z983 u67 67) u81 81),Z5064,Z7783,(R (R Z983 u67 67) u81 81)⟩,⟨Z1845,Z5785,Z1845,Z1845⟩,⟨(R u112 Z2483 112),Z6622,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z330,Z3820,Z7323,Z330⟩,⟨(R u32 Z1210 32),Z5214,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1976,Z6024,Z1976,Z1976⟩,⟨Z2807,Z6783,Z2807,Z2807⟩⟩,⟨⟨Z517,Z4860,Z7459,Z517⟩,⟨Z1437,Z5358,Z1437,Z1437⟩,⟨(R (R Z2161 u41 41) u58 58),(R Z6190 u89 89),(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R u125 Z3147 125),Z6909,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z679,Z4977,(R (R (R Z7664 u58 58) u85 85) u122 122),Z679⟩,⟨(R u96 Z1608 96),Z5562,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,(R (R Z6451 u85 85) u89 89),Z2348,Z2348⟩,⟨Z3388,(R (R Z7034 u58 58) u122 122),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3642,Z7222,(R (R Z189 u66 66) u67 67)⟩,⟨Z1021,Z5097,Z7813,Z1021⟩,⟨Z1868,Z5834,Z1868,Z1868⟩,⟨Z2648,Z6696,Z2648,Z2648⟩⟩,⟨⟨Z359,Z3859,(R (R (R Z7350 u58 58) u89 89) u122 122),Z359⟩,⟨(R u96 Z1247 96),Z5259,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,(R Z6060 u89 89),Z2014,Z2014⟩,⟨(R Z2838 u115 115),(R Z6825 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z559 u67 67),Z4913,(R (R (R Z7575 u58 58) u85 85) u122 122),(R Z559 u67 67)⟩,⟨Z1483,Z5386,Z1483,Z1483⟩,⟨(R u105 Z2217 105),Z6236,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3228,Z6940,Z3228,Z3228⟩⟩,⟨⟨Z721,Z4999,(R Z7693 u89 89),Z721⟩,⟨(R u96 Z1652 96),Z5628,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),(R Z6488 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3434,(R (R Z7079 u58 58) u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z265,Z3675,(R (R (R Z7245 u58 58) u89 89) u122 122),Z265⟩,⟨Z1105,Z5144,Z1105,Z1105⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6733,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,Z7375,(R u65 Z437 65)⟩,⟨Z1370,Z5277,Z1370,Z1370⟩,⟨(R u48 Z2032 48),Z6110,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 (R u49 Z2908 49) 57),Z6850,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z616,Z4935,Z7618,Z616⟩,⟨(R u32 Z1535 32),Z5423,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),Z6288,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6980 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z748,Z5016,(R Z7721 u89 89),Z748⟩,⟨Z1750,Z5702,Z1750,Z1750⟩,⟨Z2427,Z6540,Z2427,Z2427⟩,⟨Z3467,(R Z7123 u89 89),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3531,Z7161,(R u1 Z90 1)⟩,⟨(R u82 Z927 82),Z5051,Z7757,(R u82 Z927 82)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5753,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2471 48),Z6588,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z300,Z3763,Z7283,Z300⟩,⟨Z1181,Z5194,Z1181,Z1181⟩,⟨Z1958,Z5996,Z1958,Z1958⟩,⟨Z2775,Z6764,Z2775,Z2775⟩⟩,⟨⟨Z492,Z4787,(R Z7439 u89 89),Z492⟩,⟨(R Z1410 u89 89),Z5327,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u105 Z2116 105),(R (R Z6160 u58 58) u122 122),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3052,Z6891,Z3052,Z3052⟩⟩,⟨⟨Z656,Z4958,(R Z7647 u85 85),Z656⟩,⟨(R u32 Z1580 32),Z5506,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2318 u41 41) u61 61),Z6412,(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3338,Z7010,Z3338,Z3338⟩⟩⟩,⟨⟨⟨Z159,Z3614,Z7193,Z159⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5068,Z7789,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1850,Z5794,Z1850,Z1850⟩,⟨(R u113 Z2507 113),Z6660,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z341,Z3825,Z7330,Z341⟩,⟨(R u32 Z1218 32),Z5225,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1989,Z6035,Z1989,Z1989⟩,⟨Z2816,Z6791,Z2816,Z2816⟩⟩,⟨⟨Z531,Z4898,(R (R Z7476 u58 58) u122 122),Z531⟩,⟨(R u96 Z1446 96),Z5363,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2167 105),Z6196,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R (R Z6914 u58 58) u122 122),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨Z692,Z4982,(R (R (R Z7675 u58 58) u85 85) u122 122),Z692⟩,⟨(R u32 Z1629 32),Z5577,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),(R Z6460 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,Z7045,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3651,(R Z7228 u85 85),(R u65 Z221 65)⟩,⟨Z1025,Z5105,Z7835,Z1025⟩,⟨Z1873,Z5852,Z1873,Z1873⟩,⟨(R (R Z2652 u50 50) u51 51),Z6715,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3863,Z7356,Z379⟩,⟨(R (R Z1275 u9 9) u17 17),Z5263,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2018,Z6078,Z2018,Z2018⟩,⟨Z2862,(R Z6830 u89 89),Z2862,Z2862⟩⟩,⟨⟨(R Z564 u67 67),Z4923,(R Z7583 u89 89),(R Z564 u67 67)⟩,⟨(R u125 Z1508 125),Z5394,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2224,(R Z6252 u89 89),Z2224,Z2224⟩,⟨Z3236,Z6961,Z3236,Z3236⟩⟩,⟨⟨Z736,Z5003,(R Z7699 u89 89),Z736⟩,⟨(R u96 Z1656 96),Z5659,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),(R Z6502 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3443,(R (R Z7104 u58 58) u122 122),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3708,Z7251,(R Z272 u5 5)⟩,⟨(R u82 Z1134 82),Z5152,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1930,Z5946,Z1930,Z1930⟩,⟨(R u113 Z2719 113),Z6738,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4739,Z7388,(R u105 (R u65 Z450 65) 105)⟩,⟨Z1376,Z5284,Z1376,Z1376⟩,⟨(R u48 Z2044 48),(R Z6122 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,Z6854,Z3005,Z3005⟩⟩,⟨⟨Z622,Z4939,Z7623,Z622⟩,⟨(R u96 Z1549 96),Z5453,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z6310,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3317,(R Z6986 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z772,Z5020,(R (R (R Z7727 u58 58) u89 89) u122 122),Z772⟩,⟨(R (R Z1762 u66 66) u97 97),Z5708,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2431 112),Z6548,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3503,Z7133,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3514,Z7140,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5030,Z7736,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1774,Z5720,Z1774,Z1774⟩,⟨(R u112 Z2436 112),(R (R Z6559 u58 58) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z282,Z3733,Z7257,Z282⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨Z1941,Z5964,Z1941,Z1941⟩,⟨Z2750,Z6748,Z2750,Z2750⟩⟩,⟨⟨Z473,Z4757,Z7413,Z473⟩,⟨Z1385,Z5298,Z1385,Z1385⟩,⟨(R u112 Z2058 112),Z6134,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4944,(R (R Z7630 u58 58) u122 122),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5473,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),Z6326,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3322,Z6992,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,Z7175,(R u1 Z101 1)⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5057,Z7764,(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1822,Z5765,Z1822,Z1822⟩,⟨(R u112 Z2476 112),Z6608,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z317,Z3799,(R (R Z7290 u58 58) u122 122),Z317⟩,⟨(R Z1196 u85 85),Z5199,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1967,Z6010,Z1967,Z1967⟩,⟨Z2784,Z6771,Z2784,Z2784⟩⟩,⟨⟨Z504,Z4817,Z7449,Z504⟩,⟨(R u32 Z1419 32),Z5345,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6175,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R Z3099 u122 122),Z6901,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z666,Z4970,(R Z7654 u85 85),Z666⟩,⟨(R u96 Z1601 96),Z5543,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 Z2329 125),Z6428,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3372,Z7023,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z164,Z3619,(R (R Z7199 u58 58) u122 122),Z164⟩,⟨(R Z1012 u18 18),Z5074,Z7804,(R Z1012 u18 18)⟩,⟨Z1856,Z5813,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3830,(R (R (R Z7340 u58 58) u85 85) u122 122),(R Z349 u67 67)⟩,⟨(R u96 Z1235 96),Z5239,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2002,Z6044,Z2002,Z2002⟩,⟨Z2827,Z6813,Z2827,Z2827⟩⟩,⟨⟨Z539,Z4905,Z7484,Z539⟩,⟨(R u96 Z1457 96),Z5374,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R (R Z3180 u58 58) u61 61),Z6923,(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z702,Z4991,(R (R (R Z7682 u58 58) u85 85) u122 122),Z702⟩,⟨(R u96 Z1645 96),Z5585,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R Z6474 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3417,(R Z7056 u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3661,(R Z7236 u85 85),(R u65 Z238 65)⟩,⟨Z1040,Z5128,Z7844,Z1040⟩,⟨Z1901,Z5863,Z1901,Z1901⟩,⟨Z2673,Z6723,Z2673,Z2673⟩⟩,⟨⟨Z391,Z3874,Z7364,Z391⟩,⟨(R u82 Z1347 82),Z5268,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2023,(R (R Z6090 u58 58) u122 122),Z2023,Z2023⟩,⟨Z2869,(R Z6837 u89 89),Z2869,Z2869⟩⟩,⟨⟨Z590,Z4928,Z7593,Z590⟩,⟨(R u32 Z1522 32),Z5408,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2230 105),Z6271,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3255,(R (R Z6971 u85 85) u89 89),Z3255,Z3255⟩⟩,⟨⟨Z741,Z5009,(R Z7707 u89 89),Z741⟩,⟨Z1725,Z5669,Z1725,Z1725⟩,⟨(R u48 Z2405 48),(R Z6518 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,(R Z7112 u85 85),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3521,Z7146,(R u1 Z37 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5034,Z7743,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5727,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6570,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z289,Z3755,Z7266,Z289⟩,⟨Z1160,Z5183,Z1160,Z1160⟩,⟨Z1950,Z5980,Z1950,Z1950⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6753 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z480 u9 9),Z4769,Z7421,(R Z480 u9 9)⟩,⟨Z1403,Z5306,Z1403,Z1403⟩,⟨(R u112 Z2067 112),Z6146,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R (R Z6875 u58 58) u122 122),Z3035,Z3035⟩⟩,⟨⟨Z647,Z4948,(R (R Z7637 u85 85) u89 89),Z647⟩,⟨(R u32 Z1573 32),Z5480,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),(R (R Z6338 u58 58) u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z6999,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z7182,Z141⟩,⟨(R (R Z960 u17 17) u51 51),Z5061,Z7772,(R (R Z960 u17 17) u51 51)⟩,⟨Z1834,Z5776,Z1834,Z1834⟩,⟨(R u112 Z2480 112),Z6616,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3813,(R Z7320 u85 85),(R Z326 u5 5)⟩,⟨(R Z1200 u85 85),Z5211,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1971,(R (R Z6018 u58 58) u122 122),Z1971,Z1971⟩,⟨Z2795,(R (R Z6776 u58 58) u122 122),Z2795,Z2795⟩⟩,⟨⟨(R Z510 u66 66),Z4848,Z7455,(R Z510 u66 66)⟩,⟨(R u32 Z1430 32),Z5355,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2154,(R Z6186 u85 85),Z2154,Z2154⟩,⟨(R u125 Z3134 125),(R Z6906 u89 89),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z670,Z4974,(R Z7661 u85 85),Z670⟩,⟨(R u96 Z1605 96),Z5551,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u125 (R u105 Z2338 105) 125),Z6436,(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3380,Z7029,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z186,Z3635,Z7217,Z186⟩,⟨(R u82 Z1017 82),Z5091,(R (R Z7809 u58 58) u122 122),(R u82 Z1017 82)⟩,⟨Z1863,Z5828,Z1863,Z1863⟩,⟨Z2645,(R (R Z6690 u58 58) u122 122),Z2645,Z2645⟩⟩,⟨⟨Z354,Z3854,(R Z7347 u89 89),Z354⟩,⟨(R u96 Z1242 96),Z5253,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,(R Z6056 u85 85),Z2009,Z2009⟩,⟨(R Z2834 u115 115),(R Z6820 u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z545,Z4910,(R Z7570 u85 85),Z545⟩,⟨Z1474,Z5379,Z1474,Z1474⟩,⟨Z2209,(R (R Z6224 u58 58) u122 122),Z2209,Z2209⟩,⟨(R u125 Z3192 125),(R Z6935 u89 89),(R u125 Z3192 125),(R u125 Z3192 125)⟩⟩,⟨⟨Z715,Z4995,(R Z7689 u89 89),Z715⟩,⟨(R u96 Z1649 96),Z5611,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z6482 u58 58) u85 85) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3427,Z7063,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z261,Z3668,(R Z7242 u89 89),Z261⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5140,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1920 u97 97),Z5869,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2677 u115 115),Z6729,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z404,Z3878,Z7372,Z404⟩,⟨Z1362,Z5272,Z1362,Z1362⟩,⟨Z2027,Z6104,Z2027,Z2027⟩,⟨Z2890,(R (R Z6845 u58 58) u122 122),Z2890,Z2890⟩⟩,⟨⟨Z612,Z4932,Z7608,Z612⟩,⟨(R u32 Z1532 32),Z5416,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2240,(R (R Z6282 u58 58) u122 122),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6977 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z745,Z5013,(R Z7718 u89 89),Z745⟩,⟨(R (R Z1736 u33 33) u50 50),Z5686,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6534,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3458,(R Z7119 u89 89),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3527,Z7158,(R u1 Z44 1)⟩,⟨(R u82 Z920 82),Z5044,Z7754,(R u82 Z920 82)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5746,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2463 48),Z6582,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3760,Z7279,(R Z296 u66 66)⟩,⟨Z1164,Z5189,Z1164,Z1164⟩,⟨Z1955,Z5990,Z1955,Z1955⟩,⟨Z2771,Z6760,Z2771,Z2771⟩⟩,⟨⟨Z488,Z4775,(R Z7432 u85 85),Z488⟩,⟨(R Z1407 u89 89),Z5312,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2076 112),Z6154,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3048 u121 121),(R (R Z6881 u58 58) u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z652,Z4952,(R (R Z7641 u85 85) u89 89),Z652⟩,⟨(R u32 Z1577 32),Z5501,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),(R Z6404 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,Z7005,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z154,Z3589,(R Z7190 u85 85),Z154⟩,⟨(R (R Z984 u81 81) u115 115),Z5065,(R (R Z7784 u58 58) u122 122),(R (R Z984 u81 81) u115 115)⟩,⟨Z1846,Z5787,Z1846,Z1846⟩,⟨(R u112 Z2484 112),Z6624,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z335,Z3821,Z7327,Z335⟩,⟨(R u32 Z1212 32),Z5217,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R (R Z2808 u51 51) u53 53),Z6784,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z518,Z4868,(R (R Z7465 u58 58) u122 122),Z518⟩,⟨(R u96 Z1440 96),Z5359,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2162 u58 58),(R Z6191 u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u125 Z3151 125),Z6911,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z680,Z4978,(R Z7665 u85 85),Z680⟩,⟨Z1624,Z5563,Z1624,Z1624⟩,⟨(R u48 Z2349 48),(R Z6454 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3390,(R Z7042 u89 89),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3644,(R (R Z7224 u58 58) u122 122),(R (R Z190 u66 66) u67 67)⟩,⟨Z1022,Z5100,(R (R Z7815 u58 58) u122 122),Z1022⟩,⟨Z1869,Z5836,Z1869,Z1869⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6702 u58 58) u122 122),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z360,Z3860,(R Z7351 u89 89),Z360⟩,⟨Z1255,Z5260,Z1255,Z1255⟩,⟨Z2015,Z6062,Z2015,Z2015⟩,⟨(R Z2839 u115 115),(R (R (R Z6826 u58 58) u85 85) u122 122),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z560 u67 67),Z4916,(R Z7576 u85 85),(R Z560 u67 67)⟩,⟨(R Z1488 u61 61),Z5389,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u105 Z2218 105),Z6242,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3232 u61 61),(R (R Z6943 u58 58) u122 122),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z723,Z5000,(R (R (R Z7694 u58 58) u89 89) u122 122),Z723⟩,⟨(R u96 Z1653 96),Z5649,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),(R Z6494 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3436,(R Z7096 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z267,Z3677,(R Z7246 u89 89),Z267⟩,⟨(R Z1116 u18 18),Z5145,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1925,Z5883,Z1925,Z1925⟩,⟨(R u125 (R u113 Z2712 113) 125),Z6735,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z3885,Z7384,(R u105 (R u65 Z441 65) 105)⟩,⟨Z1372,Z5280,Z1372,Z1372⟩,⟨(R u48 Z2038 48),Z6112,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u61 61),Z6851,(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u61 61),(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u61 61)⟩⟩,⟨⟨Z617,Z4936,Z7619,Z617⟩,⟨(R u96 Z1546 96),Z5427,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2248 48),Z6298,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6982 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z749,Z5017,(R Z7723 u89 89),Z749⟩,⟨Z1752,Z5704,Z1752,Z1752⟩,⟨(R u112 Z2428 112),Z6545,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3498,(R Z7124 u89 89),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3533,Z7163,(R u1 Z91 1)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5053,Z7759,(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1818,Z5757,Z1818,Z1818⟩,⟨(R u112 Z2472 112),(R (R Z6590 u58 58) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z306,Z3764,(R (R Z7284 u58 58) u122 122),Z306⟩,⟨Z1191,Z5195,Z1191,Z1191⟩,⟨Z1959,Z5998,Z1959,Z1959⟩,⟨Z2776,Z6766,Z2776,Z2776⟩⟩,⟨⟨Z495,Z4804,(R Z7440 u89 89),Z495⟩,⟨Z1411,Z5328,Z1411,Z1411⟩,⟨(R u105 Z2122 105),Z6162,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R Z3073 u58 58),Z6892,(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z657,Z4966,(R Z7648 u85 85),Z657⟩,⟨(R u32 Z1581 32),Z5508,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2320 u41 41) u61 61),Z6414,(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,⟨Z3339,Z7012,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z160,Z3615,Z7194,Z160⟩,⟨Z989,Z5069,(R (R Z7791 u58 58) u122 122),Z989⟩,⟨Z1851,Z5807,Z1851,Z1851⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R Z6662 u58 58) u122 122),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨Z342,Z3826,(R Z7333 u85 85),Z342⟩,⟨(R u32 Z1219 32),Z5227,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1990,Z6036,Z1990,Z1990⟩,⟨Z2817,(R Z6807 u89 89),Z2817,Z2817⟩⟩,⟨⟨(R Z533 u9 9),Z4900,Z7477,(R Z533 u9 9)⟩,⟨(R u96 Z1450 96),Z5365,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2169 105),Z6198,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u125 Z3155 125),Z6915,(R u125 Z3155 125),(R u125 Z3155 125)⟩⟩,⟨⟨Z693,Z4983,(R Z7676 u85 85),Z693⟩,⟨(R u32 Z1635 32),Z5581,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2359 48),(R Z6462 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,Z7047,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3654,(R Z7230 u85 85),(R u65 Z225 65)⟩,⟨(R u82 Z1028 82),Z5107,(R (R Z7837 u58 58) u122 122),(R u82 Z1028 82)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5857,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2669,(R Z6719 u85 85),Z2669,Z2669⟩⟩,⟨⟨Z380,Z3864,Z7358,Z380⟩,⟨Z1307,Z5264,Z1307,Z1307⟩,⟨Z2019,Z6080,Z2019,Z2019⟩,⟨Z2864,(R Z6831 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z565,Z4924,(R (R (R Z7585 u58 58) u89 89) u122 122),Z565⟩,⟨(R (R Z1513 u85 85) u89 89),Z5397,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u105 Z2226 105),Z6256,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u125 Z3248 125),Z6965,(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨Z737,Z5004,(R Z7700 u89 89),Z737⟩,⟨(R u96 Z1657 96),Z5665,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,(R Z6504 u89 89),Z2401,Z2401⟩,⟨Z3445,Z7105,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z275,Z3710,Z7252,Z275⟩,⟨(R u82 Z1138 82),Z5154,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1931,Z5954,Z1931,Z1931⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6739,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z459,Z4742,(R (R Z7389 u58 58) u122 122),Z459⟩,⟨Z1377,Z5287,Z1377,Z1377⟩,⟨(R u48 Z2045 48),(R Z6124 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,Z6858,Z3006,Z3006⟩⟩,⟨⟨Z628,Z4940,(R (R Z7624 u58 58) u122 122),Z628⟩,⟨(R u96 Z1556 96),Z5454,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),Z6311,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3318,(R Z6987 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z773,Z5021,(R Z7728 u89 89),Z773⟩,⟨(R (R Z1763 u66 66) u97 97),Z5710,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2432 112),Z6552,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3505,(R (R Z7134 u58 58) u122 122),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3515,Z7141,(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5031,Z7737,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5721,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R (R Z6560 u58 58) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z283,Z3735,Z7261,Z283⟩,⟨Z1149,Z5164,Z1149,Z1149⟩,⟨Z1943,Z5966,Z1943,Z1943⟩,⟨Z2754,Z6749,Z2754,Z2754⟩⟩,⟨⟨Z475,Z4760,Z7417,Z475⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨(R u112 Z2061 112),Z6136,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3024 u51 51),Z6870,(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4945,(R (R Z7633 u85 85) u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5476,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z6328,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,Z6993,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,(R Z7177 u89 89),(R u1 Z102 1)⟩,⟨Z936,Z5058,(R (R Z7766 u58 58) u122 122),Z936⟩,⟨Z1824,Z5767,Z1824,Z1824⟩,⟨(R u112 Z2477 112),Z6610,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z320,Z3800,(R Z7296 u89 89),Z320⟩,⟨(R Z1197 u85 85),Z5201,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1968,Z6012,Z1968,Z1968⟩,⟨Z2785,Z6773,Z2785,Z2785⟩⟩,⟨⟨(R Z506 u66 66),Z4818,(R (R Z7450 u58 58) u122 122),(R Z506 u66 66)⟩,⟨(R u32 Z1420 32),Z5346,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6176,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R Z3101 u122 122),Z6902,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z667,Z4971,(R Z7655 u85 85),Z667⟩,⟨(R u96 Z1602 96),Z5544,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u105 Z2332 105),Z6430,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3375,(R (R Z7024 u58 58) u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z165,Z3620,Z7200,Z165⟩,⟨Z1014,Z5077,(R (R Z7805 u58 58) u122 122),Z1014⟩,⟨Z1857,Z5814,Z1857,Z1857⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (R Z6680 u58 58) u122 122),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3831,(R Z7343 u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1236 96),Z5247,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,Z6050,Z2004,Z2004⟩,⟨Z2828,(R (R Z6815 u58 58) u122 122),Z2828,Z2828⟩⟩,⟨⟨Z541,Z4907,(R (R Z7486 u58 58) u122 122),Z541⟩,⟨(R u96 Z1458 96),Z5375,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨(R (R Z3181 u58 58) u61 61),Z6928,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z704,Z4992,(R Z7683 u85 85),Z704⟩,⟨(R u96 Z1646 96),Z5586,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R Z6476 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3422,(R Z7057 u89 89),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3663,(R Z7238 u89 89),(R Z244 u85 85)⟩,⟨Z1044,Z5133,(R (R Z7846 u58 58) u122 122),Z1044⟩,⟨Z1906,Z5864,Z1906,Z1906⟩,⟨Z2674,Z6725,Z2674,Z2674⟩⟩,⟨⟨Z392,Z3875,Z7365,Z392⟩,⟨(R u82 Z1350 82),Z5269,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2024,(R (R Z6092 u58 58) u122 122),Z2024,Z2024⟩,⟨Z2876,Z6839,Z2876,Z2876⟩⟩,⟨⟨Z591,Z4929,(R (R Z7594 u58 58) u122 122),Z591⟩,⟨(R u32 Z1523 32),Z5409,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2231 105),Z6272,(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3262,(R Z6972 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z742,Z5010,(R Z7708 u89 89),Z742⟩,⟨(R (R Z1733 u33 33) u50 50),Z5671,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6520 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3454,(R Z7113 u85 85),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3522,Z7147,(R u1 Z39 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5035,Z7744,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5743,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6572,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z293,Z3756,Z7268,Z293⟩,⟨Z1161,Z5184,Z1161,Z1161⟩,⟨Z1951,(R Z5982 u85 85),Z1951,Z1951⟩,⟨(R (R Z2759 u50 50) u53 53),Z6754,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z483 u9 9),Z4770,(R Z7425 u85 85),(R Z483 u9 9)⟩,⟨Z1404,Z5307,Z1404,Z1404⟩,⟨(R u112 Z2071 112),Z6148,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,Z6876,Z3044,Z3044⟩⟩,⟨⟨Z648,Z4949,(R (R Z7638 u85 85) u89 89),Z648⟩,⟨(R u32 Z1574 32),Z5484,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),(R (R Z6340 u58 58) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,Z7001,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z148,Z3572,(R (R Z7185 u58 58) u122 122),Z148⟩,⟨(R (R Z962 u17 17) u51 51),Z5062,(R (R Z7773 u58 58) u122 122),(R (R Z962 u17 17) u51 51)⟩,⟨Z1843,Z5779,Z1843,Z1843⟩,⟨(R u112 Z2481 112),(R (R Z6618 u58 58) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z328,Z3816,(R Z7321 u89 89),Z328⟩,⟨(R u32 Z1203 32),Z5212,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1972,(R (R Z6020 u58 58) u122 122),Z1972,Z1972⟩,⟨Z2796,Z6777,Z2796,Z2796⟩⟩,⟨⟨(R Z511 u66 66),Z4854,Z7457,(R Z511 u66 66)⟩,⟨(R u32 Z1431 32),Z5356,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2158 u41 41),(R Z6187 u85 85),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u125 Z3145 125),Z6907,(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z671,Z4975,(R Z7662 u85 85),Z671⟩,⟨(R u96 Z1606 96),Z5555,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u105 Z2339 105),(R (R Z6440 u58 58) u122 122),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3384,(R (R Z7031 u58 58) u122 122),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z187,Z3639,Z7219,Z187⟩,⟨(R u82 Z1018 82),Z5092,Z7810,(R u82 Z1018 82)⟩,⟨Z1865,Z5832,Z1865,Z1865⟩,⟨Z2646,(R (R Z6692 u58 58) u122 122),Z2646,Z2646⟩⟩,⟨⟨Z356,Z3857,(R Z7348 u89 89),Z356⟩,⟨(R u96 Z1244 96),Z5257,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,(R Z6058 u89 89),Z2010,Z2010⟩,⟨(R Z2835 u115 115),(R Z6821 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z548,Z4911,(R Z7572 u85 85),Z548⟩,⟨Z1477,Z5380,Z1477,Z1477⟩,⟨(R Z2210 u41 41),Z6226,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R Z3210 u122 122),Z6936,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z719,Z4996,(R Z7691 u89 89),Z719⟩,⟨(R u96 Z1650 96),Z5612,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6484 u58 58) u85 85) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3428,Z7064,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z262,Z3670,(R Z7243 u89 89),Z262⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5142,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1922 u97 97),Z5870,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2678 u115 115),Z6731,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z405,Z3879,Z7373,Z405⟩,⟨Z1363,Z5274,Z1363,Z1363⟩,⟨Z2028,Z6106,Z2028,Z2028⟩,⟨Z2891,Z6846,Z2891,Z2891⟩⟩,⟨⟨Z613,Z4933,(R (R Z7609 u58 58) u122 122),Z613⟩,⟨(R u32 Z1533 32),Z5417,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,(R (R Z6284 u58 58) u122 122),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6978 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z746,Z5014,(R Z7719 u89 89),Z746⟩,⟨(R (R Z1737 u33 33) u50 50),Z5692,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6536,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,(R Z7120 u89 89),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3528,Z7159,(R Z61 u18 18)⟩,⟨(R u82 Z922 82),Z5046,Z7755,(R u82 Z922 82)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5749,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2465 48),Z6584,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3761,(R (R Z7280 u58 58) u122 122),(R Z298 u66 66)⟩,⟨Z1167,Z5192,Z1167,Z1167⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨Z2772,(R (R Z6761 u58 58) u122 122),Z2772,Z2772⟩⟩,⟨⟨Z489,Z4776,(R Z7434 u89 89),Z489⟩,⟨(R Z1408 u89 89),Z5317,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2110 105),Z6156,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R (R Z3049 u115 115) u121 121),Z6884,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z653,Z4956,(R Z7644 u85 85),Z653⟩,⟨(R u32 Z1578 32),Z5503,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,(R Z6406 u89 89),Z2295,Z2295⟩,⟨Z3335,(R (R Z7006 u58 58) u122 122),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z155,Z3591,(R Z7191 u89 89),Z155⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5066,Z7787,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1847,Z5788,Z1847,Z1847⟩,⟨(R u112 Z2485 112),Z6656,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z3823,Z7328,Z336⟩,⟨(R u32 Z1215 32),Z5223,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1978,Z6032,Z1978,Z1978⟩,⟨(R (R Z2810 u51 51) u53 53),Z6787,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z4875,Z7474,Z519⟩,⟨(R u96 Z1444 96),Z5360,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2164 105),(R Z6192 u89 89),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z6912,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z681,Z4979,(R Z7673 u85 85),Z681⟩,⟨(R u32 Z1627 32),Z5564,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),(R Z6456 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,Z7043,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3645,Z7225,(R (R Z191 u66 66) u67 67)⟩,⟨Z1023,Z5101,Z7833,Z1023⟩,⟨Z1870,Z5837,Z1870,Z1870⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6704 u58 58) u122 122),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z377,Z3861,Z7353,Z377⟩,⟨(R u57 Z1258 57),Z5261,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2016,Z6064,Z2016,Z2016⟩,⟨Z2840,(R Z6827 u85 85),Z2840,Z2840⟩⟩,⟨⟨(R Z562 u67 67),Z4921,(R Z7578 u89 89),(R Z562 u67 67)⟩,⟨(R Z1489 u61 61),Z5390,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u105 Z2219 105),(R Z6246 u85 85),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R Z3234 u61 61),(R Z6959 u85 85),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z724,Z5001,(R Z7695 u89 89),Z724⟩,⟨(R u96 Z1654 96),Z5652,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),(R Z6498 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3437,Z7097,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3680,Z7248,(R Z269 u5 5)⟩,⟨(R Z1121 u18 18),Z5146,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1927,Z5903,Z1927,Z1927⟩,⟨(R u113 Z2713 113),(R Z6736 u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3886,(R (R Z7385 u58 58) u122 122),(R u65 Z443 65)⟩,⟨Z1374,Z5281,Z1374,Z1374⟩,⟨(R u48 Z2039 48),Z6118,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,Z6852,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4937,(R (R Z7620 u58 58) u122 122),Z618⟩,⟨(R u96 Z1547 96),Z5429,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2249 48),(R Z6304 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6983 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z766,Z5018,(R (R (R Z7724 u58 58) u89 89) u122 122),Z766⟩,⟨(R (R Z1760 u66 66) u97 97),Z5706,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),Z6546,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,(R (R (R Z7125 u58 58) u89 89) u122 122),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3536,(R (R Z7164 u58 58) u122 122),(R u1 Z92 1)⟩,⟨(R u82 (R Z931 u81 81) 82),Z5054,(R (R Z7760 u58 58) u122 122),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1819,Z5759,Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R (R Z6592 u58 58) u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z308,Z3793,Z7285,Z308⟩,⟨Z1192,Z5196,Z1192,Z1192⟩,⟨Z1960,Z6000,Z1960,Z1960⟩,⟨Z2777,(R Z6768 u89 89),Z2777,Z2777⟩⟩,⟨⟨Z497,Z4812,(R (R (R Z7441 u58 58) u89 89) u122 122),Z497⟩,⟨(R Z1412 u89 89),Z5337,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6164,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3075 u58 58),Z6893,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z658,Z4967,(R (R (R Z7649 u58 58) u85 85) u122 122),Z658⟩,⟨(R u32 Z1582 32),Z5524,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 Z2326 105),Z6416,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3341,(R (R Z7013 u58 58) u122 122),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z161,Z3616,Z7196,Z161⟩,⟨Z997,Z5070,Z7792,Z997⟩,⟨Z1852,Z5809,Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R (R Z6664 u58 58) u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z346,Z3827,(R Z7334 u85 85),Z346⟩,⟨(R u32 Z1221 32),Z5230,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1991,Z6040,Z1991,Z1991⟩,⟨Z2821,Z6808,Z2821,Z2821⟩⟩,⟨⟨(R Z534 u9 9),Z4901,(R (R Z7480 u58 58) u122 122),(R Z534 u9 9)⟩,⟨(R u96 Z1451 96),Z5366,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2171 105),Z6200,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z6920 u85 85),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z694,Z4985,(R Z7678 u85 85),Z694⟩,⟨(R u32 Z1642 32),Z5582,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),(R Z6464 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,(R (R Z7050 u58 58) u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3656,(R Z7232 u85 85),(R u65 Z227 65)⟩,⟨(R u82 Z1029 82),Z5110,Z7838,(R u82 Z1029 82)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5859,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2670,(R Z6720 u89 89),Z2670,Z2670⟩⟩,⟨⟨Z382,Z3866,(R (R Z7359 u58 58) u122 122),Z382⟩,⟨(R Z1328 u18 18),Z5265,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2020,Z6084,Z2020,Z2020⟩,⟨Z2865,(R Z6834 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z567,Z4925,(R Z7586 u89 89),Z567⟩,⟨Z1519,Z5403,Z1519,Z1519⟩,⟨(R u105 Z2227 105),Z6258,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R u125 Z3249 125),Z6966,(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z738,Z5006,(R Z7701 u89 89),Z738⟩,⟨(R u96 Z1658 96),Z5666,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R Z6510 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3446,(R (R Z7107 u85 85) u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z276,Z3715,Z7253,Z276⟩,⟨(R u82 Z1139 82),Z5156,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1932,Z5956,Z1932,Z1932⟩,⟨Z2734,Z6744,Z2734,Z2734⟩⟩,⟨⟨Z470,Z4743,(R (R Z7392 u58 58) u122 122),Z470⟩,⟨Z1379,Z5288,Z1379,Z1379⟩,⟨(R u48 Z2047 48),(R Z6126 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,Z6859,Z3009,Z3009⟩⟩,⟨⟨Z634,Z4941,Z7625,Z634⟩,⟨(R u96 Z1557 96),Z5455,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),Z6312,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3319,(R Z6988 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z774,Z5024,(R (R (R Z7730 u58 58) u89 89) u122 122),Z774⟩,⟨Z1765,Z5711,Z1765,Z1765⟩,⟨(R u112 Z2433 112),Z6556,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3506,Z7135,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3517,(R (R Z7142 u58 58) u122 122),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5032,(R (R Z7738 u58 58) u122 122),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1787 u33 33),Z5723,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2453,Z6562,Z2453,Z2453⟩⟩,⟨⟨Z287,Z3741,(R (R Z7262 u58 58) u122 122),Z287⟩,⟨Z1151,Z5168,Z1151,Z1151⟩,⟨Z1946,Z5970,Z1946,Z1946⟩,⟨(R (R Z2755 u50 50) u53 53),Z6751,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z476,Z4763,Z7418,Z476⟩,⟨Z1395,Z5304,Z1395,Z1395⟩,⟨(R u112 Z2064 112),Z6138,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,(R (R Z6871 u58 58) u122 122),Z3031,Z3031⟩⟩,⟨⟨Z645,Z4946,(R (R Z7634 u85 85) u89 89),Z645⟩,⟨Z1570,Z5477,Z1570,Z1570⟩,⟨(R u112 Z2275 112),Z6334,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,Z6997,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3560,Z7178,(R u1 Z103 1)⟩,⟨(R Z957 u17 17),Z5059,Z7770,(R Z957 u17 17)⟩,⟨Z1828,Z5771,Z1828,Z1828⟩,⟨(R u112 Z2478 112),Z6612,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3810,(R (R Z7304 u58 58) u122 122),(R Z322 u5 5)⟩,⟨(R Z1198 u85 85),Z5203,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1969,Z6014,Z1969,Z1969⟩,⟨Z2786,Z6774,Z2786,Z2786⟩⟩,⟨⟨(R Z507 u66 66),Z4822,Z7451,(R Z507 u66 66)⟩,⟨(R u32 Z1425 32),Z5347,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨Z3103,Z6904,Z3103,Z3103⟩⟩,⟨⟨Z668,Z4972,(R Z7656 u85 85),Z668⟩,⟨(R u96 Z1603 96),Z5547,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u125 (R u105 Z2333 105) 125),Z6432,(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3376,Z7027,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z184,Z3632,(R Z7215 u85 85),Z184⟩,⟨(R Z1015 u18 18),Z5078,Z7806,(R Z1015 u18 18)⟩,⟨Z1859,Z5815,Z1859,Z1859⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6684,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3832,(R Z7344 u89 89),(R Z352 u67 67)⟩,⟨(R u96 Z1238 96),Z5248,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2006,Z6052,Z2006,Z2006⟩,⟨Z2829,Z6816,Z2829,Z2829⟩⟩,⟨⟨Z542,Z4908,(R Z7568 u85 85),Z542⟩,⟨Z1466,Z5376,Z1466,Z1466⟩,⟨Z2207,Z6216,Z2207,Z2207⟩,⟨(R Z3182 u61 61),(R (R Z6929 u58 58) u122 122),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z706,Z4993,(R (R (R Z7685 u58 58) u85 85) u122 122),Z706⟩,⟨(R u96 Z1647 96),Z5597,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R Z6478 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3424,Z7058,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z247,Z3665,(R Z7239 u89 89),Z247⟩,⟨(R (R Z1063 u5 5) u17 17),Z5137,(R (R Z7849 u58 58) u122 122),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1918 u97 97),Z5865,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2675 u115 115),Z6727,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z400,Z3876,Z7366,Z400⟩,⟨(R (R Z1356 u89 89) u122 122),Z5270,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2025,Z6096,Z2025,Z2025⟩,⟨Z2887,Z6842,Z2887,Z2887⟩⟩,⟨⟨Z593,Z4930,Z7595,Z593⟩,⟨(R u32 Z1530 32),Z5410,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2232,Z6278,Z2232,Z2232⟩,⟨Z3264,(R Z6973 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z743,Z5011,(R (R (R Z7709 u58 58) u89 89) u122 122),Z743⟩,⟨(R Z1734 u33 33),Z5679,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2407 48),(R (R (R Z6522 u58 58) u89 89) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R (R (R Z7115 u58 58) u85 85) u122 122),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3524,(R (R Z7149 u58 58) u122 122),(R u1 Z40 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5036,(R (R Z7745 u58 58) u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z5744,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z6578,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3758,(R (R Z7269 u58 58) u122 122),(R Z294 u66 66)⟩,⟨Z1162,Z5185,Z1162,Z1162⟩,⟨Z1953,(R Z5984 u85 85),Z1953,Z1953⟩,⟨Z2764,Z6755,Z2764,Z2764⟩⟩,⟨⟨(R Z484 u9 9),Z4773,(R Z7428 u85 85),(R Z484 u9 9)⟩,⟨Z1405,Z5309,Z1405,Z1405⟩,⟨(R u112 Z2073 112),Z6150,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z6878 u58 58) u122 122),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z650,Z4950,(R (R Z7639 u85 85) u89 89),Z650⟩,⟨(R u32 Z1575 32),Z5487,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z6344,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,Z7003,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z152,Z3579,Z7186,Z152⟩,⟨Z967,Z5063,Z7774,Z967⟩,⟨Z1844,Z5783,Z1844,Z1844⟩,⟨(R u112 Z2482 112),(R (R Z6620 u58 58) u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z329,Z3817,Z7322,Z329⟩,⟨(R u32 Z1209 32),Z5213,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1974,Z6022,Z1974,Z1974⟩,⟨Z2797,(R Z6782 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z512,Z4859,(R (R Z7458 u58 58) u122 122),Z512⟩,⟨(R u32 Z1432 32),Z5357,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z6188 u85 85),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u125 Z3146 125),Z6908,(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩,⟨⟨Z676,Z4976,(R Z7663 u85 85),Z676⟩,⟨(R u96 Z1607 96),Z5556,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u125 (R u105 Z2340 105) 125),(R (R Z6450 u85 85) u89 89),(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,⟨Z3385,Z7032,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3641,Z7221,(R (R Z188 u66 66) u67 67)⟩,⟨(R u82 Z1019 82),Z5093,(R (R Z7812 u58 58) u122 122),(R u82 Z1019 82)⟩,⟨Z1866,Z5833,Z1866,Z1866⟩,⟨Z2647,Z6694,Z2647,Z2647⟩⟩,⟨⟨Z357,Z3858,(R Z7349 u89 89),Z357⟩,⟨(R u96 Z1245 96),Z5258,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2013,(R Z6059 u89 89),Z2013,Z2013⟩,⟨(R Z2836 u115 115),(R Z6823 u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z557,Z4912,(R Z7573 u85 85),Z557⟩,⟨Z1480,Z5381,Z1480,Z1480⟩,⟨(R Z2212 u41 41),Z6228,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3211,Z6937,Z3211,Z3211⟩⟩,⟨⟨Z720,Z4997,(R Z7692 u89 89),Z720⟩,⟨(R u96 Z1651 96),Z5624,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),(R Z6486 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3433,(R (R Z7065 u58 58) u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z263,Z3672,(R Z7244 u89 89),Z263⟩,⟨Z1095,Z5143,Z1095,Z1095⟩,⟨(R Z1923 u97 97),Z5871,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2679 u115 115),Z6732,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R (R Z7374 u58 58) u122 122),(R u65 Z434 65)⟩,⟨Z1368,Z5275,Z1368,Z1368⟩,⟨Z2029,Z6108,Z2029,Z2029⟩,⟨Z2892,Z6848,Z2892,Z2892⟩⟩,⟨⟨Z614,Z4934,Z7610,Z614⟩,⟨(R u32 Z1534 32),Z5422,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z6286,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z6979 u58 58) u85 85) u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z747,Z5015,(R (R (R Z7720 u58 58) u89 89) u122 122),Z747⟩,⟨Z1749,Z5697,Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z6538,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3462,(R Z7122 u89 89),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3530,(R (R Z7160 u58 58) u122 122),(R u1 Z89 1)⟩,⟨(R u82 Z924 82),Z5047,(R (R Z7756 u58 58) u122 122),(R u82 Z924 82)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5752,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2466 48),Z6586,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3762,Z7281,(R Z299 u66 66)⟩,⟨Z1173,Z5193,Z1173,Z1173⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨Z2773,Z6762,Z2773,Z2773⟩⟩,⟨⟨Z491,Z4779,(R Z7438 u89 89),Z491⟩,⟨(R Z1409 u89 89),Z5319,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u105 Z2113 105),(R (R Z6158 u58 58) u122 122),(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6890 u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z654,Z4957,(R Z7646 u85 85),Z654⟩,⟨(R u32 Z1579 32),Z5505,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2304,Z6410,Z2304,Z2304⟩,⟨Z3337,Z7007,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z158,Z3613,Z7192,Z158⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5067,(R (R Z7788 u58 58) u122 122),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1848,Z5792,Z1848,Z1848⟩,⟨(R u112 Z2487 112),Z6658,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z340,Z3824,(R (R Z7329 u58 58) u122 122),Z340⟩,⟨(R u32 Z1216 32),Z5224,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1988,Z6034,Z1988,Z1988⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6790 u58 58) u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z4879,Z7475,Z522⟩,⟨(R u96 Z1445 96),Z5362,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2166 105),Z6194,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z6913,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z690,Z4981,(R Z7674 u85 85),Z690⟩,⟨(R u32 Z1628 32),Z5565,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),(R Z6458 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,Z7044,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3649,(R (R Z7227 u85 85) u89 89),(R Z192 u67 67)⟩,⟨Z1024,Z5104,(R (R Z7834 u58 58) u122 122),Z1024⟩,⟨Z1871,Z5849,Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),Z6714,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3862,Z7354,Z378⟩,⟨(R u57 Z1267 57),Z5262,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2017,Z6066,Z2017,Z2017⟩,⟨Z2841,(R Z6829 u89 89),Z2841,Z2841⟩⟩,⟨⟨(R Z563 u67 67),Z4922,(R Z7580 u89 89),(R Z563 u67 67)⟩,⟨(R u125 Z1502 125),Z5393,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2223,(R Z6248 u85 85),Z2223,Z2223⟩,⟨(R Z3235 u61 61),(R Z6960 u89 89),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z735,Z5002,(R Z7697 u89 89),Z735⟩,⟨(R u96 Z1655 96),Z5658,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),(R Z6500 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3439,Z7102,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3688,Z7249,(R Z270 u5 5)⟩,⟨(R u82 Z1133 82),Z5147,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1929,Z5930,Z1929,Z1929⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z6737 u89 89),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4737,Z7386,(R u105 (R u65 Z447 65) 105)⟩,⟨Z1375,Z5283,Z1375,Z1375⟩,⟨(R u48 Z2041 48),Z6120,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3000 57),(R (R Z6853 u58 58) u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z621,Z4938,Z7621,Z621⟩,⟨(R u96 Z1548 96),Z5430,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),(R Z6306 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6984 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z771,Z5019,(R Z7725 u89 89),Z771⟩,⟨(R (R Z1761 u66 66) u97 97),Z5707,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2430 112),Z6547,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3501,Z7128,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3538,(R (R Z7167 u58 58) u122 122),(R u1 Z99 1)⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5055,Z7761,(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1820,Z5760,Z1820,Z1820⟩,⟨(R u112 Z2474 112),Z6596,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z309,Z3794,(R (R Z7287 u58 58) u122 122),Z309⟩,⟨Z1193,Z5197,Z1193,Z1193⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,⟨Z2781,Z6769,Z2781,Z2781⟩⟩,⟨⟨Z498,Z4814,(R Z7442 u89 89),Z498⟩,⟨Z1413,Z5342,Z1413,Z1413⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6170,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3077,(R (R Z6898 u58 58) u122 122),Z3077,Z3077⟩⟩,⟨⟨Z659,Z4968,(R Z7650 u85 85),Z659⟩,⟨(R u96 Z1599 96),Z5531,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u125 (R u105 Z2327 105) 125),Z6418,(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3351,Z7014,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z162,Z3617,Z7197,Z162⟩,⟨Z999,Z5071,(R (R Z7794 u58 58) u122 122),Z999⟩,⟨Z1853,Z5810,Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3828,(R Z7335 u85 85),(R Z347 u67 67)⟩,⟨(R u96 Z1229 96),Z5231,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1993,Z6042,Z1993,Z1993⟩,⟨Z2822,Z6810,Z2822,Z2822⟩⟩,⟨⟨(R Z536 u9 9),Z4903,Z7481,(R Z536 u9 9)⟩,⟨(R u96 Z1452 96),Z5367,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2180,Z6202,Z2180,Z2180⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z6921 u89 89),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z695,Z4986,(R (R (R Z7679 u58 58) u85 85) u122 122),Z695⟩,⟨(R u96 Z1643 96),Z5583,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),(R Z6470 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,Z7051,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3658,(R Z7234 u85 85),(R u65 Z231 65)⟩,⟨(R u82 Z1030 82),Z5116,(R (R Z7840 u58 58) u122 122),(R u82 Z1030 82)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5860,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2671,Z6721,Z2671,Z2671⟩⟩,⟨⟨Z383,Z3868,Z7360,Z383⟩,⟨(R (R Z1329 u18 18) u58 58),Z5266,(R (R Z1329 u18 18) u58 58),(R (R Z1329 u18 18) u58 58)⟩,⟨Z2021,Z6086,Z2021,Z2021⟩,⟨Z2866,(R Z6835 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z574,Z4926,Z7589,Z574⟩,⟨(R u32 Z1520 32),Z5404,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2228 105),Z6262,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R u125 Z3250 125),(R (R Z6968 u58 58) u122 122),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z739,Z5007,(R (R (R Z7702 u58 58) u89 89) u122 122),Z739⟩,⟨Z1712,Z5667,Z1712,Z1712⟩,⟨(R u48 Z2403 48),(R Z6512 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3447,(R Z7108 u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z277,Z3716,(R (R Z7254 u58 58) u122 122),Z277⟩,⟨(R u82 Z1140 82),Z5160,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1934,Z5958,Z1934,Z1934⟩,⟨Z2748,(R (R Z6745 u58 58) u122 122),Z2748,Z2748⟩⟩,⟨⟨Z471,Z4751,Z7393,Z471⟩,⟨Z1380,Z5290,Z1380,Z1380⟩,⟨(R u48 Z2048 48),Z6130,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z3011 57),(R (R Z6860 u58 58) u122 122),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4942,(R (R Z7627 u58 58) u122 122),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5464,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),Z6314,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3320,(R (R (R Z6989 u58 58) u89 89) u122 122),Z3320,Z3320⟩⟩,⟨⟨Z775,Z5028,Z7733,Z775⟩,⟨Z1770,Z5712,Z1770,Z1770⟩,⟨(R u112 Z2434 112),(R (R Z6557 u58 58) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3510,Z7137,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37783 ok37783)
